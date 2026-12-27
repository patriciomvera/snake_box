import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s42698 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391797) (lf 57349) (lf 57349)) (node (lf 972861642219094152) (lf 1008905279020490804) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548469) (lf 7895981169550786134046) (lf 1548469) (lf 1548469)) (node (lf 15101321433) (lf 1949806) (lf 15101321433) (lf 15101321433))) (node (node (lf 79791760605869320014209030) (lf 3195245) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 96218610196615) (lf 7084252365015470014480) (lf 96218610196615) (lf 96218610196615)) (node (lf 4899528713) (lf 7527055302971760164908) (lf 4899528713) (lf 4899528713)) (node (lf 7047258153) (lf 9076770962947600744504) (lf 7047258153) (lf 7047258153))) (node (node (lf 7526974222789667537028) (lf 878296495538143256) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1062944631225090188) (lf 7084252369413516525592) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130856783528134) (lf 7896125303430559924288) (lf 130856783528134) (lf 130856783528134)) (lf 16040943791)) (node (node (lf 99516071190675) (lf 918821190502998046) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416508055) (lf 7379409283991684235292) (lf 12416508055) (lf 12416508055)) (node (lf 5973401625) (lf 7969660049559096819724) (lf 5973401625) (lf 5973401625)) (lf 1843393))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 120958896808076) (lf 1080969474624847936) (lf 120958896808076) (lf 120958896808076)) (node (lf 12819226783) (lf 7379562407478526738462) (lf 12819226783) (lf 12819226783)) (node (lf 1990891) (lf 129755660517446) (lf 1990891) (lf 1990891))) (node (node (lf 110512261177481) (lf 3416479) (lf 110512261177481) (lf 110512261177481)) (node (lf 31338833158153) (lf 6346436645261274316816) (lf 31338833158153) (lf 31338833158153)) (node (lf 119310502125705) (lf 7896107278036934131756) (lf 119310502125705) (lf 119310502125705)) (node (lf 1080992018976014504) (lf 8707908146763358076998) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 87420906365063) (lf 1008895936929988632) (lf 87420906365063) (lf 87420906365063)) (node (lf 855780147877691534) (lf 6346436649659320827928) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1513271053890715720) (lf 76974940848136) (lf 1513271053890715720) (lf 1513271053890715720)) (lf 16443662547)) (node (node (lf 47830836371475) (lf 918826688061136936) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737953542185) (lf 7084324429206577840156) (lf 35737953542185) (lf 35737953542185)) (node (lf 123709622509721) (lf 1163278) (lf 123709622509721) (lf 123709622509721)) (lf 3211529))) (node (node (node (lf 13221798021) (lf 3211601) (lf 13221798021) (lf 13221798021)) (node (lf 1351843) (lf 1008918477656555596) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 6641602578033813061672) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 8560262117887677497380) (lf 15638241477) (lf 15638241477))) (node (node (lf 909820592747806859) (lf 774708755769425936) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 128105521160329) (lf 6641611572038928285712) (lf 128105521160329) (lf 128105521160329)) (node (lf 1679563) (lf 7527136368864564609070) (lf 1679563) (lf 1679563)) (lf 59930162339885)) (node (node (lf 1140973581) (lf 864776894657355804) (lf 1140973581) (lf 1140973581)) (node (lf 1482805) (lf 6641611576436974796824) (lf 1482805) (lf 1482805)) (node (lf 12544308438262711205908) (lf 134149546344456) (lf 12544308438262711205908) (lf 12544308438262711205908)) (lf 7986798679)) (node (node (lf 14429642899) (lf 963864889196724268) (lf 14429642899) (lf 14429642899)) (node (lf 106115288703145) (lf 7896017197248293535772) (lf 106115288703145) (lf 106115288703145)) (node (lf 1827027) (lf 134150351650836) (lf 1827027) (lf 1827027)) (lf 3391773))) (node (node (node (lf 13355835527) (lf 3318163) (lf 13355835527) (lf 13355835527)) (node (lf 125905692598437) (lf 5829855753602429288464) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821732469624815622) (lf 7527136365566029725736) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927719) (lf 129755526299716) (lf 7449927719) (lf 7449927719))) (node (node (lf 95117487743115) (lf 1008885487810928656) (lf 95117487743115) (lf 95117487743115)) (node (lf 15771984011) (lf 8265006115321614434320) (lf 15771984011) (lf 15771984011)) (node (lf 130305886871693) (lf 8265006135112823734324) (lf 130305886871693) (lf 130305886871693)) (lf 15906676941)) (node (node (lf 14161191059) (lf 1008913529384468508) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025317) (lf 8265006119719660945432) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881943) (lf 8560117987306438590472) (lf 122610110881943) (lf 122610110881943)) (lf 1693418338057388088)) (node (node (lf 48932092846089) (lf 918829986596020270) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564843) (lf 8855401011470265925660) (lf 1564843) (lf 1564843)) (node (lf 1810589) (lf 118758262374436) (lf 1810589) (lf 1810589)) (lf 3309863)))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 1204357) (lf 1204357)) (node (lf 972878684850651272) (lf 900825483422728227) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1564735) (lf 7084333437505344225310) (lf 1564735) (lf 1564735)) (node (lf 876645) (lf 108863999754296) (lf 876645) (lf 876645))) (node (node (lf 110510650499207) (lf 3342703) (lf 110510650499207) (lf 110510650499207)) (node (lf 127004935774343) (lf 8264843985735028801552) (lf 127004935774343) (lf 127004935774343)) (node (lf 7047028805) (lf 7084360466799689891884) (lf 7047028805) (lf 7047028805)) (node (lf 108807456308923179341512744) (lf 9076843020541638803512) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7527046286980976582788) (lf 810737553325326360) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1433647) (lf 8264843990133075312664) (lf 1433647) (lf 1433647)) (node (lf 130856783495310) (lf 8855401031261475225664) (lf 130856783495310) (lf 130856783495310)) (lf 62129856946281)) (node (node (lf 99516071190661) (lf 1008893184392585246) (lf 99516071190661) (lf 99516071190661)) (node (lf 16577355943) (lf 8855148809891132719132) (lf 16577355943) (lf 16577355943)) (node (lf 5973401625) (lf 101164465455116) (lf 5973401625) (lf 5973401625)) (lf 3195139))) (node (node (node (lf 4630618117) (lf 3342661) (lf 4630618117) (lf 4630618117)) (node (lf 1288081174635470870) (lf 918844280247222339) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1441187619047702584) (lf 8855301933377975222302) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990819) (lf 134154915053656) (lf 1990819) (lf 1990819))) (node (node (lf 7379454313395251101828) (lf 3441023) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10920724715757726105608) (lf 7527028265980833103888) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 128106595131529) (lf 8265060173910305767468) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960491) (lf 9003074076237361938520) (lf 7449960491) (lf 7449960491))) (node (node (lf 10671497359) (lf 1080953530968047640) (lf 10671497359) (lf 10671497359)) (node (lf 1071961176664227982) (lf 7379454317788934766616) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1728595) (lf 7305577260705321746440) (lf 1728595) (lf 1728595)) (lf 16309182643)) (node (node (lf 10256777031044682629126) (lf 1008898686447255592) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3825639465) (lf 8264916049926136627228) (lf 3825639465) (lf 3825639465)) (node (lf 123159866687640) (lf 1212436) (lf 123159866687640) (lf 123159866687640)) (lf 3244303))) (node (node (node (lf 2617319431) (lf 3424597) (lf 2617319431) (lf 2617319431)) (node (lf 1351717) (lf 1080976068271767619) (lf 1351717) (lf 1351717)) (node (lf 6778626117) (lf 7895981175048344272936) (lf 6778626117) (lf 6778626117)) (node (lf 15906676901) (lf 8560118003799113007142) (lf 15906676901) (lf 15906676901))) (node (node (lf 24740957888523) (lf 810737552788455440) (lf 24740957888523) (lf 24740957888523)) (node (lf 8560118005452542083208) (lf 7895990169053459496976) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1663115) (lf 7527172397661583638574) (lf 1663115) (lf 1663115)) (lf 16175177963)) (node (node (lf 79724190736521) (lf 900809546141335580) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339638464533) (lf 7895990173451506008088) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 7969732104954111623176) (lf 1761367) (lf 1761367)) (lf 7986913385)) (node (node (lf 14429642887) (lf 1008900880973979692) (lf 14429642887) (lf 14429642887)) (node (lf 864792845361676440) (lf 7527136358968959959068) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1810525) (lf 8707908119275567382548) (lf 1810525) (lf 1810525)) (lf 3522845))) (node (node (node (lf 7305658333200028598407) (lf 3490145) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 125906229502117) (lf 6641512492847125954576) (lf 125906229502117) (lf 125906229502117)) (node (lf 118210990497927) (lf 7527172394363048755240) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040927463) (lf 134154915053656) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552835723) (lf 1080953530431176720) (lf 112711552835723) (lf 112711552835723)) (node (lf 11068316684945203691532) (lf 8855337954478412857360) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1062970472097464516) (lf 8265042163909842763828) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1957999)) (node (node (lf 1220629) (lf 756694358199435294) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 8855337958876459368472) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116164759) (lf 9002893888271801679880) (lf 135804116164759) (lf 135804116164759)) (lf 2007229)) (node (node (lf 10330573028832560988168) (lf 1008901980485607470) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362575925) (lf 6641584558137745408030) (lf 4362575925) (lf 4362575925)) (node (lf 6510338079) (lf 1359910) (lf 6510338079) (lf 6510338079)) (lf 3457321)))) (node (node (node (node (lf 1204359) (lf 3522875) (lf 1204359) (lf 1204359)) (node (lf 1279072875734867988) (lf 918839882200670272) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 4228243487) (lf 8264925058224903012382) (lf 4228243487) (lf 4228243487)) (node (lf 1925349) (lf 134152767569976) (lf 1925349) (lf 1925349))) (node (node (lf 84122371432581) (lf 3252619) (lf 84122371432581) (lf 84122371432581)) (node (lf 8486285992611741450374) (lf 6420178585559972954128) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047159881) (lf 8264952087519248678956) (lf 7047159881) (lf 7047159881)) (node (lf 132506789388489) (lf 9002902928456405270596) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 25840603766799) (lf 900803493190197272) (lf 25840603766799) (lf 25840603766799)) (node (lf 11142328850567594852390) (lf 6420178589958019465240) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 5167980561) (lf 8855355999663247949896) (lf 5167980561) (lf 5167980561)) (lf 1657386792662171752)) (node (node (lf 810733705035423890) (lf 1080971123556745246) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 16577257623) (lf 7084306414808068325404) (lf 16577257623) (lf 16577257623)) (node (lf 729161) (lf 134149814779916) (lf 729161) (lf 729161)) (lf 3293443))) (node (node (node (lf 10000343173) (lf 3375433) (lf 10000343173) (lf 10000343173)) (node (lf 122056462221454) (lf 1008916274136809539) (lf 122056462221454) (lf 122056462221454)) (node (lf 12953559225) (lf 8855337962174994251806) (lf 12953559225) (lf 12953559225)) (node (lf 7047258149) (lf 91270471270436) (lf 7047258149) (lf 7047258149))) (node (node (lf 1006739467) (lf 734170311808974864) (lf 1006739467) (lf 1006739467)) (node (lf 101716168335525) (lf 6420241635954756255760) (lf 101716168335525) (lf 101716168335525)) (node (lf 1044945627757707400) (lf 8855446056262632734764) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16040943819)) (node (node (lf 11745222795) (lf 711654507528044572) (lf 11745222795) (lf 11745222795)) (node (lf 7717953587) (lf 6420241640352802766872) (lf 7717953587) (lf 7717953587)) (node (lf 16309215443) (lf 91268592222216) (lf 16309215443) (lf 16309215443)) (lf 16443662517)) (node (node (lf 87421443301511) (lf 783720904101576748) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362543129) (lf 7379481341585722294300) (lf 4362543129) (lf 4362543129)) (node (lf 761939) (lf 127553281785876) (lf 761939) (lf 761939)) (lf 3211543))) (node (node (node (lf 4764917767) (lf 3408215) (lf 4764917767) (lf 4764917767)) (node (lf 29140078338053) (lf 1080981565829988387) (lf 29140078338053) (lf 29140078338053)) (node (lf 112713432342661) (lf 7379481348182792060968) (lf 112713432342661) (lf 112713432342661)) (node (lf 9003074085041038983332) (lf 118759604551736) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 24740957921293) (lf 900799095143686160) (lf 24740957921293) (lf 24740957921293)) (node (lf 3154485291) (lf 7379508356586416799760) (lf 3154485291) (lf 3154485291)) (node (lf 7315497035) (lf 8265060175009817395246) (lf 7315497035) (lf 7315497035)) (lf 15906726061)) (node (node (lf 9731948684) (lf 918820090991370268) (lf 9731948684) (lf 9731948684)) (node (lf 93091568025198314593337364) (lf 7379508360984463310872) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151174) (lf 7969741112153366380552) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 7986815033)) (node (node (lf 31337759301653) (lf 1080971124496269356) (lf 31337759301653) (lf 31337759301653)) (node (lf 516147) (lf 7527172387765978988572) (lf 516147) (lf 516147)) (node (lf 761933) (lf 118757322850326) (lf 761933) (lf 761933)) (lf 3473695))) (node (node (node (lf 40133852209157) (lf 3195235) (lf 40133852209157) (lf 40133852209157)) (node (lf 8412490009117514285188) (lf 7895891089861657165840) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466154191170060422) (lf 8265060171711282511912) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577847527) (lf 135255500439656) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293082253) (lf 702645109250031640) (lf 95118293082253) (lf 95118293082253)) (node (lf 11068532865973856010252) (lf 8265105194513416765456) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8707854107422429315212) (lf 8855355988668131672116) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7449960495)) (node (node (lf 29139004497941) (lf 878297595452440606) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002839869819446395028) (lf 8265105198911463276568) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571222) (lf 8707754990291166740488) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 7986864223)) (node (node (lf 101715094462601) (lf 864790095440904244) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094074909) (lf 7895963155152276619294) (lf 4094074909) (lf 4094074909)) (node (lf 15101321431) (lf 127554489745446) (lf 15101321431) (lf 15101321431)) (lf 3391789)))) (node (node (node (node (lf 1335435) (lf 3440961) (lf 1335435) (lf 1335435)) (node (lf 121506572181645) (lf 963877535526600768) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575599) (lf 7527082316872943042590) (lf 12953575599) (lf 12953575599)) (node (lf 1925351) (lf 129755526299716) (lf 1925351) (lf 1925351))) (node (node (lf 110511187370117) (lf 3449251) (lf 110511187370117) (lf 110511187370117)) (node (lf 57727112241189) (lf 7526983229984559317008) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502125765) (lf 7896071249239915102252) (lf 119310502125765) (lf 119310502125765)) (node (lf 1080992019110461640) (lf 8781695121958818873412) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9961448981879765196806) (lf 918841536568459288) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 131403384971407) (lf 7526983234382605828120) (lf 131403384971407) (lf 131403384971407)) (node (lf 7584096329) (lf 8265105227498765598796) (lf 7584096329) (lf 7584096329)) (lf 16175177961)) (node (node (lf 1237015) (lf 864783498371137576) (lf 1237015) (lf 1237015)) (node (lf 1107986675349635222) (lf 8264898035527627112476) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 53332287234073) (lf 129751768203276) (lf 53332287234073) (lf 53332287234073)) (lf 3514795))) (node (node (node (lf 11074117765) (lf 3391821) (lf 11074117765) (lf 11074117765)) (node (lf 303139) (lf 963882476215304227) (lf 303139) (lf 303139)) (node (lf 614467) (lf 8265105202209998159902) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 101166076067876) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476770955) (lf 878287698908119056) (lf 11476770955) (lf 11476770955)) (node (lf 128105521160359) (lf 7527046280379342618640) (lf 128105521160359) (lf 128105521160359)) (node (lf 1663051) (lf 7896017207143898185774) (lf 1663051) (lf 1663051)) (lf 1941613)) (node (node (lf 11745353871) (lf 774708756574732316) (lf 11745353871) (lf 11745353871)) (node (lf 16308936883) (lf 7527046284777389129752) (lf 16308936883) (lf 16308936883)) (node (lf 5973254165) (lf 108860778528776) (lf 5973254165) (lf 5973254165)) (lf 974963)) (node (node (lf 118207768879239) (lf 900814488306475052) (lf 118207768879239) (lf 118207768879239)) (node (lf 12416622745) (lf 8855220867485170778140) (lf 12416622745) (lf 12416622745)) (node (lf 1558297154291384394) (lf 107762072190996) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3424537))) (node (node (node (lf 11208302727) (lf 3391835) (lf 11208302727) (lf 11208302727)) (node (lf 88255274414891845003001860) (lf 1080987066810892384) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026930679425286276) (lf 7896017203845363302440) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274567) (lf 135252279214136) (lf 7047274567) (lf 7047274567))) (node (node (lf 42333143932933) (lf 918813493921603600) (lf 42333143932933) (lf 42333143932933)) (node (lf 11611234443) (lf 8855247882485865283600) (lf 11611234443) (lf 11611234443)) (node (lf 7315496973) (lf 8855446057362144362542) (lf 7315496973) (lf 7315496973)) (lf 132507057823917)) (node (node (lf 1543675923) (lf 963877533110681628) (lf 1543675923) (lf 1543675923)) (node (lf 134702322573477) (lf 8855247886883911794712) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804250415315) (lf 127552476479496) (lf 135804250415315) (lf 135804250415315)) (lf 7852466233)) (node (node (lf 48932092846103) (lf 864786796906020910) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564861) (lf 7896125283639350624284) (lf 1564861) (lf 1564861)) (node (lf 1843421) (lf 1343524) (lf 1843421) (lf 1843421)) (lf 3195173))) (node (node (node (lf 40134926082057) (lf 3178857) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811084653856798556166) (lf 6198808649475800924176) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259987013) (lf 8855446054063609479208) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 9002893914660080746552) (lf 16577781927) (lf 16577781927))) (node (node (lf 112710479093893) (lf 878288798956634136) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304812884133) (lf 6198808653873847435288) (lf 130304812884133) (lf 130304812884133)) (node (lf 16040681615) (lf 7527172407557188288576) (lf 16040681615) (lf 16040681615)) (lf 132507192090799)) (node (node (lf 1946329093) (lf 878307491057238046) (lf 1946329093) (lf 1946329093)) (node (lf 16577405107) (lf 6346391615862070296604) (lf 16577405107) (lf 16577405107)) (node (lf 1777753) (lf 8707836055084459556872) (lf 1777753) (lf 1777753)) (lf 210014103650366)) (node (node (lf 119307280490633) (lf 918833290969448500) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953559197) (lf 6641602572536254922782) (lf 12953559197) (lf 12953559197)) (node (lf 14967038111) (lf 1622086) (lf 14967038111) (lf 14967038111)) (lf 3457327))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 972878684850667668) (lf 1008913530995081268) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12684992669) (lf 8264916051025648255006) (lf 12684992669) (lf 12684992669)) (node (lf 15101305049) (lf 1998964) (lf 15101305049) (lf 15101305049))) (node (node (lf 79791760605869320014209028) (lf 3244397) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 127005338443943) (lf 7379400270195359711248) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933166964745) (lf 7895990184446622285868) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584161865) (lf 8707908139066776682552) (lf 7584161865) (lf 7584161865))) (node (node (lf 7527046280383705464964) (lf 783709901133471768) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062952877763674252) (lf 7379400274593406222360) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 122059348295822) (lf 8265060184905422045248) (lf 122059348295822) (lf 122059348295822)) (lf 16040911023)) (node (node (lf 99516339626131) (lf 918841536971112478) (lf 99516339626131) (lf 99516339626131)) (node (lf 16577405095) (lf 7526983236581629083676) (lf 16577405095) (lf 16577405095)) (node (lf 6510288983) (lf 90169349013516) (lf 6510288983) (lf 6510288983)) (lf 16175079617))) (node (node (node (lf 2483101701) (lf 3178821) (lf 2483101701) (lf 2483101701)) (node (lf 990895282651824268) (lf 1080969471201927232) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1581121) (lf 7527136360068471586846) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 134153707094086) (lf 1925315) (lf 1925315))) (node (node (lf 110512261243017) (lf 3359103) (lf 110512261243017) (lf 110512261243017)) (node (lf 57728185999397) (lf 6420223621556246741008) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595147913) (lf 8265042159511796252716) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 8707908156658962727000) (lf 7449976939) (lf 7449976939))) (node (node (lf 96216999387271) (lf 1008889885857701912) (lf 96216999387271) (lf 96216999387271)) (node (lf 1071961176664260774) (lf 6420223625954293252120) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1513262256455483408) (lf 78074452492296) (lf 1513262256455483408) (lf 1513262256455483408)) (lf 16443662515)) (node (node (lf 47830836371463) (lf 918841537642201128) (lf 47830836371463) (lf 47830836371463)) (node (lf 35737953542169) (lf 7379472334386467536924) (lf 35737953542169) (lf 35737953542169)) (node (lf 119311441666201) (lf 118756785979406) (lf 119311441666201) (lf 119311441666201)) (lf 3227913))) (node (node (node (lf 7231862348606289805445) (lf 3244369) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1368227) (lf 1008918473160097859) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 7084324435803647606824) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 101166210285606) (lf 15638241445) (lf 15638241445))) (node (node (lf 1155085) (lf 878296495001272336) (lf 1155085) (lf 1155085)) (node (lf 828755251310133384) (lf 7084333429808762830864) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15772262603) (lf 7896071250339426730030) (lf 15772262603) (lf 15772262603)) (lf 13429734148749317144620)) (node (node (lf 1140973577) (lf 864780749122306076) (lf 1140973577) (lf 1140973577)) (node (lf 31339638579237) (lf 7084333434206809341976) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544308436063285182484) (lf 6125057697579801018376) (lf 12544308436063285182484) (lf 12544308436063285182484)) (lf 16577880279)) (node (node (lf 10671546503) (lf 963864884029186092) (lf 10671546503) (lf 10671546503)) (node (lf 106115288703129) (lf 8264952078723155656732) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827019) (lf 7305793440084505690132) (lf 1827019) (lf 1827019)) (lf 3440925))) (node (node (node (lf 11208417415) (lf 3375457) (lf 11208417415) (lf 11208417415)) (node (lf 99517145063557) (lf 6198790635077291409424) (lf 99517145063557) (lf 99517145063557)) (node (lf 14430052551) (lf 7896071247040891846696) (lf 14430052551) (lf 14430052551)) (node (lf 7986798663) (lf 130855037943876) (lf 7986798663) (lf 7986798663))) (node (node (lf 112709673787531) (lf 1008885487811190800) (lf 112709673787531) (lf 112709673787531)) (node (lf 8633859947400709554314) (lf 8855301925681393827856) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306960629957) (lf 8855301945472603127860) (lf 130306960629957) (lf 130306960629957)) (lf 15906676909)) (node (node (lf 14161207443) (lf 1080953531236483100) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025301) (lf 8855301930079440338968) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415303) (lf 7969876220142187741192) (lf 135804250415303) (lf 135804250415303)) (lf 1693417238545760312)) (node (node (lf 10330573011789929414664) (lf 918841538044854318) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1466539) (lf 8855446047466539712540) (lf 1466539) (lf 1466539)) (node (lf 1826911) (lf 127554355527716) (lf 1826911) (lf 1826911)) (lf 3326247)))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 1335429) (lf 1335429)) (node (lf 1286173) (lf 900825483422752832) (lf 1286173) (lf 1286173)) (node (lf 4362592303) (lf 7379481342685233922078) (lf 4362592303) (lf 4362592303)) (node (lf 876647) (lf 118759604551736) (lf 876647) (lf 876647))) (node (node (lf 92919001325703) (lf 3375473) (lf 92919001325703) (lf 92919001325703)) (node (lf 11745419399) (lf 8855139796094808195088) (lf 11745419399) (lf 11745419399)) (node (lf 4899512329) (lf 7379508371979579588652) (lf 4899512329) (lf 4899512329)) (node (lf 132506789404873) (lf 8781713129760258621496) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1171471) (lf 864780748853870616) (lf 1171471) (lf 1171471)) (node (lf 61026049810447) (lf 8855139800492854706200) (lf 61026049810447) (lf 61026049810447)) (node (lf 1071978770662473870) (lf 8855446067257749012544) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 7584211053)) (node (node (lf 99516339626117) (lf 1008913529518686238) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819161239) (lf 6346436651858344083484) (lf 12819161239) (lf 12819161239)) (node (lf 6510288969) (lf 107761535320076) (lf 6510288969) (lf 6510288969)) (lf 3219847))) (node (node (node (lf 2483200005) (lf 3162439) (lf 2483200005) (lf 2483200005)) (node (lf 1288081174635470862) (lf 918844288233209928) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 175926223028284) (lf 7527172388865490616350) (lf 175926223028284) (lf 175926223028284)) (node (lf 8929278100447367282850) (lf 129757942218856) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7379454317793297612932) (lf 3473791) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 10920940896786378440740) (lf 7895963147455695224848) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 128107668906121) (lf 8855355984270085161004) (lf 128107668906121) (lf 128107668906121)) (node (lf 13355938164705535279146) (lf 9076897081329353392216) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 11745239183) (lf 1080947480969371672) (lf 11745239183) (lf 11745239183)) (node (lf 8781505959233624260750) (lf 7527028270378879615000) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 712787) (lf 82472499068936) (lf 712787) (lf 712787)) (lf 1108019665060905138)) (node (node (lf 87421443301523) (lf 1008898681950724136) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825639449) (lf 8855211860285916020764) (lf 3825639449) (lf 3825639449)) (node (lf 119311374549144) (lf 101165002326036) (lf 119311374549144) (lf 119311374549144)) (lf 3260687))) (node (node (node (lf 4764803079) (lf 3490133) (lf 4764803079) (lf 4764803079)) (node (lf 29140078370853) (lf 1080976073842098252) (lf 29140078370853) (lf 29140078370853)) (node (lf 5167947781) (lf 8264916056523206393896) (lf 5167947781) (lf 5167947781)) (node (lf 16443547845) (lf 7969876236634862157862) (lf 16443547845) (lf 16443547845))) (node (node (lf 42333143932939) (lf 864780748316999696) (lf 42333143932939) (lf 42333143932939)) (node (lf 1044936279962468488) (lf 8264925050528321617936) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15772246155) (lf 8265042160611307880494) (lf 15772246155) (lf 15772246155)) (lf 132507057873101)) (node (node (lf 79724123619464) (lf 900805692213452828) (lf 79724123619464) (lf 79724123619464)) (node (lf 64324987297813) (lf 8264925054926368129048) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106587159) (lf 8560027915313891016712) (lf 48934106587159) (lf 48934106587159)) (lf 7986913369)) (node (node (lf 7895918115861830975622) (lf 1008913530458210348) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516157) (lf 7896071240443822080028) (lf 516157) (lf 516157)) (node (lf 794717) (lf 1228822) (lf 794717) (lf 794717)) (lf 3359007))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (node (lf 125905692565637) (lf 7084234350616960499728) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503909063) (lf 8265042157312772997160) (lf 15503909063) (lf 15503909063)) (node (lf 16577798375) (lf 135254426697816) (lf 16577798375) (lf 16577798375))) (node (node (lf 86321394720901) (lf 1080943082922860560) (lf 86321394720901) (lf 86321394720901)) (node (lf 11068532865973856059428) (lf 7896125277042280857616) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 990904631520952460) (lf 8855337974269622157364) (lf 990904631520952460) (lf 990904631520952460)) (lf 7584211051)) (node (node (lf 29139004465171) (lf 774708756708950046) (lf 29139004465171) (lf 29139004465171)) (node (lf 6936804533563976614036) (lf 7896125281440327368728) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122609976533143) (lf 9076680864566774104072) (lf 122609976533143) (lf 122609976533143)) (lf 1941725)) (node (node (lf 10330573028832560971784) (lf 1008913530592428078) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362575917) (lf 7084306415907579953182) (lf 4362575917) (lf 4362575917)) (node (lf 778327) (lf 101166210285606) (lf 778327) (lf 778327)) (lf 3244331)))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 1335431) (lf 1335431)) (node (lf 1279072875734867980) (lf 918841539252813888) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 516143) (lf 8855220868584682405918) (lf 516143) (lf 516143)) (node (lf 1990885) (lf 108864805060676) (lf 1990885) (lf 1990885))) (node (node (lf 92918464454789) (lf 3375481) (lf 92918464454789) (lf 92918464454789)) (node (lf 1384489) (lf 6641539514444890226704) (lf 1384489) (lf 1384489)) (node (lf 5973286921) (lf 8855247897879028072492) (lf 5973286921) (lf 5973286921)) (node (lf 132506789388457) (lf 9076689904751377694788) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 25840603750411) (lf 900827138058944536) (lf 25840603750411) (lf 25840603750411)) (node (lf 11142328850567594852366) (lf 6641539518842936737816) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7584096333) (lf 8265105225299742343240) (lf 7584096333) (lf 7584096333)) (lf 132507192107241)) (node (node (lf 810731505810817156) (lf 774711505823563816) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 855785096216887446) (lf 7379454319987958022172) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 5973286937) (lf 90169349013516) (lf 5973286937) (lf 5973286937)) (lf 3326211))) (node (node (node (lf 11074084997) (lf 3457353) (lf 11074084997) (lf 11074084997)) (node (lf 122058542669974) (lf 1008916280780783688) (lf 122058542669974) (lf 122058542669974)) (node (lf 106115624304824) (lf 7896125284738862252062) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315693637) (lf 6789149506826970382372) (lf 7315693637) (lf 7315693637))) (node (node (lf 2885804043) (lf 878285499884830736) (lf 2885804043) (lf 2885804043)) (node (lf 92919941079177) (lf 6641602564839673528336) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262138234951729288) (lf 7084360467899201519662) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16040943787)) (node (node (lf 96217938911367) (lf 878288799225069596) (lf 96217938911367) (lf 96217938911367)) (node (lf 11289920812058490978322) (lf 6641602569237720039448) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 14430134419) (lf 1114120) (lf 14430134419) (lf 14430134419)) (lf 16443547829)) (node (node (lf 10671562903) (lf 810742501865848876) (lf 10671562903) (lf 10671562903)) (node (lf 3825541145) (lf 7527055294175667142684) (lf 3825541145) (lf 3825541145)) (node (lf 761931) (lf 129752305074196) (lf 761931) (lf 761931)) (lf 3277079))) (node (node (node (lf 4765048839) (lf 3424599) (lf 4765048839) (lf 4765048839)) (node (lf 55528894341157) (lf 1080981565829988419) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026932878649893058) (lf 8264925063722461151272) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1892455) (lf 127555697705016) (lf 1892455) (lf 1892455))) (node (node (lf 42333143965709) (lf 900827137522073616) (lf 42333143965709) (lf 42333143965709)) (node (lf 3020251147) (lf 7527082309176361648144) (lf 3020251147) (lf 3020251147)) (node (lf 5167996941) (lf 8855355985369596788782) (lf 5167996941) (lf 5167996941)) (lf 130307900154029)) (node (node (lf 9731948680) (lf 918841536836894748) (lf 9731948680) (lf 9731948680)) (node (lf 93091568025198314593222676) (lf 7527082313574408159256) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103366625961301253300994070) (lf 8560036922513145774088) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 7986683961)) (node (node (lf 48929945346069) (lf 810743593928343587) (lf 48929945346069) (lf 48929945346069)) (node (lf 516139) (lf 7896107269240841109532) (lf 516139) (lf 516139)) (node (lf 761885) (lf 130851950936086) (lf 761885) (lf 761885)) (lf 3490079))) (node (node (node (lf 22541666230281) (lf 3228003) (lf 22541666230281) (lf 22541666230281)) (node (lf 8412526037914533249156) (lf 8264825971336519286800) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 8855355982071061905448) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 134156391448686) (lf 16040911047) (lf 16040911047))) (node (node (lf 112710479126669) (lf 878287699444989976) (lf 112710479126669) (lf 112710479126669)) (node (lf 95119232770189) (lf 8855401004873196158992) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062970472097415308) (lf 8265105214304626065460) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 7449927727)) (node (node (lf 1946361877) (lf 810737553727979550) (lf 1946361877) (lf 1946361877)) (node (lf 9002857884217955877012) (lf 8855401009271242670104) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076770979996205891734) (lf 9002902895471056437256) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 210014640652382)) (node (node (lf 119307280507017) (lf 864790088998453300) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094009373) (lf 8264898036627138740254) (lf 4094009373) (lf 4094009373)) (node (lf 1843423) (lf 134151559610406) (lf 1843423) (lf 1843423)) (lf 3440941)))) (node (node (node (node (lf 1597579) (lf 3473729) (lf 1597579) (lf 1597579)) (node (lf 103364630315148) (lf 1008911880586788928) (lf 103364630315148) (lf 103364630315148)) (node (lf 12953575583) (lf 7896017198347805163550) (lf 12953575583) (lf 12953575583)) (node (lf 1990887) (lf 134153572876356) (lf 1990887) (lf 1990887))) (node (node (lf 110512261111941) (lf 3539321) (lf 110512261111941) (lf 110512261111941)) (node (lf 31338833174537) (lf 7895918111459421437968) (lf 31338833174537) (lf 31338833174537)) (node (lf 128106595147973) (lf 8265006130714777223212) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080992019110461608) (lf 9003056050843736145988) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 87420906365067) (lf 963853888912908312) (lf 87420906365067) (lf 87420906365067)) (node (lf 131404458746023) (lf 7895918115857467949080) (lf 131404458746023) (lf 131404458746023)) (node (lf 6510157841) (lf 8855401037858544992332) (lf 6510157841) (lf 6510157841)) (lf 132507124990184)) (node (node (lf 17044108140563) (lf 900812295390167080) (lf 17044108140563) (lf 17044108140563)) (node (lf 1107989974287171734) (lf 8855193845887406506012) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 6510288921) (lf 7969876222341210996748) (lf 6510288921) (lf 6510288921)) (lf 3547567))) (node (node (node (lf 13221601413) (lf 3440973) (lf 13221601413) (lf 13221601413)) (node (lf 319523) (lf 963882476215304259) (lf 319523) (lf 319523)) (node (lf 680003) (lf 8855401012569777553438) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 118758262374436) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624254603) (lf 734173610343907344) (lf 13624254603) (lf 13624254603)) (node (lf 128104447402121) (lf 7895981161854204739600) (lf 128104447402121) (lf 128104447402121)) (node (lf 7181279307) (lf 8264952088618760306734) (lf 7181279307) (lf 7181279307)) (lf 62129722712109)) (node (node (lf 6420178585566483398790) (lf 878296495806578716) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1466515) (lf 7895981166252251250712) (lf 1466515) (lf 1466515)) (node (lf 7852302357) (lf 118756383326216) (lf 7852302357) (lf 7852302357)) (lf 974951)) (node (node (lf 14429659287) (lf 900827139401121836) (lf 14429659287) (lf 14429659287)) (node (lf 12953526441) (lf 7084360458003596869660) (lf 12953526441) (lf 12953526441)) (node (lf 1827037) (lf 118757188632596) (lf 1827037) (lf 1827037)) (lf 3490073))) (node (node (node (lf 13355786375) (lf 3440987) (lf 13355786375) (lf 13355786375)) (node (lf 88255274414894044026257412) (lf 1080987063388209219) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1026932878448541828) (lf 8264952085320225423400) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274535) (lf 108864805060676) (lf 7047274535) (lf 7047274535))) (node (node (lf 42334217674757) (lf 918841536031588368) (lf 42334217674757) (lf 42334217674757)) (node (lf 15772000427) (lf 7379562399781945344016) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939107644646129676) (lf 7379562419573154644020) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16175177933)) (node (node (lf 5570224147) (lf 1008892084880695324) (lf 5570224147) (lf 5570224147)) (node (lf 134702322573461) (lf 7379562404179991855128) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441748119) (lf 130851011411976) (lf 119311441748119) (lf 119311441748119)) (lf 7047159865)) (node (node (lf 31337759285257) (lf 864786790463569966) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548467) (lf 8265060165114212745244) (lf 1548467) (lf 1548467)) (node (lf 15101304989) (lf 101166076067876) (lf 15101304989) (lf 15101304989)) (lf 3227941))) (node (node (node (lf 79791760533807327459983364) (lf 3211625) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10847144904496058220550) (lf 6346382602065745772560) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 40136939708425) (lf 6641611587432091074604) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 8560181064089500958776) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552835717) (lf 756694357796782104) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739076749) (lf 6346382606463792283672) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966907023) (lf 7896107289032050409536) (lf 14966907023) (lf 14966907023)) (lf 16175194343)) (node (node (lf 3557007381) (lf 900806791725080606) (lf 3557007381) (lf 3557007381)) (node (lf 12819308711) (lf 6420178592157042720796) (lf 12819308711) (lf 12819308711)) (node (lf 6510288983) (lf 8707908112678497615880) (lf 6510288983) (lf 6510288983)) (lf 1720439936224313406)) (node (node (lf 119309428007061) (lf 918833285130903604) (lf 119309428007061) (lf 119309428007061)) (node (lf 1581245) (lf 7084324430306089467934) (lf 1581245) (lf 1581245)) (node (lf 1826975) (lf 1769560) (lf 1826975) (lf 1826975)) (lf 3277107))))) (node (node (node (node (node (lf 1106053) (lf 3506485) (lf 1106053) (lf 1106053)) (node (lf 7969822186296669536392) (lf 1080962877555081268) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1548461) (lf 8855211861385427648542) (lf 1548461) (lf 1548461)) (node (lf 123709958095064) (lf 2015350) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 84122371432583) (lf 3285391) (lf 84122371432583) (lf 84122371432583)) (node (lf 11342766215) (lf 7526974222785304559632) (lf 11342766215) (lf 11342766215)) (node (lf 57729259986953) (lf 8264925065921484406828) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584161833) (lf 8781695115361749106744) (lf 7584161833) (lf 7584161833))) (node (node (lf 7527046286980976582794) (lf 783715955561054232) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8707709974640019669132) (lf 7526974227183351070744) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130855441318030) (lf 8855355995265201438784) (lf 130855441318030) (lf 130855441318030)) (lf 1080995317913796782)) (node (node (lf 86321931657349) (lf 963857187447791646) (lf 86321931657349) (lf 86321931657349)) (node (lf 16577405079) (lf 7895918118056491204636) (lf 16577405079) (lf 16577405079)) (node (lf 53332287348761) (lf 91268860657676) (lf 53332287348761) (lf 53332287348761)) (lf 16107962560))) (node (node (node (lf 4630585349) (lf 3195205) (lf 4630585349) (lf 4630585349)) (node (lf 1302559) (lf 1080971125838446656) (lf 1302559) (lf 1302559)) (node (lf 1441187619047702584) (lf 7896071241543333707806) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925283) (lf 127557845188696) (lf 1925283) (lf 1925283))) (node (node (lf 6198790635083801870468) (lf 3383707) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727112224777) (lf 7084306408210998558736) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906181) (lf 8855337969871575646252) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315742795) (lf 9003056061838852423768) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731956871) (lf 1008913529116033048) (lf 9731956871) (lf 9731956871)) (node (lf 1071952929991475342) (lf 6641584554839210524696) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1513271052548505616) (lf 81372987424776) (lf 1513271052548505616) (lf 1513271052548505616)) (lf 16577880275)) (node (node (lf 10256524826167014998022) (lf 963862690173468712) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 4362543157) (lf 7527046286976412385308) (lf 4362543157) (lf 4362543157)) (node (lf 123709622395033) (lf 107761669537806) (lf 123709622395033) (lf 123709622395033)) (lf 3326217))) (node (node (node (lf 1006706695) (lf 3375445) (lf 1006706695) (lf 1006706695)) (node (lf 1400995) (lf 1008918479804039244) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 7379472340983537303592) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 107763280150566) (lf 16443613413) (lf 16443613413))) (node (node (lf 15944059559947) (lf 783715955024183312) (lf 15944059559947) (lf 15944059559947)) (node (lf 1044936279962468516) (lf 7379481334988652527632) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 13758980235) (lf 8265006131814288850990) (lf 13758980235) (lf 13758980235)) (lf 13429734148749316948012)) (node (node (lf 1140957193) (lf 864776894858919964) (lf 1140957193) (lf 1140957193)) (node (lf 31339638579221) (lf 7379481339386699038744) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544308438262308438036) (lf 90169080578056) (lf 12544308438262308438036) (lf 12544308438262308438036)) (lf 16577781975)) (node (node (lf 118208171532423) (lf 963877534184423468) (lf 118208171532423) (lf 118208171532423)) (node (lf 101716973658265) (lf 8855247889082935050268) (lf 101716973658265) (lf 101716973658265)) (node (lf 1728715) (lf 8560172037099036901396) (lf 1728715) (lf 1728715)) (lf 3473693))) (node (node (node (lf 13355901063) (lf 3408225) (lf 13355901063) (lf 13355901063)) (node (lf 125906229469349) (lf 6346364587667236257808) (lf 125906229469349) (lf 125906229469349)) (node (lf 15503794375) (lf 8265006128515753967656) (lf 15503794375) (lf 15503794375)) (node (lf 7986798631) (lf 127556637229126) (lf 7986798631) (lf 7986798631))) (node (node (lf 95118293049483) (lf 1008913528579162128) (lf 95118293049483) (lf 95118293049483)) (node (lf 1417261) (lf 7527172381168909221904) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 7527172400960118521908) (lf 121509793800333) (lf 121509793800333)) (lf 15906480301)) (node (node (lf 14161436819) (lf 1080949679992627228) (lf 14161436819) (lf 14161436819)) (node (lf 103915996881045) (lf 7527172385566955733016) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441649815) (lf 8560172030501967134728) (lf 119311441649815) (lf 119311441649815)) (lf 2007277)) (node (node (lf 10330573028832560988180) (lf 1008901980485435427) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 104466222563498) (lf 6346436652957855711262) (lf 104466222563498) (lf 104466222563498)) (node (lf 6510338135) (lf 129753378816036) (lf 6510338135) (lf 6510338135)) (lf 3375401)))) (node (node (node (node (lf 1597573) (lf 3473723) (lf 1597573) (lf 1597573)) (node (lf 1279055281468375052) (lf 900827140743299136) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 4362592287) (lf 7527055295275178770462) (lf 4362592287) (lf 4362592287)) (node (lf 106994141370981130044981282) (lf 127555697705016) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110511187370119) (lf 3457393) (lf 110511187370119) (lf 110511187370119)) (node (lf 15503581351) (lf 6198817656675055681552) (lf 15503581351) (lf 15503581351)) (node (lf 48933166948361) (lf 7527082324569524437036) (lf 48933166948361) (lf 48933166948361)) (node (lf 132506789404841) (lf 9076897063737167347768) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 17043571204107) (lf 864774695835664408) (lf 17043571204107) (lf 17043571204107)) (node (lf 61026049777679) (lf 6198817661073102192664) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510190665) (lf 7896125307828606435400) (lf 6510190665) (lf 6510190665)) (lf 7584211049)) (node (node (lf 6641530511650192507012) (lf 1080953531370700830) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16577454247) (lf 6420223628153316507676) (lf 16577454247) (lf 16577454247)) (node (lf 794713) (lf 118756651761676) (lf 794713) (lf 794713)) (lf 3227907))) (node (node (node (lf 4630814725) (lf 3293511) (lf 4630814725) (lf 4630814725)) (node (lf 10551960982613777367054) (lf 963880277192015939) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 175926223028280) (lf 7896107270340352737310) (lf 175926223028280) (lf 175926223028280)) (node (lf 7315726437) (lf 134155988795496) (lf 7315726437) (lf 7315726437))) (node (node (lf 7379454317793767399558) (lf 3506559) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 10920940896786378440712) (lf 8264898028930557345808) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1044953874296258756) (lf 8265105209906579554348) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040960235) (lf 9076897090125446414440) (lf 16040960235) (lf 16040960235))) (node (node (lf 96217938911371) (lf 1080971123154092056) (lf 96217938911371) (lf 96217938911371)) (node (lf 1466419) (lf 8264898033328603856920) (lf 1466419) (lf 1466419)) (node (lf 942163) (lf 82472499068936) (lf 942163) (lf 942163)) (lf 2007157)) (node (node (lf 10268893331) (lf 1008913530189774888) (lf 10268893331) (lf 10268893331)) (node (lf 35737953443865) (lf 6641611578635998052380) (lf 35737953443865) (lf 35737953443865)) (node (lf 123159866572952) (lf 107762072190996) (lf 123159866572952) (lf 123159866572952)) (lf 3457297))) (node (node (node (lf 1543626759) (lf 3539285) (lf 1543626759) (lf 1543626759)) (node (lf 55528357437477) (lf 1008923970718318659) (lf 55528357437477) (lf 55528357437477)) (node (lf 97926681079912863791333380) (lf 6641611585233067819048) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 8560262118987189125158) (lf 16443547813) (lf 16443547813))) (node (node (lf 42334217674763) (lf 864770297789153296) (lf 42334217674763) (lf 42334217674763)) (node (lf 1044936279962452104) (lf 8855220860888101011472) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1679437) (lf 8855337970971087274030) (lf 1679437) (lf 1679437)) (lf 132507057873069)) (node (node (lf 79724123619464) (lf 900827138327379996) (lf 79724123619464) (lf 79724123619464)) (node (lf 93089501971846011145191444) (lf 8855220865286147522584) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426915254295) (lf 91268592222216) (lf 65426915254295) (lf 65426915254295)) (lf 7986913337)) (node (node (lf 1253401) (lf 1080958476085461027) (lf 1253401) (lf 1253401)) (node (lf 499763) (lf 8265006121918684200988) (lf 499763) (lf 499763)) (node (lf 6510321741) (lf 129752439291926) (lf 6510321741) (lf 6510321741)) (lf 3408159))) (node (node (node (lf 13745036271623) (lf 3539297) (lf 13745036271623) (lf 13745036271623)) (node (lf 6641602578041397330052) (lf 7379382255796850196496) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14430036103) (lf 8855337967672552390696) (lf 14430036103) (lf 14430036103)) (node (lf 15638257863) (lf 129757942218856) (lf 15638257863) (lf 15638257863))) (node (node (lf 95117487743109) (lf 1080971122617221136) (lf 95117487743109) (lf 95117487743109)) (node (lf 11068532857727317475340) (lf 8265060158517142978576) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1062962225558880396) (lf 7896125296833490157620) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 7584211047)) (node (node (lf 1946329107) (lf 878296495940796446) (lf 1946329107) (lf 1946329107)) (node (lf 9002857885867424759972) (lf 8265060162915189489688) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571270) (lf 7969885227341442498568) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1941693)) (node (node (lf 84122774184073) (lf 1080959579020197934) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575901) (lf 7379454321087469649950) (lf 4362575901) (lf 4362575901)) (node (lf 6376054815) (lf 107763280150566) (lf 6376054815) (lf 6376054815)) (lf 3309867)))) (node (node (node (node (lf 1597575) (lf 3375425) (lf 1597575) (lf 1597575)) (node (lf 10478164998020038557708) (lf 963875884313002048) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 516127) (lf 7084360459103108497438) (lf 516127) (lf 516127)) (node (lf 1876163) (lf 118760409858116) (lf 1876163) (lf 1876163))) (node (node (lf 110510650499205) (lf 3408249) (lf 110510650499205) (lf 110510650499205)) (node (lf 31338833174565) (lf 7084261372214724771856) (lf 31338833174565) (lf 31338833174565)) (node (lf 7047028745) (lf 7379562415175108132908) (lf 7047028745) (lf 7047028745)) (node (lf 128108474212521) (lf 8560262135479863541828) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 25840603750407) (lf 918823944382414872) (lf 25840603750407) (lf 25840603750407)) (node (lf 96218744414351) (lf 7084261376612771282968) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510190609) (lf 8855401035659521736776) (lf 6510190609) (lf 6510190609)) (lf 16175194349)) (node (node (lf 810733704834072708) (lf 783718705078321192) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1107989974287270054) (lf 7527028272577902870556) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 729113) (lf 101164465455116) (lf 729113) (lf 729113)) (lf 3449251))) (node (node (node (lf 13221568645) (lf 3244363) (lf 13221568645) (lf 13221568645)) (node (lf 122058542669966) (lf 1080973869248479299) (lf 122058542669966) (lf 122058542669966)) (node (lf 565315) (lf 8265060166213724373022) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 7969741127546529169444) (lf 7315693605) (lf 7315693605))) (node (node (lf 5033287691) (lf 702640709056036880) (lf 5033287691) (lf 5033287691)) (node (lf 128104447402149) (lf 7084324422609508073488) (lf 128104447402149) (lf 128104447402149)) (node (lf 1044953874296258696) (lf 7379508373079091216430) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 15772246187)) (node (node (lf 10671480967) (lf 756690501989851164) (lf 10671480967) (lf 10671480967)) (node (lf 1482931) (lf 7084324427007554584600) (lf 1482931) (lf 1482931)) (node (lf 16309182611) (lf 101164197019656) (lf 16309182611) (lf 16309182611)) (lf 134706416615604)) (node (node (lf 118208171548823) (lf 864785697394393132) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953526453) (lf 7895990175650529263644) (lf 12953526453) (lf 12953526453)) (node (lf 778323) (lf 90169885884436) (lf 778323) (lf 778323)) (lf 3375385))) (node (node (node (lf 9597689991) (lf 3490135) (lf 9597689991) (lf 9597689991)) (node (lf 88255274414894044227608610) (lf 1080981571400237142) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 918844288368394372) (lf 8855220874082240544808) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7449944167) (lf 129754720993336) (lf 7449944167) (lf 7449944167))) (node (node (lf 42334217707533) (lf 918813493921341456) (lf 42334217707533) (lf 42334217707533)) (node (lf 90068884478223274941366282) (lf 7896017190651223769104) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7315497029) (lf 8265105211006091182126) (lf 7315497029) (lf 7315497029)) (lf 16175177957)) (node (node (lf 9731932296) (lf 963859940924637212) (lf 9731932296) (lf 9731932296)) (node (lf 101716973740197) (lf 7896017195049270280216) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215151126) (lf 101164197019656) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 7852597337)) (node (node (lf 31337759301641) (lf 810743601377476654) (lf 31337759301641) (lf 31337759301641)) (node (lf 417835) (lf 8265042150715703230492) (lf 417835) (lf 417835)) (node (lf 6241755165) (lf 8707908120375079010326) (lf 6241755165) (lf 6241755165)) (lf 3522847))) (node (node (node (lf 40133852274697) (lf 3309923) (lf 40133852274697) (lf 40133852274697)) (node (lf 8412526040113556504708) (lf 8855121781696298680336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4899528773) (lf 8265105207707556298792) (lf 4899528773) (lf 4899528773)) (node (lf 16040911015) (lf 7305793459875714990136) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552868493) (lf 734173610880778264) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739125925) (lf 8855446040869469945872) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040681671) (lf 8855401024664405458996) (lf 16040681671) (lf 16040681671)) (lf 13503521126143666995246)) (node (node (lf 3556974613) (lf 864780749256523806) (lf 3556974613) (lf 3556974613)) (node (lf 9002857885867424645268) (lf 8855446045267516456984) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061472918) (lf 9076689871766028861448) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 210014640652350)) (node (node (lf 119309428007063) (lf 878307492533633076) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953559221) (lf 8855193846986918133790) (lf 12953559221) (lf 12953559221)) (node (lf 15101321375) (lf 1507384) (lf 15101321375) (lf 15101321375)) (lf 3457325)))) (node (node (node (node (lf 1335443) (lf 3506497) (lf 1335443) (lf 1335443)) (node (lf 120956816359564) (lf 1008911876090257472) (lf 120956816359564) (lf 120956816359564)) (node (lf 1564847) (lf 8264952079822667284510) (lf 1564847) (lf 1564847)) (node (lf 1892547) (lf 118760544075846) (lf 1892547) (lf 1892547))) (node (node (lf 92919001391241) (lf 3187075) (lf 92919001391241) (lf 92919001391241)) (node (lf 57728185999399) (lf 8264852992934283558928) (lf 57728185999399) (lf 57728185999399)) (node (lf 110514274869385) (lf 8855301941074556616748) (lf 110514274869385) (lf 110514274869385)) (node (lf 1049465172316979368) (lf 9076843027138708570180) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 96216999387275) (lf 963877532842246168) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403384938639) (lf 8264852997332330070040) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583899665) (lf 8855446073854818779212) (lf 7583899665) (lf 7583899665)) (lf 7986913395)) (node (node (lf 17044108140551) (lf 900827139132686376) (lf 17044108140551) (lf 17044108140551)) (node (lf 1107989973884518550) (lf 6420241642551826022428) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 5973286937) (lf 8707836057283482812428) (lf 5973286937) (lf 5973286937)) (lf 3383707))) (node (node (node (lf 11074183301) (lf 3457357) (lf 11074183301) (lf 11074183301)) (node (lf 352291) (lf 963882483530252364) (lf 352291) (lf 352291)) (node (lf 1614019) (lf 8855446048566051340318) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 127554355527716) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476787339) (lf 878288798419763216) (lf 11476787339) (lf 11476787339)) (node (lf 101716168319113) (lf 8264916043329066860560) (lf 101716168319113) (lf 101716168319113)) (node (lf 5167996939) (lf 8855247898978539700270) (lf 5167996939) (lf 5167996939)) (lf 59930564993069)) (node (node (lf 1187857) (lf 783715955829489692) (lf 1187857) (lf 1187857)) (node (lf 1990835) (lf 8264916047727113371672) (lf 1990835) (lf 1990835)) (node (lf 12544308438262711205956) (lf 127552476479496) (lf 12544308438262711205956) (lf 12544308438262711205956)) (lf 974935)) (node (node (lf 10671546515) (lf 918828887084204067) (lf 10671546515) (lf 10671546515)) (node (lf 12953526425) (lf 7379508363183486566428) (lf 12953526425) (lf 12953526425)) (node (lf 1810643) (lf 127553281785876) (lf 1810643) (lf 1810643)) (lf 3522841))) (node (node (node (lf 10134610055) (lf 3490139) (lf 10134610055) (lf 10134610055)) (node (lf 99517413531813) (lf 1080987068958376032) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 8855247895680004816936) (lf 1630279) (lf 1630279)) (node (lf 7986864231) (lf 118760409858116) (lf 7986864231) (lf 7986864231))) (node (node (lf 42334217805837) (lf 963849490866135056) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452171) (lf 7527136352371890192400) (lf 11745452171) (lf 11745452171)) (node (lf 130305886871749) (lf 7527136372163099492404) (lf 130305886871749) (lf 130305886871749)) (lf 16175177901)) (node (node (lf 10134659219) (lf 1008895937198424092) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447589) (lf 7527136356769936703512) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610110881991) (lf 7231952413996934955016) (lf 122610110881991) (lf 122610110881991)) (lf 1693418338862825560)) (node (node (lf 48929945329673) (lf 878307492130979886) (lf 48929945329673) (lf 48929945329673)) (node (lf 1548459) (lf 8855355975473992138780) (lf 1548459) (lf 1548459)) (node (lf 1810637) (lf 107763145932836) (lf 1810637) (lf 1810637)) (lf 3162407))) (node (node (node (lf 79791760605864921497911300) (lf 3342697) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10847144907794593103878) (lf 6420169578360718196752) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5973286983) (lf 7084333445201925619756) (lf 5973286983) (lf 5973286983)) (node (lf 1908841) (lf 8560262128882793775160) (lf 1908841) (lf 1908841))) (node (node (lf 112711552966797) (lf 774702701744513048) (lf 112711552966797) (lf 112711552966797)) (node (lf 846771849111306380) (lf 6420169582758764707864) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040648847) (lf 8265042170506912530496) (lf 16040648847) (lf 16040648847)) (lf 132507192058031)) (node (node (lf 3556941829) (lf 900827138461597726) (lf 3556941829) (lf 3556941829)) (node (lf 12819308695) (lf 6641539521041959993372) (lf 12819308695) (lf 12819308695)) (node (lf 5973401673) (lf 78074720927756) (lf 5973401673) (lf 5973401673)) (lf 1974497)) (node (node (lf 119309428007049) (lf 1008905279020367907) (lf 119309428007049) (lf 119309428007049)) (node (lf 12685058221) (lf 7379472335485979164702) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 1900648) (lf 1843297) (lf 1843297)) (lf 3309875))))) (node (node (node (node (node (lf 1138821) (lf 3522869) (lf 1138821) (lf 1138821)) (node (lf 972878684850667656) (lf 1080962874132160564) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1548445) (lf 6641611579735509680158) (lf 1548445) (lf 1548445)) (node (lf 843877) (lf 107764488110136) (lf 843877) (lf 843877))) (node (node (lf 92918464454791) (lf 3309935) (lf 92918464454791) (lf 92918464454791)) (node (lf 15503532199) (lf 7895909104260166680592) (lf 15503532199) (lf 15503532199)) (node (lf 5973286981) (lf 8855220876281263800364) (lf 5973286981) (lf 5973286981)) (node (lf 7047028777) (lf 9003056044246666379320) (lf 7047028777) (lf 7047028777))) (node (node (lf 7527046286980775231620) (lf 878297595049787416) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062952877763625100) (lf 7895909108658213191704) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130856783528078) (lf 8265105220901695832128) (lf 130856783528078) (lf 130856783528078)) (lf 1974385)) (node (node (lf 99516339658901) (lf 963877533244899358) (lf 99516339658901) (lf 99516339658901)) (node (lf 12013854871) (lf 8264852999531353325596) (lf 12013854871) (lf 12013854871)) (node (lf 5973401673) (lf 1146892) (lf 5973401673) (lf 5973401673)) (lf 3187075))) (node (node (node (lf 1409392645) (lf 3227973) (lf 1409392645) (lf 1409392645)) (node (lf 1288081172555022350) (lf 918844280247222307) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1441187619047702584) (lf 8265006123018195828766) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990851) (lf 129756868477016) (lf 1990851) (lf 1990851))) (node (node (lf 7379382255801213173892) (lf 3408255) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57728185999369) (lf 7379454313390888255504) (lf 57728185999369) (lf 57728185999369)) (node (lf 119310502109321) (lf 7896125292435443646508) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449960523) (lf 9076843038133824847960) (lf 7449960523) (lf 7449960523))) (node (node (lf 96217938927759) (lf 1080947480969109528) (lf 96217938927759) (lf 96217938927759)) (node (lf 1071961176664260750) (lf 7084306412609045069848) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1513271053890682896) (lf 81372987424776) (lf 1513271053890682896) (lf 1513271053890682896)) (lf 16577880243)) (node (node (lf 10256777027746147745798) (lf 963877533915988008) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 31339638497305) (lf 7895981168451274506268) (lf 31339638497305) (lf 31339638497305)) (node (lf 123159866687688) (lf 82473304375316) (lf 123159866687688) (lf 123159866687688)) (lf 3211535))) (node (node (node (lf 1543577607) (lf 3391829) (lf 1543577607) (lf 1543577607)) (node (lf 1466531) (lf 1080976068271767587) (lf 1466531) (lf 1466531)) (node (lf 5167980613) (lf 7527046293573482151976) (lf 5167980613) (lf 5167980613)) (node (lf 15906676933) (lf 127554489745446) (lf 15906676933) (lf 15906676933))) (node (node (lf 24740152582155) (lf 878297594512916496) (lf 24740152582155) (lf 24740152582155)) (node (lf 1044928033423917192) (lf 7527055287578597376016) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1925323) (lf 8855301942174068244526) (lf 1925323) (lf 1925323)) (lf 13429734148748914294828)) (node (node (lf 1224988445433233416) (lf 878307490923020316) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 29140480991253) (lf 7527055291976643887128) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544308438262711091220) (lf 6789140484234552836104) (lf 12544308438262711091220) (lf 12544308438262711091220)) (lf 135805928259798)) (node (node (lf 14429708439) (lf 1008900880973791267) (lf 14429708439) (lf 14429708439)) (node (lf 106115288604825) (lf 7379562406379015110684) (lf 106115288604825) (lf 106115288604825)) (node (lf 122060556353738) (lf 8560181044298291658772) (lf 122060556353738) (lf 122060556353738)) (lf 3490077))) (node (node (node (lf 13356032135) (lf 3440993) (lf 13356032135) (lf 13356032135)) (node (lf 99517413499013) (lf 6420151563962208682000) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490512007) (lf 8855301938875533361192) (lf 13490512007) (lf 13490512007)) (node (lf 6912794663) (lf 127557845188696) (lf 6912794663) (lf 6912794663))) (node (node (lf 112710479093899) (lf 1080943082922598416) (lf 112710479093899) (lf 112710479093899)) (node (lf 59926403915789) (lf 8265042144118633463824) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886822541) (lf 7896107282434980642868) (lf 130305886822541) (lf 130305886822541)) (lf 8855504637150434525356)) (node (node (lf 945853788350218387) (lf 1080971123422527516) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 134702859460773) (lf 8265042148516679974936) (lf 134702859460773) (lf 134702859460773)) (node (lf 118211661586583) (lf 8707745983091911983112) (lf 118211661586583) (lf 118211661586583)) (lf 2007261)) (node (node (lf 84628054252196339615170568) (lf 1008901984982138926) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1548349) (lf 6420223629252828135454) (lf 1548349) (lf 1548349)) (node (lf 794719) (lf 134151425392676) (lf 794719) (lf 794719)) (lf 3424553)))) (node (node (node (node (lf 1138823) (lf 3506491) (lf 1138823) (lf 1138823)) (node (lf 1279072873654419468) (lf 918839888039215168) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 532543) (lf 7895990176750040891422) (lf 532543) (lf 532543)) (node (lf 1892581) (lf 129754720993336) (lf 1892581) (lf 1892581))) (node (node (lf 110512261111943) (lf 3482023) (lf 110512261111943) (lf 110512261111943)) (node (lf 15503515783) (lf 6346391609265000529936) (lf 15503515783) (lf 15503515783)) (node (lf 57729259970569) (lf 7896017206044386557996) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608430249) (lf 8707755023276515573828) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 17043571204103) (lf 878307490654584856) (lf 17043571204103) (lf 17043571204103)) (node (lf 11142112669538808283150) (lf 6346391613663047041048) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7583932489) (lf 8265060189303468556360) (lf 7583932489) (lf 7583932489)) (lf 7584194665)) (node (node (lf 702645114753925252) (lf 1080950779504255006) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16577454231) (lf 6641584557038233780252) (lf 16577454231) (lf 16577454231)) (node (lf 6510288921) (lf 129751768203276) (lf 6510288921) (lf 6510288921)) (lf 3260675))) (node (node (node (lf 9463472261) (lf 3342663) (lf 9463472261) (lf 9463472261)) (node (lf 104464276177038) (lf 963880284506996808) (lf 104464276177038) (lf 104464276177038)) (node (lf 175926223011896) (lf 8265042151815214858270) (lf 175926223011896) (lf 175926223011896)) (node (lf 7047258181) (lf 135256305746036) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379454317793767399556) (lf 3539327) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 10920940896786378424328) (lf 8855193839290336739344) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 972888033719779464) (lf 8855401020266358947884) (lf 972888033719779464) (lf 972888033719779464)) (lf 15906726059)) (node (node (lf 10671480971) (lf 734173611149213724) (lf 10671480971) (lf 10671480971)) (node (lf 3557187603) (lf 8855193843688383250456) (lf 3557187603) (lf 3557187603)) (node (lf 679955) (lf 90169080578056) (lf 679955) (lf 679955)) (lf 958517)) (node (node (lf 118207768879251) (lf 1080956280485314600) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362543145) (lf 7084333436405832597532) (lf 4362543145) (lf 4362543145)) (node (lf 778333) (lf 118757188632596) (lf 778333) (lf 778333)) (lf 3162391))) (node (node (node (lf 2617368583) (lf 3359063) (lf 2617368583) (lf 2617368583)) (node (lf 55528894308389) (lf 1008923977362178134) (lf 55528894308389) (lf 55528894308389)) (node (lf 125907840344261) (lf 7084333443002902364200) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369543845) (lf 107764488110136) (lf 15369543845) (lf 15369543845))) (node (node (lf 15944059559941) (lf 878307490117713936) (lf 15944059559941) (lf 15944059559941)) (node (lf 1400875) (lf 7084360451406527102992) (lf 1400875) (lf 1400875)) (node (lf 5167996997) (lf 7896125293534955274286) (lf 5167996997) (lf 5167996997)) (lf 15906726093)) (node (node (lf 79724123619464) (lf 918823944650850332) (lf 79724123619464) (lf 79724123619464)) (node (lf 93091568025198314593337380) (lf 7084360455804573614104) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426780905495) (lf 6789149491433807593480) (lf 65426780905495) (lf 65426780905495)) (lf 7986815065)) (node (node (lf 13745439023113) (lf 1080958476085649452) (lf 13745439023113) (lf 13745439023113)) (node (lf 499755) (lf 8855301932278463594524) (lf 499755) (lf 499755)) (node (lf 6510321693) (lf 134150485868566) (lf 6510321693) (lf 6510321693)) (lf 3440927))) (node (node (node (lf 13745036271621) (lf 3162467) (lf 13745036271621) (lf 13745036271621)) (node (lf 8412526040113757855906) (lf 7526956208386795044880) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15503777927) (lf 7896125290236420390952) (lf 15503777927) (lf 15503777927)) (node (lf 15638257831) (lf 130857453863016) (lf 15638257831) (lf 15638257831))) (node (node (lf 112709673787525) (lf 734172511369134104) (lf 112709673787525) (lf 112709673787525)) (node (lf 11068532865973856059404) (lf 8855355968876922372112) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1062970472097464460) (lf 8265060178308352278580) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 7584210991)) (node (node (lf 3556941843) (lf 783715955963707422) (lf 3556941843) (lf 3556941843)) (node (lf 9002857885867424759956) (lf 8855355973274968883224) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8191327264458147414166) (lf 8560181037701221892104) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 134156258083004)) (node (node (lf 119307280507029) (lf 864790088797028387) (lf 119307280507029) (lf 119307280507029)) (node (lf 4094074925) (lf 7527028273677414498334) (lf 4094074925) (lf 4094074925)) (node (lf 778271) (lf 118758396592166) (lf 778271) (lf 778271)) (lf 3375405)))) (node (node (node (node (lf 1204363) (lf 3408193) (lf 1204363) (lf 1204363)) (node (lf 103914386137229) (lf 963875879145463872) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581247) (lf 7379508364282998194206) (lf 1581247) (lf 1581247)) (node (lf 1876131) (lf 127556503011396) (lf 1876131) (lf 1876131))) (node (node (lf 92919001325701) (lf 3424633) (lf 92919001325701) (lf 92919001325701)) (node (lf 22542605918217) (lf 7379409277394614468624) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527523827993837576) (lf 7527136367765052981292) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 132506789159081) (lf 8707836088069808390212) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9961448974183116652550) (lf 918817891968114712) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131403384971431) (lf 7379409281792660979736) (lf 131403384971431) (lf 131403384971431)) (node (lf 7583932433) (lf 8855446071655795523656) (lf 7583932433) (lf 7583932433)) (lf 16175194345)) (node (node (lf 810733705035423876) (lf 810740302842593320) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1107989974287270038) (lf 7895963154052764991516) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 6510288969) (lf 118756651761676) (lf 6510288969) (lf 6510288969)) (lf 3482023))) (node (node (node (lf 10000375941) (lf 3293515) (lf 10000375941) (lf 10000375941)) (node (lf 999903581552427150) (lf 1080973874818842696) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 581699) (lf 8855355976573503766558) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 8560036937906308562980) (lf 7852564549) (lf 7852564549))) (node (node (lf 9597722763) (lf 734172510832263184) (lf 9597722763) (lf 9597722763)) (node (lf 101716168335497) (lf 7379472327789397770256) (lf 101716168335497) (lf 101716168335497)) (node (lf 1044953874296242312) (lf 7527082325669036064814) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 1071986469458493610)) (node (node (lf 11745222791) (lf 756694358065217564) (lf 11745222791) (lf 11745222791)) (node (lf 12148170899) (lf 7379472332187444281368) (lf 12148170899) (lf 12148170899)) (node (lf 1089988771729391762) (lf 107761266884616) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 2023543)) (node (node (lf 10268893319) (lf 878307491996762156) (lf 10268893319) (lf 10268893319)) (node (lf 12416622761) (lf 8264925057125391384604) (lf 12416622761) (lf 12416622761)) (node (lf 680011) (lf 101165002326036) (lf 680011) (lf 680011)) (lf 3408153))) (node (node (node (lf 10134560903) (lf 3359067) (lf 10134560903) (lf 10134560903)) (node (lf 88255274378863047984037892) (lf 1080987063388209187) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412634141899923931268) (lf 7084360464600666636328) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986815079) (lf 130854232637496) (lf 7986815079) (lf 7986815079))) (node (node (lf 24740957888517) (lf 918823943845543952) (lf 24740957888517) (lf 24740957888517)) (node (lf 11745468587) (lf 8264952072126085890064) (lf 11745468587) (lf 11745468587)) (node (lf 5167947789) (lf 8855401021365870575662) (lf 5167947789) (lf 5167947789)) (lf 132507057823949)) (node (node (lf 1204243) (lf 963856087936163868) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 8264952076524132401176) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748167) (lf 118756383326216) (lf 119311441748167) (lf 119311441748167)) (lf 7852597305)) (node (node (lf 48929945346057) (lf 864786790262095907) (lf 48929945346057) (lf 48929945346057)) (node (lf 1414164371881738282) (lf 8855337961075482624028) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 15101305037) (lf 91270471270436) (lf 15101305037) (lf 15101305037)) (lf 3178789))) (node (node (node (lf 40134926016521) (lf 3342691) (lf 40134926016521) (lf 40134926016521)) (node (lf 1368103) (lf 5829873768000938803216) (lf 1368103) (lf 1368103)) (node (lf 48933166964805) (lf 8855401018067335692328) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781959) (lf 8560172056890246201400) (lf 16577781959) (lf 16577781959))) (node (node (lf 95118293049477) (lf 711652308504789016) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739125901) (lf 5829873772398985314328) (lf 130303739125901) (lf 130303739125901)) (node (lf 13624729743) (lf 8855446060660679245876) (lf 13624729743) (lf 13624729743)) (lf 16175194347)) (node (node (lf 29139004465157) (lf 864777994370547742) (lf 29139004465157) (lf 29139004465157)) (node (lf 12416606375) (lf 6198817663272125448220) (lf 12416606375) (lf 12416606375)) (node (lf 9076798001593970114710) (lf 8560262102494514708488) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 210014640521278)) (node (node (lf 101715094446217) (lf 900818886352986164) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559213) (lf 6420241643651337650206) (lf 12953559213) (lf 12953559213)) (node (lf 1827031) (lf 1605700) (lf 1827031) (lf 1827031)) (lf 3359023)))) (node (node (node (node (lf 1597587) (lf 3522881) (lf 1597587) (lf 1597587)) (node (lf 120958896808084) (lf 1008913531800387648) (lf 120958896808084) (lf 120958896808084)) (node (lf 1564831) (lf 8855247890182446678046) (lf 1564831) (lf 1564831)) (node (lf 1892515) (lf 127556637229126) (lf 1892515) (lf 1892515))) (node (node (lf 110511187435657) (lf 3219847) (lf 110511187435657) (lf 110511187435657)) (node (lf 57727112241161) (lf 8855148803294062952464) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906183) (lf 7527172396562072010796) (lf 128107668906183) (lf 128107668906183)) (node (lf 1080992019110232232) (lf 8560262136579375169606) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 9731956875) (lf 1008889885857439768) (lf 9731956875) (lf 9731956875)) (node (lf 131404458745999) (lf 8855148807692109463576) (lf 131404458745999) (lf 131404458745999)) (node (lf 7584096273) (lf 8855446079352376918102) (lf 7584096273) (lf 7584096273)) (lf 16577896691)) (node (node (lf 47830836387863) (lf 918826693899681832) (lf 47830836387863) (lf 47830836387863)) (node (lf 1515577) (lf 6641602571436743295004) (lf 1515577) (lf 1515577)) (node (lf 123709622509769) (lf 90169483231246) (lf 123709622509769) (lf 123709622509769)) (lf 3178761))) (node (node (node (lf 13221666949) (lf 3178833) (lf 13221666949) (lf 13221666949)) (node (lf 417827) (lf 1008918473160097827) (lf 417827) (lf 417827)) (node (lf 1630403) (lf 6420241649148895789096) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 8560118002699601379364) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624270987) (lf 756694357259911184) (lf 13624270987) (lf 13624270987)) (node (lf 128104447385737) (lf 8855211853688846254096) (lf 128104447385737) (lf 128104447385737)) (node (lf 12175328511995280900106) (lf 7379562416274619760686) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 62129722466349)) (node (node (lf 9346855575561) (lf 810737553593761820) (lf 9346855575561) (lf 9346855575561)) (node (lf 16308920467) (lf 8855211858086892765208) (lf 16308920467) (lf 16308920467)) (node (lf 12544200349672228290580) (lf 129751499767816) (lf 12544200349672228290580) (lf 12544200349672228290580)) (lf 7986896983)) (node (node (lf 118208171532435) (lf 918828887084392492) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416524441) (lf 7527082315773431414812) (lf 12416524441) (lf 12416524441)) (node (lf 1810635) (lf 129752305074196) (lf 1810635) (lf 1810635)) (lf 3375389))) (node (node (node (lf 11208351879) (lf 3539291) (lf 11208351879) (lf 11208351879)) (node (lf 95119098552453) (lf 5756068777307456864272) (lf 95119098552453) (lf 95119098552453)) (node (lf 12027736542807803314182) (lf 7379562412976084877352) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449927751) (lf 127556503011396) (lf 7449927751) (lf 7449927751))) (node (node (lf 86321394720907) (lf 963877532305375248) (lf 86321394720907) (lf 86321394720907)) (node (lf 15772016811) (lf 7896071233846752313360) (lf 15772016811) (lf 15772016811)) (node (lf 112713566560397) (lf 7896071253637961613364) (lf 112713566560397) (lf 112713566560397)) (lf 132507057627309)) (node (node (lf 12013707411) (lf 1008892084880957468) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 7896071238244798824472) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653084887) (lf 7305739390291907379208) (lf 135804653084887) (lf 135804653084887)) (lf 1693418338862694456)) (node (node (lf 48932092846101) (lf 918829992434565166) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564851) (lf 8265105201110486532124) (lf 1564851) (lf 1564851)) (node (lf 14832738461) (lf 108862657576996) (lf 14832738461) (lf 14832738461)) (lf 3227943))) (node (node (node (lf 79791760605869319544422404) (lf 3457387) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11745435815) (lf 6641530507245635469328) (lf 11745435815) (lf 11745435815)) (node (lf 7047028807) (lf 7379481350381815316524) (lf 7047028807) (lf 7047028807)) (node (lf 7584161895) (lf 9002983986652628320312) (lf 7584161895) (lf 7584161895))) (node (node (lf 6346382602072256233604) (lf 774708756306296856) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062952877763674276) (lf 6641530511643681980440) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16040845455) (lf 8855337980866691924032) (lf 16040845455) (lf 16040845455)) (lf 16175194287)) (node (node (lf 86321931657363) (lf 918823944785068062) (lf 86321931657363) (lf 86321931657363)) (node (lf 16577454265) (lf 7084261378811794538524) (lf 16577454265) (lf 16577454265)) (node (lf 729175) (lf 81373255860236) (lf 729175) (lf 729175)) (lf 1974465)) (node (node (lf 828746454143238280) (lf 1008905283517022260) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12685058205) (lf 7527046288075924013086) (lf 12685058205) (lf 12685058205)) (node (lf 1585320401457348696) (lf 1933420) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3375413))))))
set_option maxRecDepth 524288 in
private def p42698 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f8611d8fed061a1f8243ec1310041214e2a885b910a6226442d47a58f4a21f4344500982b2074c0d3500383ee400a7e6c0651f99401e27d85c6913f105c1cb4881913e2202284c4c10b8d141628285c30a1140160fc9003806202aa444c6f50fc6204c444482d8c8220b222cc43d00761162404c8a510120f5a800c0fd031d181e38f874688bf181c22f4fdf88020daa7eec0531fbe3f743f14fff8c7e1c5c7b74ffd887a11627fdc63f1ff319ac34d489d8b8a170c2b647af913a1eba7f8c43d00763fc27fbc4c10a0d3fd67c88f9c9fe705640d34fcd8cda10fc24f8fcc9fe3139c22b4fef89ca137c2e34f4d887e19ac24f8f4c9fdb197c22f4feb8bb23d7a1c6c1bb040d0e261c4838d07c921c644f88710c19126e336849b0c821a72041c3630e69020600b81068003020400080829fd3030c0aa482d887a20b22b5c56b0b8d3f9e09581529fcb1f043e64fe385be0f927bdc4fd02a520967bd88249fc3085c0ca482d807e20b27efc23b0cce09ea416c4a508b11f8641687e104f13f76409882f0eb51f8643087e09fb7170c2744fd98c421c122b0c5611faf156c2e34f738eda0f922bac43f093a3dca2b9c5730b8215d27eac71f0c9618aa7e9c5ad08c616a276fc43d1dbd198e331854f08c13f4602b80aa873719dc02d847087330e641ef839a9f9f18fc34e47df8fbe1ea644887a89f9b15942384fcb800a072a3d9c8850f650dd616084ab01590dc61ba83db06e13f263bb8fc79d9608a27e2c5f708c615b27e1c02f014a003c0814de39f863f146f182a11c193f1615282a71bb53f0e69e8d35054634ba7e0c241007209b27dfc40d0bd23d527dec3b3075e2d3a7ddc4c10a053ee600b80e71dc91fd644787f49f6f142428080bf02753ed616883129f67193c13a4fb18d5a1c127d7c0b701fd3eb609780209f5710741c94fa982ba072a7d3c60f1f4b18443824ed59daa0c4a7d1c0d517b521f6409887c9f430d6c0c64f9f82ba064a7cec0b702753e6e2fb85c69f3302dc0814efb9df6171a7cbc5d71ebd3e562dd85bf0a013e4e21e85d708b53e462fd8232902322bc1eb882110213e3e21e864b08b53e3617f830705b20402794c4211e513e2e2fa86049cd702dc0804e599cb239aa7c4c24505b20082755c41908653a3609281529d03004c315475b8cce117e21b845e88a710f422947558eb61d5c3aa8e808eb73a343ad8eaa84af008c12b4f87866a0f9273ec74d0e9639f27c2c03f031d3e0e12186750c553e060b1855b0a6d3dfe2f985029efb0adc33a805905211f6602a8f5a84af08e424082970092095c03e87d91ef7227c3d04f799ece20fa415c82b113a1e7a451c8a3114a21127bbc2d70641212644c88489eeb10f42538f73806a11627b8c62b0e4a171a7b7c6690d353db620584269ed721942ff4f6987da10a244bc75f0f2b1e5444b444d886a11327b3c89d10553d966ec8dfd053237a27b1c23904ad3d8621a862f091211327afc5f30c093d7639085c69eb70b5c05e813a9eb305740c74109836a17e411b4105820a001c0844ee1883e3b827aacf550bfd3d5e39e87729eab10ac7a9c86910d620720cbc5551e461f3a0c8c1910012065a057c241006619341b082bd04e502b6057800501591e2e01f84548f13000c3c587889ea31de4738cec910c51ee644c87b89cd7399c72987531ce1396672c8e510ea239aa72cc75b0e9e39627a7c64108a53d362b184709e9702f418a813a9e9318fc34d4f47867a0f927a2c33507293d0e00b81ca9e830b5c17e4f3f8ace171a79ec64f0082115a79dc89f0fb13ce60af83e49e5f175c79547cb9e5e1f2a79bc6e9064d3cd618a83e49e67176c75d4f3182720c9a797c8a510c53cb616b83269e57130427543c7878e3c42794c5fb027208d2441c8911105201e2eb84ea8f371e6c4034f27913e2092427c8a5109d3c963e088648fe322843f8485590d62152791c79510a53c862ef8f1f87f2088278ec5dd09e13c6e1fb8f049d7b177c75e4f19900622643e14f158bc23c5278bc825113e21ea78ac40704413c4e2078413197d38b616b83229c5319ac34c46a18d421d543ab8e0a8d4338343ac8e248d3f1a7c30786a09c233844714875b1c5922360398d328f2f1e5c4464f1187ee10ca787c3c708653c361e18ec49e170e741f1832a9e1303e41104f07848a091c1f24f0585ae0c0a781c4c50b8d3c0620286e50edd3bfe40b87c191421f0277ec25d07fa0bf277dc16304653be61a88ef7902e200645088009deb110422185c69de715fc29585409de314ac2aa4eef81f6099c1824eed866a3bae16b83fd07c93ba629485c69dcf0ffc0c3821e8f3b1e7442785549dcb088410e83ff03253b8e1df82069dc306cc1194edf8c9611623eec89d0fb93b7675f842c9db704446d04ed9902a109a437c8af084e207e3cd881e8f0f1e1c437860c9dab3b543bc4ed786263b5645587f9911e1fe23fbc8a50fed3b4e0ae80209da3098c1644ecf902a3b3645287ca9d9722b43e9c86b0fa53b2645288a29d8f10cc1ed839487830f04762c3f508653b0e1fe82fe9d8310ac75fc8a3114a205275ec0fd1d77100c1104eb988163ade1f6842b01a2207410987998f321f1a217c6210c22101c2f0821f0ede061c39a442d885e0f2c2164eb58b9e0fb41084eb38bd210341144eb1898613a2757c4c70a01) (q (ReplayFast.packedGroup 6 0x6641cc51338bb63ccc10f803701ca05fc0105129880644a287ec24921f944c614b8e46a25f1f24426512d903e226a895c73d0eed44a62ed90e8a24f03c410d830305fa0614892c64904e5448e12e911f22431d9417f511f84ba0db288ec0f11e29446e397875ea23311ac31551178b7a3d7a88ac5a11ebd444e02f8020a223168423681b90ae5443e2fa8ee0a21b1fe4188510b8826105460550ed884243b2884c4150eee441e765822aa20b3d7439a510382e20842880c37321ff0f8c17f50fd81860c0287dc0c3042943e63af90f78f2a22a287ac80d115943ce2958550a1e30fbc2e880dd21df05ec10a50ed824e2282875c127064d215642a88aca1d303c411050e78f821eda872c4171d8b0ed476250e3807a09b2870c1990e6e0e5a86fc27f06414376321826ea1b7176c11050d98f5a1f427d4c1ed1f51435e0198270a087128c8214219806e065410c85c69da7017476950d58e6a0cd47f650d3908a1512868c403032909ee024827aa19f00e40aa488580be2212866c03904e1432e2fc82349fc300dc7f050c98c9e010484750c79dda0a42862c03d0c9a0da413950c380761152860c64f0082116a85fc4171e1942f632c8485004618c43d250bb85c60f92359c6b305c542e60b08536a16f188430887348f4b1e9403e50b58c9e01047fe50918aba155c2e35007807e3b7a15ac2b52121210e27b90068f47210c3d150b38c7e1a62858c63b089942be26186b6a15b0cd41cb50ab82ba08ca854c03b2081429e33690a5893e1a72415c67b052101ee415807aa147016405550a18f5e1f5a41ac8491069427e3268272a10b421443d509d866a10741cb509b8b7615c284cc3fd1e09425e0d78166a12b06b47c450938c8609c21e0c419078115ae2b3856aa09b19a482650918cde190c847c29104e63bb4138508d8c9e09ca845c64f04e1422601a845483e3015c0f880a4a10f17dc7fb456d8bee15b2842cf3b04b1420e01a84a9015142060c3907f87fe177c10f44f38bfa1e12276c4ed0b7e13ca7eac6df0e350c1e0ae83071f51221618e88849eaf3f547ab507d883e0e5a83dc5350e4e059a0d2c15903a2069283cc3bd086541de1f2883f85ee117e3579068805300a426b845e8ff71fd43fd45258bfe202c432445f8a4a210441f8f271ece117a83ac33506d541ce33c8290a0e30b7c315506f8b821714283506d88ba1412835c6b320d302e417150678b36160c5b950658cd218f4389869aa0c7209c2924f798eb63de429150618c7a1a6a82fc7c11d6941763929024a0b7166c2c18a709eaf00a47ab50598e3e409282bc7dd04f541563d381168f531ea408b50538c823dd2828c3f9043d413e19b8166a09b1c5c34c504b8cd6181a824c24300420cec0b3488f911e38e23d4c7a90f19411e2e18604904f210c41350458c8e40a23efc03500b61f7a821c05b10d141063208ffca07f1314060500f8f66000a785c41d1e1540361f1839c88bf117c2264fd59e2e3e8213cc2790eb53e8631786889ec319cc23847df88e2183c7fe42799ef2149a08cc2790fbe04627abc4d71ec13c2632384569cfb17042e285029c23132401048a581be0082450c5f5046922662ed821c91231c5c34f488f9c7a0a7471848858cea0a4243fc5f31f7521de0e58875883e21ce2fd823490d719ec23848698cda11c2430cef5201d1f86338900c8cbf197c3f046a18d42384242fc43d1fa9198e21b866290bb057c7d0485b8e9239f242cc5eb1ead20862ef8f0884ab08e412a425b8472096a12cc23904b109f611d827c88c310dc2304279847609e23eac8210fa91f2641087c88f7b20843de480d90d62032425c86b10d1204e435884a8f7721ac3dd479390261e4a3fec8610ff91e4643087908d57223c355483d911e20f2419c88f10651fa644787e88f5b223c3d648039132200a3f3c8990fcd202e450880a8fdb22843f64839914220e2407c8a5101d1fae44287ea897f224425f478f91221e3a421c89110851aae43f86aa8c1b21dc306485790ea183241bc8730c1916e642f85b8906b216c2dc480f90ae16e2406c85d0b71202e42c85b8897f20d425f47fd906e12fa1ebc80f07ad1fee40683d68fdb202c1eb43338ffa0cca3f5c7fb06650b563f682d48f1f1fac16a40038f1e000a3c6c78d00051e463c880028f271e4c001503d8bb63e2a1bac1fd06e93ece1208fb29f03110c7c0475b80a61d6a3c5c43d0f153c4620c8f109e9f10f47a74f4b80be3d2a171c24505c50a46121829084eb090413a4273848209ca137c24104dd09c6120827088ab10f422a445b887a116a238c43f08e114de221853684db09041364457887a115a79ec43d1e793c062ee8f00a0770f8c1f08394a073008430e8290a06f06ac010430782360082180c30107ba0c1a81ac5bf0a0d40ce37f871a8737128421f8563073540c62dd85bf0a053fc63238ff09ddb107477647c78f8e0f5c435880e9efb090c7be8317063640aa3f1c8130fc540be0ae8f59004203cc2ef902d898a13ba815c37707c940a626084eea04f17dc7dd50258ce21d1a811c6ad1d5d408620f822ea03f1ebc43c501d8b8a15da80dc5f70ae140662fd9017898214027dcc5df1f71405629e901390ca211e4508846a0233bfc212500f9eba171c0b18536a01b3f643a3500b84760c3413c427b847609ea7f6c40107c9) (ReplayFast.packedGroup 6 0x447a958c3e306094abe37b86fb0c5541f619a907ca55b0ffc10f52ab84ba0b32954c5f70a0d4a261fe8269248f0b5c17f51ff88c615ca37cc6f90dfa18aa893c5df23fd196e9449126805311d4014407f88f201fa2d9c65b248d133e2d984cea2f3172c8bc4f5789123d5a7dcc0071f7147f632591fca287104c8a1504589824112931c63924c516de04585b6a54f048c8f0510387e2440a88fc3fd223d42f615290bc866708fc19947eb847e1faa16ac23d05a91e3e11e878e897f10e425f47fd88721ff2952c3f324594a562f79294a54717cc7fb52558bae40a2858c02d216143a633892549f53015c7d44e7f880643a23aac7550e921d443a78e7ea51b17ec946479f8c921e7a932c64b24c9422e020908a90d7019c4354fb380823eca950c4070ede1b8436785c70a6218aa94ec4151d9a3b2494e529f8836482a94ec5ef252a08a439b81990ae10a0e1418e2ca30f461c174522d8baa48b294dc5d508523bfc91652998b9e0fc42cd85ff1e4a489294bc2212446040a94ac4150eed4a4e13f8faaa35717ac207873d23564a02948c3eb084947f622985df23f94a3e2e991f29fc317547f0528d884204e411b528b8bce17fa822d04509d544ce2019132a51303c48ca528785061bf4716528590c617fa941c5e50b9e17fa940c3b1085949fe0e39020832f065c114527d87c20f6417f527b8bda067c1145279821608aa93bc4c10bba1b9427752758bf649ce0948234a4e317fc7388776a1bf107486f526f8366107c1c9526d87c60f6c12e82fea2270c8c19380b7222543fe1fe90ff06d93d9e7b38506a4d700fc89b52698bbe0882933d0b509d93f8606982129ecf3e7403085008f3f00e417d827488c3137427185c680ff009432c859500fe1e7c7b3857f08c1020601b821701023f82932c03f08b5498e1a58258a4c3029c05481fd0589197e029865ea4bf00b431d8f629d030054740525d8e261c1292dd25b14d205cc53f525b82f605d452f52598c8e00ec273845aa4af18bc22652558d5a1c54382525388ce01a2926c039249948fe31e923ea4a3191c229524f83da0292926c64905f609c2925c03701fd49262f7822aa48f18b414f8688a48b3b3c214482b80ce20aa921c7f51035490621f8500a47f1c6434d523d95ca2a0c06e8ab6a47719bc34d51098bde442215cc66f05721a6a90fc03d243d48e62bd88dea17b012c85e446180961182331c6ad1f0501ee03d8662a46f099c17e5235a0c61132412c44d104a01f2919c5e90f953fce02381cf1fe548c63378290a45f103421450c98cf6019c864522d81ba084a915c27f077e0b2a365c6cb0dae18aa914c6b10b8d489e1228243064148962e79102a4473c5401b91aca44306fc0e28020a43f0da48ea521d85ba0c9a90dc43d088213a290cc6d50d9218aa90bc7310e6618aa90ac41f0bf2071c11952138c36183c39a52119e2a1784203821f006e116c7c786d50edd483e20f81b3045d48362fc81b50461482e2fc81b50465482620f81c3045d481e2e791f2a40b13048fe84e8a407173c8f992019e4a17fa8ffc223200e13b28fec64b200e3ff48fdc0f9044547e62e285c30ae11f2e11582f18f9617fa176c2f1079e0bb28fbcec91d9a10548d0822b0dd2042c28551f58bee407428551f387e6034410951f188361e128f7c5db0b563d7a8f6c27f064947ae092846d0a0947a61428398a3cf030c8f2c10b02a1478e13f83c8a3c3021c0a951dfa122140a8eec52b0b0215028edc817084d46b62f091aca2d70e948b551d987d645da8ebc09d02a947563268274a3a7178477345b7877e0a1416144cf8b6e133c29f51d18e5a1502194c5f708da142a192c32907c20c928e7c17f02cd46561ff9194a39b04ac37f8326a3971b6c274514d8bda105429585d10e5e45328e4c27f0731471e7ae8536a38b1cdc1ca51c384fe470681d8322a37f16848c751bd8372081a8ddc64304e946e63bb90f722370e9488d51b78e7a45b28dac5db1dcd46ce4548776a363328468a86bf1a1946be0798f14a35b101c10f51ab9d7e1dda8d4c0f30439469e29981669e1f106478751a588da3eea8d1c6ef234310542f78778a33f1cbc3428762a33b06040c48020a33745a43b1519987de092c1d48352a32f13240605195830e086a8c9c64904e1464620c8f0c9fb3186c7ec518f8bb63d7a8c6c7250a6d462e3af90f70eed3cde0858f36a31320243f782ea84df1924137518787aa0d3a8c2c6ef0ee9460e13f8322a30319c4382517f84de45f632686490edd45ee0798f20a2f316342a0517785a20bba8bac4c109d145ae39783eb22d6205c21383d307a20bbc1a888030fe545ae3f8880122d545ce0918152a2e30f441a8516f8dfe04ac283446f88de14128b6c52b0afe15528b5c2ef07aa0d428b4c79b113544fe264913ea2cf0a2c7d551658f22215a366c6d90d9a18aa8b1c09102a94586207912b8bd644aa8afc73d22bb103c3bb515b87423db283cc41720f145660958320a2af16b42b8515590aa15528a9c3bb0865454612e833706d5449e20180f1043605fc0c28085013a3e24893514f8a5645362bf873d0a82228c3bb514b8bae18128a0c0ed228145261d08426a28f09741b551458cde1a628a1c6ef0ef145060708020a27f047c060513d84ba0b0a89dc33506dd44e62e184eea26f191c7fe51358e6e))) (q (ReplayFast.packedGroup 6 0x29a994c3fd0866287c09e8c651bea37a414d8335072634cc02b932f035a4ca29e1cec90ee94e062fb9380a78309a431f836ca77f017c14853bd82d20daa9ddc05501524ee6003813aa76f14dc2e34d319a620a8414d8dd69a6334c414a8d2ea76b4ed414e829b1a794ed66f882a71a614ece89791dca763104c895435786ae0f92997c3fd00ae4cbc05253af866a06cc9d7926ea71b17ec119938d04694ebe1cb86790522017c117532f84ce4cba9d6c41127394eae03a8cfca75300bc17e53a78e6e1dea994c3fd07ca4ca40c48f88a7370b5c1908e2d02161ba49cd9248a74b211c3db53a3851a0c8a9d0c41b08654e7e02c90729d973b2c8a14f3185ae1084798539d8dde4b649cdcecb23414e661d88df4a72f1cdc3748774a72b17ac8a14eeb88423baa944c6d925113bc62c08ef0a7270664119537980ea16740f553658e6e06641ce536381fa4d6e2ef9028a6a339f42b75349a3562f7a9a1d21516e14cbe018836aa63b0f8c1b94109a3a604222acc30f03761562974cc0325b232122afc14705360c3a2acc277073104261dc8785027a04242ac855f020a4d54207842b102e4d945ed8ba901aa361a2afd3550802103c2ee86db0ede1cc4399842b102a3b34764855f12c2257498986f9170e44ac9248bdf218f042c843455f883a0cd4207842b102e1f0440a8ec90abe4a4c13f81b3072a4dc439b92948abf100419a842b102e1f04863455982124d54207842b102e1f042ac931d081e4d5421588151d9a4b6440b87c10fee0cd49a48ba9170e0b44997455982124d54207842b102a1fdc7648ecd0802177436d876f0e624d0c19a9351066a177440b87c1102a3b34200936326b60dac96c9371036649bc20f828705660e5c10287470ab2157c9745371a51e300a9a1c10926864d561f683eb17514d0e19a840f0856205440b8ecd1d921fdc3e0934326a32edc5d4912b25b20b445ef8b8724de4d5493f53438802431e36d85dd0ede1ccc9b1836b04e2422c01c84ec91033eb411a410987720422363c6e9268504263c28eed0dba22040c4818102d21004207810904ba4e3c2db82ff01863e249b889608213220419a86dd02d210049bc81090d8e06cc937841f072e090c1f2867905b6431c00a805f242e08dc2dd876e82130cd4207842d102a205c7668ec90f8204241f68bb722564b645ef8b870bf206d4937841f046e0e5c02f87450521042619a8401263a4b6489581090e621ccc9a88c351fc22e1a084c33508020db43b782690b9208445c38bdf24de107c9a8810900be186c148537991021b740b4840f0bba37d49bc842b102e1f041d790291732030c106537187da4c5410648819dda100419a836b04ba0dbc399873126a21e146fa86dd0d8e177436246c7875e103c5cc8c5317e631c41f6937125b11b16266870705ca13042748dff216a11cc29088411102182636386090d894e4636e926c840706d410152b187fa4ac41b5538f84ba0c029c6c1ab1f594e2e35c82eea7131b7c180446f8e06008443e846ea70f19241b953858a2e34629c1c2df25e94e06975856ea6ff490c8ec537d88c612ba9bdd315251d4de61f69377875e2e629bac40122454dce98a8fe0a6e33f947f0536f875e37d29b6c7671dea485a9b5c0d11b0d4da6131836aa6cf1ae43b282eb04920db29b2c7c126914d8e0b493618ba608429afc6851bf94d769478cb0a6b74a3c642535984fe49ba9abc5d31d714d5613b810b061d4d4e2ee9028a6a306cc937841f07ca0e5c33c82db1d020a429a7c40104ba1b749a6cf8d24da4d2e0c4836aa6930fb47f0928f19514d1e1f68fe0a68b174c109534382163fda9a0c2dd07c94cfe2318504a67b06e42348572a6774a548708228a66b17ec37f9334a67316f42e284f0a66f0ebc216533582723fda999c2471ead3cde8d08f3724914cc60da928ca27316ec89c532f883e49bc0d98277061e042c11752d98bde4b62996c6e90e3540de0d89036a657015405452f381fa4bca994c3fd07ca0dac1338f889f5b04d47d65327865a2022992c411045521f609b887ca6470cdc77552fb82664bea990c26703120dc28fdc18b23f54c7e3fa87c4a63b2edc7f08cd0a637099c73553198306062c01053178e5a1d7a98aceff08554c4e0d9928ca6233b3c215530f881a0ec4922927aa5931a5c964530d9d9e08aa985c3af07622cb2984c40b081a3042983d22104654c1635682fea00300dc80053038cea090c980c62b25ff0b6c1f252fd87c60f741b652fb825a008297cc18100414bde19c872a94bb0db41b7803d04e11eee3dd881c94b3296452e862aa5eb131c35b4f57866e008232ac6551ead4bce2ef8222a5d30f9497485c6a5e349341b952ef8e5a0dca976c18300414bae2e28500a5d3130c26282e2a0e33c1c83883e4a12700e484952e780723eba972c221043e00dc7cc52e39dfe10b2970cd8725bf05046d052dd828a361a96dc33907c94b66088822aa5af4ac41b952d587ca3c1c16d862aa483110492052cb87fa4b2a969c26906014b4601d845aa59f02f417152cd84ce0c02965c2ff06ab0d541f252c984fe028c16552c785b642ba962c40d04554b0e40b87c11fc14b0620180fd06054afe20180fd1e094af640f842aa577107c1f252b984ba49b41b552b785b61ada132c26505994ad616e90de875b0eb421652b3866a) (q (ReplayFast.packedGroup 6 0x1cc4311861900421d1c0e18396a0af21542a848818a66171a3d6c3ff03164da22acc5fb1dea22020a3d41b25d20b4412c94171e2a15640a38c2727322c720a3c41301860444168813d25b244243e88ecd0e6e1eb43fc8815028e0c3c18982770dd20e64a0e90570e7a341c2fb81c908c63edaa0ec3eb085515662098109184e044496c91090fa21cdc39e87f90ab2341a974d41b082609eca0b8c9b25d204247668b3d102a4a02a0dc13d04b2505c78a827b0bc2279c4f58c851822331420a85ef02120fac2158b4b102a46b49118ecd1d92060c924927b04521ddc8d0810b19aa066439b86e923ea118c2368ccb014e008403a85930176424469d541984ee0e4aa0bc25907fe505620b8432a8271f3ca08c7b903c94bb61ff85df210220847dc92eca81f1cdc3ae52eda5da4ab2a06c72d02d2477288cc5070a0a131c88c540ba81243341b5533b8bde10547668ec9267550261b5864d06dd501e39b8576a567130428386f725654aee19a92baa807500c96c540582d246b29ebc5ed0b024f5a800c4c12001500e3e983d694bb0db43248a5ca1b304448844883a1b2051a12cc25911062f340849399161150062ee86db0edd4ffe45687d324f54ff67649294a7f74c7c17753f98d2e12da9fbc27707294fd60e393d4a7e7103c21553ab876601cc0f55371a05213a46a6c03b1f5d0966441827b06824eac9f893f31a9a03441f98259251d35369d5810b0222353443a8b1d26e23bfc94053f381a20fcc1a08109251e09640888d53184d4fc613d93ab193604241f6840b167a4fbe2158eff27794eae6628c8526f70fb4207937aa0af4eac5b047d79f3a00147d7425988260b443df87c50fee1eb43fa8313061e051c17782e90de6012414b86350046096482b87d69daf1bbc2098ed722854e462e99390a76b135485853a188261bbc189539182e616542a3535d80e6314a985c41b0469471603581e29c8f4c2c174488387ea4e844414d538bf63b8244fc10b10e5220e6a9889f05a209ec209877f066a105c4418b8726e230f43df86ef1d921fdc188877504ee4712441ce4711061efc9d6935c913f354c5db928f0f7e3b247668c110bde10541148199252a1cdc19a889e9aa709ec6018c850efe354a9a7c7991159391e9d68be29aa74eb46584d4f8546391a6a1cd4f1a860a8c6a952b38a0e1bec31586cb2003192c2744deb8826220e76692d885134ed469a8deb053e383213dc28904f643941fe85e10ede1f6e36e878484f70a2475e827b0fb918261d8892484f71ccc144827b0dba4e3c07b845b04f6097436e870705260b941a08dff1bb237dc31a82550fb6220c26a86089fab0d8c8d6428984f60edc14492b304f5353643a8c2685131d9413d83b70511225e44b8818851309ec9a7813d21ca0a243c287330e6209741fe9391271e0dac17f80fb2002091416d801f0022485c6a6868d1f063f529a7c27b076e04f4872827b0f0a09741fe9391271e0dac9a6c0371f190a2613d90e5027a04241e282891e024d3c68185171a150a263b2934d21ca0a243c253018a56065e2f68196851343940848a1b143e09ec1e2825d07fa4e449c7836b05fe03ec0c083e105b63e249808289242d4d3613d813d078a09741fe934ca7cf19f416450e7a1ce07aa9dec5d327794d161f693449c7b3e740028e6a84f709ec36e87dda1ca1e122afcb6127e22f3213dc55f07fa09ec361c5e1235a0d8c3b7427b9c7a157c1cf83fd27ce09ec780876f1c061724216881710321f043dc93ef17322c242ca80731bf634cc0f585ad094e182e29d8df684f743942af8dff07fa0b941a0813d06c61cc439983611b523764015863504b61f5c3ed87dd110609ec383878484f737fc6ec863505fe0b6c18082e50c121b0c266860b0d463e34700800d005e3e0c6998de9052e09ea9f3ce3d0abe439409e8c6516c22f340398d3327e23c0468180d31b0e05cc9e5802f27ce36a29f8c363226305cc6d44e3d8772157a718c1b1204135166a28e3d226235626a2cd45053e0a9471841f183e24f2c02c839ca7df0fb41088fe102e62db29f6c5d307da4ef60b98210a61709249de455f9dda157a84ac1b722cd157e872855f212a37d4084930a86b30f8c1ac82fe8abf43946fa855f0d8b4c2c63283b316c1157e8728df5083e10241f083fd0212474c6328cc5184e2f3408892d90f9a1f443e087ad0ff2157c68185dd0dca0bfc36287848abf3f8406983cf0abd353616282c30d1e029a6a2cd45053235329f5c17323b94fa622d90c100760bf29d4c3fd04ce4ea29f3c011031d4f9633a8704a7c717bc20a8335072a4f547e4c73703323f229f0c0d3041d170e2e180c181ca03029efcfad20414f7639e9108a7b7119428252f58d9a4bd431553d989824f1a9ebc52b032d3f1e20a85ef1f8e46829cdc41527354f5619a8392a7a708cc02e8234a7a30ff40c580f704354f3e6f48d331bb236a46fd829703ba2cb29e6cde91b420c347004ff59fea08ba9e5c02f01494f061fe93c0a7931a343154f5b9eb63e7418153c788c64cbe2fb8500a6530f8c17e5095a6020ff42198cc5143e04f4632833507ca42541cb86790522017c9048da10222309a84acdf5066a018c148866f1bfa0a8c1538dd91a66099c84a932ea6030ff42198a1b143e4ca412e82c5066a0e5488f866b0e3e18fc98053c5805e) (ReplayFast.packedGroup 6 0x29aa84c0f7030a086aa4cc4731fb951fea4c947eaa0f00cc0525505802e004409d4f719dea3dc2a81ce81003604eaa80c2c50586028c34c54f3878a098c04b82c2a1df0fc42e990eea8d7177c0c294f2a8d306b4a3550f7a1ee1d82983c5f9260d0d16a34834504294bce20192f2a9ff05fc8d652d988264b62a7ecc79049632c2a7dc0c31e2953e61258dd8a9ef3f046ed54f587d20d42063c2d3018e0bbaa79c0f9043953c61f483eb192153be0e3928c8ccb19843328774a9db3c5491192971f324872718cfad1c620082a75c6771ee153a629584470a79539e0ba91dca9cb0b441f787eca9c71b7c96054e182161412a6fc4c70dcd4ffe20a93ff2255537600380170325536e8d69223032553667ec8734a92f042ca4b4fc9883a09fc20a85ef25263f241ca53f78f9a1f443f687f9065a4fdc18754d78bf63c1c2ef882109823bec2ac54d5880a0f92a69c27f077e49baa68c1630b8d533e3258734a7931a4c9e454cd80be3e72a65c171031a36a279ac3f11e6a4f3aa64c019002604eaa0cc3d5065a506418754c78cfa01ac163434d87e205c41a69102a98b101437281471e01530e19e8394a98309fc20e939aa06b16ec81a54bf84fe1074716542b881e50aaa5ec5350e5552ee19f83e4a973005c08054b79d9a3b2479b54b58dd21dcaa59c3e9294152c61f6842aa95f4eb468e5153882e454aa56c46309694b0e1f892c329414dce1f69372a9570e8c8089102a953090412182c48f5f1ebc0d4546587aa0cb4a324f3582f63cd2a53c19102e636aaa52c02f0201528e19d8396a8a3514440a54a1881e51b2a4fc815293b3b24895549ba52a49248d082290e6e042c374819928e552567668ec9249246840859494a8cf0b14a3382caa9330e941d58b60a92f066439b86e91e155256374832aa92705c46d45491914e44aaa47c419291b0fec219548b88320fec8a954898b5e450aa43c817290b1f049e754838bba1b6c2609370a90314ac29f547f99c20ec45ab511b8afe446aa3ecec9228551ee1ec82348ff7042c93f434586920d143fd82e8a8d30fbca34522da2ee4c7c916547982e251de0c88da8a8eb0d1c174547384fe3c2a8e0c41d04fe0eeca3987d3115a4a548d087370dd24702a39c3bb082a17bc924822902160664a38d0df07c64a4aa37c6ff23d9507e20e941ea82350443e1546d874a10a2a35c33b25251ace18c86b2a8d31efc3e288090fea5182763c27f08363b1aa33c03323a951961ca946384ee0c42a30c3d506860ba2a2fc16b02ee1e4aa26c649289951761458320a8b70cec1f2545985ae3c1417f80390c8609caa28cecd249151360198272a83f3b34764933b07c63cda9e7c3f10ba605ec1084f37882a3cda93cc0310319492e3e08210a11b0104846434d8f86200c1a64f359e320d422afc0090022029213dd3ad19ed051e18182ff0072427a084c13d04f6051c2008335083a04242f091ad07ca0b7494b855f076a0d8c90d455f827a09ec20081090bc2051c20e833507ca0b7494b91ad03063f8c78392230abe439479a921ba8021e1279ac41d066a09fc1ca8765243651322afc10923a643942af4827806e0dca084c1090fb9157e3628df488bf00e401b836a821309eca0f827b028e117c1db8109083a0cd4200813d020a510c9cc94010e621ccc1b183610abe485483885a9051a4f3a2afc45f080204f413d810528021ccc39883b702124e64a2181470efe0e7c20e83350abe34cc2168f0720e2514440a86f9051a10342f78ecd24f20c9222fc14704f604f422f941b027a09ec0a3845f104e361a22fc41d066a100422f924a8213051c3bf841d066a100413d81090772326c5e6928f0f7e4cec613920f1e6a49ba9fec1431a654d069fe8814a4974d04925545787d60baaa2ac5fb1de9514e1f582eea5d30f149745451963a01cc5f9544f800a063aa26c3350042485c3389424a89700fc1b554498802003490b944786de00f41b6524ba496502aa22c00f000a040aa21c01b001a03fa22fc45f07c94d2e131934aa88317bc20a8228a4931054924543f8d161194258543b87fe50eaa1ed41700660daa9f1c41d04fe4f8aa1dc18728164652a1cc5950b222d9a755c3f51d5550de37f8ff6a86b4b6c315543385ba039c81f542f818650baa18c46326a317dc9a8542f82d2088aa16c6e902160c92a15c86f0ef150a616e9196a84f09141218322a84b0a2c8b3805d06493e8e43e8fa2a8471e5c3885107a34210542f79106a82f0daca048270a7e31c04381862aa6d31ba48d05359838606f401052e9866a4d627d1c325243a0a2c010445f87c60b7407f803726d1051e13d8147066a0ed42008fa30bc246b478a83630ede380c22f83e506fe1e1470287190e9237f27d1c40104f6051c1da87851f46361c41394010db60d846ff8dd905ce4fc27d1c147076a04f413d83b707721e14200810527325004699855f25d23e8c9ab9416a843132494b53f184f64fc45d4541f9b0e209ca0dc5dd0db640a29aec5dd1e553e8e9ae8b4a904f3e8c5d480d319511ace05e86b28a43209c2905417961201cc5cc5399a79600bc00780fea6ff38143a58dfaa5d32cf40398c4aa3f74dfca0e4fa381a23e8a171c5df07fe47ea12ccb610b12341a0a3c14704b217841ff827b235a3c549118183066a107c90a8f0707ca117c05c876f05c6)))) (q (q (ReplayFast.packedGroup 6 0x17842219580ab13430425841458fae172c96e95890af212d40a255af8d6656b620092ba8053352401455a98a2a146c5e855a7a59e4aea6a4c5970b3629b214fcd331bfa0a7c6f445b39a9216caac8c8db0a1a234a9b1c77f26c5561e98c821ea6c756441fe93630dba561c26085dd280255fc277873308b1561eac886dd26c6042cac391d30b96569cad482a12b5715e4aca55a987fa04c416b95a921310a861fe8f5b000e01741508f8cab530bfc01c8100ab4f354cac3532187fa099c990835906d556961f68212ab47091417f55a18f82205cacfc40f0851566655193b1155516ce69d8e25092a16caacad5952b32143454b953115b50a9e6fa8d331bfa0a9c71a559d8b1e29aa78bcfa11e2e495aac4c5e72b11425e2999096ab370fac9f95599aaee2a62acbc59717a1565628d85152aee30aaac8d3632b1a5642ac9c5e70bfe218c4328ecd0f82564c924821107e62f92ac9d24916ed56469b195931e7a561c8e99590ab270ee4ac35591820a4b746c38df71a66122c91e553583764f52975d2eb0aed38d671a9535154d3cf679e84530f16192c1b8558d88021774a4194010db64812ac3c5fd26c616b471952e58bc24b92abdc63f0c860db29b8c5dd26e155c628a851b0b1e2d92aa7c4010d855536206822b1d9a515640a842ca6c74d8c34b958d28a94216767941c8c5b163c2bd8b5e8b67389469d8e271bde378431685b300464212a81c813103951569b1869728aa12c438d923504c6553aa2ac5fd26c61a5c38d84f709f6118ca2a82930e0e48d436d8f990ca9515613182cd058e553401f84010ed61d949db8372a5af010496b53bf8f2a1d829b1d3bf2b0e55ec36e871b07fa1b747ca876f0e621ccc345835926c655c4a2a80b722ea0402a2ac3fd060642641f082db25aa5154a81557187fa10f496a83e105fe090497a536387fa3e543b783590e621ccc2fe936308b612bc9568ee706d216a417f85f707c255c21acc3fd06b155c692092d4a77f561cabd8f952b223ebc9df84b1080248d43b790290e66116a9dfd5872b2255ec38c868b0d221dfc7d792dd1f2a40a422d84af08021dbc39895710b46412c1dc8335282e07bc1cb8399083a4efaab8c5fd0b5217dc9208eaf0c56235cab88f07118222dc465840925370fcc94d559187fe561cabd8f950bfa08847738f9909824f1cac7c5a91c65563636e871aab0f55ecac384b1007e0104200871b0eca562e19a8372ab0f55ec7ca87190d16561c9c19584ab1317fc43188651d9a1f04924956eab0f3e5400385fb1d5e5616005800d2b071004ac0d2170edd49c62f39270aaf75604abd846309f613dc20095830e361b7436a876b0eca1b6c13893b714ba116c1b981fb096d560e24f8e32ab0355ec23184fb09ee1004ac0871b0dba1dac3b293b707722972ac0d57b0312127c1dc8208aaff1774274557d8016099c96582db242e44029dbc337276d55ee2fe8fd31c6548d636a86db08b518ce26a863324694ede19c93b6aaf3177c27451c7aaea17848e3876eaaef105491955758bc2171aab9c24104860b22ab8c8cb076222c2ab7d56f151d554e1209552aadf29dc9528a98aadb034c5bc556b8d721c6a0a2c1051bfa361c6998495028a48f232acdfd1b0e380432a8df6aad3117c08355678942054aab2c9692a622662ab1cbfb254a2dfaab0c0ef004154de5f28beb2a6e2f9aaafc64921ad425e19b9096aabb0c0417f8f8d07c6117a003c007000a04eaaadc51519f155661b8836f07fa09c296ac3fd25a9555e6988df4aaab02840a952f9806e4be2aa9c24305854b467e9815525a212c2aa8c4111981553e1db82cca2030ff488053fd82c2210a413c827020d4b4632392d09c930f7c1ec83729c8300c497c80aa9c7f0cdc1b94d8d80620dca014ce151bde38746c680530051348e6918d218282050c6904e3780b600cc0544d239afa05146914e338b1a37ea6a5d3fd1b410bc62f482f10451351e06a80d11705350e206930c86bb00cc995435586ba0d52150c20106be081a14ec59b11f50a6e14d829d05420a641528d42853b0a6c153829d1a850a866a3829f1c650a6e14d8d4b052a0a846a14d4b9c920a5c6b0429b9c7e38dc14d8d4a9c6b146c2868aa89a9339046a48299054a35426a4cd49053e38d2720ce411aee0a5c7264b298b36165c59452d787fa00ec01f92d6aa9b0f1415b85a9096d4b7696e8d32aa9711c430d8536a63b3e3418082ff006e4c72aa4c1b50b4615baaa3c05d00be4f52aa2c2951bb1550e0698ba0912f225c216554187fe3d5e7838f5707c954fe36f9362aa7b1a1c3b1526981e649a2a9bc40b07d60b44a9b941caa7749141155539882248caa9bc809102954d628a8c68aa6703c40aa55318bd210343e5552faa52355c0ed8dbaaa5b37446ab81cf1b7554ae2cd8760aa5339446aa81dd1b6d3cde7648ecd05ae107479b552782524832a92c129241d548e9528eff28395486207886f2255547e31386150e6951f6a3e9176aa3b02740a9551b883e49d2916c0dd0d7e48b2a89c19f0b121044a895423a84622aa6dac24b1b6954669098704a8fb51f43f74fa59ede19a47d255178e5e3cd2a8ac589033e544ea09927aa4e717ec20d9272aa231754881515984fe4562a87c1b705160e62a86cfc121c6086aa85c3e506ee0c82a81d4c92a0618aa9dcc0552772) (q (ReplayFast.packedGroup 6 0x9a413180290efe0a9c0aa83b70dba172c1bf87170dfe1bec37b8e330dd20ff409a80f50bfa15e47e985ad096210f4860958305fe40c41f0888505e6313a1bfc2a707fa17f436e813504c61c6c71986510b510a9e0148e3d054d0df61f68f68854f163401482630bfa1dfc0a9811f025605541348335076e209c1be87171bf63f4c2d685a9054e3e5434585f7020e1a44ac2437da64a0edc19a810b0bfa1c1c1a0871b0df61bdc27e84ff110a41ac7f6837f06fa3d942d985ad0b5212c42bb843d0b7a560c49b85cf2ac94c96200836100725004083482788021b6c3b2924d104d4b46432928a8d2318448538eae853b12c42d6426980520a74a9986910e2a00a414e826302aa03b496880150022063c13452d18b1a0a7434887170dfe4aac37d829105121dfc2e586e9189d38f609481528ca33f4c2d685f71f2a1a2c7578e3c853b098c01486910dd21c5438b86fb0dee1004328815309f213fcac082432aa63c1c1448409053a425e2e58f508ca31a4438a84010dee1bec38b82630052425c092811f09f21acc0aa86512afe1774077843d2b064ccc00e9553031e502a627cf51081e104c6274f518bce3d442ff52358aca56328cec99d020d1a463488e32a003358c2448d76933b005c0c746918d2200a413185fd0e321b6c96885ac8d2300a484b8125025604a4085857904c617f438d877f1fa63e542d685a926e21a5c34586910bee1cc491892411d5e18ac2e582412aae55921aac3f30425098e1dc83550e2e425c91a92ab110a0a241fe8715026a00a413184fd096a047c0929001133a4674134531b88120f9291ac263263600a41aa871704c6425c27e84b5023e1c54891820903124004083512382aa00a24d1c4c12afd09a620081350dee1bec1344651880255a408383df0ca1098e1aa86f70df61c5c38a8029212e047c27c84ff13460f14ab992ab059a098c200958102aa4c9408349a38772268a328c401001a002c01d8039242e1944a1a49a3a12e0d544428029023e049409486ff0e2e1c5489183fd026a268c813c0f524ed268e144810b0af205542e580ed204e1f2c2d18021133b267428689a2a2470d5484b88850e2e0a2401481290dfe1ba43bf8401021615e40aa91d30b96448c91a5325aafe177421e9582a46b502c1968fcf2a6d448e0b49592a12f054c014400f801e00140835039848640e2813c5e70bfe218c7668ec9051249245f893b117cd0d561aa8e329ed3404410947cb8302425a1aac5fd080200a40aa91d302a602dc08581290256049415385cb066a0ee4ab486dd026a1c6c1aa868d0d2e448c88f85a705b61d9c2fb8e3c86ab0ee420083352af61f2c2d181bb06aa1a723e5c5fd08020cd4abd86dd0af2169c24f868b1f2a0a449b8873120964bd47a284090bce17fc3e58863130e25c476493b086ab17dc336866b25d50a9e26086db2afe1774814871b2152130438d84a5093e3e5427440299c6600a42fe83550e2e0a9c7b48fd30b5a409c90884b0a04f3f4c81385a89ed30a9c1aa8e33005217f437b86fb0e2e1c547b48fd30b5a40c425893712b0a3e3a153d1d306aa1c547b482a69f9f17a42ff88631d9246827b4c4c10dee1bec200957f0bba400421e845109de560c00c813501fd21d60889538854f0d5438b86e91c6615e443a80291a96172c2f385ff10c6219476487c11ed23f3c2d183b925560a9a7e7c87506aa1ba437f80290bfa352c38a85cb1c6615e42f385ff10c63b2443287c11ed21bec38b85a707724aacaae959921820a24258806705213da68d0956e94bb103493d435586aa38cc01485fd1fa614121aac3b906a919562068f6886ab0d543838a5d05264aac166826323a61c6c36d9235020a195252ec35508021c6c3b286dd066a2972708c11126490d5671980290bfa56543368fcd093e3f3c70881ff031206042d383550c2e554c34e4fcf9c6600a4aca849f0cda40d438c8fcf1c2338cc0149595093e17f42d64355887e4aa42368e1085e73d9417983549f9f0f147e79370ab2b1c5c282456f8bee15baac6c06508e155f6007800501fd4c769548470a1ff163c53146b78b764dc2170c2e10d6d09a690b83fd026a43fc1b78269263955d66ae84791abd39ee73b847b1cf54b5e96b8454a5eb18ac16d92f4aabb0ff4aae538d8c1e11c29b8c4010edd4db62f3915ca6c70f7c1ec836ca63b0ce4957531b830e082271ec4011c7921d60148874a003100437b86fb09821774a00957f200256147fe4e3da6da1dba71acf5308590a8600b8009020500a63bf8028828b05840c74029a6c600a438b814525562214144871507fa04d427f86f70df613f49b692ab07fa500487f90c1096238d209ac2412b4500a60a283fd26c613fc37b86fb09fa13e437f87170e2a042c38386c326e255fc25885cb005256ac71e92dd02160a846a4959480530ff42fe86c325960f8409a8233005207d42d652cb87fa0bfc98d830280530ff4361839f04664b2c783936d263a099c17992dd00524e340da88cf1172237c1f69520a63b0ff498e402984d2099c12e82f3211e4b74014537187fa10f49b8940106c2568c90b5371887a0ff486082ff1f1a0f8401f957ca38f17843b74145a6c613fc37b86fb09fa13e437f87170e2a042cad795052992471c9b88144a38f10049729575238e563429884b1087a113c3155581aaea) (ReplayFast.packedGroup 6 0x468445688af0fa6207c1148513033228ac2b78ebd145e26ec93d941d122628348e983bd2a3e1a6435052c98c4618743828f291fd601ec72e86e9088210f4964957b12fa25348d085cf0bba229c46987c109d657640618355137555ee30e8615087e10f425784ad2af6110421e94432b971b94abf5443888210f4a2195ab8bba13aa964cfeb00f6572cad588eda59223b428a8a4aab973fac03d8e5d2b9948e691c8f50ab930fe421955b1895e187430a843f087a12b4051869aab471034a5852c98a26572a767ca5d1d9e48ba469c8d311da146c51b48d38a3e14644694ae5a592144c57250e7a77a05cc873496188e62582ad0cf53085155d62d38e5ca39717248e58952a9431f049de51a98b9a280c5094fe588223f924a9c5cf0b9a254a8aacee72a3d39ee2cd8583123939d620f81b3215938be2e98dcf8e5e3bca6e0d5a10421293e1258e38943f19f43b14a038bba472a4d6c6dd252d262e9e7912f0a8125862d68e5c832f065c73d8d60924b110421e85df01e613aa03dc07b12c226b452795a3124a1cf48e98a032a3e4552492c07b12c2574c2fd8925135a293c9ff898a93d71cdc85649ad80f625842fb95d28c131bbc700407b8c12370450f83ed00f610b421583af074a102c20689ad140627ac974898a80f7370450f83ed00f6205c3e093608c13370450f89250c1210b440b87c11b824fb450f4dc1a1ca082c00f800d032a4394501807b0e5e547c6e04d418dba491a03dc07b1b9e17840b4807b124a05d46a04e238bbe03cc1114df3a25a1d8a522c40f1489373eae489609a834ab45014a3387ea57424e5c5df23512396200836e832f55d4242848f1ce901ee47289cb143e575c2bc816900f635040ff81991b9e28cc2d18a4f0a5606cc4c5840d0e7a065a6e7c4730376169a6a0c61d0c2a027c04e8a33135a1a743438a59875e383203dc07b0772280a03dd5d703fa07d4472813d039a185421f800d0c4e0d0452c84730e6a0efc397817d1a82388c6e789ad04e601ec6f38e2f052e0e0c6f94a5983fa2964519518988f634f252cc3410c2a189c39a872f087e10f46a08a591c4545563978e2e9d331cbc7014a5988f6386a522c3e9293e52824e5c77f13962396a0288e49397272c522940512c2189c30a861d0c462964aeb857902d205ec50183c3232227ac38286ef1d32168c04f95b1149e07fc8a1852b0e7a06648aa4e998c4e185430e862314b210f45198699088e1a0c74c49cba80a25840b495d913960fccaea95d913960fec1e1919113d6104c16895db0d721d941b8836f04920cb48c455db888210f4abf55d9888210f437280f51e39575e0b495d7140605ec8d68960abaf397451991d32b5e2392aa4c5f92a9123964728960abab05ec50148e582f62392ae9c5e11de949b6936911eaba30cd41da836eab9f0cd41da8417072557365158513146d572e28f88daab9305cc492491982e62462ae3c4131ea1570e1b981fb06d956f62079270a727066439b85728aab4e4c2aa55af887e10f4ad751cb888210f48e550cb8836432a7bbc4191eed397672e847d087a56f421f8e129cbb10f472e95c2ab8b16ec10f55c3887e387272ec4751cb957061b48300ab57185430e843f087a56aa920c5f3248156fe2f985c6ab33566422084432b7a180430185c6ab7b10fcade5599887e10f4709847d2b323852adec48708ea3872addc43f087a56ec709847f1c2d56ee23a84891c3d56e60b98daeab6f187430a8698ab6b0cd41fe9146aa6b0ee4a9a55b3847a08fc3f655b18bde56144c555af813e12baad5c4af2af612b2ad1c61d0c4e1d1aaccc6030c023bd2ac2c43f088217ecac255938f86212429f55858252140a472c8e50212280aac0c4d91c3155ee050869aa47315ec52a858f0a3e247404f9238aae7144c28a8a5511da161404f892caadf160c2cd8a3d123a145404f88deaacb22f428a8982a057166c489437b86f640aaaaec6ad0d5e0c9aa9bc60f0c321b9aa99c4730c7a38a25c7cb8f02e62c92801c059200553f6318868880f7011c03d42a39bfa0a8c6fa524f80ae493a3f1c52b106a477213ec7e304f953ae33c8746a97b10fca754521a76a1354290546d82e650449de54698b1a513e2e5928aa86b102ca14c42b079e0c4aa05c0f309d94f8602a80a684b700b412d5383a62a3ad2992d4fd19ed4c76a438424a60f092c1d38e38a5934b24574850d15dd4b2628d85151a214a865ba858b16d12b9628c851f15c9498e02c8290a44b0044a27521188364c1a7f2d1031fca49ea902d451085947de1fb9078a3bf1a3438d50af8d9e42ba8dcc4152255461e1f4946ca2471a14706481185a220448a146c38bca0a9e2c185fe853b0fc41084269a63a1412131c41324e100a615383ff04d200a438c86c280530a9c1ff826900521c543614029854e00a413482630e361d9489183b705393b1e1dd8ec6a29f17549f05113877e4b2203fc04b00fd41ae1df9468a07300ac93142b98c7e0ae27f6c3f124493da60989428867f0cfca5e47018e024e0a719c5e12541313ea13911296530fbc8c348278bbe4812348c5f723bd19462f791f68b6717ac8a7430780ba0c1a179c40f23710a7607580df0e361b6c1ff85fd249a0cd41b98153030604ac092921120720a7425b82f286ff0ffc98c933306e50bce7b28b291bf50a767e9829c854f))) (q (ReplayFast.packedGroup 6 0x6c041ce4300f5006e2fe8961002a231c00d8a0d0bce244c2cd83b1010625342e783ed0c4717fc30ad4a110c9020e31186150c4e3c5420391ad223a17840798a370dce383c041876e918f006c00a8e4300f6231c50689130b360ec42078a0314561734945886d103e10a42f183eb129a44744dd48c79c8625822f1c3ed2b3d006e72180150f0a260c03d893b118e12ac2bc8a0312a604ec006801b0e361dac36e8ef5020e178c0a885ff0216218c4328ecd0f824924ac28e7a918f04ec22093c7118d24ee78a8149127526460148784930704ec22093c7087a10fc257813b248216a2476c10b279900566a7801511da1dfc721807b027610fc2208f950a0214142fb810b1cfe260c4c8896714aa49242e78ecd10c61b0a4c1ce4300f6144c476843f02761414095810b088214042f18d4f0efe0054aec898313c63b2c9244d4fa4e623b600a8441087a572c4764a138796084a4e8c13b087e11042fd8500920f105c48349c58bce450a4b6c5e72531256620c8e2c927704ec21f8504926703c417e492d82d20842492c3f32779241e1da90ac920317dc2bb48d3882a49ea447c88f14260a546a7481188262042461c415280522f60958324802b50a400a46a1887e10f434b80a309610056721807b0d420054461877f0a3e274200ace4300f61a8400a917b1276173c48088d3027610fc22093c7203214144e2896d02161614abb46a18d421dfc09d843f002a110480c88d3278e24b2350c0151c8601ec09d843f088210f438386a1018622f4492944311e6173c1f983550f8a55fc3fa86b922ee241c0958504924b22f400a8e4300f6249428f88b2917b00544698e4300f604ec21f84410a3e24cc49293c72032237c9ff88bc9267005438386a111a6510c061813b087e10f44998a4b095d24ce2208e4300f604ec21f8579278e4064282810b1cba173c4ac93ff1265397672e83552aee24ca72ec7c125a1234e00a877f0d4239744dd902b1c86234c03d502b9c8601ec8aa902b28530fec83c51558186390c03d917b129a173c1f982130f822194721928b00f539763bf95b72b751a86220843d09d61a842764a4b8292141246dc59b0bfd18761fc9078802b390c03d8e5d1496108cac888db0c3a0054220813b04d2042c21f85010bee04acac29575221625f451785832465292e52595cc946f26ec51586bf146d425e2f392029cbb390c03d813b087e110428085fb1cba1dfc4c14e5d887e04ec2828f95212e23b40858441278e39742bc8e4300f6108c8aa88db2aed45567219154a12f10fc09d85050216110428085fb1cba15e4721807b12a61dfcabb89839306144c4c84e7b930624cc952896c91db390c476807a9cbb390c03d8e5d11db1dfc4764e5d827611049e38e4300f6231e4638dfa9c8704ec92042a7883e08ca09dc13b00f61df41534a139c860a647294971881e0ec41be48f9824e49fa46dc77f235104ee09d95852ba21ba446d88f91456260c72e84150af2425a47cc2a711b61bfc2f386e9087e1734286897d221646847a888ad0af21f4c425822b0452042c0cc93510d8628ba46dc13b2ba20a9c37486ff11b6260c4b885cd08263d442bc95af0b3623e246dc13b0bce1ba421f84412342105445687d30456042c28185f7212e231e2bc95af1cf504ee2f395d1054e1ba421f80150882006c50988db0b9a1bfc46384130ef222b442594290276140c2fb86c311bd50a637485e714260a9cae888db0dfe231c2098779115a212c2e6928b2b2210fc00a800d087a110c2bc84ad095e1a5c05295492add284e2f395d1054e1ba421f84410a2a1bfc4f184130ef222ac45688af0ff21f4c40f92d92aca17ec281810b2bae50a450955d78efe0a9aac8d5910a2a146c51555d58bce1dca6c9c24b1b25574650182a6ab63030c0a8523989ae13546c74e71881a5072350c6230c2a177437344ff881610aa153c6230c3a110421f95b109fe140c2f9807b1ce21c143508991082a0a9c2bc86e9212d13fe91c861d0c461c1427f812b2ba6510aad8c61d0c461c143508e71132248e4ad8831f063a4e6aad8c43f088210f481886e509d139c691c95b11ce2147c03d4e71a47218743118705054e1ba435085791ce222f48d085ef115a212cabd807b2b6317cc2eb8ef4aaf7172c2ff4e718d4210fc220843d025640c428184eb0bee17cc079807b0af239c420a90969ce324cc4c388591ce24a0aab9c5032a3f042c924492d932224b49ff8a54905f027c0a9427d84fa20ba525c5190a1a292a964c1fd02a548e6311861d259217cc91c870509fe547c20281530f0a3ddc7be8f10aa3f4b242f982a70b7617dc91c915509fe003400d810702a145563118615080e4474373876f22aa16a291cd2c90be648e2964c61d0c461c1421f84410a0604ac77a85d9247323b403d514f82e6453a916c3f3245928f621f843d2b611a8621f84410bf604e428142a78dd2188c30e870525921a847948feb00f610fc220843d2472179ca8f88ad0fa6212c15385cd0bfe23b4257812b2ae617dc28142a79fd601ec2f3843f0886260c20a8229033215bc51e85cb054d547e7f5807b0886179c3b991a10e6e3f1442c8986a4733fac03d843f088210f42ef84af09d603ccae985f72472264428f88bca47310542e592388d433ca47f5807b1cba187430a843f088628dc4be85e7082a) (q (ReplayFast.packedGroup 6 0x26cc1fa836b06da1d9c110818e9b3f23fc1d889b4929337fc173c2e71bb10d0e1a1894901a23c1c200840707f624fcad783a312852526061813d083e1074a6492e0868703441cf8243048e49bca7d892f068625247d58399127a1cdc86c4949aba256dc0688243048e49bc4978241033206ec4aa85ed12920dac0f69552929303441fa894311871034842822886875744a7d95b701a20e7c121824724de090449f95d3014625241a181ed037607cc4aa85871bc20d246d7434387de24bc1cf813d0486091c1208fab299224f408882d11b3e0d0c46155d3aba253ecadb839f2aa55746aa29082ab9b105c1fc8f06a10704f46fa8539848637a41208dd904863d94149800b00260a5c6998375014a420c6fd81f71bee14e46d4554584860904aa28de8ab77107419555b79326034449b55af91de034447f4327883a0b5c193840307ca0cec19e866301ca03dc01055ab812e097c161559984fe3d12ac8c10915cd561e19394271c6549169228228a2cf0cd48b35585866a0ee41b755838baa034c1be52c18dca4b02abbc40b2a4555d620693111c2155be20683ed1d8142be16f90aeaacb10b47a9cf532af555860cf858505e155260949020aa831084093822ea9c31ba428252af88424abaa21c591088e17442a35413a6a214140cc86e91f8d500e29f816925594fc62e8844709b54fbe39785b2a7bf1634abd53d78bee118c7dd53c98b0a17fa9c9c5e52af54d663978540a66716149415319881e0ec48958ebf0bc54c0e2f48e10a57f1b9495f52fb8836535a17cd1dd05f249ea97cc4630add4bd620789128cc70b5c331519785ae3cb4331c3211e0a198c17e413185ae03940989196a5db218c971cec9237137061f68dc08f7707ac3dd8428a5ab108c3c252d182565472959cecd1d654abe2fa88a1001a08ca935c40d2483504c114522187da4fba90cd0112779262e2e9817b1315485e0cf93d685f321243e742f585ea0be41f252118132023401048259cfa3f12024c0250916012441251cb816e00dc00651a9846a0f641105165a5c647ca8afc5d90bea101c10f90db2446228411980b7001945560b883a325c60832339c6ad0ce618aa8a4c5ef2281451e22880f909d5450620a8ecd1d9249243bc810b0dd24a8a899c1ad036e229288cc03b24b2116c769c64b0edd00360068ed2a1d700349085071801a561a1bfc00d06fd417e00692d4a093003497a5037801a560a817c00d26653d5e0068f56a0570034aa04fd7801a4be2720c00d1c813f2e00693189f5b00349ac4e31801a38c27d1c00d206d3e2600693de9f0700347d14ef5801a4fc2765c00d25653a5e00692ec9cf7003488c4e5d801a4aba43ec00d10f9390e0068fac88df00342374e33801a4bea6cec00d2605366e0069070989f00346274d4f801a44ca366c00d0d992e3e0068e328df3003437c4a55801a488251ec00d24311b2e00686ca946f003490b4a2f801a450232dc00d0cb50c1e0068306945700348244a25801a40ba50cc00d1f1128360068f828c5700343154021801a0082501c48b276927d6839839693c70034aa993c893bb016415d900493a319ac3a349bb8c1e1d1a4dbc1611df60f6410f49678bb603cc4b389ca934f176c81e8fd70465261e20683ed0b9e260e98a821292fb0e8c767497982e6083a4b3c4c112c313bc9358f2a927711ac8fa491d87c60f741b5491984960bb2452c00d01c65582075c00d01d62292480c901164e0e94592490187560ec462b46a182ea2e3a316d259299e1dba12cc62d04b1198e00686490cc5110e0048fca887f340c677813b948a346203dc07b09b213546cd407b9b3a135c74b4015830e451a006ce4300f6163409d8015081e390c03d800d087e110c2e592710e6e06ec48044418772427209dc13b1c862744220957512f9110622089192211110639e8e43027655d4517413b827610fc282810b0d424f74350813b08824f1c00a840f1c8601ec48e89610b0649c2350c43f027624ec282810b08824f1c00686a1002a27444c389a7075e481249dc93b12c3390c2e5807a928f179c8af491d93a2247249dc015081e390c03d89d1001a28f42bc85a324e22464a98891d8e7a261a48cc13b087e5382479c2390c7600b48b248cf87d2452245cc41f03660ee485648b38e7a0bca41dc127241d020e424883a802b00544e88979082a22cc03d85cb002a04ec21f858d24660bc4938810b03321cdc39e80829167003400a8feb0b4a56645064083a3ea2862006c0830b1a003200dc815245d003600a88b90036179c00691a90bfd003600680151172251c45995d28037005400d88b9119e147c51248b9801a22e448c88f30762247428f8966923b38d48e5928a923351a420788631d9244acae9890f0bee2472487c86d11bf207c94048b9801a006c45c95d3121e17dc46f490f881e1cf42e592709167218c76685f70bf624ea21ec3b1003f173c9458f530bc500362e7801b0b1a00341f6928b10ca1f0400f93bd1165007e1f6821301860844220843d1fc256ac48c400d8b1a17f4105801f001a063c00a801b121e233c0b98daf0b5200542e785e70bfe4a64901886313ea26dc90a8eed1d9a25e496c89dc92a7417c432491387d2244a4a6cecd1d923acc9c9915c92770054487897911a62862489c3a30851231e21090ea8c4f122c23a8d388037) (ReplayFast.packedGroup 6 0x22ea458d5cd0f0a1fb446588e913be22ec4d98a21116246d44a788c90e5e350420e88c49a831fb447486250c3e0c2437787051ce528861d8841d118a283e76e91a293bf107c4d947ed8fda283c4ef8ebd0035283e4ef84070bc204f400c9297026b1b7409a47ed9b0a1fb43c24a0587da10342f4842b02824c324efc7ed1b0a277c3c249f9880a35024efc13d001600647d5801b048a090420286dd060927061f69382936b0facaba497f881e4dca4b9c3f11fc123d612382411fbd1fb63be87ed1366107447a49298b3e47fa412c463104923d63f689b3083e26d44b987ed1366102447a83b112fe10b440a8ec912521cdc94a918512dd24a64da89730fda26cc20488f5076225fc312861f0e0a090c4ef8929073125fe09e898d0bde2704aa64929885a20547648ecd033204f4a64944112de1bbc951851712fd23d64948905273a23d24efc7ed13be3f5484289df827a1fb44d9841f2992101c2ec876f0c4a187c382824300364f3437289ed0a2e277a4eac59f1ebd25ce88787ed236a27e45078a0513aa4eb44b94a0f8fda253c74c49f98fda10744d949b58f021df43f689b3083e102409e841d2bb5253e30b8629236a1cd2497c3af253524261d883a51211245620e839c8fdb577c3f68915129e4954372801a922b1fb493087812bbe0914120892f0036101418286e5141e24544fc83b112ab103c441492f8f0224bc48a8a0f127f0ec4adc492f8802002c00e8247048249543b2818f06e51fb69308781027a577c3be893f08021fb48aa851714411fb61218245128623bc940840f102a4aec49789b50fd924fe005801d031a0914120801b080a0c143b2893f01a645546c18d911afe0d2c4f8493f927e48544aa5155848a091c98d937292c70fb48aa4955848a04f4123895512ea1054aed841d07c9255620793730a2e258a49fc943127e29144aa5261abbe1df42ec8f5f027a187c30b82430016004c12085a50d32498496e42038b42080aaf1c5d32bc305ec9f755bb84860914add55df827a577600580191f5703fc7d58100abb727644658a21273a25d2aecc1112a99575e1f685d50421574ea1191a0aba30ebca9053f5883e4fd2adcc5d302e63702adbc5d31b8156661db9598ab5f20547668ec9285921de0948876aa8b25246c794fb85ce361aa63c42910321e5412182410b361eeca638762a4330fb490c542da49250b48d0497fa34225faa55c5891279522e2ca946ca057090c122842120554b7e2f38778a3b7253c48a8fed13f143662c7957a895b12bc16084ac9a631a64163499f933e34c286ac5e10439361620b8d84a10b185c3148734a107187c30b869aa057049c1904fab8dca101409a4de1883636126cfc58f2b7136161fd8f069a6324240bd88ee93ff0274aa949c191d204444f649b5883a52524cfc17302ea24fa49ec5ed033e49aa47fc5290a7d220e1f4931c8fdb258c45b939d1279197e3f691da86930fc4a5542958b9e27fa00dc295003604f41a444a387d6102c1d884248693002c00c89b30cbd0a56251829500d60d2439688ff0036090420f841d26c625cc4cf89d511064b62251c72f06910a5614a88ff2aa50d2647f82950036380c4da841f083a04f41ec83490c2e002c009862900321cd42519553014e061c32fc0ff1b0d128e1218241058611cc09e94c90526189430f824329521a5c25187051bd23684700865f1bf10d2609e94c90016091c120801906d646b407f8d831b1235f46bf8349133d26d67018617048a18a486a49b3848a091c20383e4933f25cc08889d491ff04f4005801900360a541db83bf1b0e03fc00e94da91f717bcaba4343936623fc0b88938852b006c09e834313260a541cf9082852b264c14a8df50016006407f81031326090c00982411a6227049e589b521020e844d943438036361c1a18df5027a002c00c80ff133e0d0c30f8617048a004c3148247048227044cc8dd91b3e23ec6c2841d1b3640ac10b8997069236a247dc00b048a004c00c841f036640ac47d83a3132d36164ca813d1b09367e09e8243048e0e4c7d5841f132a3616a648edb12d1270620b95c8933f0d0c4b5d5451be90a5612182411b06361414a8d888687006c6c3813d0016006407f8407027a14e41a1861f0c2e18a41238995083a366a1a1c01b027a002c12282470032361c07f8343082e0fe41f24343827a002c00c801b1b0e03fc168839f048a091c29c899907d6102c94888151d9a20241a183e5083e4b644b443438482376410b83ff1b520d1c4cb401b933e04f400d822529924b7a00dc01b01a2030c6cf9215003603441a195d101863c544b58df4933f006c06883432ba2030c20e8f29133e522c4e08d9f9e2a24ba4e0c41d0486091478a8943082a27024cfc0d50186090c12295b7133e25a47908415133227069489495102925aeadb895507760edc4a18a45127d006e1a195d11326367c1db83bb136626d41f48de113823ca44b5801b04860914a4a49c1868657444c98d9f077626d41db89b307d226c42058425102a3b348429215148a2702842c9b125b225aa6f0c41f083a25ac4d881112409367e6fa834386860e7c09e8243048e367c937896b1bc20e5420e89b129923b6a6f0c343073e367c30f86290e8e1cdc121824724de25ac0dd8fab21b226c26cfc34311fe0e7c061800b003a091c1208d9f0756))))) (q (q (q (ReplayFast.packedGroup 6 0x405a029c05304fa1d6a4b4c14927950ace15990a28017002c8a3495d8016472a4a4c00b2421250e00591328ce7002c339493780164aba193c00b064d03ae00580ea914b002c452400d80160032490c00b21d5242e0058d3086ff002c1bf490980162882482c00b206d23d60058f7091df002c7eb48d780163902465c00b1f95230600594bc917f002c7d648b7801638c243ec00b1f45217e0058f888fdb002c77a46f980163b2a366c00b1d2d1b2e0058da08c57002c72e455980161562314c00b10f9187e0058e428c2f002c719460980161b3229cc00b171d0d0e00586f8860f002c52a4247801628f2122c00b0d95090e0058a368483002c51741dd8016353a0e9c00b060d04d60058a248233002c42f4021801618aa00dc0210017002c09a85390232002c149861f247e090430b869d08e6420c38b813d1bb2006c6ff8e010952418c6fb418d8e161c3c737413592d6002a08cc00b048609047b2401d84962ca200dc00b048609046ec8de9052e34ca00cc1d303ba34b2009c4131da9002e00589df0035002e00d800b023226ca005c24500360064121801d0482536c00582c3058e1c64aa7400b803a0064a6d91ad02d23c542038d850486002c009824704820edc162836d0d2e1cb405381490486090416287ed117e04d43be8717064a06344ba890b143617bc89a829590c643620c6c18d052a26c44f383eb0762531a14ac2432799063612193cd1209006620385e1026a185c1218629048200648e98735238e500438c9297013a0b1a00dcd85003622dc46088cb031a257409a860911de0ec4214881d1096166ca27418d9196091400d88b71182063447a8908831b0fb421588170f8204d4005801d048224840c68da90686548c520893712920df446b8294926f1b6c3b681191e0d24861db8df491af0fb421488170f820df410685cf02e22482465c245003622dc4a188c11436173c48582430b36179c93892990bfe1cf44f88863142a0edc90a913512e92306005801d0efa04647838401031a267c6d448b7848a187c30b824304820efc16289ff2a0222dc12087ed026a577446094fb11961c646c748b78fda22da465c7ed0482030c06e89490db6475c46b401b826a361400d88bf881e232c20a841312ea40ac4ec4245848a1fb445f424592d209144ef8936848b266c4cc8969205626542058245026a264c168941d102a205c40487c10ba6090409a8dd91326091c1098211129205a41a3876d0eca0dcc4cb49a582e236da4cdcde112d325a46c2899892d325a42f787ed117e09142068243085620547668ec9249250b494a87790216265439b86e90dde26bc3be89a920de172c7df912b0af2165c4d28fc513350916122824107d60fb44c988b1126d51261ff9268a4730b449d04d8ba472362aa1bc0f30bbe17ec09491a8a84f1634919535b81e64d6a47ac00b003a0edc0c788f4a83348e4ac051db82b2009c3d44a41a3b62902a05c3a91f79501e0a182a8a26b3b2476685ef226a08a29dac73d1c094e760cc9406a71316947af5135a26a4a529c1c42129a94d2e1309246a64307640ea8d3aa63717743b750f78e7a44ac2c490f6a61b0b2c01982c4a5e70e2c1c383e49e9b3d343a68e048f53013405887a8a5af0a84a6d52c7ab8a08ca930c33b234d493e31086e6a44f484c85951ff80ce0ad2831c4d5276a1c2c83151fb8ba605ec2a051c7880e471a8cbc361213d46160ac81d1034d428e01990a2a2bf1a1c03b85911aed431620e9227218945667f68f2526654556499922ea28f3eb494650c5883a0b5c190828b080a4314a2d8a2ea18b101420e82d71e8e465a842c3ed1ea941c61d288baa0930fb440a88171d9a1f0475981d30421400e36d940a9ce710747394fe18bbe451a4bec3e912f925e62e989789c5f05ec7174fdf8062493a7d5c9b322bd277625589dc856f0adc801425b8c76096a113c5ef044d1b4e36992c6868b0fcc1a241f1805e07c27c1c41d2a153a661e894189cf70f44a324e73a84e3e0a6d0c5f71cf5364620591fa9b0706249904d41a4a24b5a698c3ff20e1288672e904893db002ca2443cd879a5182237c61f08dd26361e2934a92df0cf4395494f9e021b9407e92f3218a0c0249cc5f7286d24cea0f881491db0b5ca7148bbab4217fa09ac135117523a61a38808826b101409a48c981ea4e2245dc245048e0464a6a48b1880624ca332d5af245d189620e91588c130fac1f689388233107c08c40498c76012208cc8bb1b0a182400e8119133218943c285d91ebe0edc45894db0cc922c630f86170486090404e85a51a6119964a189f100160074a65890a8c4b36144cc88b10c11046645d86090c4a04641cf841d1162265208cc625048637a445d84090c121fb421688151d9223244b7812b0cca36840278118919310b440a8ec91d9a37d431288bb0c1223244f6899524924684085870d02a60b046fe48c9848650b2312c30911761824312861f04861c144768e010dde26344d79205073e22c2462c5d506f922ee12082430526420c7b248b18c3e185ca54955301421a62304c7ed116222dc6c288cb07da23a42078609085620547668ec9129e107c45d92492346042cadd88c48c131fb44748d851196103c45888b707da10ac40a8ec9129e232430488c49193090c12294951191253e312861f0dd21c148d088c99e52) (q (ReplayFast.packedGroup 6 0x10ec21b84390bd61cf442945b9887610e451044e18f021382274c4971236282c28e877d1445138627085a1092e243448d8a0b0af210d421d84390efa288c287851d142223346c585d302e614fc422880f0bde25dc09484e889c317c446844979062125c270840f146a1df45294497905a125c27085b9081e28d451d85f112222342418c49709c216e4418840f146a28ec90a8fac906320b47cb8579092e23647c485d3123616ac2078f97092e10ec21c89850bde45244068815108a22b4418877691b3270c4ab482d89c2164424b882d1f1220cc90a893090670ec48a49454905b3e5c2d084e10b22103c24b843b087223c41f685d3242a23dc2f78fca892f16e441688eb09c2125c89488d8892f46b40b48f150b7220b447584e1081e28d451d86830bb610d421d8437137e236406f8f5f222a15e448b83b12522205440b881b10323b2442388330f2a14fc2a184970ec216bc39780790e6e450c4fd89a113c2242c13f83b703920e6246cc51d11b120b648d88eb09c21a0c38385db086a17cc7cb84c10b8e46b49118161105a16ac29b81fb0c26186c7ae87251ffa1a6473b8e9b0e9a3a72416d091086a10dc732882d1cb524aea81854291d71df447583b1074a24ac8da8a0691d713842c8894b1d7a1df44e791af11d646b40b483eb081e10d47eb84271256205c8da8847140e25463978542929716e43be8a48922315e42dc85a112a1138648d85b914523c1c4a589f7229615e475e89b907d6175c21a8437081e270c51685a112220ec478a91ad085205a440b88470a861cb48e384e109ce424470949f7923617d42f8897b145a38c452289f69e0f246c783857920ae24442d089c314593c1e48d85b91e0d254648b8f8912a1438601d8ede89d313042eb85f31e7e4a8c7dd846b0e0a1844356925508b213a279fc4c10bae17cc946813925463eec3818f3f2b193eb62dc8fad13013c1e7cb8a289a831f040b495d6946b161c783493788063ccc072821f01ee24da468c5d90c0916e646885b90bb23e2a4b2c78b1c292346468896493ef24448da89f691a31df4468891b0b2228d24b2c5b911a2133448d8435087610e43be898f0ba217bc40787bf108a14f439690e112ca4f3c9528a07139e350470a50e1886a174421d8439101e2114a02853e91ef24c47c488f6944317bc40745b98b7228844c2c5790b42443c4e18984a19b1154229800527193f5e03a87ba944316e44688a210efa263a510c91b242a16aa41ac8350a7d16e62f7840f0af210d421d84390b72176c2e8880f102a211429f8169043e0f9c21545b98ba216e42f7843b0872203c5108815108a229c94a88318af210d421d89c31fae168441889569faf10d421d88f1106314f43a685e28b7317bc21d84390b7220c42ea880f102a3972418c8d10efa25922dcc91b0bde103c2bc8435087610dc21c8fd70ba2203c51085b9102a20c442288a712264a544fb853d0a7e1d240e784969faf17442f784390876203c42285db0af210d4a0148d18ba23f5c2f784390876203c40a840d1236143c468941d085626e41f691291295428e02d80a6a1071ae4831c72d238d415e2bc8f8891a3143c28b88d0a06f05fc45b502b82ea1eea7ebc5171236143c4bd951b11a13eb67d685ef12363f5c287894a9faf17541f6840d087610e47e5c80d103a10aa7d6c43b087225442e985ef101a2074ad14fa38bb2275248dc91b1fd5276e1d895829387103c783491b93b615e42cf85a51386103c7838f891235262e397898a9f1310d421d85d302e6564c9f649c393b6103c2cf857913863c1c4c28e9712ad3c1e21d84371e0d3dc639e905722553c1e39e912b0bd6415a77ac80b29213b562de92f8907b20f426d4ecba25e4ef24edc781138625dc4ed89451d2f107c7d549db8bb2174c4e18977087610e479489d513b6285c9d885eb21e937862f784151bc249ea72ec3b10bc5270e2ec89c28fab09dc3428073055916e621d84390b721f541144e439b6e042c720c22b22121f4c39b88ad26d238ce231889d278d38c62f68a5d1bc316243e78f231a9d36de23194129387270c7af4d859b0a28524e1c5790b3e16944e1891b0bda10ec21b873d1b0a15426c5ca11119a46bc4a249c38b3e362c42389c30af217b46a78d859e4622a48dc49c39b0a17442e98a3b12ae1e0450b8ebd138636867388d8fa29220526c5c59f0af2205c4288d8b0b5e353c3c09281142d362e2cf85ef10a215e421d84391a9e20d46c2c579086a10ec29f816902e646b44ab4d4f887610dc0cf85529a6301cc1d381ea971f0fd47c345438a8616c42a34a5587620794870875e84c3098434982cc9483185c11b4a3d8e5a1d8a51bc33522760dcc1db90cc945f0924977465f881e0b441f5865e944b0b5c1ed833b05fe3c1401c801a8647107413f83230cca0f8c1cf8fc891cb0cd44724a21887210ec4054a1b883a470a50ac5b10b5e27fe39e855093e3404410649e78d9e00824efc4070bc253b24ecce071c1a11e4704486980c221a24dbc5d90edd26cea0c8d8a936305fc07549af806e52e40c749a98bea267e45f82329337105c94991c904fe0f8c39b94b50645266607984070bc21b6ca009003227213bc89385c523f212642bb49978bf613042ef861f132b26dc2e34993a66a1e124bac3f925f525ae20392e48eb75644674427d8be6) (ReplayFast.packedGroup 6 0x23742e78a1715be10ac40a88171d9a1f04a20924914032804ad24a17940e2b5454385ef253229c420c91c1077a2aac1d48a1526760cb4a8b4a158f7e4f3a503c5ef082a281c1ff8a1515e2176c8da8a71083a0cd47768fe307ca2aec16782dd0f022b7c94083b107d6205440b92052856491476487f102161ba40cc87770e6e3c2c146828b120a090c46586b906e60924a2b4a15942a281c50b8a2395be288620a8a1d9422507250bc5e11dce416c41ec5cb107928567768aba942320744259468940f281c543483d882a0bc441e9270941716347df4a0781060c2420a88dd13d22b7c1f6842b102a205c76687c1288249249a28a0115e2452457595d701b205643d44a018106476c75a49e9876a3aaa4dfc24906a526261f0933a92bf1f3445392951247510441ec7370332241a24bd00f201110ee04e814e88731cb447242a78af2270a041c2a70bce020c2e7843b087216342924435907a1f12153c083054e10d450e8497124616547c4494b81861ae4814494585ba22fa471c5fb02523fda24bc2a7086a28742078083092e16bc2f785eb13122934a93933111c627a43c284370212290c50085b9874a0df4274c0c32835125e1538435143a020c1f6840f087610e421588150ba6203a21ac2a7010610d421d85d3092e248c0b984e911c6042450093cf0f8621242dc44e981060a9c24b892302e6174c21a843b09d221142dcc5950a7d13a615385b924e6262224bc0830ba60a9c2748989253e125c52644e9854e020c2e984e90f7e4f3c500919113d210ec21c85ef101a22b48d1894489d30a9c2dc898909d24a7c52644b38a624bda21bc40b26e5020e15389bf140e26244af80830b2a15fc4918a4d235a474c21b816902fe28044d5872f1296282a21bc9bf054e020c2c88a310afe29342ca8923140e26244af85791e2a46b48e9816902fe28043978a0b1296263c4dc84690ae61d0c15389bf14021cbc04185911462257c20385e10af210d421b862d09663a444c28734941710d421d85b921a5281e4df82a712be020c2ca857f124629348d681b5030a05fc42f49fb8bbe13042fb93d71fc2171c08f81250a66006a4fbc16921a920d620d85f9106a432a4f9c40301e2088a4f0c09720d6022c00d49cf86861c6a4e4c9332839270e8fc92a8937f16340414917930a1a6a2a9c4070aa647f448b90d4935706e44d549b9811a26ae4c78f149343178426085c70a6614c4203846308d611b429c91fd131e435478e81870c8a1cd24c7c0e701f2006a4c2c63f0c7a471a4c0c46d0add25ee01d8f8e92ef027c0aa4951810a0802495c7770ef21cdc3748e3290a30b44009482d8dd2431a2aec0f32835154e01f9007226e471a041c82d0106179c21a843b235a05a44284083905a154c04142318bf208c2041c2a7149a1574041892307620eac50e90e51401020e2f0855d054e020c4958ee7140124ae15383a50efe2872041c2a714b60a9c04188e3021210d48d68f15244605a40bf85171486039c00d892b0a8621142fb88b7098211b4328898892570a9c3978a0081070a9c2f08435087610e473f89c9235a3c548d781690186290c4a5853f0d7e020a2aec2a70aba287421682a7242a262420385e10bde10ec21c8815101e252c11082a7242a26242ae8a1d082a03cc4718109235a28040b4892a8abb0a9c1fc8951124617848d68f151bf610d421b81fb1c12381c2ab855d1fde44624a8d1ad054e48544c48169054e10d421d89510a7e252c8bd88e3021215f450049518bde0a9c21d8439108a2134766880f0f7a252c0f5917b11c64b6403989e9238226aa495c43511e1245e92c91c691e30fa4397892b085123662fc90cb08363c548d6883592ba08ca118c5e1025208c48d4922301be0c1a0dfc533037e060c827482d854e257c2e582a712be179c4784553905a154c15385cb12bd154e1538553106a236447182a71486245c1538517128b1dfc52d48d98aa646b42f28435087605a44a5853f128a211241ac8d90aa620d44758951235a3c544d8808512ae2604289850d131e25ec09284672b2a12c24abd1ad1e2a037c911903692a346b40bf9223054e24c44c4494b854e172c2e88a42906b154c41a85cb0aa620d42f692850bda251621d8439101d20d62f682a7086a10ec21c8a43235a17440b488349263483c48dc90d0236006a429c4210c2e08ba2a9c8d90bbe3b9c8d6816910a6154a428c5cb10a214fa2a9c2a7086a10dc500872f0aa6125a48bc9c3143924468d68f152446039c81b48d991b20a9c4298922921b048490448f7883e3e42478c43b08721492466c73d119923661538de110a6257c4c488f111b1020e04184da91e3101c475841f29ad23ae20385e12232435401f926508b6191c8e348d98a920a9c21a85a91c29214e2e5882c90a3211c7b5457d82ea25422a9c543108a213c50a44e1908e150a153c781054d125e2bf882c854f125c153890d09c2443c4bb44e1892e105442942a7892e138450b82a7128a174c0b984351236282c2be843b0a7e2114274c43b087217ac40742a789c2125c50b891b141615f421a843b041623641538851108e14fc2e884e91b150a9e2708497142e17ac48d8a0b0afa10ec21b8d4f0aa625dc0cc85f5054d23662ed849702d205d495689f2919b0eac3af485389c2285c48d8a35141520c6341875c905b))) (q (ReplayFast.packedGroup 6 0x125ca2a814317964e1468085e706563264a27c58d24050cae2e786db0bba37848ba8c25082a16349198f51021604443748505198627e416b94c1083a432419553858a2a125a0a1c497289e1b6c20393851222309420a94010bc21bfc8ba864b0a3633ec2c685cb2466042c0a185050aea12646ab538592224e12a2ac49716be179ca2a8c9928b638245e5545b880e1e14a2794010e5a2d7c2cd86db0bc2179c8ba8445235a05a42e5854720264362a2ac5e716be1e1424b86dd28aa2f2c2e7859b253217fc66f886510ce1f043dc817312f24eac061938f18c5515675e944f892e145468054339ed2006aa17c7f107d2102c168947529c9506607b801aa8270fb41f48bc0a8070a347a2425184a2094c8d453f798664eb46674a9ba35a061454d8f14936b329c4da8ccea79b069c9c6c7b300054e1661285e92336330a46ec59511b94da620785cf1d6d4cc66008a05174d4c7e16e88caa5f71cbc0ba9178a5df1c94974c1630a6d4b962e785cd17b14b1e37186d100414b0607d92768c2f1cbc0ba94f48b87108416b840323924abc429861710fa170c11a52af835605fc963528985a21bbc0888012a4230fc410951fd8b4a452a8fdc5c70e5214da8fcd4bf17e1476e1d4801c91db103c21588151d923b3416b840311da0c0c17f8c3301ee4924a169033021647fcaca51cb8d2627849154c59875e31628e4c4032a11470e3fe8856a3531e4442b519ba606451e766913b90c64f7a899c68507521d8a41bc4110222509a3c7c78f106d43d628f9384a1d7415c40a50d3889e45d2863c25d1d85276e61989db17091f563ea8c6e926f176c49b4a239b1e10aa3d4ca231ff9020e04187a891e7020c47950998106517a3c6c0830f19000e04180028f27020c3c94837810620da42bc08310ad21c604188708c1b020c306478781061e1a3c8c0830f211e260418788a0b71a0c3b05057a2923002827d1491876403e28e8c2ca00f495489b8f2e9f9716548fd4fad897213ba7c4d1490f7d3a6e21086df07fa0b5c944909925b603ec74d4f6b8d7223fe26091750b8e111447f4f07888a14f24cbc5f505c61b342d589971dd7119c7dd4eab87fe26a274ec57500513a6e1a193232b0d39d630b9432818313240604e5b8dd250aa719c5e71c1138c628f85151a35281650289869c13166c9014d8b8b5237ea579c41525b2044416891090e6e4fda578c3b515d7507c4314adf8d0a46641d4919a9353176c86d821f006e107c4d480b711412b568d6895d1e292aee3048a249537039481b4a87882e29c61dd95c894b71b948144a23801214da50fd5230d7e037495283d3263e514a46ec17526b1125e46e84971536179c5788a2311ba179c578849715363a5c5438a1f127e2b7a50fc8dd0f02179c57848dd892e2a6c46e8af1143e3a5c5434a1f892e2a6c46e8af10f022b7c1f68a1f15e62bac514c40f1d82450a511d10f14e1287e46e8d8a921f1cb450f48dd91ba243c5118abb14522bca511cad515be288c52d4ad5921e2bcc46e8ad514533af45144ad5892e2a6c564c41b0bf625d44b58234921f125c54d877f15be172c6a98a7120b6243c9454aab876222ea52dc49715365074216840b075e0ec41d28ac9155629c49748ad491bb296c5798a2914b617f43c28e31157613042ee8497153617ec52d8af3150e38241f88ad511ba218c9db8ec91dd6450c5644e31950e0fcc704c5cb150e125c54d8e090bfe354c82d4e0990ca1f046a993bd14e1296e543877f15be296c20783ed092e2a6c431886d1d92207c8ae84291cba52cc39b839f14e239d456a4de18dba17ec78085dd28361304abf8f5d0c9603ec31589091ffa119480c4aeb9e522b22529c6e51345288e40e8a0790964f7a24bc415140e2b24511849715e6468c457881f14a63af4575851315e21e0456f842b07d22b548da928114e1294e5038ac9092e2bcc8d188af103e10545438a5329622b7a529ca071592125c57991a3115a212c2f788dd8f02294a24bca230efa2bc43bf8adf092e54fc57585cd11ba2b546a7c3e91415237651184970dba471c3bf8adf0bde105452d87310e66218c43689091d9a3b2440f94410eee10b40cc8737073e0ebc1cc82871555125e041877f15be1df45788a07159217bc20a88dd150e172c1f689c11eaa10ac40a88171d9a1f04a2092490426056408a8113004e125a511ca071592105455d8d4f15be507440a8ec923462bcc5118d8b8efa2bc2511cabb1446353e5038ac915760b442f784150efe2bcc8d186ef114e22ac7e380130ff20664085831104ee2b2455d84172b9e2b54a72832d073a1f849e64a5b8efa294e9ef8af0949b3c1401c82738c9a53041394a49866a0edc7e44a439d9a3b24516c27f2859285e20a929b254a0e7ca0f87be940f281c50b8a2d15be17bc20a8ad507d210ac40a8ec90ef21ba47669249021651040cc877710361fa440b88010fe2101c2f08737074a47b47858aab04ee0a2c51d8327157528ee12582ab0e924664a178b28945b285c503877f15e628ec3c08a2d15e128ee56a8abb07f247045558a35849628c6a868dd8945b0b5c9608a298a262baa50bc083140e2b54184841511ba2a1c1f88a1715e228a456f842b102a205c76687c1288249248a48aeb0baa575cad2816b02ee1ea2514ca170f022bc250bca0715aa2a1c1f88309082a) (q (ReplayFast.packedGroup 6 0x13042e38529209e303c51492390b5e042c46e8fbb2546306c2328fd90e0a14dc30886cf1d62060c0b184990aea54b2171c2e30be643547b4818311961f563148eea8d0313042f985d9122240f48d69223132a265c0c942af8056050424b8d09055e2f2c3408bcb092e050461293ad198617bc8a087bf0faa4a3c64c47d58dca495407d87010bb245d47808edf279e337c482874b88ca1c0c13e4681a21e2d7c340874b19851a062ec85f516be1a0464c83f30982171c94684210332058c29b859528da1c94394839f07660e5413f8c628e9717642fa8681193203441f981730ba625e42ca87c50f861fd44248f6b22ed1a063729277018605cc2e989790b2a44bc47f42af8056050424b8e97184a342420385d91d7a32641578b5f2712147467d42afa292224c42287ff0fde1f943da84c10be616541578cdf07de15f40ba83ab0e5e11141a88f2f2af20f54061938a855f16549d68cc3276e29246318685076601cc9d582af0ec605a4517460d87a2545a127cf0b051a366a09fcecd07d20e8c76c402b8e96125c09f8d1b081e473c09f8141199e37ac61d874b092e45942169205102a042c7668ec928824a548d081990e6e1ba4785841d051600ac5b981dd13bd00ae8b28deb18764814085842d102a3b2494a87371d9a51040cc91a10dd251cc63b8f0b051a0a2c13b873b0e7220643dc881b0fd20434087840f14a217cc2ec819b00e60ab415486810e9e07ac01585070f2213242638857149a1aa467a83e911d104fe0a08ccf0e96125c8ec901917b204fc3ea8b6a827f0fb4207842b10361fa440b87c1102a3b247668a391e5230cc9249441252a4684085810f021a066439b87390e761ba4375844128e63c2c6768c6f04ee0e9434282ad055604fc127820d213218323eacbd907da103c215881b0fd220547648ecd07623ca44ed85ef248a492494a91a10332042c3ea432b9ce210b45d383af065547662ec91d90a2e2dac8e9938919da34341d294b323f3164439786831be547666f58517186617bc1d892812a9a205440d810b1d9a3b243f4944123424a540cc87d58dd21cdc78594730fa937ae2108faa999f1d2c0a08497199e346c66b840b1bd6473e9b98be09bd745942168e97102a37ac61d5165874a0ec467a91b516e5333e24b874b028240648b28bd907da333c205842b27ee205c3e0910f27da2daa8b2d019092e050474b93f6a033145c24b48798f0e21e274ec3a50b22111c4784a4d880e0cd452488cb0486241497890d491f70044238474b892e342428b8d0084e71fc41e641418f0a1d2c36d85dd0282125c0848cf31a0e40a48ba803b1d3a30e45268bdf11f609cc65683a50ba64592139cf0104e627e247dc4971872042467983e911f63352526c6db0bba40a4061810919e6471ca9f8a4d0e5a32b466a83a529661bfc9028817239e042c4008b290496406274ec74b0f0a050424b81091a0e4cd46f08cd5195a47645ef8eb90b5e3a728ecc5fb0db617748ba84c1238e3d74a67474b8282346424b810919e6341c3a592c317bd28763e0881729651d2e0a08d07092e042467983e90f0a101c2f0874b1872103450e8cad149a335437f85ef239e0e94a599205248a205440b881b0216066476488010fd2457439b91ed1e1631d413b8a3aa39f10341f487ef0fe23b3440b9249084a042c1d09019a3da31d2526ca1d195a10340848cf302220e94a289290943b1784203810919e60fa436e876f0bde55d466a8a4d13f11d2e794840f1a32125c0848cf319aa1d2c656946501aa2dc41d19291102e1fc48ec84d513270e8c2ca817511e11d2e2fd8f1501ee039420f88bf27a63fd20a1c4c11eba1be20a0c1430e96264c0a08497081e2874998414193261d2c3c281410286179c74ec40f0db6177481485fb22ea00ec7d78ff70dd21bec37b8779120a22bca0992bc9327264c3c2814302821d2c74e90190db61c0437f86db238e17748ba864b2052103c2038827143a30042e5858d05e254c40cc810b0a0a41bc9ed84670042263c39191cea033050c3a585e728aa4f7a4c9c14113263a7624b81430e9605043c28987081e172c2f38e9d20323a6c641501982221634a984e9d98023a6e1f59460930f1b6c8e384070bba40a426085fb22ea3d74325862b0c5a3a7480c474b8f0a050436d8143092e10147808ebd130e27e478280390e960a4c8cb936e930f103c75e86db0bba40a46f080c30b96261c4dac3ed1305261e2f38bb528be2e12476cf0113f2193420286db1e0a00e416b8e9b0842427ca6a92870e460d0c369c6d300411d2e20286db1e0a030c6f086ff23f2261c195d4c1172d05060a18785092e0cac20788ed02824b9428a8ca71d6e2f620a0c49728ca26d42e5840f0bce145428d8ca7186634341f5941d1eaa205440b8ecd1d921fc4400822b1d664db40a081990e6e1d4c3a58441222633b400e8c6e936b179c28a89b51865519624b91ad12d640840f68d4a91db1e140a1832b11da125c972840f0bce14545ec83ed28c316347aa48ed892e518424b85c30dba1c0437f91c70a2a146c476871b1a1a0fa4345824319d951862e58a9b0bce14546678c3328bf044488495310ea65532a2dc3eb1ea95156207886d103e4e16a0e842d07622cea21ec59b08790cae0a1832b092d3d4e1d895d88657179c28a8b6b0b363d4c94041438f0a) (ReplayFast.packedGroup 6 0x403246ec51f0a2a34120dfc94d1e2903de2c680f71d7a172c0df921511ba3aec82fc1bb0b964a2c436881f081e3d4437495bd0e6e52cc5498ad32466042c8fa84630a1a43aa75dd28b10da207ca59928114d123762fe87db0e6206fc2e595bd0e6e1784201821f1d76060c1b18369129a07241cc90ad051e0f849638ec2837f03dc0df8a95082a3af456e85cd0b1a48cc1788f5124e2042c0cc86e90e6e47d4231889f8a1a2b6a0dfc5f901ee06fc5678ebd15ba17342f385e10bfa227c2c693df21ea219454d873724fe071c4238a6b1f4214a446e41bf81ee06fc54a84151d7a2b742e685e70bfa1f6c39887330b1a4f7c91982f124e23d44431810b03321cdc3748eed1d922b0c49d890923462b8a0dfc1bf0bfa1f6c398873324fe107c0e3905f215a44841b1805f129a435284dc5bd2135448619a839ca1eb56f41318ac2a16342c400d50eb95b652cc5684e818e8a1d0c74050bb8a6215da82fc3350e8a417a2b7c61f0a66210c2b74a4188422902858ca19207d42ae28d955aa13339f480c50938062435282bc8432031413e16d83048e5714c439550379fa6270a80cc56f0aee15e4807c7372b793e8642185769ed706ec2204a3590da207c8c34991837228d24a6c0e52831227e20182d7083a3d1c3c286dd13f2471c3268734838b1b7478240f7913e25344c880f70b964f4420a85e90bfa1634a9885ff24e23d44178810b10c61cdc374819923ea3f4c0e240f78b9617dc20a85e90bfa03dc2c685ff24e20bc4431873703324a747e985769e1f0b5c20e94db1a9b0ceca6a4991929a227c20a85fd1a9a4f442c685cb24e23d4417892330e6e1ba40cc810b23ea11b423180a7132135362e584151d7a17f42c680f71d6249c47a882f12466218c39b86e90332042c2fb91f51fa64a724a6cd4d113d07162fb85e9253a25342de853308da07126a6d1c9082a172c8d68f1502fe039400d81b908da35342bc92711ea248cc39b86e9021647d26a6c5730e6e4424085935081ef100c2de85331d76087c07b8192913f485444f8d4d0b1a172c945886d103e4a0475e851516313bf680f8fa08fb71f6c8e34eeb8746163c45d4eb18bce14542ff858f16b9227e44f8eb123a63af428a8c189db3168c99e4eb19a9a38c650894b29a9b3af4667c5151845294614586291eed29362368572946b06bc00d49db8a262a7a488c469095d22de2d1801b129246f242fcfb703724e020e2c01b01ca3aea060c1bf27a2217c30f81c5060e2864060489fa392482c1ef920d036a04bc45b9037234d005620180148fdf13f438d47e592e200ac1fd84970f021dfc3f289db195a2f7c068889f1a3e32b40848cf3077a354c3f78f0f18ea1a1412583a91c1a376c8498d88913f125c01587810efe276c68f87e5195a25c45ef80d107e62dc40848cf302e208343df87c51d921fdc3fa889f187224448d08c750e16246244fc4171a3e3ca444f4a2f8e6e3b1a44fccad113e33524edc7e5005625c44ed8496913f227c91c49db8efe276c28f8caf0bce513a4edc77f13b51f9624b802b0f021dfc51790e505ae3c441dd94c50fc928be015877f0f0225c424b8a2f146a354c3f74a3580561e0424b8971145e2f7c5b8810928f233ca517d1f70efe43944ed851f16e625b467a49db8a3e2f821b8c91d22420dc24e8c25d1dfa0c043b292fc92e300ac30e8970932f0cf44e849838c26493a4b8c02b0efe260c01583fb092e1e044b8899718ea32b40848a3519e5265e01587812b1d260e0158ebd092e1e043f24971950e00aa48ac011000a064a488cc3923821fba47fc03d04e923a600b815f21751fbe68f8cd5275a30e23f2d0f51c62347a3ead1d50f3e471a3d4c58d0b2a2dc22acc5fb2156156230bc27f077e530a171cd4d22e90abe19a828d122905061e4933a805705043be82af05c6185c61d840d005605048a48815296633d43d494b117c11ea675e91b52709185e0a082e3055e00ac24b8617195e3a5c9bd8be08c2f17d42ec84c10b8e3c0475e86e524ee3d745f091750186192c3d493890ba625c45b9432b881e3ada171c2e3055e125c01581410c2e1f5419587e5174e36845c247e5881e0fb406890eb08551f56372925501860cae3ea8b850fca452440a832a8fab103c3ea47e5976a4eb45c246179e52125c15782e3028200ac3f2840f098217cc2ec85c70fde185ca0e8815102e1fdc3e0928f11d1185e59d93890c2d1fbe2079281076220543fb87ef243223a62f98bb505a24e84085841f254608dc7ec92e88fdf48645d347e5898217cc2ec85c70a523c0437292770e5a3d748ba80c3088a192c3d48861251a103c3f293890faa2c1a3f2d281102a205c76487c1108e4fb42ca8bb5291214f23eac3ed0ba6260a3d7c5910e971cbc3b142e3855e125c01581410bb23af4340840f05c61ebc9c4874a8f5f4e146c78b1a8e973af430b941d102a452480746178a3a3282171c2af028200ac75e8681092e4a0440a905707d620643dc881710021fc48a483b1081e13342ca87e5201e11cc1718c1b0c2e264c0ba872f06a60cbc85887bb03ca208c03687ae85c71d2c2ec82e306ff1c0448242e385c6039c061874b09823f842f985d90b8e1ae437086cf05da090c01082490a6a1f541bf47e5828200ac1578ebd0d02125c94088150b2a415c1f58817108e45243fb85f30bb2)))) (q (q (ReplayFast.packedGroup 6 0x43fe0039093880e178496b82209e9700bc84949e98bee4412490c5ad138519ce7d3867286ef0b5c490400781ee1dfc07b837713d203dc1bb841905ae001c2c68f4b0bce3c441cf83bb0b9617fc43188670f2a52dc54f8a93233e2a327a5cf2906ef03dc3bf83769d4b1ba499f476b80661daa551c7551d491dae018891d27510dde1bb91f701ed0e064158383070215ca1bbd2cb01ee1dac41583f70bee105c90a948d07060e041bb85770b8a535497f8f4b27ca4aa23b5d2cb000e17f42c68aa31bf616b43b584ab21fd1dae00392cb154617f42c68dfb0b5a3f4c14f8fa527b214142e5810b0bce17fc4318ecd249248543b54aa38b962a8a87fcf652a0e015402b934c95472abc55190ff21971bbcae34fdf8e86530a7edc9850d311dae4ed8a9885ff0bf417f80bb0ed6171a7bbc09b1eb71144258485f8e861d1442f4e3793220d7255dc6ad0cd24972529c2db2609293620b8f46821f043c086879092430a2c49083e4864f3ddc14583268e070a349dd4007800e03dc788841905ae0fdca6a8f471f060dec19d862912b21c0c3f692c7249d248619e828d1575217e1bc8e368fb316ec7ed43df87c6059c50c400781ee1dfc965920b27b603dc42f800700aa118c2fb83f7253e02642d187d91f3a3d6c7db82fd224a43a41e18f0d0ae60f7c7ef876506dd001e905885f00aa4b2c0529215000d217e965920b25c203dc9ed810b25ba02dc490885f053e29342bc84a5242a294c28a851f154a30dc62ac5cb2a71293696e937d219629343208ff89243118c94f85a3000e12d49be899127ed217e96e851f10be31545978ebd01f6166c5cd89210b9e54e45fa52e18bee48549e9520b81ee1dfc07b93db08c64b2c44e85a324164d3402b93cb25c14d36231934ca4170fdc9058d22a7ef12943208f6f9ede4e02905c4631cfa4f5c2fb920aa7b703dc3bf8ae523ab1b948ea53d39056221402f8fb6a7a33e7c8d652cb81ee4b2c1fb9414a7771d141cc53b9a99a0e629d0c3e305b60e5c3a1802092df14c44b7538584ba0dc2905d2610a0a4464905866909614d362fb92610a0a4cb673e85770e8a482a930c463206111a6234828500d146060e09260913b17dc2828503113a131c8c0496f8e8625ba321c2cb0c860b0a97cd50529b54b2e1dd80f6a197432c96e80b7124200ec9be52b98b1e2c2a6abd52f2a5207840ef8d269a5b355c0ec8d2c8b17162c5a2520da26e3caa905d2290e09415e334861b0d9529367ce805d14993ac6a82800703251926181864905f938de97f8020954b147c28a8cd290bf147c28a8c7286bb168c97c40f7a70a415c27980290bee2a943e5835d01ee1b7490585cb1d622b0c209858d21ea3d4439b86e9242a38dc0dd83b90732217c41593bb23e9482e36e84c128363c04abf80fb01d2252476f4eb189e62a941ae92b921552a9607b84f306ba415c75885cb150229acace8173005201ac2f385ff10ca219c3e087b912f207ac06186dd271e0ecc5524eb189e6415c96580f706ba172c28a8cc11d62218c4328ecd0f8248549818b7f162a453c6114eef87fa3bba1aed38506b93e3644086289c6f0ff412e83b7271e4d34958435da0ae3e3427985f70b960ff401486dd265a168c0f981fd03f24ac41ae8e372776426271bc46d1c6d0d76905920d07be0d741b5532d8dba00a42bc85cb0bfa16b4255840f265a3d427c6c4f320ae3e3478087310e6617dc484938b8c5611ac80b52cb9e021ccc39885dd0bee378426080290c56050c9e393b8a573415c3e580f70bee00a423180991292023436e8a1909924b2c2814f8d89e63e342e590570b1a403c36e85f70376426c2b9938b0ae13e362e5858d201e13cc7c690570bee118c7e2889d0b7a14c436e850126e21ccc3154f8d81ee415c1fe8029015a1b7412e938f005e3e32958c3fd257138de0548e37005e4ac29c5c53126e211ac3998908a703118c9c053859dda415a9c1c5b527bd4dbe28f8c36a6a319b42b9533d8c563d9a998cde109e54bc628f851517b94ba62ee8904a58705ec6e052c1978e4f3c66d46438c861a6285dc2d72705417e2cb8adaa0af13cc2fb905709821b7c82f92c108c64f649eb86ff0dee1bec202941b1e021774abf8f9d0c5a046402e90baa58313cc82b86df23ab13049608f011dbe55fa82fc4f31bc2415e07b85cb20ae417c2f3858d0bfe218c432886d1d921f0440f9189081e24aca5985a315a629fc92d95d6a0bf415c07b85cb0b1a179c2ff88650f82462490a905701ee163482f91d4a0af03dc90a85cb09e64b0c23192f10b1a415c2f385ff10c6219476687c125d1415e23185cb0bee103c7a886e9278e3edc7ca85050b8a017482b52f1880a1b7437f89f91e0a141401c8e6aa5874b0c85552e9a5e24ba45bf92d9175d4bc660a92d919654b0e07b858d258547562fe91d4a5d305ec14e52c38a2a146c5e88ce5074a007a42fc5a310bd4af67668ec90d8f492436391a089eb13d484852878e5e29fa8c4ca81279e2b3a242c485250e11e48c452879c3e123c69c44859c26385c2428d36a49f09ac17f51d98b1e2c7a8eac5ad0322163492d8daea16342c4074801aa39f12d4257864108b546f62069186830b100c00d894d030a088a8d3ce7d0aed06fe0dc81af037d45963689141a16e471a42fc46310bd43ae0e481c100353aee18083030562) (q (ReplayFast.packedGroup 6 0x112e22584d78efe07a2225c5cd03d2112c00385e70a26145453a8acd0b36104c2ff8ea510ca2a7c3e088d909ad19467648ecd0bee1944a2092950b8a4e7226bca8b254a2afa225c1e924e6118c28984d70af22274085844b08261054609444b8af2166c22544d78a26179c93984630bee17342ff886310ca219c87a87c1108e1ee458f8c130826098ca2a87370dd24f1c99f8f950b8a3e840cc84d715aa2e2226bc97902e6135c0f2874d27214b8660292a51711454612192f6a093144c28a8a7492a751e4ab841d183a2254a7e5cbdd0a322f42487c593121d11a60478468852f1cbc7e54049852e0122339c5cf20910d967ec867286af0d941ab47d580721f5230bc41d0c2d2b261fe9150802b0f1400a49ab8af64e4a2bec5950af9199e9398ac8835f06bc4d540538cce014a5c7c417171d4b5e2ed9388838b10140e2528b800e1f923efc49d0fbd25a602a8968a4c30b5c86f5245883a566271ac40d2489269e2f889a68d43073435049219992146466941e9924207a41d88e3528d1390620286dd0edd0c1e2cd956483d339040f48307168e2d9458c859728bd390649081e9060e4984207859b1c824b5c11885e725c2146c9458ab8a5c3327c945c5cb28b539069308e410a36166c20785fd0b5a172c21e8bb328aa098c54286e90e6e04a40e389c2a4c32d9428d92e114dd390621e8bd09a932d9428c8b6e860f24840f48307242a3abc6a492611c8203de2e585e715560fac1f48bff01ee3062930ce41087a2e0a6a4d215060e07a44908eaf1a92303461b90998b96406637794549d5f102c2068c0c860f07a44908307163239062e590989a93172c2c693e4860f24840f48307000e2ce4458ca112b350c1e11883070b9e2c12225cb1f0bd239020f4c50d124251946a4844b03d20ec42cd85cd081e3abc1d8859b0b9a17f421e8b810bce51549458aab0dd2219c1f5879511622ff20f4c9211a92103ca3285cd0a2a166c0f480070bce2aac2ff83eb10c643d454741e9a8ca24841d8859b08c6112c2e681e90bd248cc1788aab0bfe042c0cc83e710ce498499f91a70f2a1c5439b93170edd07a6a3289210762166c6a484630b9a17dc21e85e728aa4a2c55586e910ce0fac99f93c723d61ee408f85c5203206640e089f703d2006c5bc806b01da0552225cd4928ca1734289850d1242112c618859b07623abe2f49460889724842898d491d5e51942e6859b27ca179c9458aab10ce21b41f583e90f721e5440f83ad08953abe205840d18253526a3285cd0a2a14344908eaf25c2001c55b8d49081e179c1d883eb11753abea32892128ea103c00384630b9a14542fb89210bce515455586e907ce0fac1f4933f1d5e569c55954758b9a0c1aa32c5cd0a1a5194a3a8b45162e16349fb54799d9224aaa3ac9210a2a1734a32947521322982a3ac921213216342f3840f08c617dc7a885ff2b7a1ba44368737267e4f1c8f58f95103e17147d09187266e566c0e08b13161a2c3c12083b713a1426620792ea860f118c20785f702524cfc28190990dd213241838f51012a15e4257803b029d51962e685151242179c20792e1000e3a6c53254619c6a17fa9edc3eb15553c9679290d89557166c55553058b9e0fb445d42a78bd2229c3e68865252a4684a2092490bfe1cdc374819902160a9a87ac4152609248687a892119822d7461193db19f21664a2fc5cb27ef104c2fe82631ea248cc9fb82f0a34f17dc8d353dba8be43d44908b5d0b36172c9ed545f924243d45ae8c231792173c9d349218b9a143487a8921184232fc20a8b5b0bfa166ca2a923305e2098c9fbc6e90216066439b93ba9243173487a93f70b36248487a85cd27ee4f6e9ed84151d494f6e23185f71812104c13194550e6e1ba499f93c70b8a2b542bb49218b9a143487a892127b54e9e20a859b1d494c1623185f71d9a3b2411582290216066499f8e7d0dd24e9c2bb49218bfa4c146108cbf16b610442cd945524e248cc17886e90e6e042c0cc8920a60b179c9fb859b260a104c20a8c08a60b118c2fb85ff1ea249c4431886510ce1ba439b8ecd0f821ee499f932f02161714115857716fe4c140cc8173238a00a29fbcb43162a104c975c58d1d4b48cc7a8810b1d4943d687a85e716ba166c970800715ba325c9018bc912d649fa87ac50d0a2a4fdc2e685f925c22b0c56d84130b36118ca2a90f50dd21cdc0e392eaa8ab166c7a853f7a5c229aa9edd3db27ee179ca2a8cc118463414a0c91a2a8ab4f6c9fb850d0a26173467f8c29198e10442cd93e4a7ef23749fb8cc11a0a51462f389c5283322b4a0ac84b21b14fde28992e115c54f9617892330332042c9a653db96ba144c5b153d387d250aa07bc5fd01ee397607887db0dba4f4a52ac5cf0b9a2eca487c4470af922c636e87db121e1c6a225c5fd180a2fd460f80f70b36397412e8b8911621f6c19a83b707c22474396816914a91126225844923514f4eae090d4a7971c548e3402d87de0eac39781750afa1d7c3b1835303d646640168449088e195c3d249f7833207040f280eb13ed4eee4e1933f0b594ea60ac8082a60b2dfc8818c14a5c304a493f52d7a23a03da965c3eb1ed9497640f8f6ca49f05440aa81250155482e1208302a33f47ac48544cb95de1bbc56342e189960b82851cf4b2145449646590d4a20b09d401e803921a9) (ReplayFast.packedGroup 6 0x2e0c99f85e902165532195c37f1f9607640f481d11e52173c0038a9906562ffa0eccae51f96001c1bf81e915ba325c5e485cf23e61f044328f2911b6308a0e8c3ed0b9e17a420681d90bfe22ec0e882f0a2df0fac1f68ba49f972b942fe8fcb0f09236e2f488da9f973f2c8b750339d923b34a16941f28de478a7e5c1e91a9307144fc86dd01da2bc609586ff0a0a40cc8ff832495cb2b941bf877f16de2bc428f8a6e95e32b943bf81e911f2172c1bf8b19247e3522572c1e91e522bc43bf837f15ca339661b851f15312b963bf8af127ca2b92578c5e70b3655ec0f4841915e246b40b4859b2b920e7c9fb4af18bce0dfc975877f0b36179c1bf81e9274e14647e585cf19ca2bc42ff4fcb86fe3f2c9f2c5cb247d33962f3837f0b9e4a6491f8ce4a74f166c2f38bdd0b9e4a642ff8af119e14bae87293e4a47f105497550ff8a52203a82ac3eb07d22aca38ac71512090dfe0f48f2906fd266e1dd899a93b7179c2078aaa86ff0dfc4ed905521fd45460508154a0ab276c1bf81e92912415287fc51514c141562898b1ea06f54dc91f4069811201a27e1c08902a53e1e57d8e7116013ce63c49054945b28b494b4d899102536a150c4070bc24a5c16e8f1505422b54a6d49db8bd217342fe867310c64e722ccc3c900e63ce469a8fc31b110dfe1bf8599296a52e22ccc5150b310b2613f82c88b3340dc1bf859913b528b605d92a886ff2bac2cc80070b9a0dfc3bf8515152a179c547840f27b50dfe2cc837f14592b5620e8f8686ff218c7668ec9252a1cdc8d086e9288206642f0800712d607a42fe90ff15aa24ec1bf4ad595aa426e7e98650945b28b4575c5e7274d28b62cc800710ca1f04516877f295128b60f4877f10c63b248d086e9252a1cdc7669441033249240858f0b051a10742fe8aeb296e28b416f82430966091c9b885bd0b76426c2bb85ad093e1c6a4fbc4070bc2107419a8a371fc627dc48282470a621d0c8a849f7866a107437e8745064a44841ca8123073e27da51eca3d238d403613f900d21bd530e06d8082946f101c20e833507ca0b747f185e1051a0a2c4828243224a232c36a8a36a56719cc431503790c617f4339cec9252a1cdc8d086e91d9a51040cc9249021640dc328422381e207120efcec9252a1cdc8d086e91d9a51040cc9249021650b420e941f051609fca5b921d07920f74465918101d6088c2de85bb213615dc2d684a1029d07661f681df0ce648bc3df81d92565077e75a83ed0ce6077c91754b98bce52e2a54d563076252a2a5cc5cd297152d62f485cd11b516662cc85fd296a1e12a5ec2d70c4952e628991d90bfd45be0f4812b0bee45bc8e6c15102a613248e654b5a91207a2a54c59b0bce17342ff886510da1f0440f9563081e10a400f949187d62de2a44c12b0dfe054c0a88ea523da47aca3cc02f015551be7648ecd083a52dca209295285a0b7c0cc8737062a0a3412184b3048e24142de85bb213616b4ab38576945b218c7648ecd145a0f22a2ac12b28dd3ef64808f39874e3ef22ccc5991e7251540f4911d083257241cf8a8721ca488c8d681691f3e24540958fe70156118c99f91a70dd21cdc2898c1f180a2fd4aea83ef04961cbc453880106a551960f5806b02a551560f484190b3257241cf859b235a05a42f485cd03d217fc9fbc8670f7207ac970c06b1fcd3ce60f484190b32572409586ff206a4cfc0a98325056e4142752c12b267d16660f48f390b323a942898b889d4b179c20c85cd28b60fec2cd85ff10c621944338ec90f821e5495292e11d4a0ed49fb827f248a1cdc3b986e911794fde19a859b17ca0ecc342952b0ec61cdc39690ad06de511c0e0818e8b33515479c81e9083216649fb886310ca219c3dc87951d924a5439b8ecd288206740cc8847100204f4483859b0a265192a3ac50f1779519616b8bab005a2f12a2acf3928aa07a2a2fc9ed0035516e09590c4a8ab10642e693f710c621947668ec9296e1f04a20929505ae440c95281990e6e241c2898c92a7ef17a49d3c5cd273b16342ff4ea5a2064a945fc45998bd2173420a94b710c6144c2ff85991d493ce60f48f3908324dbe09586ff243a4c5e0a88153239b00bc0834f3988320b5c8e64953a0461b9a490d1ad07f2105c5c78f3929b52366289851515991f1e95280dd27f5135e3e391f28997143428a8ab68897092c17441e9889624840f48ac709ae2a920f4c5cb0896248400384cb14de07a42c68b390826236458288750cce2c6246cc5e723e6480c3df857912a5132e98b84d71242112c0f4859b08263d44265887511b24dba98bc44b1242001c26b859b0826179c2ff8f5110ca132c37787c1195647cc5ee4c0d838e241a490c5cb089607a49399317181a135c5a393a712414c5e2e5841303d249cc26b844b262e30dc80c8b18a62f135c225939d16de27144568d490fa6212c98b53e598324a645c1539d8b364fda98bc5e9082208ac11485ff0216066498b4ea597ae4ae4752487990f21a229c9c0d52ad94e462318650a62f15e4a1852d38db24b4a905c82b0ca13e561cb839907c60cec19e8287050a1824905444b83d21dfc2254ad58bee194494e846b0a62091a44ec5fd0b1e4a82225c58d0895162e2cd858a8897112c572844b0b9a07a4939850d0a2633349fb8c3084d70904963830306020b6c50c826b0041))) (q (q (ReplayFast.packedGroup 6 0x2c8c457881f08564cdc1f68af89647102c8958fa32a362c6a450c30f141e17bc51483ed075e2be23e8c4d90e210c3e57e8b2307da54847d18b488383206c3cb86ef0e21040603b8101169a2d8c5b78405114244a453a81c1060b26a458f41c18816101496c85ef02221f44aba9109240a1fe41e783e90e6e1cf41cf830f16b22dcc13b825d20763d141cc9363038207243b2894d060922865b18b4d0816101458585d507da10dc53a8f37163e17d489e84292966107c1cf8b59114208cc4e8895d270944f640b87c12b4a030c7f4c12902a13cde1f6840b0856205440b8ecd0f8249248f395a4820301dc2028101168e3cdc8948f4194de4eb44d48b189e6f2d742058b0507da10ac40a8ec923464e54234cb19242a2daa080c077080a04045a18469225229ac9d68e3d93522c52234c10129522c042ea8469162a38f4787c51714d538f60508e3c88d32d0c20293ad234629ac45388ad01421f043e992490216053c061820f242205a49d18b4e82031014080912908d2350628b89a914c111a608091290a2e17bc207840514ce1bbc8d18a0f14523f1c45388ab073e0e941e78199108e1fe453483110026097419a827702160db41b583930e5a1d942e8816903060f8477983050056253423494b8961b167c9be4101a9520404a5189038a2e297c1f68a290bd63e8c0154101a9521014050840f020238f457b8903074a0fb41cf842b1626205c6a09384920752a40508101081e2bdc7f488c4820304f4481839f020217bc20786ef234628a445583cf07da0fa43fc831115fe29b613b913c920708942078a0f15fa17546e085e3118a205406c8ecd120504069f28101066a44f416d911f0c930a1c1214101873e4f9419a937480ef1924080807714ea2cbc5b18405081e2dbc16b9337075e4dcc40a94c716163b34764893722562c7c5b99441252a066439b892911d61a7c5b4808f888e1a1c73b4077820219240478b5d1656103c99b8685102a3b248958b6b29de2c645ae840f14de2cac99b88151d9244ac5b5865108c61a7c5b280ad00ee34f2047c08f14b33bb4787425f881e298453183af266e1a1440a8ecd1d9251048959295033200ac39b89290d3e29b447584471ced0406324810116de2d8c53a8405081e0b5c52c9583161624dc12f4a59874a2b545ac410194b224dc08094c1163104063248a59126e040252cc08f16ba2c1420783ed08562054764912b16d65304a778b188c9344a487694bd0c922d8c5858b1f165e0ebc17fc2ff0bc51926a5e90ed2252023c5ae8b1916564cdc17fcf371029097ea608b1e811f52a42ec945b1f461f9404793e904be1a6c33593b484bf3ca4a2d81018a2e5304530408f85ae10140478f29161a1a1428b8a6b298e2962047c2d7080a17642f98f5f0c920404047825f08ca4b1c20e8f4684bf12c404d82bd04bd023e04784a104fe0b2a047c4b1011e026c12f82fb1ed2353400d425f85ae10147a094a51cd639f417f4101a99210143b792471e0a097412f8735020202ec7ae54cb86b2051a9f4c4050dc618fc3b74649880a4fa488c8648961b2c345318af9164e10549b954a9a996143ca54951b16b62c0c58b8b4507da17bc51454cba8b652e2a64c4050dc64d2aa63cad5079152e6287851714d9353616b841d1a9952a6a548b44a96b2c040bd8b4e96472d0c1d78b22a817502c48054a994da2d6c21b8b02a9472d0c20794a2a7cb4f945a154a39686299c9b98afca7531064a5b48fd91fa04f418490ed27522c3aa44d48901aa034c57d548994be037453253e5874a2d02481cb1112064ea6a2093a924911e769f291028b6316c43ce546f954a2b1a73dc7371cf550b652e955124f5504620d8558a81b173c46d4a3d8cfa1c6451e46c9a23a27dc36453f7a7ee1efa8cec03723394fde4278ef0a7cb05c4a0853d18dfe39ca099c41f08060b5c0994a1b8dd2286a9e4c5e527914e9e1db93d4a7470edc9c252f182e605d45e052eb8e5e539a92fc2dd15a9289619a83b704ba0daca06911e928b251495d43cd879a539236ccab5254a2a02304cf9f2946064a099c1331e8e1b643048343274504ce16b841f08063c14072837707ca0c840998a24a47f107c2acc5e1244615648d651e3a4be34c412d5141879644aa4fbc12713ed3f2e1c293b49f873c5491186c901be22fcaa049f7883e08d411785bb121a06f40758ee5029600c410e4715a4464f4237ecfe3064a1bf438a46c99e2a037c8d684070bc2107c48680eb121623a4364914091bb04947e148db882a5582150c0f703d317f4ac741d98e7a098a07bc5cb06fe2b9407b8b5d03b2001c59c83eb14de103c21588151d92179c7aa85790a3624ac5b241d981ee0dfc0f48ae516ba04aca7790c51632288459c40f783d203dc00382a103b10a561f583e9191903de0f488f901ed077e339881481ef2b942fe878503d20a540ec8ae506fe17f420788db07d60ec4acf881503be03da46dc1e903b2447414a8ae506fe17f45ff859b03be1ed440a89f725ea32322ccc1df10290cae0619124852b0a541bf8ae50656237456e432b95ca0a541bf8add065607640f486ff0bc225ac2038f1523da4a5c0618c6105ba2b542cc429583d223e4572837f184607a42f48ae503b217f40ef8294865707642a4911d251507660ec8fcb06fe0cac54281e9076256a49788f290dfe) (ReplayFast.packedGroup 6 0x240e92e88ae91fb21a428348a195f20e8457f486f8bde43fc94e47c7822611a23d3c3af0f4d1eae20793148f4f175420788c501b2032c376c5e31b822054312cecd1d9211a69d884688b330f7416e92968a970ffc956818301d60882034c52b1de9004e034877d00250cae9e783a12021088e207929a80d301a43bf801280d3088c5b0801316da01a4539810916ae0cac52294ef16e10cae111801316da01a45b08013163a1bfc19589f9038a00e46a68e7286571034539810916ae0e945b68b3d2536424c584422396c22db4009806914e604245ab83e91696102c1d28425102a3b3496c8b1d1d924ec49a14069865601a45b08223038a2c2406183050f7e3b342a58b1d024e43122a5d51f21890cae5b08b3d00d20cac093840f0d9249fc5848b71254a4d3c89544d190de4572195cb1d167a01a41958b09254a1efc764903323722dc2195cb61167a0fac1958b57149228dc362866486572d8452294b30b322dc2034c0691696107c0949215045e2dc40cc82998e7a17ac12fd3b110aa45b208bcb61148a4d0a034cb4b163a01a459e86dd16c2102c08b8b0904a70fb46ff842b09b2205c3e08304849b175420583a5148a52cc4628dc1102a03640658ecd08d1045e2f089f301e2471c0b483010e5a09241b48b5707d20e94a5980779dee0d4a034cb4b16c2566c40a8ec90ce64ec45b8401380d2004c5398b6d0a2e2dd2009c07724e601a403b83fb16da2dd458e80131612045c59e824d08323c4416b837b273509365ba8b4b2346229c45588ad0f2e1f4c924810b16ea2d2c12690e516ad09363e086ef0baa484406184d90a1e1c445b38685029e028459641178d7e0fcc91692a50f8e2d2c3df82cf2751004e0348b1d00d22dd403b8f1501be030c5b6911d167a1afc2f08013169610640958dff2aba1b9c4c28dfd0d0a2a1c5964013882a17bc35f82d123461bbca3e801311563f1c1f7850f02161fe40cc8b5716ce0c4448582770112494a080c57f290101de3c280698f0201dc0348b63081e2cfc5b781012a462c2a080c069167e2dbc0808b4d16c6103cacd88151d9244ac5b98817108e17648d68f151ebe3e8c0b480c30af22da46c885d1088e1ae48318546820301a45b18deb163e04047668ec9288249248d092950332042c3748737083a51cc785828b13be17648d68f152446037c48583c90c1104062078b3f102a5072034c06902022cd45a18b5d245a2c042038e3d16ba48b45808f1501861bbc20986bf05a217642f791a3114e22a44558f5f0a1e1fc479187f90f2e09342bc82ed06221c445af82991fba1cf4879410180d204045a3840b1672566c40a87f71d9244ac8d1923916d61fec58c410180d2045c598825308162bec1f6842b102a3b2489591a316764854080425380d2045c2038b3104a629949d689a9161d094e5988f1501be176474b8b0f0dde283c7e383af074a06645908b330a1e242c59b8087050a0494929411780d2045c1f586bf143e2bf46c88a29291217bca8d8100822f01a41f586bf1e2a030c6c8840f08562054764912b0a1e2d247d18b4480d3045c5ae8f0f022e43b458a8b5d166a01a45808b3507e61afc3e383d3254a1efc76485ef0ef246e428786e916be3a945ad4069a1da2c5420a8f1501be030c5ae86bf0bb204ac1268b5f2256229c45687f10fa6143ca208b5b0332094c5a7890b08ce0a2c034425387de24641778b27059e1892126cb5d1f46143c5ad41178bb2097c2038deb022e2ce458c840f1ce2205440b881b10323b3476487f110021fa43ca9441249244ac8d092950332042c5b586e90e6e24a43288b6508da3c2ca3986830b2209dc59583af14760aac3b18b5304921cb456a8335263e0dca08bc1171bd6093428b8a60849b093428b8a64849b103c35f941d102a205c7668ec90fe2510492491a1252a066408586e90e6e10747859473051652dca0f921d059e0f241959452822f37ac2038f15081e045c587941d102a3b24895850f16363e8c58b4117881e045ca0e94b3266e2ccc5248b20822f103c061813d0612205440b8ecd1d921fc4a2092492256468494a804d0dd21bac376873909a21afca2982ed047a0b3c16981170f4e1eac43887b3049a094c0d3815701d64a9c56a8b2489a32cec752850f166d097e12f8b39160a1344082936b14dd134612f840f22de10ac40a8ec90be643b40958b1923421ba48e6850684bf097c082825f2912361a182c5d52b49097e8768101081a097c40a88171d9a3b243e0912b09a20fb418244d18bde2c1c87a850f16050c162ea92a52bae084c01388fc84bf1034a588f8682032bdc50f8b0e80ef01dc080825f165e2d8c5a68b6f080a4cdc40a8ecd09a22c2c8948a7525b20c12268cb4d16c62cbc99b88151d92102c8958b73102e1f0476683af124e2314aeb80d9019611a490a8b1e88d351049248159022a4f3212fc10100ee097c5a18b270dde1a14187ce011f4a37f212fc30f2252040403b840504be3d045a3425fa25210142348d41044a283c9d6839f04bd11a6894851714cd0c3e0808077080a0c3c5ae8b01295217542348b152a363c3a234cb270d0a2d0c37785d9234617bc7e388a7115222ac3ca87970e223e8c35c84d116be1dbc405873d0e5a152c3ae430f820201dc1878b2b168e2c141d783ed141e5484234430fa9520c3c45089030816)) (q (ReplayFast.packedGroup 6 0x32e1f684050dba004c13581bb0f56575c182816902f2030c065830307c60f8416d834f07725614a9a83970cf2090a1a7c3e107c606ec2ea89fd0dda1e9c1cf8c5b072602741308287274109ae20683ed080a1b742f787ab2bae0c140b480c306060f8c16d84d304d60ee4ac294090e62090c315871b209619bc81d426b94a22c92113c013223a089c5e1423f921a0cd41dc841f275e09ac143926e844f447436e83350772360c20286dd044e1ccc398845b121218ac38d868d0d164ddc1a78bd4844f447c1b693772182393c26a8e5482fb004c3c2804502fa089c11f83a50f3648541f486dd18223db440b87c1100205ec39790ef21fa0d4a3cdc3e92a4a0aa23c4c73d21f24ec235ec60705220e72154cbf32ba230e211fc01302fa0d0404e83bf047e0e942ea8013055206ec009820703fe168c3c58c2f069f111c72742a9881e0aa211fc4051dc208fc2dd8e408553578461c423f883e48540d983bf1f2a484c30342278baa0fa420286dd044a10342f783a5118a2d146e08e350186032c06c881502d60c0c76682cf24922024026823f0f121ec452281a682fb44745db8227170e48540be4227a23a2edc1d283e9223a1b741138b992ba23db45ef8815103206ec764879523421ba477a871b17aa19f43d74227a23a17bc1d283e9080a1b7404e83bf02fa06ec10381ff0af2168c0b48bd5088e1cbc17985430e6e21347ca879b137e49f20bed11d17be1cf49d888a90f2a446a047c3eb2a4230e2022c0130f0a023c49493551076103c022817d044e324460183b9149203341d78c4a844f103c94d839f083a20ec1d78a17183a2fcc2008335013a09fc835924524564a4c4c695350d1a06dc00d874705ba3d1a0bec04510760c2409e817d138e300c1d2901082fb01141d28222808b20ec4949355081e2e1c2f78045178605f45ef873d237214ac2bf88a91e46154409586ff20d905f61dc833503763dac94987371732255c94a40cd926610a2022c83b12522e1c4ad8ba926aa103c20e8341074a29145ef81bb11fe2e645918815102e206c7668ec90fe220043f492950e6e1cec39c824b0e5e4664594834f02fa05bc06683d5065a0bac1ce86c10d7a09dc438885705521ec43c88ff3008a089a47fc09d077e09fc91581ff05861a4c47f40db81b646a2494c5e1080e087c78a89b1010a45ca047c08f1251255e75f8b229253321400987d51976100419a83b923a62edc11183af068e314a3eac40f190a0e943ea929b176d1f561a08c8507d61784203821f1e2a05a43ea89b10e5e16dc6298b231dee4662126c815102e20243e087f1065a24a2047c013011e0934abb8c9108020cd44ab89c707da17543d387ab1896084c04e898d0186053c0858125023e442400d873d0f9632b21a3d1d72a3a047cab4424d868e09344abd525180509364e3824c92630fb43e0942f04290d1e20583a52535023e009808f12ae0d1c84985e123a6101c911821f126230724abcba912ae300a498c17f12610d1e1a39093aa4a2e1a1a3c2d107d20d0420585e1080e488c10f8f1502fe030c3ea89b1126216dc5f9824b21260ba2047c0130f0a0d1c0478ba923a63242047c0130a8e023c5e14f3d823e391a047c3b90bde0fac205912f17be06ec87f8b9926ee2c8c40a8ec90ef24a54374873723d63bd41cc8bd51e7a48c404750ff83760ee404e90fea25f57449d8873d173222a404e8f2322da066487fc1ff23ae5474493811f11dd151e2f091d3080e087c78a87d5136216dc2a350938fe2205c591454798b617bc1f5840b1e160ebca90881519e63b2487f434786820fa41a38ba90bde1784203821f1e2a1f544d885b718960e842058f6d102a548476490ff19590d1e84985ef05a20fa420583a52596548440a881710322f7c76488090fe2211c3ca81bb0ef21ba477a8bd50b22174422387af0e5e151c33e83472ad60baa849c3410bc2101c10f8f150faa26c42db9093074a102c96588151d9217bc87fc7790dd247aa849cf1501863c3e16883e9074a4b2c40b87f105d2092c84941b187723c3a0a5c1b1025203b4048814a8cb704940a5421b81e2100c10d817f2392196c0a58d4112a3049400d419581da09040ca8950a1db0b5c78282fd289a052a862c12b105d06c693a954907c206ac0d8887d048244fa849d52118e910ee061843a936b17544da506387da103c2f188172b664042195c3ed065540462f783ed0baa103c2f1837d1c6a370440a80d902b23b34041822a93130f8c4c4426b877e101412e8335223e0dac398818104d53f762d382069f0f341c7a2d0ef225e38ba7a0d2131e913cde1cf87609dff09fc8359261077e3bfa788c08500353c3e19a943a9e172c8c62d4eff82460474ad5801a9deb168c9c04ea5874a4a42739c3a51ed9391e0c08189003538f61df94709a830b6489f4b6d982232ec5b5c3a5279e3bfc32a47d18d0a1f425b2c5a328612d1e64d80dd17992d1691784290816304259cc52b0afe262a595c3af18b52c9e11e823f10112c969e78cf28fd71fac0014b23875e109a451cfd90a6d040689588a302012c668dc873d0b0e22a43ca8830960b0edc1b649f393e645da528c5d100d128ee2e893ee9207468c1f483a5120527ce92192ca93bf3c5435c80c328a524a67238214924f04948f0491985ae1064a6a8f15244646b40af8a511299) (ReplayFast.packedGroup 6 0x1f5490781b31dc2485409d86db22721f6406181491f661fcc78788f28fe70efc77182cd094a169a09dc13b0fe6340a09dc04502751f562a3802d20b6104c3ea85dd1252309c5e6872f0ba605ec2d98d072836030c87787bf1d92468437491eb0982252e2fb893191022292494c929170e05ec39785d3074a4b2c40b88011262466406191d717e524a62ee82d107de10ac40a88171d9a3b2440487f12b6649248d08331065e045408986f30de209444a547d586120fbc0e687d5037624a46818c27179a1cbc878817b0f7e1f0c764884923421ba477a944319f924a60228bdb0f564f3a479cf8717991f563ea817d0fe72f345a38f868fab2f6c364cb391a31151e016840720f2416c7e1879b005a24a43648ce1183a151c65d46c9839a46bc82d8f15235a26c42db86c9125202140618169080e0fbc08b82d104960ea417487f310060d4c39691c71c721c6441f837b1a891b26632804518e1045e66287d519a100b682d877f005a27ec364802d822e23cc016840f19220fa459e83a3079246a406688f9180523ce4fb8117005a26945ab8bc311e64c64093927f19e5269601683c90d8a27dc08b8d9511e6049c93f911b149e4d2487189a4a2372e6498c8c7491e70f2436283eb081e03344794d9587921b1482d8013165a1b6c5278d95227927de1f58117005a27dc3cd86c50792103c066912e822f045c88d89fb979a326c670802d18ca2d841d383c913f5446e08b86c9993633840168c6516c21e6c1e49306822f1b2401686c5022d23ce5f98b8713f63072364c02d07921b1482d879b0d92446c59e88f31805446e89783eb081e2d1488d8814a25f2fcc5278c1ca2373b24766913524924684415810b29c11e7620a879c93e309fc278479d9d9a3b24a4d44f1881e4d543328c03170e4a6c61a402da0b65154a3f802d022d083620f890d045e446c0a8413f979a2d1c2ea8214822f416c08b8c9b19c22d846628bcd07de05c409f9215184e0b9c952820d09d2340a173c5ef0f7e1f0c76690f50f72492467e810b0b3a519209fcce1179a05c42098d072a2a309c20f879c822f045ca8d840f26aa04fc1738cbb18222edca598171102a27c4766912e85cf103c8368c91183a2f0c965929b102a17dc95e8cee827f46a4207935520b604fc94d843f0db637fc27880c3227a0b9a8d4cc91148a32b208bc013167a2d5c5a581172596291458e881516e2225e7668ec90bee1b1a016d47f20b61b24016479d99c22f3468385eb0e7a162426c81990b6304a411744d982e207942d8879c822f045c5ab402da0b6136464d8cc5184e17bc2098b6119c205d42ca95152482341c0ce8ce116c21654383813d0ce61ed43ff8845112615f401684452006340a26cc29320b61c1c09e840f23522c746088c03183a0fac96588190f721e5439781750b2a264c3a588970f760794012862f091e1cec26c51a9a2ee23ce4798cbb148a52cc8bec1df19a923ce3cd93ff11e632446568e3b83be52ca479d3ff0bde103c1f592cb240a50ac71a8815022a044c37986f103363b2494a87390ce616a467987a91c7623cc4c95177a0b61574009513d9f6613b282dd2d520b6342c872913ca2e71cbc3c4513da0b633dc89e8c7907524c9496a8d0b22e645dc1de8ddaa2ef31e467b8cb10f363c645f15173a27a416c96a8d0b16ea0fec9928cf7146237645f190e3292544f682d92d5220a342a3a5c5950e953b8e04e8ee2a0b7416c9398784a2630ecc87bc68521ed16c62d887b4a23706f4452510d833205a4a1e81fe9e331cbc0bd93cf1e32466282dd05b28521e1282dd05b1806443496a90e51935443659e911b221944be8f39248a2374b5464d91c118961a1459e93ff195a2cf464883ab0b2a1cbc3b18673112544366488c850dde4ffc1d591a31f8e32b445488ad03321e543e9924902164d3465186830f5d44161fd91529cf73b243fb88091cf61dd287ec7bf1249424e0cc88ab2b9e1fe4a31505b8f0a439482d909321fa2f0c87fc191226143f6836909396ae2c240c8817b1b5141b60c881751b51416e3c283fb150e45ec82d8a31049633bc35f86851bfe40dc6fe505b98b631c439786bf2023380c3b28dfea01b4ffc66a4ff392c2388a7b6c27f0cc93da688688aa8017049c93f85fb251a130428381c3037a3eec4528f611ed23cac228800a93f705c412589fb1b553be61258bf29def2e1c7678bde92c730d4a168d1889e3258c60e8ecf19e504fe09f8b8684df3ecc13784f09297515c4a582e896db13045b64ebf8b0e416a727c40f1655365612583a129ed2db644089e58bee421c7dd836508da2792595d49f28392ca639884b293fb4f3c2e989fd06fa084406b8b2582da4f3250bd0dd1b7927ee8718dda93e70e9459549e5914a40a24f1c3b12955258607984c113f625824e3c3e5062e0e724adc6e125d1255e2c0946c92670e8c77c8912827f10345e1813f17bd21c61f589f290af48645d447b18762283a09fc13f24f51e9e20e900c8f37101c2f0917d22091bb62ea834889b3011c3d242a987da1b74a928c1d0772360c2698bf305520ebc3e58e5509b213546ca8e4f01c222dc86144d38772431c12e92b10b6e0b64723434f8f0a01140be80ca844f168c25740cb844e089436e813d0026032c4f28b6d066a0ee480883af18a60274863911f04d74aac16d873113c5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d9c7d043478d2e1fbc2584323921218ac8ef40cd805a447461380cd170d068e016902703450aa6042865a834700b4202878520f2004a0c4c12b21d904fe8b487ae823703d49a940cd8026108c3c2802d186a05f4154408f81ea296a022d11d005b416c022877f011e00b464d840f076248648d78ba8805b023c82d802d08020114a00872d0db617743bf80cd023646bc90a8bcd1a0e0fcc0b985d30bd647743f1884d09721f2487d84ee8237416c3bf80cd011e073461384b327fe2f3468389250ce61efa066c08f20b600b4200804528021cb406691af242a24fc2078bdf0e7a162489583b121f10336066893f011d033606683eb0236023c1d8840f005a416c200804528021cc439986db085220643ca813f170e30442ca8a3d139d04fe207905b008a10a440a8ec9011e07343bf85ef1c6a4a540cc8737133240cc5db411b819a023c2518815023600b482d8323170d046e04781cd0ce50336047893f011e416c02286db07d60ec49ad8ef6816b05cc2e993b2811f023c82d8045005a1004a0087330e621b6c3968b3d23a62ea43bf8c9b081e174c12680cd1959023e82d877f011e02d4a928b60816b011404791af005a100405a9525081e416c0168401008a500439686db0ba609349a140b582362c22047c02d20b6100402294010e621ccc39686db0efe023c05a8c2716c217bc20a85d30346341c066c7cb283618ac8f588a4816b023c82d802d008a02d406681890ba6103c1f98401077206ec1a3813f182106260c48044868f1004a0087310e661b6c1a18703062b42bc97440cd816a103c047905b005a100402294010e5a1b6c18a802d0772033218acc390ba609362f581a2827f0b44acd84e9049903362e985ef081e0fcc82d802d08020114a00872d0db604fc0d18cd5149203341d78c74834715fc295912b00d2229c25c88471e0e55fa09fc40f07e60b44acd87ab102a205c12682111d9a3b24ad980d7019211a205ac40f011e416c0168401008a500439686db099a2c7405a81df2b3502d62e985ef123e2dc42d4873d0afe16cc03491092602389c0b68179016a1a940d184bf0f19023e82d80450efe023c8d78bcc811f00b4022808f23a62e1c09f8189ab36225c40a413f881e00b404791d316562f7a091c81f2b35023e8bb8b08808b416c3bf808f1936416c022840f0762048c7e188568247023c601808f20b600b40228c9b27fe32b420783b124320c8c5d44045811e32a482d877f008a326a047d05b0efe546c047411b866a483c0d9890d0772046c72384b6811f023c613813f02462f3468192a50f7e3b344698d070bde43d467e859d039a05cc22385ad12ca36ba09fc12320b604fc662841d26dd04fe0918bcd002600b41f9840106120ee420a85ef066a340c18a8d070f9606ec25b8169031204fc3df8ec923421ddc3748737068e47ac1cc90ad003620ac1f0913f01764cba25bc1ff013a50f218acd030e7a4ec445388a90f823c8c1a3813f221a45b212fc52b0afe1542091c02d066a100482d85e123a6004c2a5825f198a107451b81230df9097e2f0802d0a96097c683802d20b60c549e591ea84bf17bc0cf873d04bd12ce82d802d27fe341c191c315238e1b54191874309650c5639987310645023e04781cd008a30d4206802d23a607340228bdb147e0fac20083b90ba60c541d78c711492334416887ab2b360934108881501ae032431243158bde103451f83eb08520df46e0813b1c6a205406b80c90e6e06647668ec908d2427466842cb919646b2047c013011e0b2c016840f080212dc2a186c509e237d4a6382dd062a4c5a2a1c3b113e112de6688bb707624a6a165c08f00260fac16540db8d82036a165c02d20b60b2c60883b1261e45f45a242cb946e1bfc45e4117876e0a1c34682c5243e46b2047c0130946205440b87c1011e24945c386732691023e009905b005a103c2518815102e1fc4766830911d6045c36282cb238e1ccc3988323011e258a191c5e10c5647ac2a5408f894620547648ecd102e0c241f5808f24924a548d094412b66042c0268113061a1ce439d86e90de2066c2828449105637b2165c0130946205c3f882d113bd045e47585e105a200b419a83eb20b60edc08b91c70e661cc419180a10d2e12c425b82cb0e3616a484886b114190c8ea1c85ad0762394208bc40126cd00b60169429022e00b40e68323235e2ea464887f319350c8e64d804519510aae08e921c822f00b4a14811682774d042f141178a8e00b482d811719c254945e185d307d6073460e840d0bde04ec65d82ab19e60c8c4f98f0b1c6a0df440b80c9240a1f0402689fc8647107404e83bf04fe48ac1918fdf0d260d0a155c40d07d61cf42bf91b92602442445781990216207c71e8f0a82770fac3d5957706aa13a467741178a8e00b409d8117107648545db8cc519aa103caf141178276151c016905b022e177436d82ab198a309c5e6872f02f617bc3ea8d07037623fc6329199100a204c3cc90ef018613b40aa8445013e150c2c88cfc85570e944aa840f170e2edc2f783a507de52cc066942b0cca206c1df86e904ee1fa45cc871b049619f41554117839a416c08b880f1a062f3439790f102f61f0c40188492332510c632911319f9203e0228bdb0fe728749e747d58ba63d14717852b018621147d6880e8277151c01681cd20b6) (q (ReplayFast.packedGroup 6 0x321c14b8515190108de6a98237047e102c2118a69054212cc75e8ab309465074015881d0bca5052259d22114fd08de11f923f046d128e2fe80f7130e1e1211bc40b046e4a2c2f2858303ae128c5df85cd047308e43614237846e22c45cf42378a3e08da251cde1086f147c5e243df805617942e583df0bfe08e611c886287bf108c1ebc58300550e768248a6e86bb47c42ac434d930e0a82191c2d905410c2e2e5826e85cf147c28a8b6e85b337843c2423f847e172c205858d24e21cdc45c42a98bce3d5214bc5dd0802506ca00802902860a060178fae84df1b0ca4e886284a7261c279423f8bfa4854ac742399d92251a11bc5cf086e0fb475c8c8d09fe324c0efc8170f8213a4ad241d78b9e42120d1d327267506567e0826e829b44fc4a8814c8243107c4cf411b80f64002078c3db02cd01ee243849109263592032c065039501de71584891c31018e6018ef9183900f604a8089003500b60169027005a101401e807700f60b5c4638127084242ec96d866306424c8c07682410cea0a0403192c71482532c35b407b80ee49cc03d4019aa5a00646d381d71a4d02ce07692cc80f706543c28077007a01ec0e6802d080a0cd420f92bb25fe0b6408d82430166099c8cb88bf215a19e41c940b3807a01dc20f802d080a0cd497f807b039a046c12187330e624aec16c86dd223a0c0407688bf016603c483a912110be4094825871a81e319bc07840b3866a0d8c0c790ad01660e4a08dc40525760b6420f83350dba447472085bd0b76046c13388bf046e04841ef835f13ea0e4a08dc301220203b408d4195807a00b403b825d080a0cd420f92bb076e4bfc88f8243050e4fd481d904b0589046e7ac823281e319d438d4077807a00b477690e500ed02ce008907280ef01ec0e6802d007a1e1472e8195034601ec01681cd0d8a046c36e807701e2030c0598301218226ca0d1c2db07c21b749c7825d076e03b495892fd1eb2090c14393a6832b01ec0e6803d005a1b7420290c706061b1406180770237309cadc8b8680ef073436280f1016601dc20788c480ef4ffc0b9807712f103c60e68bcd17324ffc99b81df17bd02ce6818eaf243100f601e945b005900f601e877f007a49cc03d80b319de32ec67b8c1d27fe1bbc6798fc72342066445687d32492042c9a6850f19d102ce03d83ab005a00f488e807b05ca046c0b88195186a03c42e980b2832b00b488e811b00f6175488187bf0f863b244248195187a304420986ef0ef216d414b4195805a00f488e811b00f6175417281950167440c3df8ec91d9a105ca2091a1082a492494a81990e6e02cc196933b073a0eec90540b38cba440c3e188030f3205c41f8834d06a20f5c11c86390e3a02cc354830b0f1d06562ea91030f7e3b2476685ef11a633548a18d1e823701ec5ed8be3176e2e1c9ff85ef0dde2f7c8a18fc7114e22b40cc88470fa64924085934d121e2f52078ccd1186a544c68c403d805a00f46a48784808b19b4282403d805a046c36e8405007a01140ca8c26808b046c01e8045005a1b7420280f1032a3072078c40f005a1b7403d840501e2065620f81290b62070c0de824106020c0c0a78033143103c661a86ed170d00f603d81cd28fe00f46628ce11a0601145e683f102e217547f2821100ef0b9c683403d805a046c36e840d007a01dc5e1825319dd01de03d81cd20d900f6206807b039a51fc01686dd01e243543ed830102d21cb4124864d007a427c03b93ff19e6101436e830307c20c0401e83230c361d0c7cf8ebb274101de1f480771225046e0ca811b2a36309a08dc11b032b01ec0ca8d0b198a338468191a3114e1f040229511179906560e6947f032a283c65d8e3b201906560e68cf72966291440a86731a3d046e022807b039a51fc08d92151822068c5c3411b80f60734a3f823f02ea06442d481950d92046a11fcbc31976068e2059218832b01ec0e685a9032251fc0ba811b0baa18341a4411b80f62f7c2c48dba80f700b40d186dd023601ea0bec3e107c60efc1c9407b83461dfc01681a30dba065403d40cd8b462442065c2a9143101ee0168013019605f411f83b9019a01ec1a3802d01c217bc0d1826b1a0e1cf42bf852b237222a4791855108ba0d3c092814911de07fa1a7d0310a0a390437b86fb048509ae36e87cb0482049423691eb20621bdc37d890480f700b40d1817d00261b741dc8d830196340c202830106064b4c860826b1a0e15fc03d89770b4d09ae1f083b903761f2ca9a93a1051e2862130c6dd218e02741e2826b24d9032e20781a3005a05f41a08013223a1b7411f84d3019a032c51f8bdb19a231c41f68b230ba60ebc40a837d1b8248147668ec9004e1f1a0bec02d03461b740be819593f2071401c8af082fb09840168013223a068c251817d069e33845e68d030e5e05ec25980c3068e3d148778d070f862124a218cfd013e168c100819502c20d72259c02d002644741a78bcd19c205ec397826118ca0ea41f88d0303461b74180824906a62014409944312ee33f2251c6dd080a06cc7709215121a16ec7209213028e0f8c1f086bc869f103c130802d223a0d3c5ed8cef065631c20becc2702fa30d21a3c1b7035a09020bec17d183909860d18013013a00b436e83bf04c20c8c19e91d7124e054c076824108b606b429a8ee3068e169c2fb87430e56) (ReplayFast.packedGroup 6 0xa6e2c6829b181e17948e98b7b0b9e0f0c361886310ca213c3e0826f08120f2c1088169236e28cc0cc8731120e53ac9ea429b8efe172c8e98b7b1826179c9ef886310ca219c0dd8ec90f821e5448387370e8a1ddcaea83cb0dd208440b48a330e5a090c41884c7278e302a123c58d0442091c1a685cb0cc6045c8e9840d04de17a4206829a8cc7330c312d2e30b63218c4d5434d9812303c170c40f0615091e27981170442091c08b85e905c2474c2e585ff10c60d342d886dd08020ee44c484c28b63045c2f4840d03ae10348e985cb0bd217fc436881f283a2e721a6c5cb000e10342f485ff10da207c0eb834c85c310042f48549039a275c2e593df082a48cc178886310ca01343e083b91312474c5d782e1097e31f436e84c384d60c0a25fc3f306aa0324108802716490b860038ac3240631f2123c7cb1812100420785cb0bce51a49388f5110ca1cdc3748335077206ec3e0839923a62dec9828eb5075e05a45f395852812263414282870e62006c12382e100410b661fe825d02d241d214dc1d7176909369769282822f045c1268cb9022e2d0411093ff180d093608b8b410b360a841268221180e105414d917b175a173c0c1429b822e2d041108c07054217742cd85e9000e2b0463d9203175a0a5e26085f71b110a3e2ef84071fe5093608b8b410442301c65981d1175a0a841d88407049a1b6ca0093ff19720a3c0798e232006449c228864b0e6a3e7c38f8998851f045c5a08221180e07445d682a1081a17a40038c7b2522205487a8826849b045c5a08221180e32cc0e88bad080e166c1d882a10bbe32f428f8ac11c4605a449e89611971045e872811683073f3c4169232822f088414b82a10bfa13cc16c8401204e103c2c68117162217a42e5824d2af64acc5a44117881e045c0c181d1173a0fac25f4183a4422dea08bc401081e500436d85dd01e6388c89384ef03060d8c90f84c50986449401e92e9022e1a2c147829b0bce30fc270c5cb27b50b662798b430b3630242f482a10802409ca00872d05b255ec711900310ca05a422284e08a8f0fac2e58fbe85b330245a182d90bd23c921a6ce7117390b665a18c7d124a2eba14bc22109e60a842fe958f080250043998731283617dc260933c8443354c11042378f8221943614221846e088493984f284430a5c1108ac1046e147c65e422185b208dc14b82a10442299c117c51f169908861108547045e3af4945834d14fa172c999826f10ca0f2ca50434d8b624a2c43287c110c63b241a685cf22560f2c1098623818649da1a6c51f177108be11782211562125c4ba8a7d266621943e08924845f08841a6822f0b63147c5dc933319ad08be43188651d921f041179207190645049de422f90ca211c431884f08362ed42f385cb236e06645c7822f0c4a1b3c967422187ea0884003859b0b622ac453e860d8b96179c1f986228b63166c00385b10bce480c28f8c868b630fd4110800717722e3c93f86b30a3a4f645d842d989e608de16c927305b20a5c11b8cb316860a8490a8cc328922ebc2e793c910ca211c20086db26361cb49f542d98efe0b621a6c60d0d990b6614b82370bfa2b0c5a182a1069a0b6463e434d8b36179c9018987175d0a5e1a69525069a49cc1a68297046e2d3c15085b119be4ec4456884b266646bc5dd45b1854216c41a6cd53069a197694585bb8b9616ea32dc54317750d3614b834d0cb6104c32e8a690b96406456c465d8cba147c5ac465d8bce147c6498e091789196e333834d09e517e62099018869b0a5c11b834d0cb617e43bf8ace8cb71dfc5a745f98efe32247198bba8b7b2c2c9018b3e849b1b6ca00872d04990a5e6a982968a87173c13742978bf216f411b8543052e504452f877f0a3e2c2a312c4c10bba17ec2e3852908024c6c396873110c214f429b822f088a00247d78f1c8a870a5c15085dd0efe106c31285431516271445587f90a322a0c2fd84c1046a3bec085861f24721144ae58a7a8a87196c2a1877f0cb6172c28f82630e7a2f8232dc59b0b96098c39b8c0c8c4b0a5c4ba82a0896714545ae4297854212cc540851f052e2f3a30dc22115c9183620d83b52a8e4822110c5df20a220d411045bd8b7a17e615085fd24e6100409485fb06461e122dec2a10b7a18342e784130bf216347a882630dde1cf49458cae8c1b17ec26085dd0b8e14a400384cd0b9e179c20985f90b1a3d4413185ff0a4a1bc437986ef10ca2afc59f89cd0f82211c0b989790a8214fc062871d0c6e470a2fcc4130bce173c1f9858d1ea2480c2ff86ef10ca528453a45bd84160a5e2fd8de1052d07662c185cf03b116ee2c181d88b6b15ec5aa45b18bba17e409484c11f76220423689e5114a506a2acc0f50dbe499c46445478b1e15ec5a44237aa3608da2a1c59b0b062c1a278c09302a90ab603c82ac864717740a19400847f15ec7a84237846e08fc2078a11283a31ec94585830e7a56f42e785cd175a3af465b423f846e08fc2788a6706460a8421e83eb14fa3af455844f18846172c2788239005513c68e98a7d0b96179c20781b50b1a56f49828737073e41f2191c5e7081e299c2e58aaa847f08dc11f928b0646474c21185fd05b2295411c4323847e108c2fe8322897f172c4ed423f847e474c21184b384a60a82251d1ab005508fe11f88b1173908fe2fd93690a3e))) (q (ReplayFast.packedGroup 6 0x3c3427945a78bfa02cc19a90950802497c72381ff11ca41d4a0481bb0e62422c2d3841d287e366a36cd5790fb24072352c5cb135614ac80a43f58db22b72059c0b306b70d04776826a84773d449389233292e0bc2059c2a10b1a02cc3b3834104d610043bf94010c221cc41a190af04861bb41fa835b0bfa16a41a0826b0f8e0a346f7823b0d4a103418546a596761a9458343f587ea2c543128b5e8ddb1bb43b347c787ea0d041358af70b9656f400f8737073e1074a0140b38b3602ca157c41d05164482059c0b3082a1d9c1a0826b0b961b6c1788f5124e206643748737215e0abc974472b851a4482059c0b30ece0d04135861107fe5004398834306b741fc1ad8363284a1caa059c7c707ea179c2e585ff10ca1f04059840f0bce2aac21e94908f8f1dfc3b3479994922e2a285c4c10c5211ac2fb87ed0a151e3e1f993fb06a91e362e79201041d1d9e2fe87dc8e8704ac9eb46118c1e18444ad471d8e3a4f5a395c5df1f72242a38ec5f709823e3237ed24b10c91bee2408e9e8def00cc6c646c987c60f74a23467380b20292331c3f30b9e0842306c3b728e1159e347869500410b9e82482e714dd130e16b83fd246d0fd61a08f2904d50f0e208830a869b2d74154c5cd04dd09ae04785bb022d09a6342940e84c31aa461440b397f624945bf408f81661dfc059808f217e4a2c81382a0811f045c11080b3011e09ac130826923a6144c6578be1254a1f044af4269899a0a82130c221022e02cc047826b0552098468d8ca707860fd48e984c317b109861a68269195e2e9c2e7826084d30d3420885e906fe2f842e7856704d24f7a2b3c5cf106e125a261c51f092e0fcc2e785e90dde27144088fc7114e0cb40cc87c1125a12da1bfc58d0d510aa611081170166023c154826a869b45ec4b842a985420aa42e785e9069a419c331434d8b9e17f43d490ca855310443f2917b17c22e9c16886ef138a424c7e3426b987609ac2898c3284d730ec2c687e522f619cc5c2408f8166023c26690bf06fd023e059808f022e10442e5858d05e206641318737120d09a643287c110c63b341f983550422030c1a642618b1a432a0e4c2452051023e059811704420724047409181223c420e4c1c904c21dfc2f38c37138a281c456426187861f2c1fa826108660f840148091010a006c452913e84c30f0c26087cb0bba12fc092811f0036391c04881ff0ac208220e4c77f19ca001c84085cb0b1a032e2f390cb153e30149018b88811f02cc08b82210efe032c07b85dd039209840478c0484c3072407b85dd22f617dc26084bf1102049445290290dca16343398b78839303dc8bd81c9163e2e242cd860c83930b4407b84bf0216179c76b40cb8196001c0e48c050a3e2a3a0e4c1c9163e2a7c7198b888393147c2e585f914c1032e2e5858d01ee177c2fb84c10b8e104c9388f510e6e1ba448381c90ace3eda059c0b300561bdc27981170442032c13482a104d617348e982a904c20d3c2f48b970b1a0ebca3042a9a3a617341548ba7069f0fb450542a98bd2102c2e68e9a84d7102c2e691d3170a0fb42c682a884d302cc08b84f30196088461286f7054210442f4802b23a62f2c9ef886310ca3b343e0822b254a042c64c834f04c220ac1dc9134819702cc37b8221186634040658bd907da4b9450540cba3a60a82059c6f7022e02cc2e580f70b1a10442f487cb24660bc42ff810b0332218c3288b651ea211b423586e904d20cd41dc84c70992517a059c221022e13cc37b84c30b1a03dc37d86c908021f2c37e86dd04d602cc06583028dfb179c37d85cb08161b12364c5cb0816001c36444c384421bdc2798117184603dc2c684130df6179c20085cd24e24f7c39b88650f8206ec1dc90ad2ac60f8436e84c325151bee8e980f68def1bdc279802b08021b6ca0087330e62506c01489a30c561f7c52546f98bbe4d6c079920c8def13cc376c4c10bee100436d85dd283655fca008029110200ec39886f900aa1b7e05b801a8dab03d44bb85588d93179c2c686c59eaa075ca4846c1a7da29da35ec6ef2ba51ade0928f3c8d631bbc42846a98b96432a346c11f0a0519ce2e790ca897f17dc2ee8b6c81b303640bc820e853717dc8d24117853612fc8fb81168537091c65984bf0ce644745d68221180e04f44e985e905364f7a25fc2470d1a2eb463d85cf0442091c6038675048e173c1108c070bd2274c08b81cd27be218c4328ecd0f825104924804d097d1a9620685cf0bd216349ef953105e2219402687c1097d1a3612381170d1a32cc2c686730b960fe41108c070f3646b478a89b1082a09bc938808519721cdc1de91531db21dfc626869f1bc51a361238c7b07d60884603840d022e19cc2f4879b235a3c542e589b10b1a22ec1d785b7189919ce1238221180e2b043398c7b25161a345d686978b9e19d2346c2471d7a145465b4673848e088460385e90ce6513c5d64673848e088460385cb0ce619d697686c28ce7091c3398cb3022e16342e58221180e32e420a8f5124e248cc37487370376042c2fb91f50efe268455246738442091c5108c06869b05a41a6466791b251ba14dc5cf081a17a443188651d9a1f047598a010455091e08b8221048e0a6c2c6883c8cc717fc4318ecd082a248c938434d87860fd4114822b0332042c0ff84b7010a02441f1903f205d) (q (ReplayFast.packedGroup 6 0x17a42e783f50f7e1f0476488650bfe15e482f91b91b6e00aa1ebcccf15290a9e21085cf0192354c10483d717f632242d39485054d169e2e7844087af354c06485e70842173c06d85a70b8247cc90187c1054e0f5a2e0cd5301b6032421085a70b9e082434b802b054e1f048c445a78bce2a54901851b18424f5c1eb44218192036c54084210a2a2f22210cd5301922dfc10480db1502169c2108edb175d10862608ba117761bfc81a91ed0841169e06480db0a9b2f3c28f8a8088432e440cac19529f1032621080c91aa64da41cac40f140a08241988bf8819310842e780db0b4e17a43e3820901922acc37985ff0af22ae41ca85c1092d032606d87c70b4e108410480c90b9e2b4c2a692a48f8f169c21080db07da173c3e3454d8bd21efc3e08ecd1d9221941538eb326da15342ff47c7881a3efc21588151d9a3b2495e8eb326da17dc2a6c54d092d032620685e907da173c7df89c1085603240bb816b102a205c7668b270f823acc11580832b49169e21080db0f8d108606d8d53105a108408285a70f9614545d247cb8a2a172c3e545a78b4e361a210c82d01b62a141048d5314ee143454184210056168c6db482d906e17a441680db0412215c4298b9f07d255d45ce893910691f2e2f483eb081a3d5473888151d9a3acc764936d0f9620f242bc82d10a6147c5d54853944220da41ec54d005520de6a98b7904122df406d85e7081e507440a8ec90ef21ba48438835948a00aa416cd5301b629dc2f4820920aa29fc210802b074a396c84347c79aa6082439fc7dd1525198e39f811686ab17a42e785ff2196035a16ad06f06ca39f206bc8631d9a510443287c10b9e0fcc331835501ae05647668415164e0b5239fca451769036e2c680da8247336c87a8cde81b7048c39f820905d617a42e585ff10ca1f0441b88631d923b3406d84152882468493881990dd21cdc4e1912b17951cfe09182eb0bd2172c2ff88650f821f1c9e7812305d617a42e585ff10ca1f044318d530e7d1f1e2f485cb0bfe218c764841523421ba442942eb9aa6082443e412385d6048c109c3ed0b9e282a064c3ed0b9e10342f4959b0f5620544e082131d9a3b24593817702d60324759822b0eee153408a938d2011048e2e581230b1a082441e8b9e8a8f17a483841238bd2048c37993de8247151c20685e9024606648a38228824708245df87c7024621b23e3c50d13562ef45b28bc08a8f17a49ef85470de7103451a45478bd2082489d8ecd1d92151c2bd86c70bee2f02198c17b13810bae6a9858d0f8d0aae2c68d530412215c5be42518a262e0a06dcd53041215e441a85cb105a036c42f85e90bfe21943e0883681b720b441a85cb0af2354c1048bc917762e844a08b7f07de17a42ff88650fe20aac5d782d108220bc4919804d0226571ca7286f30de20cc4197825105d6036c17442ab905a20d42bc85cb1aa62dfc20a8f510dd20aaa41bc837279e322241bd2a50cc605ec66e482d8b9615e441b85e9081a17fc436881f230e20b2155d317083a0aaa43ecb7f10bf1f7460a48538b96421c429473f9d923b342e5813d041230545dd8c8913de468492494410cc60d541f986e902b205e4041908705a21cfc66f48578b9621361f485e7081e41c22a3c2090a8e2e7a41ac5791aa620d442685cb0bce17fc43287c110264f3c20a85cb0af2060c429c26f1795213641b85790b9620f61f48fbe906f15e46a987c78b961f1a41ac2091aa615e44168c150b9610547a886e9210e196c66f482d8af2354c41a85cf0f8e17a42ff88650f8220b241ac209173e151c5be482dab625692409d3cf16fd203e4a38c88900b4cd411045c1948a2ad2210ca7f148a2a020d5c41327dd03c6a3580f1035639d443e40f18842214c119817f255e170407847efa026373a3eed3cf0f8221942c6938313151f2690a802a8c8b19144f4473f88220bc40d0923302261cfc131420986820824135476782224f7239fc73f0fb91c0e2e7841104dd04761e2833504fe41ac84a94f30036047495a46ed8e020082265c3c507fe0cd4835925f212a1eb400d43959b6e132a134c3352525082605991d304120e5479482690efe2fec20785cb04de1c0c60042699e5208241ca8c050bce3ca41048395080202cc2c693df10c6219c764879507721d9cac2872d04d230044a3919117f509a620e87c91ed609a45f243958b1a0e52220c67519310e5622082090b9602cc20a927104de1cdc7b58ba6841308242e586ed072a1634794877f0f8e2dfa1cac6ed1e5208242e583950b1a3ca43f787030bce17fc43287c1254a103c1378c328e0702cc20083b90ece56143988335281210740dd87031b351fbe20080b30c2250043988343215e090c19a83b9083a0a343f743958b1a02cc3bf85e70bfe21943e092a518461b6c2008335077210743b3958528121cc46cd8343051a0e54335871a8fdf403c1ca4441882a173c059927105e21cdc0cc84408413292410447e38b1a0fac7df47c78bce1f1a3eec5e90bfe219443182f1246656cc404804d0fd51f5620a892a8f9739c440a85f70bd2146c95e90f517a11f2613f953485ab51040419248841302cc1048401066a0ee43b3943c821f043c16a47c7881e1b122d3d3931a8e2ffa104c209077202ca104c0b30b4e08242008767866a425492f8e468b4f169c376c0b3083a) (ReplayFast.packedGroup 6 0x3842a387a5084247dc5d78bcb1722160c1d4917288431f8c3fe95310a2610823fec02916f91f8e20785e707d20e94a9d874b17091f561e28e4715911b5604c82510296352436a87e317022f4488585cd0faa2e4ca8e810b284d1f563f1809902962e048fb8bc70b1a1f523f1c09904a21b540a5850d2b2e2e0c3f18b952a3a042c3fe877f17911ff62e595308fc70264128814b0daa2e0c3ea91f717911f561d78dfb240a37d408592c88f970fa48ad47c78b722542128c09923ee09423d2c5331c6d144e2c1808e84a3094410d809884a309445e780990a26409c5e442518f4a546c5c482510132353c2e6902717b91e9612887c7013217a41f487a5204e144c5148bb28f8f144c04c90272a362e0a3d2d45b01310946128840d0f8e2f1404c902717ba17343d2826f011d1f1e2898099204e2efc3d28117011e2714198c331115909462208b890132409c12847a59dda02621a3c3bf068d151e4bb88dd04810d1e6e7854702d22f1c0ff834712ed1d2e2bf88b28d4b15ec352473f87561d2a37ec3e329950b9e17380128df3174c9f540d98ba2036230dc3f90c351bd62f591b68de70fa473944c381da130a14dc12505351a5e08b8cba8b830734059426b868209aa047c341011d091e1a082468b7303846a045a7839a0a822a6c3a511e115062fb8fa086e310141b8452f82960262220c83b044110869ee8bc0821f3b3420a9249021e20220a6c3f102990fd61d4953c87bf3a041cc43138e6e47a20a6c5cb02f60322066cb7d212e2a4a064c5e90dfa17fa04cd429062605340648c970132145455a409987be0c4c0a680c9192e0264066850d19290f7e189814d1aa62fec0648c970b9a11020a6c58d029a08246a9809906260f7c06485cb084223ac27985e70a5e168c2a085ff10ca218c76487d501aa168c40087f1182a1cbc1fa91db17d515062f38a950bfe218c76487d48a5f145444f416f8e5e14bc0b7917888430c4c2e58d53084217fc4318ec907be00ac0a682090a8213cc8dc84210bfe219c3ca802b182a1cbc2dd8c090e7a444c3af83a917d515062e584210bfe219442388631d9200ac8dc8c150a8e30820a6c0c906260f7c6a98c230bd24f7c43288470132101c2f080c90626082466e872f0b9646b478a929702d205fc05d814c87bf16342a083130192172c04c8d5304121e6c8d68f1502d226c42a680cd07be17a42ff88651002143466d872f233216dc62f454d813246b478a89b10a820c4c2e58d53041210842ff8865108e23748d681690a1a336c6e78cfa8a83026418980c91aa608246118cdd0bd21cbc9ef88650f3646b478a880102d226c48cc85b718c105360a68540827f1cbc1d48687027e46622a3c72f29d110862f285e918490f7e2868c20854b123c15287a48627151c1ef85e90b9a0c4c379939c8627108418982090a2a2aca2a3c3df062603242a3442187be0c4c06485470b9a353c064831307be02642a385e904124f7c2108863019a3b244078c8e8a8f082414a83dd19191086104850d19150f7e1898d5301922ffc2e6858d041221345fc431394420c4c1ef8d5304121084a59881d10962baa210c51515250fd605193f886270f7c18985cd0fc50c4e04c831307be03246a98209019a17341f5850d182e0e942c681de819b46b478a89b1010a23ac06643df94420f7a1eec58d0b960f721efc0c91aa608247188c1887bb10342a343d7903a0cc642589aa86270f7c6a983eb04120c4c2e580990bce46b478a89b1010a163420685fd2a620bc445d810b03320e7c4178fdc8627179c2e5858d0bfe21b440f82392966306a175c72f22650aae35386f50ffa221a064c2090132032427982ab05d626ac01542ab8556032418942eb880e500436d85df09820bac413844f2af10aae27985e727be0aac04c8d53080e500436d80c90bbe0824198802b22ea192c175433190c63b2443387950412305439685830e7a4ec43af875d18120e7c1d4867d17d609fca334313882a218c7668ec924924684895810b0dd2421c01542c9877e0b22155c2ab28d10bae26089e8855722c46a9886310da207c1558ecd0bd21034115810b1162032404c840709e60c8c2fb802b081a3b241049187101d0aae436881f0555077e2f381de854f263ca1941df881e22ea0a6c5290a5608642fb802a8193026493483dd139605fca3580f3227e05344a486f88133077c04c80c902160a9a064c0c905d50a9e2e78415284d077e064809903be0a9c540851529062f22153c0c90a9a077e6a980c916fe17a404c810b02562ebc20882a68193026408580c907da077c2f4840d262208aa0efcd5303be08245fc80c9290e354c155c20929662fe20efc1df0192173c6a98209081e3adc39f41df8132077c2f4810b081a0a9e1158ecd10c617a49ef41df9aa603240ef809902561fcc1048bf9183255dc08b41df854e03242e78d530412103c0ef85b917f1077e15380c90b9e077cacd42a7819202646a9820902560a9c5fc8bf708160cc2153c12b02161fcc2e78d530412307c08b840b05a2566c40a881d0fee212c361831318361ba49ec80db8a32305a064c0990216082415585e9081a08ac76688151ce2461c5cf409981b603241538099156a145464b40999aa6036c0648421054e041410483d707ea03446be90ab0a2a348466e80a3013231841368d9287eb)))) (q (q (ReplayFast.packedGroup 6 0x75c00f8b0b160e271481384bf11562bec08587f92471076620881d916161bbc2e5823e826b0fa4775411981e61b6c801840721aa500448a803f242642dc09a8119133107a60f4808e872b0d1c04741e983d20d1e2ae81d683d31b5413581d703d20d1c1ca828f07ba514467a43dd8bd20c1e1d18306872b17a40eb801f051e2dcc0918b54868f1b540f481d7003e0a3c2fe8d0904b21aa20f4c01f03d207640eb801f068e0fa41f5902716650d1e2e5857b1f7d07a62a485fd04b2050c0ecc5cb11b5050e3548b6281970fa41ee408f8196050c04781d917ee1dfc4588c0883b3032c0a18117011e4a2c522877f1811050e047877f011e032c0a1848f04d6104c0f485e703b20d1c150802b072a16342e792030d8a2fea1cacb7f15ee2df45bc83c307d60e8c72d434783d20d1c2e785251d6e0e52292cb1522b230520ecd28b03b20d1e57b834716f907a62e58a7714c22a4c3bf83491529050e24782a103d225c4247808f0bbe09ac2039401235a3ac40a141e9891e15240f4448f8cba02621e1d483210d0cc60db83bf23d10c2e5228ac284c7169c1548a6e8197023c13183310786032c04c877f082a17a424785cb29060c2c01585f727ae4af42c59284891f17a48cd43c384c617f419884150b96032c104809924b606442c692331ea236bc08586e9210e16a2065c5cb01950cc613185dd011e1b6c41391c724263af404c94db2a0a0cc42a4860727690cc64b881438bee050a131c2a10b960264065c6752515023e04782630b96304c209833106fe02648ec80ca86ff172c137928a86630cc42ee808f04c6172c60984c10826179c75e82090132307c58f90d910ca211c1378c3b0bee20b2198c08f0faa098c609841318760aa461b42638a3e179c0478a9f1522450c456884b04c64a2c04c90d914c1098e04785e7153e0cc454842478fa622b4895408f84c6091c1e1808e86630cc48a1426386fe123c33382630a4a4a2c04c8b4d19ae045c2c7814d0b062ee2292c4cd021b10542f485cb0af614ac93892331ea214943a0810d055514e62ee84c10bee4f6449d83290b8e22042a98539131e191499c45838bba0a5a247c51f04c50dfe2e5837e87030fbc579437f84c621d42bc93030fa622b49d68ecd10c610442f4837f113a26ac86c892b16e50dfe04c85832515098e33382630b961894945809914ce125c2fb84c1082a045c2f4858f02ea43640a68f5124e248cc178886514fa1774374873702160664423893b0b8e14e429491d084c7199c2f4841104c62b648a188ad0fa608ac0858331092e4f5c28c8ad084c7199c1e1928b0132125c1bf8abf07de0b442e584c114ea177420885e90b1e43640a682632b8e48cc1788fbf10c62a2c39b86e902160c340cc8ae32722194449d841715d2154c84890a31fb6068c24783bb070120b62e3852925f5199e41686670faa044428a93ad22121cf468d482d905a199a1cec5a7073920b62e584110faa09bc24b48279d7a082240ec57b0299202654d8098900b05840c947ef8b961fbc9ef47fd9d7a02623f1cb0112e62d723eac0f7000e0262175c2eb14f11e9694580988dab45ec0eb46a58fba2bda331c0b314d1196e33783988bcb550c64b45bb81a2364a2cbd57d278915669c887be89af0b4426b421d9f82438c10e448f9c9a392c2478d508a8f1774a0d84c10536252a297c12b12711436295858313150c0e0b994b485c303d437284051e0908365858a2915f9049e093820c853b0a74181850d0b82075c297917b05c24ffc60a452f8efe0a74181850d0b8214bc60a940d177514be14e83030a1a170498c8513a7fe2df2286c1d706062012220c5850bca17fc436881f22b2236c97a8b7e86070d3c3bf8303053a45641a3933503ad10862f290d90b961cbc80994e686071dfc181834fa35e075a181c29d22b20c0a1a3d3ff148a2dfa181c5490b76198c5d7429d8efe0a740eb86db2006471c222872d0d490a7600f80b3053a2d3c207854315fd0a76a8d81d7003e29142c18b150e7a105493886db0b9e4d6c5804251a86e075a109c7dd1615075e00f82a082470fa451440e1948a2d0a00fc1d7218a007a014c0170fa9007e04c91f709e61dfc00f84150bd203840eb809f08e6082c128802904264f7c32d812310c5084e0708213003f1dfc04c86dd080a075c04f82510882045c81380290b1a007a128c7dd01c1069e2a481a683af075c10dd1f70131075e27980991a921dfc0eb852f01c23c4c2e7826f011e086c3ee834f19b5086e78985cf04de023c3ee8c1683af02646a4877f043602642ac8597022e03842e785e7082609bc04781d70a1a337200fc0e10b9e179c2ff886d103e21943e082630e6e104c13780991832305460d8305003e4cdc0dd80c3073e2fa418183e11f29086e04c814b01c204f42cb83f10b9e082c0e685e70bfe218c432886d1d9a3b243e0881f24220a74a59802702d6204c20a9249288256cc05884690105038604c821b0daa026404f815501da03842a387a5029603d4417810b04a22e0c9ee8bd884a3173436a809904a2027c0aa80ed01c2151c3d28d49029620bc0858421068e47dc0148bba868f02648fb809904a2052c36a809f105e042c6a4815501da03842a387a50b9a10842898baf17964ec42c188a7108e0d1a289c2510daa027c04c882f0216052c6a4815501da) (q (ReplayFast.packedGroup 6 0x17842f380b3011e536c9ef816110c624e44218650830b045c02981350efe03dc09e8b15011e13343838309021a25c209ac0530efe03dc08b84b280a7045c0c281c916c6045c0598b590bc2179c07b813d00a62c7c828813502d21fbc4b84053822e023c07b92bf167e02cc5ac85e123822cbc125851b16d213047f0871d01ee146c08b80b316b20ea420a813d011e0c244b8906723721cf41378d851152442402987e7280d072628f80f6830b045c07b813d05cd0536794808e822f023c04c85e10806045c4fc8e41038a19340728118822f045c0474131880604c208cc2d7083a3d1c1a18118826304c437f8119883a0ddc7164117813204c42f085fd1a9a061409b83270f0903de1a780f70cc6023c04c80cb0b8616c40478ec91dda46e454940f782320d1c08c80f70efe045a07bc08f0dfe032c24b80f7024717dc84381370391045e08c8341022e023c37f84070bc2026436e8e4105ae52fc0a341198bfa046436a878482330d0404784f31e52046406584970b1a298407b85cb1f9e105491982f10dd249c408581990e6e14e208cc5cb0d86218c7648119013246e45304119811e106416b94b70c3a298208bca4514d503861d593788197026400f928a811f023c3bf8116811f053406585a701c2045c091808f044204642a38262829b07a4065c117029a1dfc0708123011e032c09e928b0425053610680e1811e03842d38987022d03860479411011e09444048117029a023c110812301c1045e04785fb0bce07642d384c10b4e045c2ee8ee8822f172c04782210b1e05d486c811710c907a60478421044104666618bb5081e04620ecc08f024607640f48d53045d08360478d530246023c110850d15f907a604792730246354c53341d983b208340f442139aa62cc457e93691685083609e81230a3e2d343d28123011e08842868bb883d3048c04782210196546c18540cb8246023c0f4801f03ae04a40658b4883d3048c3d28a6683b3048c0478809169a048c047880904a2147c533412383b21dfc09185e721b2023c09185a703b225d426085fb039a088443188651d921f0442389c51fda4ae42e581750bba171c294935883b3048c0ec813d03d2169c04782630246076409e81e90bce023c110820d2af616143e4420d90c621944368ec90f82207c4e28fed25ea2f3a0f4c1230b4e094c04741c9a02e177c260888108d6171c4c785310391076609185a70826179c04781d911c61ba4a0c92de83b307a40ec81230b4e098c04741e983b2048c2d38987011d076609185e7011e088494c81230b4e023c279897524e6172c2fc8a8a824707643bf820d03d2048c04782210a3e084a106cd53011d07a60ec8123011e088493981e914be0fc42e5834124b608443df8ec9138a1dfc53a41e983b2023c939848e83b307a4130826b03b2023c11086f3102e1f042f383e9027a048c9e7826304190766047822103d209840ec426b824607a409e8261011e145428f8b5d16c6098e2fd8de1290651ec1914261824607a413080992662023a130c13d01324a2c0478221148a04f404c928b0826150c1548bc883d307a42f3808f0442098413183e904d6238c37483a5285509ae2f3808f04420fa451481230826297c2e58a751bc2506c53280c305a20d141be4263aa3629aa130c41303ae1f54131849684b3007c04c928b0a1a2a020f4c4130287007c1bf80988247023ca0881e9011e2024091813d0826179c110814312e209641f48a2909fe205476487790dd24f644c3851b16d1096640489870a3e2d8a0a1c54903d2023c110814307d20f5c27f4143901217f412c8987028507a60478809024608840ecc13d0faa00ac2098a45069904d694f861a8247023ca08808f04a204d4091814d92e2261c3ea41358826023ca8d81231012261c13141238bce023c11081350ffa29ac0918a74826b20241ce41198b9e0d2208bc84726b1032e2a384be8193172c09a408f811e007c06480cb022e2c442f3811925322dea08cc0c90196179c047801f1622045c36a83071811032e06585e70192023c13581d70232172c0a6896d0b1e05cc865878d09d2307a0a6c5cb0826179c5be858f026a432c5bf877f1711046606580c9011e09ac08c85cb0b1e432c1ca8c1e8233075c36a85cb051e104c2f38119026a309208cc4130bce0a742c2813504c1032e064808f04d6007c58981d701962bdc9e787bf0f823b2443289c513562c7c2a38b1a8197007c58985e703ae1b5458a83e914522c7c14e81191635032606481170bd2032c94c808f0192032c2e58415029a17a40eb81d9176a163c0c141d983ae1b541478117026a330a0a6c5cb2ac1032e064808f003e032c57e8117003e20740a693cf169215642c540cb822e007c36a80cb1685032604781e903b2032413583dd003e06440eb801f0bfa151c2d48d9e87bb0a740eb801f0a8e1f745aa40c98e06075c13583dd0aba173c97880c90bf233d2064c5cf07e2163c06443dd83ae13042ee801f04d617f41ee829b0bee12fc440810b023e229400d8c5524923cac3e98451115a468c95043dd96e62d544e2823fa69e4f3a0ecc1e9011e09ac0ec801f03ae0a7411f841103ae1b6c3bf829d0a8e268c9788bc11796166c222854c847f151c58341d983d2023c208801f03b208fc1ee81d70abb12fc085858f18a90f7684c8be0847f) (ReplayFast.packedGroup 6 0x2b5c3b38c1c8197001c08440c7800e474c670408f9aa6023a04cc9830a6d023e522808f0efe023c04c80c70bbe41440bf8f210a92014a063c08f0132001ca3585df20a205fc79080e7003605a475e83410f36031c66c8c11190a1cf42bf872f23722c6456f88a91996314c1de879513720a149f3875c81931c8429b40c7800e3c840618ebd0bd6032461e80c7180503263b380070bd62bd455e80c7a2860fbc2bf872f114e204413987888133023c3c08007235a05a404c80c719a2453460840c7800e46b40b48413018e28ec61a40c7800e52bc20991ad02d228ea04cc00715960264576408f8bd6152404780c70efa001c2a485eb011e031c75e8c27198a326c20a84071e2a500406191b90e5a15fc3c488a70fe20f32063cebd28d6177c06392d7200e53fc02940c7800e309c5708cc519364a24685408f811e1df400391ad02d2309c8a68d02811f46b40b4808f1846302404cc5d10355023e047841501324eb451d8cc0813328ec682408f952a453456e4053898217cc2e388a31ecd007e4668893112a3b2440091710eed002e264902e800f001c1ad8208800f014c3bf800700a6023c04c800b018e007c47c829d087a337a00fc08f018e001c029829d0132007c47c8b548133023c029800703ae031c00f800b053a14bc60d8b5503a2337a029c053000e075c093808e80a7031c04c8c1f00a6032400381d7018e023c3a180da8193002c063808f000e075c1708bf907e6306c30a93328133014c2c780c90016173c02988db000e075c09e80c7011e33d41708c8f0b360d52029c007003e031c5ac8b13000e007c063800b03ae04f404782e116660d5428c8b510e8616d2005c0c700a6001c047800b177610641fd809911f22f04aa08fcb0865026602980c7000e007c57f859b16fa02645e080c9882a001c0eb85cb0305026600380c700a6007c2898afe8017031c029808f000e075c1708b9f0bba007c57f840f283a2054095800b1d9a3b245be92df24f61ba48438bc0800f02643bf80068133001c06480cd0196031c04c80d701ee00ac2d38053021a023a07bc5e7018e1614999920310c63b2440740d7969e4da459940cd8192173c04c8007018e023c94580cd0472173c5a788db11da1492066d28b0132031c2d38135169d032e0648099018e198c21e8ace8193031c0298bbb0bce103c063805301322bfc06484e1173d0326063805301322bfc2d38007011e4a2c4768512813303342e780cb046e023c04c8007038a030c06685cf0192032a066c09923ee014c0638bbb081e050a064ca1304dd001e00380c70b1e15ec0658140800f0324063805301ee05bc06b814d032217f40668bf91b3e001c2d440d782de014c07b81910192173c2f385ff10c6031c46d928b01ae480c6478d9f0bfa426a06bc0c7011e0c2406b8ab282df03dc063814196b2147c33140f7818e0324065808f26260934549851f183d032602980c7086e29fa063c58d0bce05040b7808f018e075c170801f00a617f40c881d901921dfc07b818511f24bc40e4c5a91b5d06162f38053011e172c5bc8b890bfe05d41f783ab0e5e219456f8801030a2dda07bc0c9011e031c0eb83fb03b2014c00f819102de177417091c122fe03dc2e584150306075a07bcba725e236d45cb40c983b205bc2f380c700a6023c07b88f91796103c06440f780a6031c00f819102de03dc063801f00a6172c0e48b7e81ef0eac20a808f0b9605d407b823b1b560f6c1f1837a8193014c0648bca83b310840b7c5e7018e007c02985cb2af607244338b010f2a0fec3bf8b0b0e5e44cc8a98af8821b1bfc1e140c78bce04340658141018e172c0e441418b9e17fca428864818f172c08685e70bfe218c43288671d921fc442387b90f2a07640ef877f03d20504266928b02ea34c42f38053011e0eac39f872f25f615f40b7937903ca07ac3af86570c5e14b40cc806d00de3c5c4cd9257126a2e2c41188290f260fbc3c386bb018d07a694580cb0419077e2f385ff10ce1ee443287c10196014c047802b160248540ba88131a62105411d827f1721076643287c1021a4a2c06585e700a6023c8c48a5f24b629ec3bf83ef1516219c3ca886510020bac94383ab030b26fc0c2410d948a04320e4c40f07d2014c04795bd03be3d4439b839f0746286c450410d8a1a04340e485cb028207643bf80530322179c2ff8865108e07a42a485fd0b5208340ba8dae841b179c029851f0b7907a652f928729cd07661fd808f05ae454ca6241c980a6023c2e58b011e521102086c5e700a6023c0a085490392172c2ff88650f82096404c84cd061213cc38388ed021a204a0e4c3fb01320b5c78086e52426051c9a586070c2e1cd20a0c1c9148a05040e4c0cb054105060a0821b0b96179c2ff88631d9205342d3805323721a920a0c0530b96179c2ff88650f82218c76485a7011e46243f193132372204a091c4c11f35045e37f812280a7014c2cd81170281061643387b910c63b241dd899b04fe06648e282c28283014c2fe81cd1b15045e02985a70bbe17040e6829681ef1054047841d0bce17040e685cb21b208ec431827f028102ce9ff8a9480a7045c0598053011e03dc95f8a11081e5074a598b3281ef014c08b80f7027a1f544b88135881e02cc522826f0b9a2d4a029c053026a261c0c2811700a604d43bf8b15235a))) (q (ReplayFast.packedGroup 6 0x60e60792d117e1049e0a181270306052c0c281a118362f04a0985ef145232e417f8eff18b10686003802d0bb2052c0c2813d204e4e24a2d840f225622b43e988a703560684a3a8bbe83431f042f5840f07da56cc5149441045632dc0d0830501b2020a0d5cc190a1e305a0c2c40f178a33d460f873d2256174c09d9109114e0ebc08587c118ba10ecad241838296001c01685d9074a29140c29389030506161d28a45026a516c0b7c3a5030a05bc37789551769061634183a5181e1ebc89686f2830725545e9416f8bde0e949e9413592aa2f82093c127191e2e7c003802d081e1cf42f5912b115222b479187d30a5615fc2e986f5101a15440cc84b908ba55242f9957317f1049e09a800707d200b488781270bde04dc0bd85d31f12084209ac007005a443c09a414d800e3fac0164135824e17bc09b81350ba20e949614127980217ac0934143800e1df401641378e962e9a09ac74b194d049e3a58c008237046c55187551d0e1d4c756411b8e5a216c3aa8ea70eb23a22051c05312e246fc00ec01d0146014c4b891ad03f207b44c2811b0e3204dc8e3411b930a04d408d40a3803a028c8e387190f09028e00e89852446028c7fe805312e21d9439a85310e3e049c0a181af0fb215c20a1c05312e200744c280a3209a01fc78a84070bc225ac5164127803a028c90989850e6a1c7c34e876524463ff48d6817f00fe1e6c78a805312e207ec0f782c30286263c03386d88147014c4b885a3003a26143c287190d1610bc8e380210a621c7c7e2401da35a049c0fb81fb0146154c78a80c300fe101c0a6878528021cb41cf83bf003905368d6812703ee07ec05185531e2a01fc3cd84070bc24a5c05c83bf06f601ec0038d4518d5049e05185531e2a488c03f879b080e05343c28707024e0334054805b288a50044ec816e824f46b40a681f902fe488c03f879b1e2a101c045801b0172049c6fa414d80a625c41c6805312e201fc8d6817f0146154c911879b1e2a17840f7814d019a060c0cb8563212202ec00d80670731060e0038de318d505363cd82cc82873c5420385e112d64a5c05d86908147014c4b885a3235a050c0298971029a028c0668df482df03343b280071c1e376c2908e06829b3c5491191ad02fe22dc05d85a30bc2081c2b584b4828707dca56401d828604342078429102e1fc4400807b000e328c674801d18d5050e0038ae119fa457c632411b9fb638a49a8407b823601ec24a848b1d290506003872f19c104de39a85310e3e406a09ac0a31edd049e06682c507123962031c00700c5043600394f0819b001c4f98ce107523192046c00715ae0e94570407f8c3a017e04681dd2392004402f862900be0b5c04681dd083a517202fc08d22ca014c4b885a103ba06e42ed84031d7a1df479991191302171423691111d0226147d3832900be01546fb829f1bf237f4699807f1bf5023604681310f0902360038127021a46b40bf8f15129a05a475e88eb00a625c40df8a9b261202340668ccb0d2e3a7466840cd800e023498480cd183a30d474e8c2e811b11b40468226819b11b40888651240a20541cf80cc824f001c670872f1d7a340c662810d235a05fc78a894d02d2014c4b88a9b184e0444003846d0ca24424422873728863b6467e410d800e2b2c0038ad70e5e2b8475e8aed235a05fc78a894d02d245940298971037e2a6c54e87db021a1f2c55685b7077e0a1432683de821b001c40a88171d92211c94a94430e6e3b6457340cd800e4cdc8de869718b60444189910880a703340938053099606c2066c0cd0f0203c60a080cd026a3af402980f1021a3c543cd814317f20faca9083af026e2fa20a1c1351d7a05043cd80cd1e2a04348dc88af103e04dc7389337188105060868053026a03c460a80cd28d63af42a491ad1e2a1df43cd817f19c615fc39e898f252a22a43ca813718ae1a1479b8140826b04d40a180cd0bb6152420391ad1e2a25ac94b817f288a02ec2f985c72a96140a0a1c135021a03342ed8053126e100c10f81690286043406685db0806087c0b4814d00a605bc8c780cc82df077400891c90c52176c201821f03f2352a0a6cad315a2103c22385d10201050e66e8c1519b6111c2e88415020104d696b80cc821b04343c080cc821b03343be8a45019a443c0938135021a30a209ac127019a443c09a8bfb235a3c543cd872f0afe05a409b8adf17d504d6093810d8e5e15fc78a91ad02fe488c0298549026a263c0a085ed0219050620e90952a1e0f8c19e9025189d04d606691ad02fe101c09a8052826f014c2a4906b077e04dc4c7808b212a543c4cb82c8826f014c8358407026b10742ed85490b324a5c7a380bb0a6e56fa093c0cd00a60774145841d05ae04dc190410d873e0422066c61d0199042639e8415231503de23286ec81b7103c4e440cd80a61e148d6922302fe4f42047c40f09a1014e066878101ee023c06691b501b63c548d6817f1966176c20785eb0a921cf4702918d0be61df40298219196e12e452840db819a1e0406d80f7a21e033206dc0db019a176c8da808f0a921d9c8d68f1502fe1df40298c1f0a2e306206dc0cd236a023c5498acf0bda10448dc88a7115e211c40f80db2b362aca06dc57f235a05a475e8ad3099e294206bc00704f50336003808f019a1a5c0658aca819b354c04791d3000e) (q (ReplayFast.packedGroup 6 0x98c1e582ad15f6169404f8fa3174e44ac4548f230dea06640d04207845a2e941038523882a2e8c1568afb0ba2111c2918ba716320404396872f02d22e7c20095848a47098c15681d915f5081e1568afb04c6169404f8fa3040d08b61568afb04c6175c88a822d0a422e8c2d2809f040f10545d3912b11523c8c1568afb04c61bd40cc8781040e2e841dc81268a43105413185d7055a2bec88a8ba7225622a4791873d0bde161c095852310fd08b620a82630bae0ab457d9115174e44ac45487950e7a1c1c11685f31fb2452c8fe84c10af22e8c4188ebf0e5e1cb41cf8b9f0b8e42e4472422d882a098c2eb82ad15f644545d3912b11523c8c39e85ef0a42042c1168ba30b0e09f4291c45d21e508b620a912b115a1f4c2f7822d03320ab457d82630b4a027c771820717160ef4ae88ba08a434a8c131451f8f322e7a28dc8550de9075e2cf81d6855b0ab45d0878104c50ab61d8851b173e4ffc5d385151756283c5ce841d14922e2c34283ad102a206c7668ec90fd2510494a81990e6e44849c88277055a2e8a28dc5ef07460fa42068263122638d4a158815103206643748ecd1d921e54924929502161cdc3be8bab145216543978b9d226651cc5c54269876e09a228ac77d04c5134e794834886cb555c9188de2868736ac69a855f24f10cf626085f310fe0d9428342e38bae0b8c92a41dbaafa3d8443f41b3a84621620bec589119904b62eb9174819b3d2c33940c79c1e34fc0ed8db2811b107c45f8f90803b00b4003c0c70a2a001c11383a501960c2a003c0c7073e03340468007003a1e140be83ed074a4dec19181b3102a13fc34b827f083a04b49cd835483670e942078007011a3b34764912b005648541aa94c125b20e9434b417d874a0942066d1d3018e032c12683ed075e08dc2078d53069217bc524842f14520f5c06682e12b3655dc40a83c31d924af489585f7092d033636e84d2818f0f3406380cb0199031e3c28515068e0e7c28d80c7025b107413f81b329a651c40be833d025a460c8e58342818f031c13083cd01960c141a785ef0f3a285228dc515068e0f3406380cb060a146c28a8d53068d146e1068261079a0d3c28cd2d9290a1f32063c0a30682031a28ac3b107560c1401680cb0799144e0a9892700521f1a286ce7d1ec241ba1edc3db265113ce245863289d3471c20390771e291386430937089b3100495d841f0bea176419a86210c321abc35a874726e2171c4308537072e448400883b70521134620e87450e55132e0b4813e85ff0bfc078878119c503c617f80f1183e132c8878b588997132c67a84d126322f12268c0f1183e3a5c17f44cb81e2485460f44bf839a082ca5340f181e21e0417f4007800e27ca009c007002512ce003875a887f001c21f448f800e4c9213cc00704f111060038f78887b001c58e443b800e2cf221bc00711c110be0038aca8843001c6424411800e3042201c00716950f7e003852287bb001c52b43d7800e2bd21e6c00715c10f0e0038aec873b001c2934395800e344a1c6c00717bd0e260038d1e86ff001c6174377800e2e1a1adc00718690d560038c1c869f001c613434d800e30f21a4c00715390d1e0038b60868b001c6814329800e33f2191c00719210c860038cee8627001c56b430b800e2d5a183c00719e50c160038ce085ff001c67b42f9800e2dc2178c00716e90bae0038b0885cf001c5b342e1800e2af2164c00718050aa60038ca88543001c64d429d800e32c214bc00716590a3e0038c5a84f7001c6294273800e312a137c00717e509ae0038c6484c7001c5d44261800e2f3212cc00717a9094e0038bda84a3001c5e1424d800e2a2211dc007173108e60038c78846f001c556422f800e31aa113c00714e508860038cd08437001c5db4219800e3352109c00719b108360038cc48413001c68e41f7800e2f8a0f7c0071a2d07b60038d0e83d3001c57341df800e33a20eec0071995040e0038ca281e303c40038ce303ba33dc0ef85db1cfe324c1f58b59261e040c67a41df99c62f14206922101e22d620eecce315b217bc0ee839f075e0ec462e8b5901462f141f69575197a530406d8c9283bb338c21688151d9246e467a80f10207001c5ac8415076248645e28cf70be217642f78d891e2a488ca6d84b90b8a02ec0ee8ad92bb232f46a684c1020507760038cf70bb2101c10f81691e2a030c2f88e7f24d2324c67883eb245e205440b929d1072211c2cf8ceb27e2420ca2140f181e233d40038cf703b3176488a40f1882a44ac0ec8ce3115a1f4c52e8b5901e255bc5e241d9800e338c20a912b115a1f4c52e8b59114e211c2bf852b0a9233dc2ec8127235e101c10f8cf102d2174429f8447271233aa0ebc5ef1c8507461e489010d4236aa0e2c0b7029252920dfc5db1dce028a0dcc3ab09b106c62cf85f1229506be2f6819f0b02485c17c874d248106ae4ca869107b2208430f41a18772081a0c3c05b08e1022e09e807f00a60f1400a818712e20cdc8ca91c901ca25344c8808b03fd060e435816f89ee424209fc5db255900b6003802c826b175c7c54127800e00b48878185024e068409a8b6b02de0c247f585a5185a05ec09f818282df17643be9389187605bc6164135874a103c7f585a517a61df409a91f91d49068660d8bc10efa33d450f8e711b1e33b20c2ce4f024d) (ReplayFast.packedGroup 6 0x176401645b7a62e0b747c1426d84da3f042dac03302a916c62eb84c12b7d16a62d483c301ba09322d4c0d501a2094a2cdc2e50b3648f40688bd08b4f33e49108bd08b471984805459d81a617940688bc886070c0c0ba8bba8b37034c91e458f88a64944769458d881e104c106458b8b8a36220efc2e703be0e8c19442458dae4e2c12240d381a6035409b4585a3a6028a2bdc5d30af5160e00395b7049915ee1f69347042205ec19045738dc2279a2b8c4c105aa55fa2b5c3b72b69158e50790628abf2e445c687b116ed15763428df3266d15362a68e8b0e1e3a122a6c70b0e1a3a0a2a3c54308fe35da2a1c53d092211f46b7453d892a124c37d45398e1638aa1fec3fd2b1514be4ea8ffc8a4f129434f41d183220742291cdcd0a4634fa292c46d08ce16aa291c1cf1b6514862908de70c6e3772290c63b0c72386a28fc5ab015611b499691ea8a374f047fc4515a122552a27fc64b136d12de3978b1888f342d4a2582d888ab040468a42f3880a1b4482742d9a26e115476f931a841316fc82341bb8b4206165e7810117c101c616c806f87ae2f740c2801300e2009c10483b1080e26a461b85ef00de06ec17f406f881e16541d8817507d252cc39782f313263f5c3dd88190e7601cc03787951e2e1d8a0ddc071004e0f5c5ee8209080e26a461b85ef2bb2334c2ed925f1dda4a5a038c2090376546c61b83d717ba44a465583eb0bb6061400985ef081e15e409e8a47048e0ec468d922f011e38d42cf88150e6e1ce40cc819d0336344476680cd258a0bfc8d6854b02d20abc3dd8cd300e2197c08987ea87af103c0c29221002506ee0c280130412463c49f8bdc830b08240dd81851a0a17641eb41bb8f0208220c2c1bb1a363414104818505fe46d45ee83ed081e44ac457881f283a13fc6558eed19a506ee01382091a0a06ec8878c36837708240c282ff236a2f741f685ef2aea06ec19a83b919a64274949873718e610e61d7808e830b0d040c282d984121e04682418585fe082416c818517ba176c1ebc101222a346a16cc209084606fc3f98bdc830b082c10481d9024d040609e818505b2091c08042d9805a174c0c285ed081a1cf40d2806922121174156c4b902163dfa0c2c02d04c6443c0c242a58a3644aa0d2c57f0a563dc20c2c2a5005a15241318185171214ac2bf85d307da103c2f5873d225601a445484b90bb21004791855108ba014439685f30a064edc092811f1c8e57441b783c517e90146207912b11523c8c37a857f0bd614ac39e855100a21e5445388470b66462c29e875d075e069432c84791df9098e1528263163e4c645c44263827a098a152c02d027a082c1238287148a0bfa080c02d0bb23d7c2bc802d0bda103452282ff050e100458585a50a561cf48958bd7114e22a44238f230dea15440cc845d07720cd42f9810117ba409c7dd86b7096d040629585d1088e040429e816908710a1e8da94490025091e013802d04c6009c1239129076246b40b489e3180a0faca904247971210341238a5c850b05d417f4263aa36009a127c3fd1449009e1eb8027153e065c74b8a8a832f093c1eb878115c60fb40cb9520849f009c03c8a9e832f009c54f83d70762443c53a4079a42a125a013c079004e2b8c0cb87f31515065e0cb8a75004e0d0405141b98b1206e2116c5330325081e20e824e832f009c03c8ae3019b16540ba872f074610341f485ef29660bcc92088171032264c3dd873b033a20043ca802506a61cfc31d82a480f31e041eb4027804e2b8c20b8ec505fd009e20a82ff11ce01e454580cd155e0ebc32a813b102a1cdc39e8ecd1d92125c92492210ba629d41be8dc11ed6009c0588469159903360668abf05fe01e454583ed076e56d40b487ab26c1033603c8a8b05fe0f5c0cb8aaf14922b34acd95770199065e03c8a8b082a0f5c497941d019b363c577407985fe08b47ea80cd07ae0bfc8da8a75045a4ffc24b84150bde081c0cc8078819b0bfc1db819680f32abc39683d7236a29d41d8859523161cdc1cc909d019a20ac2b980791aa9065e1eb82ff236a29d41038199045a1cb419a93ff092e0ec42ed84150bde1eb40eb8ae90b3a462c39b8399050a0a1c76f80a704863f6c26381972122382a116c3d705fe46d453a93ff092e16542ed9371066a0ec41ff8415027e436c0b4822d06da0edc557826305ee1b8c1bd93371eca20546fd90a70ca1098e55783d7157e0fac6fd87bb00f3167c03c8ae8845b030c35c82ff249a0bec5248abf1b222b32103d4411d9a20542f783b11c6a0fac55f8595075a49ac16c8aae83432924116820703422aca116c27f0256437c19283e30dd23f248d0839f1db9081e94088150a3a143c1709149157106860d08207081a4e440eb8815019604342154207988a292413f8c8b07d20e8c33241a18846128a09bc1a116f248545d385eb045a098c09b8206845b06845bc8f29173e098c0d08b790bea100420f921525761364967823484570ec4a9041a184c6081c0d08a7b0a2a2eac131822b085a20548a48517174908ae0d08a7b0a2a2eac9d68b9d074a0ebc28f41a184c606843be8baa8343098c0d082078f022e820d0c1a11746081c1f48b9f04c617642f783cb0e0e0ab457d822d0b422e9c291912b16322e94456872d0a421f4c9b8822b02160cf2116cfeb04c5068610383e9173e))))) (q (q (q (ReplayFast.packedGroup 6 0x8bc0568073079234d21a1c23f005a1fcc2594333a42a0e5218ad22f29660fac645430f8b42463c66d8a090b4217c411f92c10f7e1f0c4248ecd249251040268ec902f61cbc2e885ef082a4a7443787770a5212f425d873b0e724d642a284490ea60cbc79a41ab992a322c5228ca082b720e42e8880b09b6056c296844882db363ca0e4159a07a17cc2ed8159098206ac34041598982269c340406f881e0fb4105934703da01bc215413b8ba608fa037c8170f8208fc9a3813d2b4a1df403780c5019e47cc1f68211144e20547648423225600ac0879215185504562d38012821f3b2476683ed2492510494a91a1275a01340ac87390dd604543c8810e810708fc2f783ed039a103c21185d30fe60c3c2f1837d0276370471a942b102a166c39e873902f205b47668ec9164e00ac92485f10b4221bc02680b10d4e1e442348083021f0ccc087430f847e0fb4207842b0ba60fb42078815102e3b347648b270f824924a20912b2b4a0844058804d02b205e49c6918485e316ac302428daa362b6a12cc25905d605ec185425982ea05cc128424d849a371c23a8dc4849b11fc2448dc2847f09641468b810f022f1c11f82f1177a2914a598bd3102a168412642f1847e0a345c08259082a17bc3be8bd70f022f1c1dc82f114922ec48d18a290dde4eb445583cf07d62a0c3fc83111746027453642f184b21df45eb8781178e2e4c34f83af224508fe1468b8104b217bc3be8bd70f022f1c58183b1141e2ec411f88151d9a3b2496294412342457408581990dd21cdca398223172508fe1468b8104b21df45eb8781178e0ec45078bb1082a244c99b823e851b096488782590f022f1c58191ab242a2f4a126c2590be2445c94e423f977a29245c9405fa25246d402f42238d3e4d7a0d3d17501f60b620d1c02d03d1065e1fb945920ca18f42a3416b8006038416b8417296e1efc9cd828d05260fdca628a4d07ca4b1c78d86fd01861dbc2e4816b242205de28b832082d7145c12940d98196000a057d28f0645000e178834900060f342068007049a0fb4057842f0852205c3e088151d923b3421b91b9005617dc36392490786160c08980d927da11a2057c0af0626000c00382f106920f34206824d07da10a440a8ec91d9a1e142f791b92856510401586e90332134477682230db60c52057c003000e0bc41a483cd081a220c1264003849a0bc4001842f21ca0c4c1a4877f01c2470411b868502d6089c0b880af05c253e48718a1682d70c4c1de81a280070934178834900060c4c3bf80e10bde08fc8a1411582ee05ac0b893cc80070934001877f032d000e12682f106920c3c21b86ef12be441c7e387c1022a044c1da8417066a06641c983970cf2174c9de821102d205e40ac8a330006181c3d981a6861f0cd41da8417079e17bc3778fc703320e4c1cb82770e6e08e2178c24d05e20f341f6800703ee023c39e87c885e31dfc1784079a76201e2178c2f103ee038418788a7112a450c217834321ca0c4a1a1c59507561cbc899875f145e08da187c24d02e6174c0e68847061e0c4c9758078861f09342e9830f0e5a3bcc03c430f876a0cd41fd841b1466511c1b692251eb2063cae7907d0cf248542e28747211e188413f911f11d10bc66a982268473104c7b4877a84470b8412683cd04460f0a109c213060a0fb4128421387d20fc413041f78bd601e2069c1051b0e034c2d482a883e30b24a08813683df0d54a08825081ab16a406a941106b503863c2802d01c20bc40f7861d03ed07be0138239069a07c417f8519042608e41a681f105fe07bc0d1d41f142903860f881ef05fe009c1d581a302ea038425f81f6847308e46a982f084730d74a8d8027242a08e20f8c0cb03e10a761d582fe847307dc06582ff071208e41d5819901960bfc1f8895684730a7411c81f70f0a032c17f8389047e17ac9d8899b04250a760fb80cb05fe05c409e81cd03de0a4c1d38073068507c6016802683df1e141de83bb05e208e401681a3804e032c17f8175004e032c17f872f0f0a068c178859527561ed43db87bd0f82226c9e788cd07ea07dc4b881ef28224e441a641a38f0a0fec01380cb05fe0ea414e8413034607c40fb41a38f0a009c06582ff07e22ce4a8b93cf0fca0f543df929f082e068a14ec78507f6009c06582ff0752084c20c81f103ee0fc459c9517279e1f941ea83d10f7e4a7c0d1c3bd03460d320f8c02701960a4c03f848f1461038611c9411069a17bc06582ff07ba105c8e083bb042604447089109220e1f343e7873b0e721bc442387b90f2a038417883c707020a72070c57d01c21cfc3178878815f1e040e68685015e0c3c8e381f121fe0942187c6e30d0a02bc3c081cd0b8200b43bf830f0f0200b4371877f06f20d2435c8dfd0d7a419491d8959085d0c3e34280731a6637f46fa8e0306ea3fe49bf41f1839a471c83640af8f0200b43bf83fb0eca07342e0830f0dfa051c03983e11a6637f46fa80af1ff607c4180430f804e08dc342814705ae10bc377830e86f300b42029153046e105c219831307561dfc01392150fca1cf487b8e0508260de485d842e8b9f36f43878dbe8a8f48ec4ac454385821a7a29ec5430a7a151c6b645cd8126433a2e5c2cd228a0b0a2e2c6131375170e09581508b8317041d583a9052d170614783b3061516fe3c0802c8b7b) (q (ReplayFast.packedGroup 6 0x68c1fd813d28520b9c8a9822f015a2232023c0470f02044c02f804722f607a408180e1282212cc1bf80fb275a07748e080f881f7044c02383bb01f5044e30e804682071dfc02340fb80be011c8bd81e9045e0b9c03980ad019612cc2ef8ebd043a34bc125810281f30b9c0f4822f015a01cc1d38d54808f0054023805f12ce0ca2023c01501f233fc02f83290b62056461084c10be62b6c0df8b5b0bbe4eb49ff8cbf19f6154c440804681f300543be832880bf03ec00a805f19fe1df407c40fb8f0203e600a832900be020e3bf80e080bf017c0f6802d0a2e07a202fc5db080e087c0b490db018600543c08cf91412020c02f8cbf0dde145c56d828d2252308464a85ef23463f1c88395d305a2229c455804d022619fc8c788470af2133c355815a80bf176c203821f02d200543c08cf91bd6308420a85d100be46d466d830f27de33ea02fc781002a37ac61085ef082a017c64a85db080e087c0b4922300264ffc2ca8cfb01e24a5c87580f919b60eac3978adf2316317c39b812b0f4d03e638380151492088c62f40f1a4be5372041c781002a33e435f8c9522522b6c02f8cbf275a3a5c610405f80be2962023d1751e5e14c437080f90a1615ca00ac015008e077c04180c18efa009a041c333008e108c060802b01060fb411f81df037e00548d58b688183020c1f6823f07d20fac00a80fb066630c465280c101e103ee04183ed047e108c0ef8047037e0fa41f58015044a17bc09d80131ea61df465280f11dda3332041c015008e103c07d81a106662ba461885ef2aea33340418b690762165491084291c6a023ca15823f102a20640cc87370dd23b343dc92c5021651cc63694052755020e0ef8047084606fc04141a181f6077c3be8015008e077c5748c310bde55d46669149102a4cdca598c6d149203c209dc015008e077c211877d186206fc5b4883303bd03ee0ef8e9701f6077c11f8015008e1df4574897f07ad03ee11f81df0bb200540238f3f00de1df45748ccd26ae329206dc2e32052076c951406f8dca10140d39276802b00541498707044500560238015154e01bc28b8c6880df011c00a840f03be108c0378bed1e7e314406d8c4507d6507451488150bd61fdc01587fb2471036e00a81df00de2fb479f8c51081e3af411f83ed085628a440b85af0f82188cad2406f802a077c8a488152b4639c411f894f18890056023801500de08fc06d80e7102a205c76487c101f604ec54b928f17f904ee023842322c21f2207dc40f047e039c40a8ec9008e077c21186e5225600ac09d80fb24a904ee0ef86e51e0204562eb91750c9614ba073c3ed27e5036e1f6840f1446077a037c015008e103c0ef84231d7a01bc0df80e7275a036c63f8b372292205448981a081cf045475e80e717f904560ac81de81cf103ca0e88170fe220543fb83eb0e0e077c2eb85b101ce302c91c810b0aa615c2073c4c1080e154cabc84eb0d72030c07c80e705de0b3c20e83e51e8e0cec237857280df3af4023806f156e2a5c06dc40f02da077a037c4071352077a00ac015008e108c06d8013235600ac0379215152d01be0ef801501b6004c94088170f8201bc11f84071352145c615406f841604ec03740db808e103c0ef8423037e443c11f8a9726e630aa00ac0470bde036c08a93ad141e28a44818ad107620fb41f58335002608fc00a8ab6822b2b1428b8cc881b753042f7840f083a292413f80db062a20547668ec9292a08a494a83e326c9036e1cf83a501b6322a023c13d0462011c08a81ab05160bb41a18c9f0ac60ebc1d28c451492322a1a1d45b05db08c402383ed051617bc51481ab022a1c1c09e8cc918fe158c1cf83af07620e946288013196a027419a825d25564f042e5428b8356045402383ed0462546c20781df17fa30ac1458c0b0dde28a44da842b0bd6205c40d85d9185a1f043cb91152bae1f44009816917da05c42b58c1685170454a8d945b17f906ae08a951b0356409c5fe41ab83be011c1f6840f14450456118840f283a2054764912b008e287c10581df084606ac68685d9222a04520d5c1df0bae103ca0e88151d9244ac023951b229230b488a9221162d011e118840f0356507440a8ec903be08fc02382872252176c383912b1ebe46b478a91af02d2030c00985a119ce46c48b541ab83be08fc02382872252176c59b8f5f03be108c2d081aa808f077c11f91290bb608c4a8d8707081e46b40b483b1069a15e40238bfd0bde283c9208c7f03320bb41f48c8b0a9629248b3828b0d3e31141af8f6485db077c89482312a362ff45078c7f081e05a497087ba808f46b48d78343069a15e41d88f15018605a4118951b027a103c1f5941d0f76206403587b903ca011c61586bf10e23f9c6054047808e103ca0e88170fe2205476483eb1e2a030c3838a0f240a46840cd8651164e11ac7ed82d30d721c2429c42d385da0bbc01182d31e710d368c781de868707348f781de846308c4199c77d03bd08c609e840f03be17641998b6907620d0c68a834d047e44a478a8ca501be0fac21488151d9208c461880cd234203c4374919e869b0ccc49f8b6886874c64123433383be176488a845483bf00b425981df148a0cca0efc02d0966108c0f480cb0686028c173840f122620547648ecd03be0dfc96c94412492468494a81dd0332042c374873728e6) (ReplayFast.packedGroup 6 0x1f1c0b08843022b189c08a41a185f60684016877d03561b8c81380c305f6015c0a580130f02077489487c7048223740228153010e01641e4888f03a1011682680450d310776016876505ee0bec36885f30b7a1014008918103ee4b1c178802d204e004c3c091290b7a11947af945b03ba03542b383c906ca07420eec0131bb2028425583c9054607420a5c6e3035600b43c085b9204e44a43be85bd080a4e2488a814b03d2021400a8765003638fc09381dd0a1e33720eec01503ba2f2c25b8b7e83bb00547a2850f1a01015e17d80c3005a1e042dc91290efa16f420281dd00ae44547af81bb0eca021400d8e3f024e085617f8f451a1102160428e8c80af409c00981dd005a1df403882fb01861e048948057034207b617f8285042906863b283fc80af00b40f682410f8e409c00981dd05ee0bec37181ab0be61e042dc877d0b7a10140d091eb08da005482680d5049a021c02b82851ebe147ca63837083db409c00981dd005a1df403882fb01861e0489485bd080a1d9471f82ff050a07b44ea8215830a17541f882150f86212410e83a31b8108769758d0883ef0cfca5d838f20f507b62f9918105e1077e82b90b283bb409c01685bd0efa06ac37182fb0d7207a400981df02d201c417b80c30f0216e489484051ebe15e43b281850baa083c3e187b903ba01ac0e281eb076616ac1cf9555007a24040af836c83bb05a42f99129027a0b940a987c702c2057c2e3884309720774313839d1082064479d834106da096c1bd8ddf04f2375a0f4d3891ebe07ec0fc85cb02a61a7c3e393fd01a9077e0d5802d204e1df40388df7005a16f44ea80788357409c0d586e308b507762ea8435041d076e3868e568357101401690271f1e26da0d3cf0909fe115a0d1c005001221dc0e541a1807a2c320c5d1a70aee14cc3e34177805a020a0b5c5bd0bb2020a0adc6471ee904ee016800281af032c06b83cb082a104c1aa8697242a4a3418381990bd61cf402f40d782761dfc065813b01ae0d5490a83070b12032c90a8307225622a4791873d0bd603840bb85fb0836177426085c70a52155206bc0d70efe04ea06bc20b027a073409d80cb02b60c8c06880d70d2e47046c3828f273222320adc13b0196082c09e80d70d2e47040b5828e8277032c09d8355060a1034910413b81960c1498c9215060d04ce0e68302822b34dc2408e12822710343dd4103896a040a084d42b04c1040e29e801481f7103c08140f984a2291413040d58962121400a40838196000a03cc4470029000e03c80f9044e000c04180d5079a103c00380fb0e5a040c90a897081f7020c001807907fe4aec20f80d5066a1f6c3c294010bc21664274408381aa0f342078083044e001c001807907fe0d2407d93ff02d2062c4b88595248206642f08f15022610742178a0f01c204543ed810928023e6405d86911bf5045606a834901f6089c00180790b2a0f342078007010605a49208199022610742178a0f01c23c549ff89710e5a0d8c39987312316382c31587371fa64ee48fa411380063c5406a83cd081e020c0038079066a0ffc1f280b902121cb41b189eb2315042600185e101aa01e41ff87db24364a5a07dd1ad000503e68e9800281ab439403c40838bde03e203cc0fb01c2035403c80830006028c38a94db1e2a04cc008841f1fe903ee04183cd0626000c051822707460fa4207842901aa07dc04183cd081e01e440a8ec90ef203ec3748f31085d0356189808300060f34051822700f20e8c1f4834912fa48bc75e802b102a0f0c06a850f2722005206ac083079a0c4c00180a301aa089a081c5eb0e7a16248c5407981060f3418980030146089c1d183e900f2040c24b8ecf09a5040e04183cd0626000c051822707460fa420780790852205c3f888151d923b3420382e1242a0d2494a91a124921c54a6d8f15235a1cdc374810b02be030c20e947307ca08dc167844a80f30b8404183cd0626000c0518227074610bc96588151d9201e407080fba286468c07cc1f7069101e63838083079a0c4c00180a3044e0e8c21792cb102a3b2403c80d5819a0d22041c08306261cbc07c82270b2a05d40019411069203ec1708103234622a43ca913301a9040e001842f05ae248207dc41700062b7c538823681f3187400140dd8bda042206aca87046d01a60618f2101a9017e9fb93bc808f1c34700401f8756162439e85eb003d005602f80150652176403480471f163082034c05f002a0ca40238c21221e16ac02f8015008e4854610404780be00540348cfb008e08fc06e8adb0ba60ca407c877d19fe4eb465f91490f7e47cc9608c9505ae1b947808eef022903e600a805f06521df400a805f01ba2b6c67c851719fd037602f80152a36308419485d901ba2d6c88a8cfb00d303e42bc852b008e08fc2e9873d082a17bc00a805f065246e488480691152042c25c8f230aa211747bf40f9802a017c7f5832881bb017c00a951b184210542f7813d14120ca4023823f0efa33fc07c8cf90b2a03ec3df87c51d9a3b243fa9441249246848a18777033201340cd810b0dd232fc39b945b28e6325462f83f301ba1afc1d982d321cd03ee023823f00be0054194951b184203e467c877d19fe4a949608979192a3bb40618cbf0dde479488340f980be0054a8d8c210652011c11f9027229243f464a405f8f02))) (q (ReplayFast.packedGroup 6 0x193c0ae800d017a4bcc1ab90d104e906260b188428117193c2ba808b25b903f66ac870d1ab5022e0c4813d2192010433d80670c9e062c05b801b0116139407e92e7108614d427e86d281fb010486481890316022c2728067016e03f44858fb2811704f40098f99011639aa0c5c64f0aea352a0c4d0c9056237d432785751a9642d424c818903c237ea0c4c1890c9e15d496e4189a16a126486482b10c9e15d46ab932112ba34aa0a7c66d01db05bc238407b9be652ca021c093010e006a01fcd2d03c207546e8403d807a03b4278814f00860e7c813802d007a03b48b180130f02101403d8041007e0bf448e8fbc829f010c813802d007a03b48b180130f023ef401e8005080a06249188043073e00b4076877d04ce0bf41ed851b207501ee01e80ed0316053c021839f204e00b48b180130f0216f406a8fbd04ce01ec1ed82f308ca27b20c5c043073e00f4813802d01da458c00987810ed63ef2064c84302de0322021c03d01da010c0188154808700f40768043006a0552021c02d080a00f4076877d0f02458c0c7830107b6010c04a818b07921d9437b418f81da16d20c5c0150d3e062a03dc4050b1e0054002800901aa01ec0c6c84302de552a0c5ce07091238320c4c0ed0986062202bc50f002900f601e805702a104060ed8e0c818f0b543f6906e80ef4ffc5f540599852067c68440578f8e00b401e8fe9035617cc3c085b9204e44a43be85bd1ebe05542bc806b00ae1d9402c8169001a05840af81f90b8e210c00984f900ee04041cf81eb0f6e1ef43e0889b031a011c06389d50316005439b818f0ec1011e0238dfc831b12ac2a1410182aa3fa46fa8f5f03f2004c09283b3031a0404802911f053904064ea80a118ee0404633418d82563d7c0fc8013076605a40929129031a40142af89d509560e4c1d88dfd0812318463187570baa16ca0c6c0a1002a063c6fe9533073101de01e8155005a16f47af805913ba07e402b86b92252064403b83831c0a37f43a49010818f01c40c285d52bae08446148d090796545203bc03d02aa00b42de8f5f00b2277409589d1273e38146fa87511bf9016602b81ab0eca380c3058da880af00b401e81550b7a3d7c0d590270efa0c0402c8057057e1a7a02cc1550956015e4d98071008b37fc3878dfc807b06ac016877d0b7a1014061803d136e015c022812b029201dc239938913aa063406a93e900b219a47ff8fd90e0a1cd412e8a5280b3409c009802d080a26dc3c091290efa04f417281a100e201646fb8341073a210479d84d504b6031c1b08de4834337fc3858e00831b409c2de802d2712004c4ea8f5f0f0244a43be8465093e13dc27e92b7120a01640b3c18d1bfd01de01685bd008a3d7c0a481ab00ee04540a5c16f0b55045608a801480ef00b42de804502921f1c0928057080a00f44db81ab0efa445403b8513242611c485980d480ef04942de802d222a3d7c20289b70efa1a7c06a884308e214d47c09213077207fa022c057005a101401e89b70b7216f47af8153008a4e2488a8085012202740f986fd0a1a059a022c153005a16f47af8057080a00f44db81ab204e1df40a58045028e0b5c16d80770942546428240778026005434f8076808b052c813801302a6015c016803d03561df40508015008a01de03b8dfc808b00b43be85bd27d2011203bc67d00ee1c3c14284891b59063e2448df68297054c01685bd1ebe015c202803d136e030c0d585f30efa1cc4399814b13aa1b2c3f6856b1fa2147a0a5d51b0b7a00b47af8153080a26dc2d584a11cfa17cc2829229120a194c3988733141a12ac0508473204e004c0168405136e1cc439985050fda16f482c83591ebe15e40a98781204e44a409e82e51c0a052c1b0818f1c56385c6f88e1f09aa11020c7c7511be9052e1a0806b1eca37641b5839f1bfa18c412a8f3b10f653f40ee81730abd01660f6807080af00b42de8405007a26dc02b8059029644a47af81532a3607e47d4819106c60da476183e127a9052e01685bd080a00f44db81ab0b721df409287c70292058442180d502964e2472392268297015c01685bd080a00f44db81ab02921f1c0b0884301aa412c4ae8059225206441b1839880b300b4202803d136e06ac2f991290efa16f402c81250f8e05240b085c71086131c06a93e9056a19bc0f482430321016602b802d0b7a101401e89b722523d7c0a9951b03f201647d481910b5621741b183691d8602841f082d713e9015e01685bd080a00f44db9129222a21740a580570b7a00b488a8405136e44a40a989d50566064493e87310e663674365414b8b7a00b488a803d035617cc89487c712ba05240b0888110861504263819101aa19ac4824057805a16e4894877d0b7a00b488a815313aa064491288d706c61ccc1b481df058900f6061802d0b72409c89485bd080a0bec17b8057029606843b281d1038a00f44ea8191031e489419b8b0511ad00f601685bd1ebe101489490270b721e042d5951b0af201ac0b48013007a028425084ab02be14140c8836d073e3df4a6381dd83d63d943db855f03ba1f042ea820e83a31d9401681a101860bec02b814b05ee06ac2dc91290b7a101417281d103ee119c00d8161043b210c0a941f7827a237400d819102be0db41bd85211bb237e469982571bd107766378c6113c62fba0e8c01502a6) (q (ReplayFast.packedGroup 6 0x193408c40418f0a05dc03f91c70e5a010434b841108064ffc1d585ef082a08648b2921302ea165438292412316066439b92f9277501068e384070e020b5c0bb84190082051c391934b0fda0a0c010406986820b2413b843105f601a46cc86bf06b6177478a83bb06ee45fc2dd826e80d304f4068806906ed09de17e935305fa0fec98d82c907de0d0409e80c3056a0be418482d108261bbc26083032286229c45587f10ff20ba4188824904ee519c1618281095255fa181c4c10bba0d042f587e513d21c1c7d3863f27b2088c73742fd8a2e0d6a17dc3bb05690be6a478410856b0b241a0826f1f8253e212bc2570446399a155d2a3002503663c0802d0f02036417c80830616004c59c8ebd05d503663c0802d0f020be421d80d9282210f42f680030afe05dc185872f2372037445685c10fa638448e0840281b31e0400182f905d603447a280d9061505b6030814e8253175c0a9815500ba22942f984c129a1014615a8b6301c2004c2eb816d161604a459f86e51e0245d492a872d00760aac112806f0ba601445b981c724fe167c2b742ab802603840948b3f0dca4954061816d16160ad45b18b1f22921efc9a2412981c20ad45b1801305f6009c0948da1163d04a62f98f2902520aac81042fb82da2c2c15a937b16c505b607082b516c6103c0098ebd02b22cfc0b68b1e856b1e04070409b866a491413f8945288e026c8258ed085573fdc2d88f971fb23e02154cf2b208a3dd40aa4195852e0c2c009819508750316062834481a7034c0014237807e08da129c6290b6209f429a87ec846f01d403c8d62844f34e411b8d3684232ce41304203847647041bb420180a625c20edcd6b046235d20e2c2311ae506d61138d3c828f10143b2814682631c9c3a3410f8736043a08ecd2b0a9e34e2027c6a3009e19841868888821f21ac1cc40cf9c2e03f471240c581464b540bb8321007a000c211840f018a094c0ed8013122610fc40a8ecd242a04c41ad92d9044103160bb8321007a000ca5988170f8215ea051c2b50026028c08e8ab908460aa40e2916f27e5028e211811d15720aa415a8013038a04dc2e9916f137a205440b8ec90f8245849e795a50422329c64680cf018a05a42f885a1021e2ffc0da820304020f14051410f9d9245842f79575252a4684087886f0e760aaa15ac40f05520ec49108595026e23ac15a8295191a4a0440c87b9099607aa15ac11d157201ac01f82b511be22ba15ac2a922c22c34653429587d240aa08ec2a9023a004c14a877d00e1047608e8c81056a01c43be82a8823b07341548f29023a2ffc17d8287077245bc8aa42fb8552047464682fd237e0bea17ecc8d12aa04da08ec3a5075e323408e8c46856b0ad42058295055222bc40f86f3191a0a1c8b7842a856b1bbc15a4295852a1bbc94088151d920ad68d082fc852b546c5ff8c8107620ad445688af0fa6207c9249441075a48bc0858199188e183414a42b5aa362ffc9ff8ca719020aa418185db07624684374812b231e275495491eb0af2088c26482cb056a3232181c3b1026e0c0c40b87c127d90c0e09b865505fb546c5ff42fb948a329a17bc5250a090b8e2eb82e322ea126443f42f587e6135a179c36f028a4bda178c3b725f90bb62088ecf04310b9e13382291c29028e05181fd1fd50b8676a8f5e858b17cc34640a39aa6028a159d5210609028e1cf83b9077a0acc04f80a30426000c162830506aa09442068425102e1f049a383210ba64a3cad2862306450b161dc83bd0566027c05182c504c20d3c1708b3900550b861dc83bd013e028c1308559279d0b161dc83bd0566027c16282e1081e0caa170c2b3013e0ee41de82c501460ddc20688cf102a03e49c8802a858b028c14782c504750b5690a8834858b1fcc13542b58e5e01ea159c1fd05170a2c6fd42b184c22ce4182407d88e601f2152c4730d110a8e239844c802b123400a428d8a220052145c59100290a0628e801484f3122c00a42678912005212dc4930029095e2c3801484ab120c00a424d89020052122c47f0029090623e8014847f11ec00a423788ee0052118c475002908be24a80148453124400a42278d0e0052111c6830029087e26c8176841f0ebc2ae41f7880211e20d2c40f034907b616b859883d304cca5a41e18bee0912012c02509e5077e20782a483bb07347de41db8846028a0e8c1490501013e02785a2838b04f40df4029827a028a008c011005105ae0b58904835715a4977418f82d64dc20c5c4131cf5062620e89c682bb0fa4499411b8b3e24aa018c5db113200c477240fd890e005205ecebd0025022e72a870f1ca501d62c9801480830b5c1fb841907c900fe03a801480030004045864f0aea00fc0a98002807f193c02090b50be63e4c24c8604801b3e4c29740018002496486490b522a2432485a808b218200fc27d84990c0a000a000c64f008247fc86490b50562022c860800d007e133424c8473052615d400084fb0c0900fe2eb84e502b9000627e871b01c2153407e803f0001003686084cd0116010485a849908e6432415882930c9e15d48ff838b001a02f40b184fd031216c4271871b01c203f46ab800187be1e8c00040bd80820e2c1c383912182022c85a849921920ac403391ff003602f4979818b1f660d9c08d418b816e0bd481685d702bb4544001400d8082) (ReplayFast.packedGroup 6 0x44c00181bf02832ce409b41098f0206fa041d1b500fd014e04180530f09034e2f5840f1d824572041cd53005a020ca08819104b2485411381c880a70424014c13d0efe001e02980830052001c1858305242a128a014c02900a6034c91f805280530b5402940078106000c014821300a6050400380d384221f22003c0530106000c014821301a60504003858d263a01020a0c00705661f22069d31300a7020c0ab82130082014c0158003000e034c182834f028205a40bd93cf04d61efc3e18f191d9a200c15092d906a6083412489f881a7103c2128815102e1f042bd889701a505a6182834f279e17bc3df8ecd14863844106415780a600ac001802902ae0d3c1a384150bde46b438a8141000e53742ca823b003a462c18481110e6e3ac48d38fd31b45055e001802900a646b4a6d800702d253740ab823b003a08dc1aa830b0bde3d4a11bc40f07d210a440a8ecd25b208da11dc4070bc21b6c4d64237881e0fa421488190f2a1ee4383843d0e5e264c2ca93ab0e7e1eec0f2875f0c5e00fc036873b054a407c0d44053846e014c11d91ad02d229141aa89e3061508ee1a793ff068d08de1588213000e291415942278afe1ea210dc89101d6413210cc2970616092c21d40d781ae0102101c5d72059070e272893083070a041468070829f26cc0514015844e005412a8e12825b13d42d54081807a02044db40eb8c7a18fc34986950c1e03ac070812d00e20a3401381c301fa135413c82311c42060c1608d790c06054c493814e83070384146802701fa13541188e2103060aec1018ea91f9a0e6c1cc418384f203f46bc86430c06060c0a94203810e389c7a68e0e838719046fb419d9a6e0934709417f84f234fa096c6410d2603ac070863d0259028e0518c9682271e0400140eb8d2a0a0409d86950c7a19042ec8f5f1bfe37dc3858279046238046998df909ea410a048c091046209346b340919d1e09e46b8404d8b7e0132044cfb32376210c06a404d8112042c026951b184a17bc2ed8e7f1932024409586b119850226203804d012246bc68085db1cfe326402b88dd2aaa065c8bf8c6329f2337a026d1af033a05fc00983b1012246b4a8d840f02d205fc8c785790bb639fc0268c01141e320c095815300d61eec1f48c8f032e02242d5404d812246b4a8d840f2522205c3f886bf1e2a030c4388169231e15e409e805711ba065c0758157009a45ac60d404d87d60bbc11e85ef2a9a044c026926a833b463c2bc840f0bb639fc65383eb012228e409e8f15235a030c0b4951b186617bc0bf8013076239c451492412a9a50ac089870b102e06740cd87f105a505fe8d68f15010a26c2048c77d0122546c61d40918bb639fc657809102fe1e04684417f8bde073409e83eb019a0ec417f942b032e1ba48c7812505ed02461018f1501be46b40bf80910efa46bc03888eb050e0bfc3c08d090e5e0e948c785a503f601e40e18e7924263f6a101c77d16e5013602682d283e3174c5e441c5ab160f220dec1bd1a6e099c69e41bd845e06f20e1c1c304f2099c6b041c39aba08bc73b41bd84f2385a0cbc5db0a9505f674082ae82e30ec408c952081bb34242bf80dc82bb30244288bfa828f051c748824d1ad1051e13c81c482330fb41f58136822f430c8448154819f0b9c067410d821a385c1188e1e821b099c1228e128213546c00140f99a86195206bc17101ad034e9e78354808300b402080030196034c1bb921501f20e32069c5ef0082000c065821304a2034c09b82612aea086ca60841d04760e84902810902161ba479640d381a605dc12840d3805a0104130840f07d60b940038a45084e0e3440a921506ee17dc95e80d281cb042c76b404180820ddc016877f0006038407293ad0406086a072c0410efe00b400180e10d0a05dc128829306ee4eb410d8dfd032e04dc86e94f88083010411d8d5305d648541c685fb0efe0384898930b082604e410d40419aa60bac90a838d0776010410d8139251a09fc76383c121be070c0de83250e6e094416e801b0dd24c342f5867d0ee622a42c483ab277d010690a838d0bd6354c175877f01c2450c454879502ee0944397817c803b05dc2f08407238e1cb400e804101ca1dfc0018029235a05a40038119021a000c014841d000e0d1c1a7830505420fbc52193ff0ffe00ac1a8832d022d04360bb8003000e00a48d68169083a101c2f0810d081e051c1aa843d02ba5484196802b022f0f9408b81ec828f05dc0868003000e00a47b68119879237d2072c785018b0384020801d238e05dc07283552382031414740e5a38e039430e81770f36101ca7c811922a60a5a08cc0e1238e000c034817701c2187439685e10bde10548e085c127fe1f942fb9213122e05d42ca8dfd2316490411187370332118c2c5857681cb03840bb820b03e2470413980c58d0a3d046fe404182ee00743cd840700821a5c21094f922a609ea020c003003a010407081770d2e10841f785e1005208342018dff0746488c8d686bf05da17dc110822d0a1101060bb869708420fbc20880030efe001c014820d080639c417685ef244646b440a822d011e38d49c885f70e6e06648ab401da38e101c0bb800305ca01fc020877f003a3c5491191ad1d7a3e3c0728013018a046434b8411041a0fa4917897d102a00ac9c889150b5a4f1411b411993f2)))) (q (q (ReplayFast.packedGroup 6 0x1e470b428984ce1d2470d40ed80c203b2143c12503910a0e2f59395252a4574604427d80523c2213dc719018a014a13bc7191c510566821886902a503c6078815884e705f4089426f806a016c24e80a884d732740688bce809301246fb84d51bfd00b6180802c802b12bc00a426182324fca12dc0fd1e05032e0bc80ca82b338541188e1c80f301e4038401d82b20072101c20300390426084801c8103020400e404d809a00720cbc19700390966170801c84a7094c00e4255858a0072128c2e3003904a6094801c836306c400e4031806200720d3c1a70039036e06d801c84973dfc00e42498b6200720ebc1d70039090e88b801c8413082400e424191a2007211fc33d003906ee0dd801c827f04fc00e4135826a007211ecb0d0039046e08d801c84774e2400e4237a3fa0072116c9a90039089e7d1801c844326dc00e421984fa0072109c87f003908468a5801c841b275400e4207a29200720f7d2a3003907667c9801c83933d7c00e41bf8be200720cac601003905f62d0801c82f7167c00e41798be600720bbc5a5003905ae3be801c82d317d400e415d8f0600720abc7810039053e302801c8283180c00e413b8bb60072092c5d9003903f62eb801c81970074065914b013e03f470e81170462385207ec01d0196452c04f811701e3090407e8e128197032c0039042819700748a5809f022e033a006c00d00a1031601e9536817b502c1e48100801b02f4023800d017a0112058c25b1d45003600e80130bae02c48228f2b02aa00742f980350aea21fc092914b001a129c07840b1803a004c27380cb0276031402d80b101e104ee00980bd09ce04ea065c013017a139c08980cb02773dec06a41139f2e0072024c13d1bb237dc69980491bd103e6078805b0189038600e84c101620382078c01d1f2e030479780c502923d8495140e1803a175c4ea880709de00a489b40d7894e032e25080c5803a175c795814910fd030600e85d70fbe21fc0a482a8817b02f4060815520a600740098f2f017b007400985d71ebe02f40a9812b003a004c2eb80b10b56129424f9175157609f2060c01d1f2e004a05ec01d002602f42f9914b0956086a05ec01d02920aaa057c01d0bae1b848694083803a1df4614830908261bbc041802b015e1ae4372833d17f6042c7da87f90fee22ac44587750e221d24111874f0b3e1d9473440af803a020c015877d061213042f985d724aa45d47b3803b1f4e0032041c01d0efa30a43778309098217cc2f5808324aa3d9c7ec8549204a4ed2041c01d0dca0cf4085815c80ff00a406a4069900a171a031c01d2252020c05e40578306015c00140538d3e03ac34c4015802a34ec70e823f1c290106447944d0511007600e813a805300d4078401d80521e1400e83bd082e52343c2401d808200741a0825900d10106020806301790106031801309821e14031801d00260d041fd85dd22a6065200ed2d500c6032c182830b23ee0c8c00e804107e6014c1de841706aa2bcc34b941f0f7e02ba031c1cd00c6035c0318069819651da031c785003b01a448c813d28221e04034830900c60072034c78102ee01fc3bf80e1027a5044060876500d2031203fc781027a504403f80f881831e04a08813d01f20fe42f0876f018201fe8d6817700fe3ac207cc13d0f021dfca0880f9018a038418491c70dde38040bb8fa729b101a610593ad00d207ba07cc0c10f023af43bf80e128220bf43c0877f01c2030475e93ad064e145c11040c1827a018e3c081770bc23c7c3cf92230bc24144a08840702ee18748a98dd90432018c9ff87e5045a17dc09194210b8d02c62eb84c10be60a6c498405780ae060c013400783b2001a016d545029d001ea14802d000d023e34f83bf01d6023c32d8698811f1a7c0758e2880f700d416c4007800e1e12001c00302262b72001c141153217bc0608a8507da01ec5698003011e0ebc5548a4902ae2b1a047c0c1150a050454c807b15a617bc1f6840d11aa023ca90922f01f21cdc24b8815102e3b3476487c10ba64ef46e0837d002605e40588f6b08d22b1a060c07b15a6000c8da801302822a641d880c1102a48bc1f58ab90efa3bb40138a0f158d030603d8ad3000646d4009814115320cd49ff84970bde0ffc7668ec9288249248ae91a10332042c39b86e91652030492f8ad5055e0b7c26882071196090c9c3816a8183050454c807b15a6000c8da801307622b1c50780c080f7044c0018169150a06fc0098add02822a64206872f12fa125c0eb807a82d3044c3f98adc8283000c0a0878115b905060018141221e004a0a0c41f0846485401580031f564c6454240f180760552066c0030282125c0898ab5019a29940df81370232000c90a8a8f0bde1fcc55980f11562055e51480c081e3485454785ef14923dac5508737087103360668a8f02262ad41d880030efa009c5078ab1081e050424b9219026e101c00185d9039a46b407892970362055c559872f00f5055e91190eb080e107419a890b0c223f8c0be40cd82262ad420783b10006486474b813680f716541d8807b044603320a0c14102262ad20a0c1411566108c00185eb22c2229c45687d302ae2a3c52e8a65037e04dc29581a50ba64f7422e82ad1015055e001910f1d56299498c8136828305040ab8a6482830fa40018141080e26a49878a8e82af) (q (ReplayFast.packedGroup 6 0x86c0718056812f05dc086817702fa01a40b5805b1ec2027404b8057285216140a0819503de3cac0938fae813b016c0bb806902d602a4017935d00ad01a6065809f02fa07f4087809f019605ac04e869f00d2043203dd549204205a411983d901f209cc11b82010252074403d935c825303e40b48127846e475207cc16b00ae049411d40f5822a04b40de400582f20012026c04d12e103ce0b081451f0a00dc9ae408f8a6616aa045c55b039500ee2d580ce801f003c0bb808e801f003c0bd90a90075003e92c800e807705ec045400f81ea00ec2d580f30c96113c007895d02a5003e09f83fd020e003c7a140f5807605a40a980b700ba257448d819702c63fbc0838f8f220103ce22180f880cb05540e685ab0886019406a958901e603d41384065839a01940b18141043903ce045802501e600ec07cc12908b503ce1db8264811716ac2b280d50116430a078c0fd0982230410c40ef82ee044a06dc0890183086c10c405580aa130407e84ef01b603a44f08f9c81130224126822f1c3d001607e81f908c244dc0608009000a1452075c52b02e625e42e9959281c713040bc88fd04310386a2382f281bb05e428040c189ba4942047c03b1ffa184c7c082492185022e26f81bf02a601740e140899a7a091469c40859892310c98c8b2080fb054c0a8805b28f100b6276802c80c305ac042817700c21a7c04780eb013a06dc0d685cb02aa054c01c86de80c316fc042817700c242d408b80291dbe44dc034815502a601f406180f301c6250c04481ff26c6551c723406982ee01a2030c08502fa05dc03081f3021e0432030c17d02ee05540a980d510d6018423886770732250c06f408582ee07f40fa808b010a023c06f408582ee07f4045811702fa03040ac8085033903060a980d509fa011c38d408b877a07f40aa80ef01ea05dc04590b51346464c1e2879e811707f40aa81fb139603f4061815303ea02140bb817d01163fc4060808f01aa0184421954b02ca1d943b695c30112088c72f40c18db6022e0fe815501de07ec4e580c302ee268c820807d077205ac044c17d024e08540dd408582ee05f4045808504ce08c470f81770462022c0be8085011205dc04e809182d61a7a042c44502b202144d18f610e36059c1468070811705dc133827902fa022c04881591ab10246045817704f208c42228765028e024429d8d28812305dc04584450eca051c13c823103f6357c22280d50c7a09dc3a680f08117022c0bb844502fa03e2045c177008d022613c8d3880fb024438781671ab209347bd8e6480d3422407080c080b303842d5404b80b613d47b0402582ee003405084ab004a055c1e4940b011500960b5857902ee05ec006806b014202c40ab80238792502c01280230ba2174c03891af0309009691f84bf0309008e17f81750046342402c81e7274a373a011c2ff02ea008c49e804d097e2f82011c263187500360bb816b1bfe0554011800d0322085c88e80f301ba055c8e383c92816484c3878f491ca50036025802302ee05ac0068dff027a01a41428025027a36e424c84a5211a37e46de90bd1bb101a6011815302d637fc38781a102fe37f2025c02302ee05ac0068dff00d201f40a981a102fe012a034c15302aa05dc0b58dff032200dc09d82290e1601a46ad4023804634ca03ec2851a49012e6938d590e1e0a12011c17700461734025815302aa46b405b803d04ea02bc083404b82a606440c98161027644740444023852605dc0b5800d1bfe37640e98023050a36a2011c6350046054c09e81a109fa37e4025807d0f423c9c79d8f630d7e0a8c02284a51bed073e6e581cf1b51074e0ed815302aa05dc0b5800d032200dc079822903a607546fa8e03008a0ae44bd804883a705dc0c8813b02f6074c6ff870b1ba601a60ca8068845305dc0c880f3223a085c06ec0dd0441076e149817703b605ac6ff8dd904520bfc1a58da88453008c0a9813d034213f46fc804b00fa1e847938f3b2072173c50184a51b71076e39691c7032101a627c8068816305dc058417f82563e92058c16b001902460bf80b1048e02420bfc0b102fe35c41228d7a82ff08bc1268ea0816305fc114827d03b64d4c4d1803b04f64104058427b84f6268a0edce19219a09f4114846b051248d43c581db1e9e37240e78dd485133d3c058427d8452359c6bd82478c82114c320845926a508a61178d67048e08a46bc4247848e159413d878b0a46076a13dc2470aae0922123d0cd03f34d4c124803b1ffa184c30788fb0a6d076e009817d21990636253908881e3076c13c824d1d25033e0bc80cf0422045a067c0cf01e2050c096c66d00a503b6334805281bf05540a980b7007a049408b80d500c2037c8d681070012063206fc061016e00f401b81071362091c2d5404f81be0494932814903f2004c0a1804704f609f41498087032e0a24096816700e20a7407682b7051a39147308e63009e3692146c4d504ce39b2144d265021909f6932900500b6043213dc0530d3e484c04382ca848f04940b740dd8e5a05dc0bd80130322537409281570ed20a7410592970e2a04f402682472a9203746144187802e037c01840ed9c1a099c703404782d64944023805704f6043203cc50504360432023c047018a015a023c2870282014c3b2805704fa03b40a98187073613d470280470512) (ReplayFast.packedGroup 6 0x240018049020a16746c340498012025c12e8049060226bc2b5404984ba00f46118765008b100417892ba80874ffc026403d8012025c009828727fe00ac0b5817b00ad00ee35c80091792330464b800305a216740f8878e807300ec01e8041008603542278e050432130407e8179007219c491488f48077002401e80430fca040c26080fd02f204742e3804100763e02021c2190cd2130401e804102261294abf82490e2641840bc90230ace1ca42818abb063e0c647b9404180c2044a01ec11302f6036a019c17b043203543348032807700140b184c102f2140c10c805d01163ca430f8f5b0e2e3f6201cd05d043100ce260957f01aa0784029402da67e4e5c412402980120a645614025866a05a420f8235247e3d6409080bf0b8e21847c086132ab1008e0bd9430802b0024009800114c5003e20a81d6801b17b40cf858902e6174c0d783cb00ee51b43a6805e801714ac2c0853e8013050c004803302f6118c12c8209001e095404a90ea801300340bc803300aa055c120803d001600541498009004a0f2413690371bc500261498153023e055401e8125001a00cc46e81970802008c0839119031e002401c8733019201fc91d8048802b002c0a9812b023e05540ab803d02f2090402a800d002600cc46e951b002a065c8ce81070346019a011c00d006605e40aa803d11ba065c0a9811f020e00240928765005213dc021863d00fd005601e817900660094a9b876d0f3e3ec441f8015004618f424f895280470b341bd82c6802b01540099037017a00ea005c157007a04940bc824100aa0034009803311ba546c05084a10956002c01d80452a6e1db481186e70b8a00542a591ad0e2a536c05e815f03123ec200ac055001a004ca8d8085002a01a2005c03302f2055c12084a70956128404a80a1007a049400688dd00161d943b48025032e1ccc86b80230992041c0164023806623740cb8095014201540bc85c7276e03740a294171efa3d92005c179048200cc005818f0049002e019817902ae090425584a1012a02842bc803d024a003446e95372abe1db481186e70b8a008c020800b276d010601988dd032e0034a9b805506e646742e182911ec9008e0198095014201ac02a800d002623740ee83c900460104080926306360c5c44285c30c124bcc1258e7d017628aa006c03302f2237407e821105522294006849908ca45d42b9804b8a6a092201dcbf527fe31da006c1790066084407e82a911ba229402581530256130406e804f00761294a8d800d235e015412480f300cd013e07e917509621d9487486ad20ca0cfc2b3404b81ae00ca014c0990b8d005600a80330276083402683eb045500560198015024a0834207802924422f6200ac03305ca1afc6ff8125041a012c2068015076248846fa9205141e1db408585b71769012e0198125041a287c5c2802985ca05c200ac5ed033e230a007c00f02060054320804b00520762025c04f00960834019404b8066012c02a8443239d013e0d582488097005401981350052473a007c2430ad900360199259001a05ec007864f00c9010e01e94df031d00ee058803380fa00cc01d804300aa033c0478249028201640a581510126012c01e8106809701f402791ac807701f4067814100b200ec08f84c90096141a03ec05902a6033c02a807d01fa052a03ec07d01be033a03ec05902a602ac0674059814a02a40298081018a055c076803300b2141403e82bf029200b2040c0a5011202a2027c0cf00aa061c01980870282242c8d78f15009e011c04040a580b2043403e80d900fa00cc15f815d0e320164016407d80b20452019c0a50d3e01f4065803301b30524aca4033814a1a7c065815d0e32015402c924f006600b2065c059022a01f606780a500aa01f4055c14102d902a602c810c814b033c0a0806100b20154086816f00f9016602c8116807701540df803a80b3033c02a8058810b021409b409fa852036201bc037133a03fa04ec44526b900c6004802f006101de76586f880d301dc6314067839e34ca020c29307920102030c0050b5500060bc8067000203f40308499029d01860308067098205e407e814f212216aa000c06702f203f41498f2b0002016c01780690942053a034c0ab00aa02a2000c06900020a4c04e8d4480d30a4c07e89a300ce05e4336863d214a053a033c2930432018403389a320ca00d2033c2930432044c03387170a4d019e0898213052601840338001053d019e07e896902b640a201ac21301fa3cac4b480d4800303f40bc814f0526027c000882b098203f424c909100d100060ab8293013e19ec4d18573052603f40bc809f00ce00d40a78005134609241e486cd01e600042608f5d0eda071201ac293013e00d424d8293006a027c33d89a30c7a429408940358526000404f806701fa378c01a8f2b005e032c052823b0151032e07e809f00ce00d4795802f00aa044c25080aa806b09bc24e803500aa02aa000c09f0002027204fc213110a086204ec9a3249a4d7204bc005050d0226076821880c300140894055829a00160bb800502d603b409682191e9e015407a400582ee05ac02a817d00c2015c0448005037901ee10c905d049101560f9805480d321ac109831d0431015603494290b0a05dc0be807b013a025c0c680350fbe056c1098055265502760bb817d02d6))) (q (q (ReplayFast.packedGroup 6 0x22a44558f230ff2006c59a8031168602843778fb48063013c00980f1011d006e8dc88af103e2914216959b017a0e7c5988b2127c62cca007c13b002a0102006c00d001e4ffc06b400f801e00460768006801b001c006800f01d9003600680070022027c0158287000a004c580800115f21cf406994c10231004605e8afd002202f403f8bb28023089405e9429175e049400084c1040e2e3440a959b296609840298bad0dca3c0419a80112052268c4c690e10176006c00780b10661001e006803100a250a402780070056010c01980a127b9010ea1480070056013c01d91b9148a22bc02b881f14924cdc02c4031801a0734018805b00ba003c01f9105008501769ff805c80b7016c9ff802a80b700ec1d8840d039a089c03a803f007a015c2f780df00662924021c06100b100c609d8031041a010a018c1cd00ca00c405380f900b6084c20381a700f101962a9808880c302a404881b480a7101c2028136806b00fc0f5400d801a082c01a810100a6018414540538226130407e800500a6424406d405381fa03d4814815b26b900d6113800d006a055c092802b27fe08ec00940358416014c08980ef094e12ac250935d042600d47bb80ac80a7014c112820b00ca038406280ce80cb014c3b680af024a019408984c102f6127c10982190d660c7c3f6804b01320f92032c053015e01940f793d902164f7406b40658fda012c03284b109fa032a032c45109ce18a405f4053841603fc089400d820e040409281c9000a05ec0098157001a00aa010c0fd0dca40a407489a308a213040578f01080a084c0f793d700a6119423387df016e0084858808b05b602cc0c080111eae01948cb927c820f17bc8ea800f01ae1cf48dc93dd1152042c791821301e3117412f40c989823f840478467054d031e0578249018e15cc2328537011e0322001d14f000500de0bc80f08013002401b410582f2096a081c16b04d6000a041c009010504060b58183000501460b5805081ff002412840fb82d60a72063c16b018d03e600493e081eb00242cb40ed8502000a01fc03f000503ae17a800281c705e427040e182d608fa06fd5d90005037600481ec81b3478c00140d780121f92015c009005503469d58002819f4b7400140cd82f24eda065cd4b000503260049504818b00243eb40c180124e6205fcd23000502f69d68002817700240bc8f66816f05ac7ec40b382f22182058c16b0fc102b60048fae815705e47ae40a78012029a054c00901590296068800281430444001407f8a2e000a036c06d000501ce039800280f7002407f405d82d60172038c16b182501be0b58c2880d305ac663405782d60bfa023c16b193900ee0b58bce806705ac5dc402982d62e22013c16b00e1005610684c10066044a001c15702d6002400a80030056049410680568007002400180271502005404b8013001a2a5447b8f29033200a2013c0090006005404b8013080e08b40594023876203ea001c097000601a400a8013004605ac004801511d6108c01d8595076246ac0158027151a015c0048423005605ec23184ad1ca1009e0b580090762009c00a83ad0d0a083c40a881b10321cb476487970f2a471c3b080470d72046c3b887108047002400a801300464ffc24b402382d6002400a800f00ad000e0b5800900d2005400985950762009c211803b244222d453b93ff141e00ac53e800314f20eb41079205102a1cb4397810b1d9a29fca20818f0332008c023400382d6002400a80130762009c50785ef0006530452480cd020a064492d88c31afe48140cd94c280d305e4004841f046648540cc81df092d006e00d90b1016e080a00ac0150225014e0bc84c101fa3fdc7ae87ec802b01ec030921500f6018426080fd002a00ce03f90910d2214c40048061000a154c91193e1006500560048053084601ec8ea80cd002a00eca0e8815102e081c3e086c0802b01ec07e806f02f20024002800114c6014c260807b01fa018444080150ac20024002826900d229a43f98a5e80f700240bd8497276a05e40bd85c5098203f403d84650e8e188447a405382f200240ab8053092e044c0028a6b27fe2a5420f88f7046a066409c802880a703f4106816b02f2002401381570446001c53580fd242a2a54260888100a6268c9a9855321523e1454081731b61014e35c87650d9e1b844b7802108d6086437495d2802b002421180a1002a0014003802b02d60024013825700a619b40604015801202845338a65014a1ae40548a69066a00541db81f7134502a60b58009004e108c37988150fee240c522923914c21fec01540a582d60024013822307d60b440528a6902d6002401381c10de502960b58009004e088c35e86ef14c21c4420f888b0002062c1db8a628143002406680ef02d6002453382d107d603f401386ef041a1f94ae8873d010217aca4c823881370974582409982f247ea04ac3b70135024e19c80e0811f094c109408b824a18b2044c16b01e9021e2c080ea810b03f438e40818bd6069203fc0fd024501f60b58fa480d3013ca6d406782d61a6a032c005040901760268be080b305ac5cd405582d6319a027c009021100f61d1829480771054004840f152900b6004803d008e2f2435c80970026000c64b859d00760fcc0f893bd0f1e1efc1e98ec9225600ac0bd8139005900f601e8c228093) (ReplayFast.packedGroup 5 0xc40cc90212b5a042c1678ed7251a31f2016d2770031000e00c80030186029493b8c888007001c0058003005e305400c806b002200ac2c4820b026625e43e187b91092078c37c81990e5a408478080ac800700640058003002200ac2c4820b039a09249ae80f3094e04cc6c04019800201fc00c80a307e6009c008802b04162ce403b8cdd0e5a10040168220804f004498c802a803300440159319002200ac59c8001004e006466e85eb0062066481095ad1dda042c1678ed71981006603f8000801700d400c8011005616242e981730a564ef43df87c3109e2124005844501aa11742f589fe806b00d401c86e524ee030c4d1801100561114043403980060fcc1f683f107ce0f2c0198011005600046449131188656b4006821f20d24b3c05f4035800201fc1f683f107960044015800104163374898804918c100ce0038001002200ac2c48173167224fc60a873d0062066401993bd0f7e1f0c76487b9050603441348bea8067001c008802b1672000449f8c15066a10040b985d307960fcc89885b317f62fac396809a80631cf42f58ef100be3c8c1e591b2803300440159319002200ac000820b003201fc01880390e7a2ce466e8e050b8a19ac02480668063000c24f82868033000c0928019093e072200cc00700e600645f580310426086409c807c8063000403f8c6080330044015800300021a3c14384a5003200cc12584c9006100ce013812f0063009c008802b0e7a17ac0008e050e8e04c4310808d11ee06641c281b913da01fc66e4027800e000403f8c22803319f410c89a30dd21ae40d940118002089c076400381da00060038011127e01bc2e9817300321edc3e0800322064ef4013805707963c0439685b3000200ac01880548033004409280190f86000c4bc80270186296a00cc007127e05cc2ca80d100aa004403785d310920064127802b00630974202841f066a071c9d3804525fe192200cc0071092200c0b9859500220b9407d805703d607941f8951716721cbc2be806d065e0d4c0d490a101b1004649f820b0206011c2ca817312f20fcc3e187b90062439ca45801100d6066401980d702f6073400c80091b2d00ce0b9859512f21f0c3dc80d100aa1efc7648f452762015c1348068806305cc2ca820b020625e43e187b901a201543df884f0fee3b242e9839f01f60cd4018802b0dea4ec40cc929300d100c6003806f083e011c9fa927f038e09fc085806908263a64075401180ea00d2006c0952519001e0068011000e4ffc00dc13b0035001e008800d0276001c00dc20d0099001e006804f02ae001c0088063002613047f080010bda02bc20a91b90e7a)) (q (ReplayFast.packedGroup 4 0x10b440a8ec9001a01c408093b10035002e00180010012100409280dd15a9000600380090002002c5bf803b002200ac2f5841f2b5a0b3c794887301ca2eba008c00b000e000490a8b7e8017006400383b1000200a421680ed102a3b248b0800a8013001c0018001001200445c1807f0051004600380030012004460c807f00ad0046008800311d6103c3978595007a01ac01f823d004600aa008c0070012000c007cc2300fe01ba004d23f0032165400840038006003c004801500ea0064008c011002d00668d58017a42a00aa00ac1b1022600ac2bc91ab002300040e68bbb03d217ac39e83ab0e5e007c1e5918a801f001c001800116fe00a4006c0ed2356002e113802a8013002490a8040801307340d8802b11ee3f2c00483352b5a23dc08981b108020494012845108be1b243b284ec801306c42008125083e23dcad6800d10e61304071821f0dca4b3a001c0030012049400a4009a35600aa001c01d000e13040418c09001e02bc7f080c9010a023c02580c701ed000601380110056000459c80028003006400580110056049410581cd0802000400b8009013a021a00bc011005600640008f010e5a02d44bc4009805e0304004807b002e131408280b9019a463429b83e50156024c15e8e4880030294061801100560004019802d0bd6) (ReplayFast.packedGroup 3 0x50e001400180010025000e00380031c09001e0038009015e092490a872520ba1d1c30c8036800f001c001c1570012089c00140078002001c0ab800b012e2c52005c0070002002c37480970026130410c800908ba4f1c0408b1a80170004003800b081e1dd445587f9001a014402780e7005100360008007081e507421583ed001a004c5878ebd15ed0036003840f08560fb4a59804f04c22df47768b7b286a042c076807f00422e0a005c40f27862052004c2870002001407680508003055c00040038e7a00aa000c0090802000411680030016001c007400b800e000c00083b10016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42698 : (runProg 6 (evenMask 217) (s42698,get4 s42698 0) p42698).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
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
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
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
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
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
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h16 h24 h42 h60 h63 h64 h80 h88 h91 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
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
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u40 := (R (R (R (R (R Z7426 u16 16) u24 24) u80 80) u88 88) u104 104)
  have u128 := (R (R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80) u88 88)
  have good : Claims4 f s42698 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3564,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z613 u80 80),Z4451,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5216,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u128 Z2467 128),(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),(R u128 Z2467 128),(R u128 Z2467 128)⟩⟩,⟨⟨Z166,Z3811,Z166,Z166⟩,⟨Z968,Z4757,Z968,Z968⟩,⟨(R u40 Z1825 40),Z5422,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u60 Z2643 60),Z7716,(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨Z295,Z4064,Z295,Z295⟩,⟨(R Z1144 u88 88),Z4910,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z5719,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R u103 Z2829 103)⟩,⟨⟨Z488,Z4219,Z488,Z488⟩,⟨(R u91 Z1394 91),Z5063,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u42 Z2246 42),Z6910,(R u42 Z2246 42),(R u42 Z2246 42)⟩,(R u128 (R u126 Z3306 126) 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z721 u77 77) u80 80),Z4538,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1593 93),Z5258,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2515 113),(R (R Z7456 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z186,Z3875,Z186,Z186⟩,⟨Z1003,Z4784,Z1003,Z1003⟩,⟨Z1853,Z5467,Z1853,Z1853⟩,⟨(R Z2680 u124 124),Z7782,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z331,Z4102,Z331,Z331⟩,⟨(R Z1195 u88 88),Z4937,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u40 (R Z2051 u39 39) 40),(R (R Z6716 u16 16) u80 80),(R u40 (R Z2051 u39 39) 40),(R u40 (R Z2051 u39 39) 40)⟩,(R u113 Z2927 113)⟩,⟨⟨Z525,Z4279,Z525,Z525⟩,⟨Z1424,Z5091,Z1424,Z1424⟩,⟨Z2275,(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),Z2275,Z2275⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3690,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4602,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5314,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2551 113),Z7546,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3990,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1035,Z4813,Z1035,Z1035⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5533,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2753⟩,⟨⟨(R u40 Z357 40),Z4145,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1307,Z4966,Z1307,Z1307⟩,⟨(R u42 Z2159 42),(R (R Z6790 u16 16) u80 80),(R u42 Z2159 42),(R u42 Z2159 42)⟩,(R u63 Z3016 63)⟩,⟨⟨(R u91 Z554 91),Z4346,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1450,Z5121,Z1450,Z1450⟩,⟨(R u109 Z2318 109),(R (R Z7235 u24 24) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z922,Z4734,Z922,Z922⟩,⟨Z1789,Z5364,Z1789,Z1789⟩,⟨(R u49 Z2588 49),(R (R Z7647 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z276,Z4029,Z276,Z276⟩,⟨(R u93 Z1088 93),Z4854,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1960,Z5603,Z1960,Z1960⟩,(R u126 Z2777 126)⟩,⟨⟨(R u65 Z441 65),Z4172,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1348,Z5007,Z1348,Z1348⟩,⟨Z2222,Z6833,Z2222,Z2222⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z585,Z4387,Z585,Z585⟩,⟨(R u93 Z1490 93),Z5179,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R Z7404 u16 16) u80 80),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z617 u80 80),Z4513,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1553,Z5224,Z1553,Z1553⟩,⟨(R u49 Z2491 49),(R (R Z7435 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z174,Z3825,Z174,Z174⟩,⟨Z972,Z4763,Z972,Z972⟩,⟨(R u40 Z1830 40),Z5432,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2651,Z7721,Z2651,Z2651⟩⟩,⟨⟨Z299,Z4070,Z299,Z299⟩,⟨Z1148,Z4916,Z1148,Z1148⟩,⟨(R (R u103 Z2028 103) u104 104),Z5739,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,Z2841⟩,⟨⟨Z499,Z4235,Z499,Z499⟩,⟨(R u91 Z1401 91),Z5069,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u60 Z2252 60),(R (R Z6935 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z747 u13 13) u16 16),Z4555,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5264,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),(R (R Z7471 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z190,Z3883,Z190,Z190⟩,⟨(R Z1010 u24 24),Z4790,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1860,Z5476,Z1860,Z1860⟩,⟨(R u49 Z2694 49),Z7824,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u103 Z335 103),Z4106,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R Z1199 u88 88),Z4942,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2083,Z6755,Z2083,Z2083⟩,(R u113 Z2939 113)⟩,⟨⟨(R Z538 u27 27),Z4294,(R Z538 u27 27),(R Z538 u27 27)⟩,⟨(R u60 Z1428 60),Z5097,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3710,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z883,Z4607,Z883,Z883⟩,⟨(R u42 Z1729 42),Z5321,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u113 Z2555 113),Z7582,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z255,Z3998,Z255,Z255⟩,⟨Z1039,Z4820,Z1039,Z1039⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5542,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u126 Z2762 126)⟩,⟨⟨Z380,Z4150,Z380,Z380⟩,⟨Z1321,Z4973,Z1321,Z1321⟩,⟨Z2189,Z6799,Z2189,Z2189⟩,(R u60 Z3054 60)⟩,⟨⟨(R u91 Z558 91),Z4351,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1465 u124 124),Z5139,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2329,Z7278,Z2329,Z2329⟩,Z3458⟩⟩,⟨⟨⟨Z139,Z3762,Z139,Z139⟩,⟨Z927,Z4738,Z927,Z927⟩,⟨Z1800,Z5373,Z1800,Z1800⟩,⟨(R u113 Z2602 113),(R (R Z7670 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z283,Z4034,Z283,Z283⟩,⟨(R Z1116 u24 24),Z4864,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1971 u104 104),Z5612,(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2787⟩,⟨⟨Z459,Z4190,Z459,Z459⟩,⟨Z1353,Z5017,Z1353,Z1353⟩,⟨Z2231,Z6845,Z2231,Z2231⟩,(R u128 (R u126 Z3197 126) 128)⟩,⟨⟨(R Z590 u16 16),Z4403,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1501 29),Z5195,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2386 45),(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3596,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z694 u13 13) u16 16),Z4519,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 Z1567 29),Z5230,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2507 113),(R (R Z7441 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z178,Z3854,Z178,Z178⟩,⟨Z985,Z4770,Z985,Z985⟩,⟨(R u40 Z1835 40),Z5438,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2666,Z7738,Z2666,Z2666⟩⟩,⟨⟨Z308,Z4083,Z308,Z308⟩,⟨(R Z1170 u24 24),Z4923,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u40 Z2043 40),Z5757,(R u40 Z2043 40),(R u40 Z2043 40)⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨(R Z508 u106 106),Z4240,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u91 Z1406 91),Z5077,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R u60 (R u42 Z2256 42) 60),(R (R Z6943 u16 16) u80 80),(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3652,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z772 u77 77) u80 80),Z4571,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u128 Z1645 128),Z5273,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u49 Z2526 49),(R (R Z7489 u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3974,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1017,Z4799,Z1017,Z1017⟩,⟨(R Z1867 u104 104),Z5499,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u113 Z2719 113)⟩,⟨⟨(R u103 Z342 103),Z4123,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1261 29),Z4952,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2121 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u126 Z2979 126)⟩,⟨⟨Z543,Z4314,Z543,Z543⟩,⟨(R u60 Z1432 60),Z5105,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2298 45),(R (R Z7196 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3718,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z900,Z4677,Z900,Z900⟩,⟨Z1751,Z5330,Z1751,Z1751⟩,⟨Z2574,(R (R Z7636 u24 24) u88 88),Z2574,Z2574⟩⟩,⟨⟨Z261,Z4011,Z261,Z261⟩,⟨(R u29 Z1044 29),Z4828,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u40 Z1927 40),Z5554,(R u40 Z1927 40),(R u40 Z1927 40)⟩,(R u126 Z2769 126)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4155,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1330,Z4981,Z1330,Z1330⟩,⟨Z2210,Z6811,Z2210,Z2210⟩,(R u60 Z3061 60)⟩,⟨⟨Z568,Z4356,Z568,Z568⟩,⟨(R u29 Z1473 29),Z5148,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 (R u42 Z2334 42) 45),(R (R Z7336 u24 24) u88 88),(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,Z3464⟩⟩,⟨⟨⟨Z156,Z3767,Z156,Z156⟩,⟨Z932,Z4745,Z932,Z932⟩,⟨Z1815,Z5385,Z1815,Z1815⟩,⟨(R u113 Z2612 113),(R (R Z7676 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z287,Z4051,Z287,Z287⟩,⟨(R Z1121 u24 24),Z4889,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1975,Z5621,Z1975,Z1975⟩,(R u63 Z2802 63)⟩,⟨⟨Z471,Z4200,Z471,Z471⟩,⟨Z1357,Z5042,Z1357,Z1357⟩,⟨Z2238,Z6851,Z2238,Z2238⟩,(R u63 Z3228 63)⟩,⟨⟨Z599,Z4426,Z599,Z599⟩,⟨(R u29 Z1506 29),Z5202,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2409 109),(R (R Z7417 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3616,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z715,Z4532,Z715,Z715⟩,⟨(R u93 Z1581 93),Z5238,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2511 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z182,Z3861,Z182,Z182⟩,⟨Z993,Z4775,Z993,Z993⟩,⟨Z1846,Z5458,Z1846,Z1846⟩,⟨(R Z2675 u124 124),Z7755,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z325 u39 39),Z4088,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1190,Z4928,Z1190,Z1190⟩,⟨(R u40 Z2047 40),Z5802,(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R u128 Z2877 128)⟩,⟨⟨Z512,Z4270,Z512,Z512⟩,⟨(R u91 Z1410 91),Z5083,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨Z2260,(R (R Z6977 u24 24) u88 88),Z2260,Z2260⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3672,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4597,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5298,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2531 49),(R (R Z7501 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3980,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1024,Z4804,Z1024,Z1024⟩,⟨Z1871,Z5515,Z1871,Z1871⟩,Z2734⟩,⟨⟨(R u103 Z346 103),Z4130,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1287 93),Z4957,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u42 Z2151 42),(R (R Z6784 u16 16) u80 80),(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u63 (R u60 Z3000 60) 63)⟩,⟨⟨Z547,Z4331,Z547,Z547⟩,⟨(R u91 Z1442 91),Z5111,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z7228 u24 24) u88 88),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z907,Z4694,Z907,Z907⟩,⟨(R Z1762 u106 106),Z5346,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2578 49),(R (R Z7641 u24 24) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z265,Z4015,Z265,Z265⟩,⟨(R u93 Z1076 93),Z4834,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u40 Z1940 40),Z5577,(R u40 Z1940 40),(R u40 Z1940 40)⟩,Z2773⟩,⟨⟨(R u1 Z408 1),Z4168,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1342,Z4987,Z1342,Z1342⟩,⟨Z2218,(R (R Z6823 u24 24) u88 88),Z2218,Z2218⟩,(R u60 Z3068 60)⟩,⟨⟨Z575,Z4378,Z575,Z575⟩,⟨(R u93 Z1484 93),Z5159,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3489⟩⟩,⟨⟨⟨Z161,Z3793,Z161,Z161⟩,⟨Z959,Z4752,Z959,Z959⟩,⟨Z1821,Z5408,Z1821,Z1821⟩,⟨(R u113 Z2616 113),Z7694,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z291,Z4056,Z291,Z291⟩,⟨Z1139,Z4905,Z1139,Z1139⟩,⟨(R u103 Z2019 103),Z5708,(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2817⟩,⟨⟨(R u42 Z477 42),Z4212,(R u42 Z477 42),(R u42 Z477 42)⟩,⟨(R u91 Z1390 91),Z5058,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2242,Z6864,Z2242,Z2242⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z606,Z4434,Z606,Z606⟩,⟨(R u93 Z1529 93),Z5209,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2421 109),(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3566,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z614 u80 80),Z4452,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1534 93),Z5217,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u128 Z2473 128),(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),(R u128 Z2473 128),(R u128 Z2473 128)⟩⟩,⟨⟨Z167,Z3813,Z167,Z167⟩,⟨Z969,Z4758,Z969,Z969⟩,⟨Z1827,Z5425,Z1827,Z1827⟩,⟨(R u60 Z2645 60),Z7718,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z296,Z4065,Z296,Z296⟩,⟨(R Z1145 u88 88),Z4911,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R u103 Z2025 103) u104 104),Z5720,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R u103 Z2832 103)⟩,⟨⟨Z491,Z4220,Z491,Z491⟩,⟨(R u91 Z1395 91),Z5064,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u60 Z2248 60),(R (R Z6932 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R u128 Z3310 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z722 u77 77),Z4539,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1606,Z5259,Z1606,Z1606⟩,⟨(R u113 Z2516 113),(R (R Z7458 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z187,Z3880,Z187,Z187⟩,⟨Z1004,Z4785,Z1004,Z1004⟩,⟨Z1854,Z5468,Z1854,Z1854⟩,⟨(R u49 Z2682 49),Z7818,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z332,Z4103,Z332,Z332⟩,⟨(R Z1196 u88 88),Z4938,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u40 (R Z2052 u39 39) 40),(R (R Z6733 u16 16) u80 80),(R u40 (R Z2052 u39 39) 40),(R u40 (R Z2052 u39 39) 40)⟩,(R u113 Z2928 113)⟩,⟨⟨Z530,Z4280,Z530,Z530⟩,⟨Z1425,Z5092,Z1425,Z1425⟩,⟨Z2277,(R (R Z7075 u16 16) u80 80),Z2277,Z2277⟩,Z3353⟩⟩,⟨⟨⟨Z87,Z3691,Z87,Z87⟩,⟨(R u113 (R u65 Z872 65) 113),Z4603,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5316,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),(R (R Z7567 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z247,Z3992,Z247,Z247⟩,⟨(R Z1036 u88 88),Z4815,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 Z1905 109),Z5536,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2756 u62 62)⟩,⟨⟨(R u40 Z360 40),Z4146,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1309,Z4968,Z1309,Z1309⟩,⟨(R u42 Z2160 42),Z6793,(R u42 Z2160 42),(R u42 Z2160 42)⟩,(R u91 Z3041 91)⟩,⟨⟨(R u91 Z555 91),Z4347,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1451,Z5122,Z1451,Z1451⟩,⟨(R u109 Z2319 109),Z7248,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z923,Z4735,Z923,Z923⟩,⟨(R u103 Z1796 103),Z5367,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2589 49),(R (R Z7648 u24 24) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z277,Z4031,Z277,Z277⟩,⟨Z1091,Z4855,Z1091,Z1091⟩,⟨Z1967,Z5604,Z1967,Z1967⟩,(R u126 Z2778 126)⟩,⟨⟨(R u65 Z447 65),Z4174,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1349,Z5008,Z1349,Z1349⟩,⟨Z2223,Z6841,Z2223,Z2223⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R Z587 u16 16),Z4388,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1493 93),Z5183,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2382,(R (R Z7405 u16 16) u80 80),Z2382,Z2382⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z671,Z4515,Z671,Z671⟩,⟨(R u29 Z1555 29),Z5225,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2495 49),(R (R Z7437 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z175,Z3826,Z175,Z175⟩,⟨(R u91 Z979 91),Z4764,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u40 Z1831 40),Z5433,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2660,Z7723,Z2660,Z2660⟩⟩,⟨⟨Z300,Z4078,Z300,Z300⟩,⟨Z1164,Z4917,Z1164,Z1164⟩,⟨(R u103 Z2029 103),Z5743,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u40 Z2843 40)⟩,⟨⟨Z502,Z4236,Z502,Z502⟩,⟨(R u91 Z1403 91),Z5073,(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R u42 Z2253 42),(R (R Z6936 u16 16) u80 80),(R u42 Z2253 42),(R u42 Z2253 42)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3642,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z748 u13 13) u16 16),Z4556,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5268,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2521 113),(R (R Z7474 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z191,Z3884,Z191,Z191⟩,⟨(R Z1011 u24 24),Z4793,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1864,Z5477,Z1864,Z1864⟩,⟨(R Z2705 u61 61),Z7830,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R u103 Z336 103),Z4107,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1200,Z4943,Z1200,Z1200⟩,⟨(R u45 (R u42 Z2084 42) 45),(R (R Z6764 u16 16) u80 80),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,(R Z2942 u125 125)⟩,⟨⟨Z539,Z4295,Z539,Z539⟩,⟨(R u60 Z1429 60),Z5098,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z7191 u16 16) u80 80),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3713,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z894,Z4608,Z894,Z894⟩,⟨(R u42 Z1730 42),Z5322,(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R u113 Z2556 113),Z7590,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z256,Z4006,Z256,Z256⟩,⟨(R Z1040 u88 88),Z4821,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u109 Z1917 109),Z5546,(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2763⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4151,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1327,Z4974,Z1327,Z1327⟩,⟨Z2193,Z6800,Z2193,Z2193⟩,(R u60 Z3055 60)⟩,⟨⟨Z560,Z4352,Z560,Z560⟩,⟨(R u29 Z1468 29),Z5142,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 (R u42 Z2330 42) 45),(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,Z3460⟩⟩,⟨⟨⟨Z141,Z3763,Z141,Z141⟩,⟨Z928,Z4740,Z928,Z928⟩,⟨(R u103 Z1808 103),Z5377,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2603 113),(R (R Z7671 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z284,Z4035,Z284,Z284⟩,⟨(R Z1117 u24 24),Z4870,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1972 u104 104),Z5613,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u63 Z2789 63)⟩,⟨⟨Z465,Z4194,Z465,Z465⟩,⟨Z1354,Z5023,Z1354,Z1354⟩,⟨Z2233,Z6846,Z2233,Z2233⟩,(R u128 (R u126 Z3198 126) 128)⟩,⟨⟨(R Z591 u16 16),Z4404,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1502 29),Z5197,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z7412 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z695 u13 13) u16 16),Z4520,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5231,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2508 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z179,Z3858,Z179,Z179⟩,⟨Z989,Z4771,Z989,Z989⟩,⟨(R u40 Z1836 40),Z5439,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2667,Z7739,Z2667,Z2667⟩⟩,⟨⟨Z314,Z4084,Z314,Z314⟩,⟨(R Z1172 u24 24),Z4924,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u40 Z2044 40),Z5774,(R u40 Z2044 40),(R u40 Z2044 40)⟩,Z2867⟩,⟨⟨(R Z509 u106 106),Z4254,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u91 Z1407 91),Z5078,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u42 Z2257 42),(R (R Z6947 u24 24) u88 88),(R u42 Z2257 42),(R u42 Z2257 42)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3656,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z773 u77 77) u80 80),Z4572,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5279,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),Z7490,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3976,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1018,Z4800,Z1018,Z1018⟩,⟨Z1868,Z5510,Z1868,Z1868⟩,(R u113 Z2720 113)⟩,⟨⟨Z343,Z4124,Z343,Z343⟩,⟨(R Z1278 u27 27),Z4953,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u109 Z2122 109),(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u126 Z2990 126)⟩,⟨⟨(R u91 Z544 91),Z4318,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u60 Z1433 60),Z5106,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2299 45),(R (R Z7197 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z901,Z4679,Z901,Z901⟩,⟨(R Z1759 u106 106),Z5335,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2575,(R (R Z7637 u24 24) u88 88),Z2575,Z2575⟩⟩,⟨⟨Z262,Z4012,Z262,Z262⟩,⟨(R u29 Z1050 29),Z4829,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u40 Z1928 40),Z5555,(R u40 Z1928 40),(R u40 Z1928 40)⟩,Z2770⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4156,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1333,Z4982,Z1333,Z1333⟩,⟨Z2211,Z6812,Z2211,Z2211⟩,(R u60 Z3062 60)⟩,⟨⟨Z569,Z4369,Z569,Z569⟩,⟨(R u29 Z1474 29),Z5151,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 (R u42 Z2336 42) 45),(R (R Z7339 u24 24) u88 88),(R u45 (R u42 Z2336 42) 45),(R u45 (R u42 Z2336 42) 45)⟩,Z3465⟩⟩,⟨⟨⟨Z158,Z3769,Z158,Z158⟩,⟨Z933,Z4746,Z933,Z933⟩,⟨Z1818,Z5386,Z1818,Z1818⟩,⟨(R u113 Z2613 113),(R (R Z7682 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z288,Z4052,Z288,Z288⟩,⟨Z1127,Z4890,Z1127,Z1127⟩,⟨(R Z1976 u104 104),Z5638,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u63 Z2805 63)⟩,⟨⟨(R u42 Z472 42),Z4202,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1358,Z5043,Z1358,Z1358⟩,⟨Z2239,Z6853,Z2239,Z2239⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z600,Z4427,Z600,Z600⟩,⟨(R u29 Z1508 29),Z5203,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7420 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3617,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z718 u77 77) u80 80),Z4534,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1582 93),Z5241,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2512 113),(R (R Z7450 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z183,Z3864,Z183,Z183⟩,⟨Z997,Z4778,Z997,Z997⟩,⟨Z1847,Z5459,Z1847,Z1847⟩,⟨(R Z2676 u124 124),Z7756,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z328,Z4099,Z328,Z328⟩,⟨Z1192,Z4931,Z1192,Z1192⟩,⟨(R u40 Z2048 40),Z5803,(R u40 Z2048 40),(R u40 Z2048 40)⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨Z513,Z4274,Z513,Z513⟩,⟨(R u91 Z1411 91),Z5084,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u60 Z2261 60),Z6994,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3674,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4599,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5299,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2532 49),(R (R Z7505 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3982,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1025,Z4807,Z1025,Z1025⟩,⟨(R u45 Z1879 45),Z5516,(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z2738⟩,⟨⟨Z347,Z4132,Z347,Z347⟩,⟨(R u93 (R u91 Z1292 91) 93),Z4960,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R u42 Z2156 42),(R (R Z6786 u16 16) u80 80),(R u42 Z2156 42),(R u42 Z2156 42)⟩,(R u63 (R u60 Z3004 60) 63)⟩,⟨⟨(R u91 Z548 91),Z4332,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1444 91),Z5116,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u109 Z2313 109),(R (R Z7231 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3737,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z908,Z4695,Z908,Z908⟩,⟨(R Z1763 u106 106),Z5347,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2579 49),(R (R Z7643 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z266,Z4016,Z266,Z266⟩,⟨(R u93 Z1077 93),Z4849,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1949,Z5598,Z1949,Z1949⟩,(R u126 Z2774 126)⟩,⟨⟨(R u1 Z421 1),Z4169,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1343,Z5002,Z1343,Z1343⟩,⟨Z2219,(R (R Z6825 u24 24) u88 88),Z2219,Z2219⟩,(R u60 Z3072 60)⟩,⟨⟨Z579,Z4379,Z579,Z579⟩,⟨(R u93 Z1485 93),Z5160,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2359 109),(R (R Z7400 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3491⟩⟩,⟨⟨⟨Z163,Z3794,Z163,Z163⟩,⟨(R Z960 u27 27),Z4753,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1822,Z5418,Z1822,Z1822⟩,⟨(R u113 Z2617 113),Z7699,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z292,Z4058,Z292,Z292⟩,⟨Z1140,Z4906,Z1140,Z1140⟩,⟨(R u103 Z2021 103),Z5711,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u103 Z2819 103)⟩,⟨⟨(R u42 Z478 42),Z4215,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R u91 Z1391 91),Z5059,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u42 Z2243 42),Z6869,(R u42 Z2243 42),(R u42 Z2243 42)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z607,Z4435,Z607,Z607⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5211,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3569,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z615,Z4454,Z615,Z615⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5218,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z172,Z3823,Z172,Z172⟩,⟨(R u91 Z970 91),Z4759,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1828,Z5426,Z1828,Z1828⟩,⟨(R u60 Z2646 60),Z7719,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z297,Z4066,Z297,Z297⟩,⟨Z1146,Z4912,Z1146,Z1146⟩,⟨(R (R u103 Z2026 103) u104 104),Z5721,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R Z2835 u127 127)⟩,⟨⟨Z496,Z4231,Z496,Z496⟩,⟨(R u91 Z1396 91),Z5067,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨Z2249,(R (R Z6933 u16 16) u80 80),Z2249,Z2249⟩,(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z724,Z4540,Z724,Z724⟩,⟨(R (R Z1627 u16 16) u24 24),Z5262,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2517 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z188,Z3881,Z188,Z188⟩,⟨Z1005,Z4788,Z1005,Z1005⟩,⟨Z1858,Z5469,Z1858,Z1858⟩,⟨(R u49 Z2687 49),Z7820,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u103 Z333 103),Z4104,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1197 u88 88),Z4939,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u40 (R Z2053 u39 39) 40),(R (R Z6749 u16 16) u80 80),(R u40 (R Z2053 u39 39) 40),(R u40 (R Z2053 u39 39) 40)⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z533 u27 27),Z4290,(R Z533 u27 27),(R Z533 u27 27)⟩,⟨(R u60 Z1426 60),Z5093,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2286,(R (R Z7108 u24 24) u88 88),Z2286,Z2286⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3707,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4604,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,Z5317,Z1712,Z1712⟩,⟨(R u113 Z2553 113),(R (R Z7568 u24 24) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z249,Z3994,Z249,Z249⟩,⟨(R Z1037 u88 88),Z4816,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u109 Z1906 109),Z5537,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z2758 u62 62)⟩,⟨⟨(R u40 Z366 40),Z4147,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1310,Z4969,Z1310,Z1310⟩,⟨(R u42 Z2161 42),(R (R Z6794 u24 24) u88 88),(R u42 Z2161 42),(R u42 Z2161 42)⟩,(R u91 Z3045 91)⟩,⟨⟨Z556,Z4348,Z556,Z556⟩,⟨Z1453,Z5123,Z1453,Z1453⟩,⟨(R u109 Z2322 109),Z7251,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3759,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z924,Z4736,Z924,Z924⟩,⟨(R u103 Z1797 103),Z5368,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2590 49),(R (R Z7654 u24 24) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z281,Z4032,Z281,Z281⟩,⟨Z1095,Z4859,Z1095,Z1095⟩,⟨Z1968,Z5608,Z1968,Z1968⟩,(R u126 Z2780 126)⟩,⟨⟨(R u65 Z452 65),Z4175,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1350,Z5012,Z1350,Z1350⟩,⟨Z2224,Z6842,Z2224,Z2224⟩,(R u128 (R u126 Z3195 126) 128)⟩,⟨⟨(R Z588 u16 16),Z4401,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5193,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u45 Z2383 45),(R (R Z7406 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3594,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z692 u13 13) u16 16),Z4516,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 Z1556 29),Z5226,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2505 49),(R (R Z7438 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z176,Z3829,Z176,Z176⟩,⟨(R u91 Z980 91),Z4768,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1833,Z5434,Z1833,Z1833⟩,⟨Z2661,Z7730,Z2661,Z2661⟩⟩,⟨⟨Z302,Z4079,Z302,Z302⟩,⟨Z1167,Z4921,Z1167,Z1167⟩,⟨(R u40 Z2041 40),Z5755,(R u40 Z2041 40),(R u40 Z2041 40)⟩,(R u40 Z2846 40)⟩,⟨⟨Z506,Z4238,Z506,Z506⟩,⟨(R u91 Z1404 91),Z5074,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u60 (R u42 Z2254 42) 60),(R (R Z6939 u16 16) u80 80),(R u60 (R u42 Z2254 42) 60),(R u60 (R u42 Z2254 42) 60)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3649,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z750 u13 13),Z4567,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5271,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2523 49),(R (R Z7476 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z192,Z3885,Z192,Z192⟩,⟨(R Z1014 u24 24),Z4794,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z1865 u104 104),Z5494,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2708 113),Z7840,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z340,Z4108,Z340,Z340⟩,⟨Z1254,Z4947,Z1254,Z1254⟩,⟨(R u45 (R u42 Z2089 42) 45),(R (R Z6767 u24 24) u88 88),(R u45 (R u42 Z2089 42) 45),(R u45 (R u42 Z2089 42) 45)⟩,Z2946⟩,⟨⟨(R u91 Z541 91),Z4296,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1430,Z5102,Z1430,Z1430⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z7192 u16 16) u80 80),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3715,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z896,Z4675,Z896,Z896⟩,⟨Z1735,Z5327,Z1735,Z1735⟩,⟨(R u113 Z2557 113),Z7612,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z257,Z4007,Z257,Z257⟩,⟨(R Z1041 u88 88),Z4822,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1924,Z5547,Z1924,Z1924⟩,Z2764⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4152,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1328,Z4975,Z1328,Z1328⟩,⟨Z2199,(R (R Z6806 u24 24) u88 88),Z2199,Z2199⟩,(R u60 Z3056 60)⟩,⟨⟨Z565,Z4353,Z565,Z565⟩,⟨(R u29 Z1469 29),Z5143,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2331 45),(R (R Z7302 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3462⟩⟩,⟨⟨⟨Z146,Z3764,Z146,Z146⟩,⟨Z930,Z4741,Z930,Z930⟩,⟨(R u103 Z1809 103),Z5378,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2604 113),(R (R Z7673 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z285,Z4036,Z285,Z285⟩,⟨(R Z1118 u24 24),Z4871,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1973 u104 104),Z5619,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u63 Z2792 63)⟩,⟨⟨(R u42 Z466 42),Z4196,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1355,Z5024,Z1355,Z1355⟩,⟨Z2236,Z6849,Z2236,Z2236⟩,(R u128 (R u126 Z3199 126) 128)⟩,⟨⟨Z593,Z4406,Z593,Z593⟩,⟨(R u29 Z1503 29),Z5198,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2395 45),(R (R Z7413 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3614,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z696 u13 13),Z4530,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5236,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2509 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z180,Z3859,Z180,Z180⟩,⟨Z991,Z4773,Z991,Z991⟩,⟨(R u40 Z1837 40),Z5454,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2670,Z7748,Z2670,Z2670⟩⟩,⟨⟨Z317,Z4086,Z317,Z317⟩,⟨Z1186,Z4926,Z1186,Z1186⟩,⟨(R u40 Z2045 40),Z5775,(R u40 Z2045 40),(R u40 Z2045 40)⟩,(R u128 Z2868 128)⟩,⟨⟨(R Z510 u106 106),Z4258,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u91 Z1408 91),Z5079,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u60 (R u42 Z2258 42) 60),(R (R Z6971 u24 24) u88 88),(R u60 (R u42 Z2258 42) 60),(R u60 (R u42 Z2258 42) 60)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3665,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z774 u77 77) u80 80),Z4575,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5280,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2529 49),Z7494,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3977,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1019,Z4802,Z1019,Z1019⟩,⟨(R Z1869 u104 104),Z5511,(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u113 Z2726 113)⟩,⟨⟨(R u103 Z344 103),Z4125,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 (R u91 Z1281 91) 93),Z4955,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨(R u109 Z2128 109),(R (R Z6782 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨Z545,Z4326,Z545,Z545⟩,⟨(R u91 Z1440 91),Z5109,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u45 Z2302 45),(R (R Z7203 u24 24) u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3722,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z905,Z4680,Z905,Z905⟩,⟨(R Z1760 u106 106),Z5336,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2576 49),(R (R Z7638 u24 24) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z263,Z4013,Z263,Z263⟩,⟨Z1065,Z4832,Z1065,Z1065⟩,⟨(R u40 Z1936 40),Z5572,(R u40 Z1936 40),(R u40 Z1936 40)⟩,(R u126 Z2771 126)⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4166,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1335,Z4985,Z1335,Z1335⟩,⟨Z2212,(R (R Z6818 u24 24) u88 88),Z2212,Z2212⟩,(R u60 Z3066 60)⟩,⟨⟨Z573,Z4370,Z573,Z573⟩,⟨(R u29 Z1477 29),Z5152,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2338 45),Z7383,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3467⟩⟩,⟨⟨⟨Z159,Z3773,Z159,Z159⟩,⟨Z934,Z4747,Z934,Z934⟩,⟨(R u40 Z1819 40),Z5403,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2614 113),Z7688,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z289,Z4054,Z289,Z289⟩,⟨Z1128,Z4894,Z1128,Z1128⟩,⟨(R u103 Z2015 103),Z5639,(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R Z2810 u39 39)⟩,⟨⟨(R u42 Z475 42),Z4210,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1359,Z5047,Z1359,Z1359⟩,⟨Z2240,Z6854,Z2240,Z2240⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z601,Z4428,Z601,Z601⟩,⟨(R u93 Z1527 93),Z5204,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2412 109),(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3618,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z719 u77 77) u80 80),Z4535,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5242,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u113 Z2513 113),(R (R Z7454 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z184,Z3866,Z184,Z184⟩,⟨Z998,Z4779,Z998,Z998⟩,⟨Z1848,Z5460,Z1848,Z1848⟩,⟨(R Z2678 u124 124),Z7757,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z329,Z4100,Z329,Z329⟩,⟨Z1193,Z4932,Z1193,Z1193⟩,⟨(R u40 Z2049 40),Z5807,(R u40 Z2049 40),(R u40 Z2049 40)⟩,(R u49 Z2895 49)⟩,⟨⟨Z517,Z4276,Z517,Z517⟩,⟨(R u91 Z1412 91),Z5088,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u60 Z2262 60),Z7017,(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3675,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4600,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5303,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2549 113),(R (R Z7506 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3984,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1029,Z4808,Z1029,Z1029⟩,⟨(R u45 Z1880 45),Z5517,(R u45 Z1880 45),(R u45 Z1880 45)⟩,Z2744⟩,⟨⟨Z353,Z4134,Z353,Z353⟩,⟨(R u93 (R u91 Z1293 91) 93),Z4961,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R u42 Z2157 42),(R (R Z6787 u16 16) u80 80),(R u42 Z2157 42),(R u42 Z2157 42)⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨(R u91 Z550 91),Z4333,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1445 91),Z5117,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u109 Z2314 109),(R (R Z7232 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3739,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z920,Z4696,Z920,Z920⟩,⟨Z1765,Z5348,Z1765,Z1765⟩,⟨(R u49 Z2586 49),(R (R Z7645 u24 24) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z267,Z4025,Z267,Z267⟩,⟨(R u93 Z1082 93),Z4850,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1956,Z5599,Z1956,Z1956⟩,(R u126 Z2775 126)⟩,⟨⟨(R u65 Z434 65),Z4170,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1344,Z5003,Z1344,Z1344⟩,⟨Z2220,Z6829,Z2220,Z2220⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z580,Z4380,Z580,Z580⟩,⟨(R u93 Z1486 93),Z5161,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z7401 u16 16) u80 80),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3498⟩⟩,⟨⟨⟨Z164,Z3800,Z164,Z164⟩,⟨(R Z962 u27 27),Z4754,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R u40 Z1823 40),Z5420,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2628,Z7712,Z2628,Z2628⟩⟩,⟨⟨Z293,Z4061,Z293,Z293⟩,⟨(R Z1142 u88 88),Z4907,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2022 103),Z5712,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2820⟩,⟨⟨(R u42 Z479 42),Z4216,(R u42 Z479 42),(R u42 Z479 42)⟩,⟨(R u91 Z1392 91),Z5060,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u42 Z2244 42),(R (R Z6886 u16 16) u80 80),(R u42 Z2244 42),(R u42 Z2244 42)⟩,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨Z611,Z4449,Z611,Z611⟩,⟨(R u93 Z1531 93),Z5212,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2435,(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),Z2435,Z2435⟩,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3570,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z616 u80 80),Z4455,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5222,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u49 Z2490 49),(R (R Z7434 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z173,Z3824,Z173,Z173⟩,⟨(R u91 Z971 91),Z4762,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u40 Z1829 40),Z5427,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u60 Z2648 60),Z7720,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z298,Z4068,Z298,Z298⟩,⟨(R Z1147 u88 88),Z4915,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5738,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,Z2840⟩,⟨⟨Z497,Z4232,Z497,Z497⟩,⟨(R u91 Z1400 91),Z5068,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u60 Z2250 60),(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z746 u13 13) u16 16),Z4553,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5263,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2518 113),(R (R Z7469 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z189,Z3882,Z189,Z189⟩,⟨Z1009,Z4789,Z1009,Z1009⟩,⟨Z1859,Z5475,Z1859,Z1859⟩,⟨(R u49 Z2693 49),Z7821,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z334,Z4105,Z334,Z334⟩,⟨(R Z1198 u88 88),Z4941,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u40 (R Z2055 u39 39) 40),(R (R Z6752 u24 24) u88 88),(R u40 (R Z2055 u39 39) 40),(R u40 (R Z2055 u39 39) 40)⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z536 u27 27),Z4292,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨Z1427,Z5096,Z1427,Z1427⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z7176 u24 24) u88 88),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3708,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4605,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u42 Z1723 42),Z5318,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u113 Z2554 113),(R (R Z7572 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z250,Z3996,Z250,Z250⟩,⟨(R Z1038 u88 88),Z4817,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5538,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R Z2760 u62 62)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4148,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1315,Z4970,Z1315,Z1315⟩,⟨(R u42 Z2162 42),Z6795,(R u42 Z2162 42),(R u42 Z2162 42)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R u91 Z557 91),Z4349,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1456,Z5138,Z1456,Z1456⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z7259,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z926,Z4737,Z926,Z926⟩,⟨(R u103 Z1798 103),Z5369,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2591 49),(R (R Z7667 u24 24) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z282,Z4033,Z282,Z282⟩,⟨Z1114,Z4863,Z1114,Z1114⟩,⟨Z1969,Z5611,Z1969,Z1969⟩,Z2783⟩,⟨⟨(R Z455 u77 77),Z4176,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1351,Z5016,Z1351,Z1351⟩,⟨Z2230,Z6843,Z2230,Z2230⟩,(R u128 (R u126 Z3196 126) 128)⟩,⟨⟨Z589,Z4402,Z589,Z589⟩,⟨Z1500,Z5194,Z1500,Z1500⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z7408 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3595,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z693 u13 13) u16 16),Z4518,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5229,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2506 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z177,Z3830,Z177,Z177⟩,⟨(R u91 Z982 91),Z4769,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1834,Z5437,Z1834,Z1834⟩,⟨Z2664,Z7736,Z2664,Z2664⟩⟩,⟨⟨Z305,Z4080,Z305,Z305⟩,⟨(R Z1169 u24 24),Z4922,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u40 Z2042 40),Z5756,(R u40 Z2042 40),(R u40 Z2042 40)⟩,(R u40 Z2852 40)⟩,⟨⟨(R Z507 u106 106),Z4239,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u91 Z1405 91),Z5075,(R u91 Z1405 91),(R u91 Z1405 91)⟩,⟨(R u42 Z2255 42),(R (R Z6941 u16 16) u80 80),(R u42 Z2255 42),(R u42 Z2255 42)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3651,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z771 u77 77) u80 80),Z4568,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5272,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2525 49),(R (R Z7486 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z193,Z3886,Z193,Z193⟩,⟨(R Z1015 u24 24),Z4795,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R Z1866 u104 104),Z5495,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u113 Z2714 113)⟩,⟨⟨(R u103 Z341 103),Z4122,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u29 Z1260 29),Z4948,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u45 (R u42 Z2090 42) 45),(R (R Z6779 u16 16) u80 80),(R u45 (R u42 Z2090 42) 45),(R u45 (R u42 Z2090 42) 45)⟩,(R u60 (R u42 Z2962 42) 60)⟩,⟨⟨Z542,Z4298,Z542,Z542⟩,⟨(R u60 Z1431 60),Z5104,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2297 45),(R (R Z7195 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3716,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z898,Z4676,Z898,Z898⟩,⟨Z1750,Z5329,Z1750,Z1750⟩,⟨(R u113 Z2558 113),(R (R Z7633 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z258,Z4008,Z258,Z258⟩,⟨Z1042,Z4827,Z1042,Z1042⟩,⟨(R u40 Z1925 40),Z5553,(R u40 Z1925 40),(R u40 Z1925 40)⟩,(R u126 Z2768 126)⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4154,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1329,Z4980,Z1329,Z1329⟩,⟨Z2209,Z6807,Z2209,Z2209⟩,(R u60 Z3060 60)⟩,⟨⟨Z567,Z4355,Z567,Z567⟩,⟨(R u29 Z1470 29),Z5144,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2333 45),(R (R Z7304 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3463⟩⟩,⟨⟨⟨Z152,Z3765,Z152,Z152⟩,⟨Z931,Z4742,Z931,Z931⟩,⟨(R u103 Z1810 103),Z5384,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2605 113),(R (R Z7674 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z286,Z4050,Z286,Z286⟩,⟨(R Z1119 u24 24),Z4872,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1974 u104 104),Z5620,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u63 Z2796 63)⟩,⟨⟨(R u42 Z469 42),Z4198,(R u42 Z469 42),(R u42 Z469 42)⟩,⟨Z1356,Z5025,Z1356,Z1356⟩,⟨Z2237,Z6850,Z2237,Z2237⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨Z595,Z4425,Z595,Z595⟩,⟨(R u29 Z1505 29),Z5199,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7416 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3615,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z714,Z4531,Z714,Z714⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5237,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u113 Z2510 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z181,Z3860,Z181,Z181⟩,⟨Z992,Z4774,Z992,Z992⟩,⟨Z1842,Z5455,Z1842,Z1842⟩,⟨Z2673,Z7749,Z2673,Z2673⟩⟩,⟨⟨(R Z323 u39 39),Z4087,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1187,Z4927,Z1187,Z1187⟩,⟨(R u40 Z2046 40),Z5779,(R u40 Z2046 40),(R u40 Z2046 40)⟩,(R u128 Z2871 128)⟩,⟨⟨(R Z511 u106 106),Z4262,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u91 Z1409 91),Z5082,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u60 Z2259 60),(R (R Z6975 u24 24) u88 88),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3668,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z776 u77 77),Z4576,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5281,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2530 49),Z7495,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3978,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1023,Z4803,Z1023,Z1023⟩,⟨(R Z1870 u104 104),Z5512,(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R Z2731 u125 125)⟩,⟨⟨(R u103 Z345 103),Z4126,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1286 93),Z4956,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2133 u106 106),(R (R Z6783 u16 16) u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z2999⟩,⟨⟨(R u91 Z546 91),Z4328,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1441 91),Z5110,(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u45 Z2306 45),(R (R Z7227 u24 24) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3733,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z906,Z4693,Z906,Z906⟩,⟨Z1761,Z5341,Z1761,Z1761⟩,⟨(R u49 Z2577 49),(R (R Z7639 u24 24) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z264,Z4014,Z264,Z264⟩,⟨(R u93 Z1070 93),Z4833,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u40 Z1937 40),Z5573,(R u40 Z1937 40),(R u40 Z1937 40)⟩,Z2772⟩,⟨⟨Z406,Z4167,Z406,Z406⟩,⟨Z1341,Z4986,Z1341,Z1341⟩,⟨Z2217,(R (R Z6822 u24 24) u88 88),Z2217,Z2217⟩,(R u60 Z3067 60)⟩,⟨⟨Z574,Z4377,Z574,Z574⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5153,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2357 109),(R (R Z7398 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3488⟩⟩,⟨⟨⟨Z160,Z3774,Z160,Z160⟩,⟨Z936,Z4751,Z936,Z936⟩,⟨Z1820,Z5404,Z1820,Z1820⟩,⟨(R u113 Z2615 113),Z7691,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z290,Z4055,Z290,Z290⟩,⟨Z1131,Z4904,Z1131,Z1131⟩,⟨(R u103 Z2016 103),Z5643,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u103 Z2816 103)⟩,⟨⟨Z476,Z4211,Z476,Z476⟩,⟨(R u91 Z1388 91),Z5057,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2241,Z6863,Z2241,Z2241⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z605,Z4431,Z605,Z605⟩,⟨(R u93 Z1528 93),Z5208,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3619,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z720 u77 77) u80 80),Z4536,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5243,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u113 Z2514 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z185,Z3868,Z185,Z185⟩,⟨Z999,Z4780,Z999,Z999⟩,⟨Z1852,Z5464,Z1852,Z1852⟩,⟨(R Z2679 u124 124),Z7776,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u103 Z330 103),Z4101,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1194,Z4933,Z1194,Z1194⟩,⟨(R u40 Z2050 40),Z5853,(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R u113 Z2921 113)⟩,⟨⟨Z519,Z4278,Z519,Z519⟩,⟨Z1413,Z5089,Z1413,Z1413⟩,⟨Z2273,(R (R Z7068 u16 16) u80 80),Z2273,Z2273⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3689,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4601,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5313,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2550 113),Z7516,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3986,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1031,Z4809,Z1031,Z1031⟩,⟨(R Z1894 u39 39),Z5532,(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z2750⟩,⟨⟨Z354,Z4138,Z354,Z354⟩,⟨(R u93 Z1299 93),Z4962,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u42 Z2158 42),(R (R Z6788 u16 16) u80 80),(R u42 Z2158 42),(R u42 Z2158 42)⟩,(R u63 Z3011 63)⟩,⟨⟨Z551,Z4335,Z551,Z551⟩,⟨(R u91 Z1447 91),Z5118,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u109 Z2315 109),(R (R Z7233 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3741,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z921,Z4733,Z921,Z921⟩,⟨(R Z1788 u39 39),Z5363,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2587 49),(R (R Z7646 u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z275,Z4028,Z275,Z275⟩,⟨(R u93 Z1083 93),Z4853,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1957,Z5602,Z1957,Z1957⟩,Z2776⟩,⟨⟨(R u65 Z440 65),Z4171,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1347,Z5006,Z1347,Z1347⟩,⟨Z2221,Z6830,Z2221,Z2221⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z581,Z4386,Z581,Z581⟩,⟨(R u93 Z1489 93),Z5178,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2364 109),(R (R Z7402 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3501⟩⟩,⟨⟨⟨Z165,Z3806,Z165,Z165⟩,⟨(R u91 Z967 91),Z4755,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u40 Z1824 40),Z5421,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u60 Z2633 60),Z7715,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z294,Z4062,Z294,Z294⟩,⟨(R Z1143 u88 88),Z4908,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2023 103),Z5713,(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u103 Z2823 103)⟩,⟨⟨Z486,Z4218,Z486,Z486⟩,⟨(R u91 Z1393 91),Z5062,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u60 (R u42 Z2245 42) 60),(R (R Z6902 u16 16) u80 80),(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩,(R u128 (R u126 Z3305 126) 128)⟩,⟨⟨(R Z612 u80 80),Z4450,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1532 93),Z5213,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3563⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42698 ok42698)
