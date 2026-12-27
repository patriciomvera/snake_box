import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s25569 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 734173610880778264) (lf 57349) (lf 57349)) (node (lf 1286299) (lf 15033172014) (lf 1286299) (lf 1286299)) (node (lf 1614019) (lf 91269531746326) (lf 1614019) (lf 1614019)) (lf 15638257863)) (node (node (lf 13356032135) (lf 963870381587324982) (lf 13356032135) (lf 13356032135)) (node (lf 96768164659336) (lf 10403037198) (lf 96768164659336) (lf 96768164659336)) (node (lf 15772246155) (lf 130855172161606) (lf 15772246155) (lf 15772246155)) (lf 16577781943)) (node (node (lf 2080514063) (lf 105562780467216) (lf 2080514063) (lf 2080514063)) (node (lf 105564995944592) (lf 1153011674963247140) (lf 105564995944592) (lf 105564995944592)) (lf 5839151175) (lf 3522835)) (node (node (lf 99516339658901) (lf 7822284264148849655836) (lf 99516339658901) (lf 99516339658901)) (node (lf 516147) (lf 747672308692598792) (lf 516147) (lf 516147)) (lf 15101321375) (lf 3162439))) (node (node (node (lf 1335431) (lf 774708756574732316) (lf 1335431) (lf 1335431)) (node (lf 10551960982613777399822) (lf 116560447045686) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 98531217821732469624815622) (lf 96768029491236) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15638241481)) (node (node (lf 110511187370119) (lf 13423370312) (lf 110511187370119) (lf 110511187370119)) (node (lf 26941055131661) (lf 747682760227078164) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062970472298791052) (lf 9445480653445977653284) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 1711438234393477180)) (node (node (lf 44531361898509) (lf 7822131139562495524888) (lf 44531361898509) (lf 44531361898509)) (node (lf 64324987412501) (lf 936845489918836784) (lf 64324987412501) (lf 64324987412501)) (lf 6510272597) (lf 3490079)) (node (node (lf 30238650343447) (lf 10603577374) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362575925) (lf 9395699724) (lf 4362575925) (lf 4362575925)) (lf 942183) (lf 3539291))) (node (node (node (lf 4630683653) (lf 10603749406) (lf 4630683653) (lf 4630683653)) (node (lf 1466531) (lf 123159664394326) (lf 1466531) (lf 1466531)) (node (lf 7047028807) (lf 127554489745446) (lf 7047028807) (lf 7047028807)) (lf 1957999)) (node (node (lf 11476770955) (lf 7822104113566684741648) (lf 11476770955) (lf 11476770955)) (node (lf 97318390243469) (lf 936833944711200790) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436416017) (lf 1153018270220484656) (lf 5436416017) (lf 5436416017)) (lf 2105537)) (node (node (lf 114910844559503) (lf 7822239225953552613400) (lf 114910844559503) (lf 114910844559503)) (node (lf 31339772796967) (lf 1071964473856475204) (lf 31339772796967) (lf 31339772796967)) (lf 1810643) (lf 3359023)) (node (node (lf 100615985488019) (lf 7379508371979579588652) (lf 100615985488019) (lf 100615985488019)) (node (lf 864795044384964764) (lf 82472901722126) (lf 864795044384964764) (lf 864795044384964764)) (lf 1990819) (lf 3244397))) (node (node (node (lf 2617319431) (lf 1335342) (lf 2617319431) (lf 2617319431)) (node (lf 10846928735012479320070) (lf 698140415009931276) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 128107132035271) (lf 13288128568) (lf 128107132035271) (lf 128107132035271)) (lf 16443662549)) (node (node (lf 95118293049483) (lf 774698303832293392) (lf 95118293049483) (lf 95118293049483)) (node (lf 61026049777679) (lf 15570526312) (lf 61026049777679) (lf 61026049777679)) (lf 5704818709) (lf 3178761)) (node (node (lf 1220629) (lf 7084261378811794538524) (lf 1220629) (lf 1220629)) (node (lf 135801968320663) (lf 1108016360619688046) (lf 135801968320663) (lf 135801968320663)) (lf 761885) (lf 3391803)) (node (node (lf 31337759285257) (lf 123156845821996) (lf 31337759285257) (lf 31337759285257)) (node (lf 11806208975238779568176) (lf 9076734911060837531662) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 15906676933) (lf 3441021)))) (node (node (node (node (lf 286727) (lf 810737553325326360) (lf 286727) (lf 286727)) (node (lf 1286173) (lf 105565196386356) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 140747555733526) (lf 1613893) (lf 1613893)) (lf 16040911015)) (node (node (lf 40133315338247) (lf 900825489529700416) (lf 40133315338247) (lf 40133315338247)) (node (lf 127555161342088) (lf 85221681070094) (lf 127555161342088) (lf 127555161342088)) (node (lf 14832771269) (lf 127557308317776) (lf 14832771269) (lf 14832771269)) (lf 16577650871)) (node (node (lf 81604190059559036492267526) (lf 116557896908816) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 7717969971) (lf 891803996086911014) (lf 7717969971) (lf 7717969971)) (lf 7986667543) (lf 3326231)) (node (node (lf 117110136316053) (lf 109961632350236) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564861) (lf 1107960283043135496) (lf 1564861) (lf 1564861)) (lf 1843297) (lf 3359055))) (node (node (node (lf 1597579) (lf 954852741669879836) (lf 1597579) (lf 1597579)) (node (lf 855771350710796430) (lf 8265042170506912530496) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 963880284776317062) (lf 114360215797796) (lf 963880284776317062) (lf 963880284776317062)) (lf 7449976939)) (node (node (lf 10268778629) (lf 14362001475) (lf 10268778629) (lf 10268778629)) (node (lf 26941055082509) (lf 891797948303196180) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747531) (lf 9445624768634053771300) (lf 7449747531) (lf 7449747531)) (lf 17249001663)) (node (node (lf 26939175837705) (lf 8264916047727113371672) (lf 26939175837705) (lf 26939175837705)) (node (lf 64324987297813) (lf 1098975076504469552) (lf 64324987297813) (lf 64324987297813)) (lf 6510272537) (lf 3227941)) (node (node (lf 47832446984211) (lf 100066161770526) (lf 47832446984211) (lf 47832446984211)) (node (lf 4094074925) (lf 134149814779916) (lf 4094074925) (lf 4094074925)) (lf 106994141370981130044981282) (lf 3473761))) (node (node (node (lf 11074084997) (lf 819749701120606252) (lf 11074084997) (lf 11074084997)) (node (lf 10773348923200854310916) (lf 10402988040) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729796874309) (lf 135251071254566) (lf 57729796874309) (lf 57729796874309)) (lf 13651122103080490516530)) (node (node (lf 7453250302387237781643) (lf 6641530507245635469328) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709976289488486564) (lf 1153006726825377814) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027399313) (lf 9076734929752535203888) (lf 14027399313) (lf 14027399313)) (lf 3187075)) (node (node (lf 7674638247921714299016) (lf 7822284261949826400280) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 65424767508519) (lf 936857584546742342) (lf 65424767508519) (lf 65424767508519)) (lf 1827019) (lf 3522863)) (node (node (lf 118209782210711) (lf 7896026213243641315372) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362592287) (lf 96766553096206) (lf 4362592287) (lf 4362592287)) (lf 7047258181) (lf 3195253))) (node (node (node (lf 2617434119) (lf 864790088998453300) (lf 2617434119) (lf 2617434119)) (node (lf 15503646887) (lf 792718755963994124) (lf 15503646887) (lf 15503646887)) (node (lf 114912455598217) (lf 16509747256) (lf 114912455598217) (lf 114912455598217)) (lf 16443416757)) (node (node (lf 95117487743109) (lf 819734300642885648) (lf 95117487743109) (lf 95117487743109)) (node (lf 91277957943850287122169870) (lf 16509747227) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 134704470319301) (lf 3326217)) (node (node (lf 46731190542357) (lf 8264916049926136627228) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107986125593821334) (lf 9445363544462503018504) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1810645) (lf 3375425)) (node (node (lf 10330428896601853558792) (lf 963870381587218478) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11806492703664705568816) (lf 96766955749396) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 15369543845) (lf 734170311808974864)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864774695835664408) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 846763051944411276) (lf 8265105214304626065460) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14295834821) (lf 9076590800270807924758) (lf 14295834821) (lf 14295834821)) (lf 1908841)) (node (node (lf 9740205138888510980100) (lf 1008911880586788928) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3154468875) (lf 1044920335231418382) (lf 3154468875) (lf 3154468875)) (node (lf 15906513037) (lf 129757942218856) (lf 15906513037) (lf 15906513037)) (lf 17248985321)) (node (node (lf 711647915559436422) (lf 6641530511643681980440) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 16308936883) (lf 1071947981182058534) (lf 16308936883) (lf 16308936883)) (lf 135804653068487) (lf 3440925)) (node (node (lf 117110136283269) (lf 117658213859356) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564851) (lf 9445669789237164769288) (lf 1564851) (lf 1564851)) (lf 1153045214564942032) (lf 3424597))) (node (node (node (lf 872488965) (lf 89620801241118) (lf 872488965) (lf 872488965)) (node (lf 8191210140077751713934) (lf 8265105220901695832128) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1646665) (lf 134151425392676) (lf 1646665) (lf 1646665)) (lf 16040943787)) (node (node (lf 110511187435657) (lf 15033172035) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926403915789) (lf 1098963531162615828) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449665551) (lf 9445615762534310641702) (lf 7449665551) (lf 7449665551)) (lf 140753999085790)) (node (node (lf 10035244958226898321416) (lf 954846689523777560) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 134702322573461) (lf 108862053597240) (lf 134702322573461) (lf 134702322573461)) (lf 6510157849) (lf 3162407)) (node (node (lf 100615582834835) (lf 109961766567966) (lf 100615582834835) (lf 100615582834835)) (node (lf 499757) (lf 9445471633052583362572) (lf 499757) (lf 499757)) (lf 1876131) (lf 3162467))) (node (node (node (lf 13221601413) (lf 1008900885470511148) (lf 13221601413) (lf 13221601413)) (node (lf 15369347237) (lf 891797947497889800) (lf 15369347237) (lf 15369347237)) (node (lf 57729259970569) (lf 108863462883376) (lf 57729259970569) (lf 57729259970569)) (lf 16577880243)) (node (node (lf 24740957921293) (lf 7822122127965194256400) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709976289488437388) (lf 11812429872) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430150867) (lf 1153035862406725688) (lf 14430150867) (lf 14430150867)) (lf 3285391)) (node (node (lf 1543675923) (lf 109961363914776) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 1107994370387132486) (lf 34638307581975) (lf 34638307581975)) (lf 1663131) (lf 3359031)) (node (node (lf 7896026205551422750854) (lf 8265006130714777223212) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953575607) (lf 127552879132686) (lf 12953575607) (lf 12953575607)) (lf 7315693605) (lf 3277175))) (node (node (node (lf 10134560903) (lf 954862087988478004) (lf 10134560903) (lf 10134560903)) (node (lf 15637733541) (lf 936833944040112140) (lf 15637733541) (lf 15637733541)) (node (lf 936859236700815496) (lf 127556503011396) (lf 936859236700815496) (lf 936859236700815496)) (lf 13798700558169410289718)) (node (node (lf 11611021453) (lf 9664053264) (lf 11611021453) (lf 11611021453)) (node (lf 26941189365777) (lf 792723704772952100) (lf 26941189365777) (lf 26941189365777)) (lf 134704470204565) (lf 3195149)) (node (node (lf 83418980840614172431630340) (lf 7379508363183486566428) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737953558553) (lf 96766150443016) (lf 35737953558553) (lf 35737953558553)) (lf 6510338135) (lf 3506497)) (node (node (lf 10268885140) (lf 12885426222) (lf 10268885140) (lf 10268885140)) (node (lf 140750441922748) (lf 135249863294996) (lf 140750441922748) (lf 140750441922748)) (lf 7047274567) (lf 107212047761424)))) (node (node (node (node (lf 1335429) (lf 1008895936929988632) (lf 1335429) (lf 1335429)) (node (lf 8117414155484147122316) (lf 8265006136212335362102) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14295801989) (lf 9445615753738217619478) (lf 14295801989) (lf 14295801989)) (lf 1621353597059760200)) (node (node (lf 84122371432583) (lf 13087801408) (lf 84122371432583) (lf 84122371432583)) (node (lf 15771984011) (lf 1107970730014720014) (lf 15771984011) (lf 15771984011)) (node (lf 15906611341) (lf 140753327095916) (lf 15906611341) (lf 15906611341)) (lf 17181884648)) (node (node (lf 86871016292486) (lf 8264843990133075312664) (lf 86871016292486) (lf 86871016292486)) (node (lf 1482805) (lf 96760781733915) (lf 1482805) (lf 1482805)) (lf 999917328870719638) (lf 3359007)) (node (node (lf 7822230218758660702340) (lf 94568603549726) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466523) (lf 9445408582657800060940) (lf 1466523) (lf 1466523)) (lf 140752589668560) (lf 3391835))) (node (node (node (lf 1409392645) (lf 900806791725080606) (lf 1409392645) (lf 1409392645)) (node (lf 417827) (lf 117661166649416) (lf 417827) (lf 417827)) (node (lf 40136939708425) (lf 11140530214) (lf 40136939708425) (lf 40136939708425)) (lf 1639370194860933164)) (node (node (lf 1138699) (lf 684626311284719632) (lf 1138699) (lf 1138699)) (node (lf 97318390292621) (lf 792718756635082774) (lf 97318390292621) (lf 97318390292621)) (node (lf 12322920488879407022094) (lf 9445831935316424818726) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 135255903944894)) (node (node (lf 97316511015053) (lf 7084360455804573614104) (lf 97316511015053) (lf 97316511015053)) (node (lf 1098981675319574676) (lf 891820488761327684) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 761931) (lf 3309863)) (node (node (lf 118208171548823) (lf 123155906297886) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953559197) (lf 9445525676248111906828) (lf 12953559197) (lf 12953559197)) (lf 1990891) (lf 3211625))) (node (node (node (lf 7231862348606289805445) (lf 105564055535662) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412526040113556504708) (lf 1098963530357309448) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047028745) (lf 134152230699056) (lf 7047028745) (lf 7047028745)) (lf 7852679221)) (node (node (lf 9887652997286160605188) (lf 6715326490739862650896) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 26941189316623) (lf 13154607172) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134419) (lf 9445669823322025230406) (lf 14430134419) (lf 14430134419)) (lf 3482023)) (node (node (lf 12013707411) (lf 117657945423896) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730988573316399126) (lf 1153035864219058256) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 794717) (lf 3178809)) (node (node (lf 1677910037) (lf 8265096202707324796972) (lf 1677910037) (lf 1677910037)) (node (lf 1564855) (lf 140747018862606) (lf 1564855) (lf 1564855)) (lf 15906709733) (lf 3219847))) (node (node (node (lf 11208351879) (lf 1008905279020490804) (lf 11208351879) (lf 11208351879)) (node (lf 11879620745) (lf 1107970729880502284) (lf 11879620745) (lf 11879620745)) (node (lf 876619) (lf 140750642741316) (lf 876619) (lf 876619)) (lf 2023655)) (node (node (lf 11611119757) (lf 7822239221555506102288) (lf 11611119757) (lf 11611119757)) (node (lf 12953460909) (lf 1044925283906158628) (lf 12953460909) (lf 12953460909)) (lf 1098995421161226388) (lf 3408145)) (node (node (lf 99516339626131) (lf 7084369465202851627036) (lf 99516339626131) (lf 99516339626131)) (node (lf 1405158271937314840) (lf 129751499767816) (lf 1405158271937314840) (lf 1405158271937314840)) (lf 6376054815) (lf 3195205)) (node (node (lf 237595) (lf 963886874261880878) (lf 237595) (lf 237595)) (node (lf 565315) (lf 9076545763175022510100) (lf 565315) (lf 565315)) (lf 7986798663) (lf 900827137522073616))))) (node (node (node (node (node (lf 155653) (lf 711652308504789016) (lf 155653) (lf 155653)) (node (lf 1302683) (lf 8264961099116549947444) (lf 1302683) (lf 1302683)) (node (lf 1630403) (lf 10066788374) (lf 1630403) (lf 1630403)) (lf 15638257831)) (node (node (lf 7305658333200028598407) (lf 1008913531129298998) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 127555161342116) (lf 738675560569667598) (lf 127555161342116) (lf 127555161342116)) (node (lf 14027415749) (lf 134153707094086) (lf 14027415749) (lf 14027415749)) (lf 16577650871)) (node (node (lf 3154255887) (lf 7822320286348798918672) (lf 3154255887) (lf 3154255887)) (node (lf 1466419) (lf 792724804284579878) (lf 1466419) (lf 1466419)) (lf 6376054855) (lf 3277077)) (node (node (lf 117108525703317) (lf 105563585773596) (lf 117108525703317) (lf 117108525703317)) (node (lf 516139) (lf 8560036922513145774088) (lf 516139) (lf 516139)) (lf 1827031) (lf 3211591))) (node (node (node (lf 1597575) (lf 810737553593761820) (lf 1597575) (lf 1597575)) (node (lf 86441664369572064459407374) (lf 117659958689846) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 127008023060679) (lf 11006312484) (lf 127008023060679) (lf 127008023060679)) (lf 1908965)) (node (node (lf 13490004103) (lf 14228414548) (lf 13490004103) (lf 13490004103)) (node (lf 59926672416811) (lf 792718756500865044) (lf 59926672416811) (lf 59926672416811)) (node (lf 1062970471896088716) (lf 9002803831672416895012) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 1711431637323710524)) (node (node (lf 26939175854089) (lf 86871619387416) (lf 26939175854089) (lf 26939175854089)) (node (lf 31339638464533) (lf 1044931880975925296) (lf 31339638464533) (lf 31339638464533)) (lf 5839167561) (lf 3522847)) (node (node (lf 47830836387863) (lf 7084360459103108497438) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362575917) (lf 108861046964236) (lf 4362575917) (lf 4362575917)) (lf 843843) (lf 3318163))) (node (node (node (lf 4630814725) (lf 94568939110444) (lf 4630814725) (lf 4630814725)) (node (lf 1351717) (lf 698134917183275016) (lf 1351717) (lf 1351717)) (node (lf 4899528713) (lf 129753513033766) (lf 4899528713) (lf 4899528713)) (lf 7449960495)) (node (node (lf 13624254603) (lf 83572547584016) (lf 13624254603) (lf 13624254603)) (node (lf 130304812884133) (lf 1044920335768289302) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510223377) (lf 9445615768031868780592) (lf 6510223377) (lf 6510223377)) (lf 17248821441)) (node (node (lf 114908697043081) (lf 8264961083723387158552) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339772796951) (lf 1098986071620747332) (lf 31339772796951) (lf 31339772796951)) (lf 1810635) (lf 3408175)) (node (node (lf 118208171532435) (lf 7822230229749414133804) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564735) (lf 9445408583757311688718) (lf 1564735) (lf 1564735)) (lf 8929278100447367282850) (lf 3285391))) (node (node (node (lf 4764803079) (lf 548910) (lf 4764803079) (lf 4764803079)) (node (lf 10847144907794593103878) (lf 10403020812) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912455614601) (lf 13959299128) (lf 114912455614601) (lf 114912455614601)) (lf 16443662517)) (node (node (lf 10537246859) (lf 7379472327789397770256) (lf 10537246859) (lf 10537246859)) (node (lf 91276186993368266130636814) (lf 15838961772) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 7852433429) (lf 3211529)) (node (node (lf 15944596496403) (lf 8264852999531353325596) (lf 15944596496403) (lf 15944596496403)) (node (lf 855784546461073558) (lf 1153055655428358260) (lf 855784546461073558) (lf 855784546461073558)) (lf 15101305045) (lf 3473723)) (node (node (lf 1677893641) (lf 1008905279020367918) (lf 1677893641) (lf 1677893641)) (node (lf 96718788228421268288241712) (lf 82473304375316) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 15906676901) (lf 3506557)))) (node (node (node (node (lf 548871) (lf 819744752580083736) (lf 548871) (lf 548871)) (node (lf 10478164998020038606868) (lf 7822320306140008218676) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 11953940559313576148996) (lf 6494001593950499291158) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16577781959)) (node (node (lf 40133852274697) (lf 900827140743299136) (lf 40133852274697) (lf 40133852274697)) (node (lf 127555161325704) (lf 882790748645785614) (lf 127555161325704) (lf 127555161325704)) (node (lf 15906513093) (lf 129756331606096) (lf 15906513093) (lf 15906513093)) (lf 17249001717)) (node (node (lf 87420906365067) (lf 117657408552976) (lf 87420906365067) (lf 87420906365067)) (node (lf 92487031301390908245950482) (lf 936839992360697894) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 65426780905495) (lf 3424537)) (node (node (lf 99516339626117) (lf 8265096193911231774748) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548467) (lf 1152996279987929096) (lf 1548467) (lf 1548467)) (lf 8657838175) (lf 3457359))) (node (node (node (lf 1335443) (lf 10940022812) (lf 1335443) (lf 1335443)) (node (lf 999886538786652302) (lf 109964048269376) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1035937878814244998) (lf 127554355527716) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16040960235)) (node (node (lf 110511187370117) (lf 14362894422) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926672416805) (lf 936833944576983060) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449747527) (lf 792724797640802342) (lf 7449747527) (lf 7449747527)) (lf 16577847519)) (node (node (lf 44531361882121) (lf 94568200896536) (lf 44531361882121) (lf 44531361882121)) (node (lf 93091568025198314593337364) (lf 1107982275759226928) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 5839069209) (lf 3260709)) (node (node (lf 47832447049751) (lf 7379562407478526738462) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074909) (lf 135249326424076) (lf 4094074909) (lf 4094074909)) (lf 1892581) (lf 3490145))) (node (node (node (lf 13221568645) (lf 864785690951942188) (lf 13221568645) (lf 13221568645)) (node (lf 10773348927598900822020) (lf 738675560167014408) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535120437257) (lf 140748629475366) (lf 44535120437257) (lf 44535120437257)) (lf 16577896691)) (node (node (lf 1155085) (lf 6715317483540607893520) (lf 1155085) (lf 1155085)) (node (lf 8707655931444491223180) (lf 11007123492) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15101206673) (lf 9445831940813982957616) (lf 15101206673) (lf 15101206673)) (lf 3195139)) (node (node (lf 936845489248256136) (lf 8265006119719660945432) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 65424767508503) (lf 1044943975603830854) (lf 65424767508503) (lf 65424767508503)) (lf 1826971) (lf 3244337)) (node (node (lf 6715326495144419672198) (lf 8264961094718503436332) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4228309039) (lf 9529917454) (lf 4228309039) (lf 4228309039)) (lf 7047258149) (lf 3277173))) (node (node (node (lf 4764917767) (lf 900818892459933748) (lf 4764917767) (lf 4764917767)) (node (lf 1035927981061849222) (lf 85221546852364) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595131529) (lf 17180917816) (lf 128106595131529) (lf 128106595131529)) (lf 1103514964915290292)) (node (node (lf 9731940485) (lf 900799095143514128) (lf 9731940485) (lf 9731940485)) (node (lf 91277957943850287122137102) (lf 16510050422) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 117112149942421) (lf 3358987)) (node (node (lf 46732801155093) (lf 94568469331996) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107989974220062870) (lf 9445399573259522048008) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 14832803997) (lf 3408193)) (node (node (lf 84122774184073) (lf 1008906378532012078) (lf 84122774184073) (lf 84122774184073)) (node (lf 11806492703664571351088) (lf 9932570644) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 1892455) (lf 878285499884830736)))) (node (node (node (node (lf 1106053) (lf 954852741401444376) (lf 1106053) (lf 1106053)) (node (lf 990878240020267148) (lf 117659824472116) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13490495621) (lf 9445525681745670045718) (lf 13490495621) (lf 13490495621)) (lf 1621353597059760200)) (node (node (lf 9740205143286557491204) (lf 1008913531800387648) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7181033515) (lf 1062934733740933134) (lf 7181033515) (lf 7181033515)) (node (lf 15906611397) (lf 135255500439656) (lf 15906611397) (lf 15906611397)) (lf 140753999134952)) (node (node (lf 79174434898054) (lf 7379400274593406222360) (lf 79174434898054) (lf 79174434898054)) (node (lf 12282388627) (lf 1098969578946330662) (lf 12282388627) (lf 12282388627)) (lf 122609976533143) (lf 3473693)) (node (node (lf 6641530511650192507012) (lf 123155772080156) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564843) (lf 9445795890026731372552) (lf 1564843) (lf 1564843)) (lf 123709958095056) (lf 3424599))) (node (node (node (lf 1409359877) (lf 810737553727979550) (lf 1409359877) (lf 1409359877)) (node (lf 303139) (lf 117660629778496) (lf 303139) (lf 303139)) (node (lf 44535120453701) (lf 135250937036836) (lf 44535120453701) (lf 44535120453701)) (lf 1071986469458493610)) (node (node (lf 13490069641) (lf 15033983072) (lf 13490069641) (lf 13490069641)) (node (lf 90671650296583557193433100) (lf 10403102742) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12322920488879407054918) (lf 9445624769733565399078) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 140753999085758)) (node (node (lf 10035389090457605750796) (lf 963853888912736280) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 134702322458773) (lf 114359611818040) (lf 134702322458773) (lf 134702322458773)) (lf 1549285556453179416) (lf 3211559)) (node (node (lf 118207768879251) (lf 116558836432926) (lf 118207768879251) (lf 118207768879251)) (node (lf 499741) (lf 9445480640251838119948) (lf 499741) (lf 499741)) (lf 1990887) (lf 3195235))) (node (node (node (lf 11074183301) (lf 11544059948) (lf 11074183301) (lf 11074183301)) (node (lf 12148056197) (lf 936833943771676680) (lf 12148056197) (lf 12148056197)) (node (lf 7047094345) (lf 114361021104176) (lf 7047094345) (lf 7047094345)) (lf 1108019665060905138)) (node (node (lf 80999653353768227677749252) (lf 85771570872336) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941189349415) (lf 458779) (lf 26941189349415) (lf 26941189349415)) (node (lf 16309199059) (lf 9445624786226239815748) (lf 16309199059) (lf 16309199059)) (lf 3293443)) (node (node (lf 3422740499) (lf 8265096191712208519192) (lf 3422740499) (lf 3422740499)) (node (lf 65424633159703) (lf 1044949473161969744) (lf 65424633159703) (lf 65424633159703)) (lf 999920077649821850) (lf 3408183)) (node (node (lf 1253401) (lf 105564659515436) (lf 1253401) (lf 1253401)) (node (lf 12953575583) (lf 129751902421006) (lf 12953575583) (lf 12953575583)) (lf 7852564549) (lf 3342711))) (node (node (node (lf 11208302727) (lf 963869282075697204) (lf 11208302727) (lf 11208302727)) (node (lf 11879637129) (lf 1044920335097200652) (lf 11879637129) (lf 11879637129)) (node (lf 1044945627757707400) (lf 129755526299716) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 2023667)) (node (node (lf 95118293049477) (lf 7084360451406527102992) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416622097) (lf 90170355810340) (lf 35737416622097) (lf 35737416622097)) (lf 1098999269653364932) (lf 3244301)) (node (node (lf 86321931657363) (lf 7822230220953321111580) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737953542169) (lf 107761266884616) (lf 35737953542169) (lf 35737953542169)) (lf 794719) (lf 3522881)) (node (node (lf 84122707067016) (lf 954873077803057198) (lf 84122707067016) (lf 84122707067016)) (node (lf 1153027620231151792) (lf 140747421515796) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 7047274535) (lf 819744752043212816)))) (node (node (node (node (lf 1597573) (lf 10939990040) (lf 1597573) (lf 1597573)) (node (lf 10551816850382935736334) (lf 105565330604086) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8412670170696942895236) (lf 9445624760937472376854) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 197919140266056)) (node (node (lf 9731907719) (lf 954873085252239432) (lf 9731907719) (lf 9731907719)) (node (lf 1053936882281627786) (lf 1153006726288506894) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1062970472298791108) (lf 135255903092846) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 17181868264)) (node (node (lf 1187857) (lf 85772107743256) (lf 1187857) (lf 1187857)) (node (lf 31339638579237) (lf 96767425577008) (lf 31339638579237) (lf 31339638579237)) (lf 1108007568553951382) (lf 3408159)) (node (node (lf 7822230220957683957892) (lf 864777994169073694) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1400987) (lf 90169349013516) (lf 1400987) (lf 1400987)) (lf 140752589652176) (lf 3440987))) (node (node (node (lf 2483134469) (lf 954852741804097566) (lf 2483134469) (lf 2483134469)) (node (lf 1351843) (lf 123158724870216) (lf 1351843) (lf 1351843)) (node (lf 5436416071) (lf 107763280150566) (lf 5436416071) (lf 5436416071)) (lf 15906726061)) (node (node (lf 1006739467) (lf 6641512492847125954576) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577771) (lf 85222217941014) (lf 130304007577771) (lf 130304007577771)) (node (lf 12322920488879004368910) (lf 1062946276330897456) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 2105473)) (node (node (lf 114908697059469) (lf 7379508360984463310872) (lf 114908697059469) (lf 114908697059469)) (node (lf 1098977826827436180) (lf 936856485035114564) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 680011) (lf 3375405)) (node (node (lf 100615582834823) (lf 954857684640055340) (lf 100615582834823) (lf 100615582834823)) (node (lf 12685058221) (lf 9445624755439914237964) (lf 12685058221) (lf 12685058221)) (lf 1925315) (lf 3260777))) (node (node (node (lf 1105927) (lf 109962102112302) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 1153006725885853704) (lf 1368103) (lf 1368103)) (node (lf 114912455614661) (lf 135251742343216) (lf 114912455614661) (lf 114912455614661)) (lf 7852564533)) (node (node (lf 86321394720907) (lf 7379409277394614468624) (lf 86321394720907) (lf 86321394720907)) (node (lf 61026184060967) (lf 13288128539) (lf 61026184060967) (lf 61026184060967)) (node (lf 8929188018558074372242) (lf 9445831952908610863174) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3514795)) (node (node (lf 12013723795) (lf 123155503644696) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 1062977065811017832) (lf 100617327796375) (lf 100617327796375)) (lf 6510321693) (lf 3211577)) (node (node (lf 31337759301641) (lf 116559775957036) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564831) (lf 8781388847497343172622) (lf 1564831) (lf 1564831)) (lf 16443580645) (lf 3375485))) (node (node (node (lf 13355835527) (lf 12080930868) (lf 13355835527) (lf 13355835527)) (node (lf 15637815461) (lf 1153006726154289164) (lf 15637815461) (lf 15637815461)) (node (lf 614411) (lf 114362497499206) (lf 614411) (lf 614411)) (lf 2023639)) (node (node (lf 6346382602072256233604) (lf 100065222246416) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879686289) (lf 1062939682415673380) (lf 11879686289) (lf 11879686289)) (lf 9003002017000365523092) (lf 3457297)) (node (node (lf 117108525670547) (lf 8264961085922410414108) (lf 117108525670547) (lf 117108525670547)) (node (lf 516157) (lf 135249057988616) (lf 516157) (lf 516157)) (lf 778271) (lf 3227973)) (node (node (lf 253979) (lf 1008922871206674478) (lf 253979) (lf 253979)) (node (lf 581699) (lf 9445624759837960749076) (lf 581699) (lf 581699)) (lf 6912794663) (lf 954842291477176336))))) (node (node (node (node (node (lf 90119) (lf 774708756306296856) (lf 90119) (lf 90119)) (node (lf 1269907) (lf 100067638165556) (lf 1269907) (lf 1269907)) (node (lf 1663171) (lf 108861718052886) (lf 1663171) (lf 1663171)) (lf 16577847527)) (node (node (lf 1122313) (lf 12215148598) (lf 1122313) (lf 1122313)) (node (lf 1044931881714614408) (lf 747682759824424974) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 15906463941) (lf 135253218738246) (lf 15906463941) (lf 15906463941)) (lf 16577880279)) (node (node (lf 25840603750407) (lf 7896107262643771342864) (lf 25840603750407) (lf 25840603750407)) (node (lf 3691421747) (lf 91269867438118) (lf 3691421747) (lf 3691421747)) (lf 7986667591) (lf 3162391)) (node (node (lf 99516071190661) (lf 7822320292945868685340) (lf 99516071190661) (lf 99516071190661)) (node (lf 417835) (lf 9445480638052814864392) (lf 417835) (lf 417835)) (lf 14967038111) (lf 3260743))) (node (node (node (lf 1204363) (lf 819744752848519196) (lf 1204363) (lf 1204363)) (node (lf 105014031999119) (lf 123157516910646) (lf 105014031999119) (lf 105014031999119)) (node (lf 118210990497927) (lf 107763145932836) (lf 118210990497927) (lf 118210990497927)) (lf 1908937)) (node (node (lf 84122371432581) (lf 14227767363) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926403964965) (lf 85222083723284) (lf 59926403964965) (lf 59926403964965)) (node (lf 1062970472298741900) (lf 9445525689442251440164) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 17249001711)) (node (node (lf 44531361898505) (lf 6641602569237720039448) (lf 44531361898505) (lf 44531361898505)) (node (lf 64325255864357) (lf 1062946279485440048) (lf 64325255864357) (lf 64325255864357)) (lf 5839167513) (lf 3178789)) (node (node (lf 47832447000599) (lf 98966650126366) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362575901) (lf 114358605185036) (lf 4362575901) (lf 4362575901)) (lf 942187) (lf 3375457))) (node (node (node (lf 9463472261) (lf 107213926809644) (lf 9463472261) (lf 9463472261)) (node (lf 10773132750418740527108) (lf 698136016694919176) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729259986953) (lf 130853024677926) (lf 57729259986953) (lf 57729259986953)) (lf 16040935654)) (node (node (lf 11476787339) (lf 5829873768000938803216) (lf 11476787339) (lf 11476787339)) (node (lf 130303739076749) (lf 1071941933532561430) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750363153) (lf 7674737344151785357360) (lf 53331750363153) (lf 53331750363153)) (lf 17248821441)) (node (node (lf 792713258540826760) (lf 100065759117336) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 34638441930791) (lf 1107993270875504708) (lf 34638441930791) (lf 34638441930791)) (lf 1810587) (lf 3457327)) (node (node (lf 100615985488007) (lf 8264952087519248678956) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362592311) (lf 90169483231246) (lf 4362592311) (lf 4362592311)) (lf 7315726437) (lf 3482023))) (node (node (node (lf 1543626759) (lf 819754099167117364) (lf 1543626759) (lf 1543626759)) (node (lf 10847144912192639614982) (lf 738675560435449868) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128106595147913) (lf 15838576696) (lf 128106595147913) (lf 128106595147913)) (lf 16443547861)) (node (node (lf 11610988683) (lf 7822194185559232315408) (lf 11610988683) (lf 11610988683)) (node (lf 91277957943850287122169894) (lf 15973179502) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 64327135043605) (lf 3260681)) (node (node (lf 29139004465171) (lf 86871887822876) (lf 29139004465171) (lf 29139004465171)) (node (lf 1107989974220161190) (lf 76974940848136) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1843421) (lf 3506491)) (node (node (lf 3825410069) (lf 12080021550) (lf 3825410069) (lf 3825410069)) (node (lf 11806492703664705601592) (lf 90169885884436) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 16443547845) (lf 3539325)))) (node (node (node (node (lf 155659) (lf 819738699561877528) (lf 155659) (lf 155659)) (node (lf 10478164998020038606860) (lf 109963242962996) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 97926681115941660810297348) (lf 792716001547780118) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16577781927)) (node (node (lf 9739988966106397196292) (lf 954868679756505152) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1400875) (lf 891797947900542990) (lf 1400875) (lf 1400875)) (node (lf 14027366541) (lf 135253889826896) (lf 14027366541) (lf 14027366541)) (lf 16577896681)) (node (node (lf 87420906365063) (lf 123154966773776) (lf 87420906365063) (lf 87420906365063)) (node (lf 12282405043) (lf 1044926383417786406) (lf 12282405043) (lf 12282405043)) (lf 103367511432038389123694614) (lf 3375389)) (node (node (lf 117108525670533) (lf 116558702215196) (lf 117108525670533) (lf 117108525670533)) (node (lf 1548459) (lf 9445615746041636225032) (lf 1548459) (lf 1548459)) (lf 8657838161) (lf 3539279))) (node (node (node (lf 7158066364012550996100) (lf 10469531676) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 999903581552459926) (lf 8265096213702441074752) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8486466154191170060422) (lf 129753378816036) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15906726091)) (node (node (lf 13490004101) (lf 15033172003) (lf 13490004101) (lf 13490004101)) (node (lf 59926672416781) (lf 1044920335634071572) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436399631) (lf 9076590809066900946982) (lf 5436399631) (lf 5436399631)) (lf 16577847487)) (node (node (lf 44533509398541) (lf 819738698689396760) (lf 44533509398541) (lf 44533509398541)) (node (lf 99517816152213) (lf 1153018272033013808) (lf 99517816152213) (lf 99517816152213)) (lf 6510256201) (lf 3309861)) (node (node (lf 84023517546404981246148614) (lf 7822284265248361283614) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 499765) (lf 140746884644876) (lf 499765) (lf 499765)) (lf 1925349) (lf 3514795))) (node (node (node (lf 10000375941) (lf 900814494413422636) (lf 10000375941) (lf 10000375941)) (node (lf 12148121765) (lf 747682759421771784) (lf 12148121765) (lf 12148121765)) (node (lf 7047028805) (lf 11811618864) (lf 7047028805) (lf 7047028805)) (lf 16443662547)) (node (node (lf 24740957888523) (lf 7084252365015470014480) (lf 24740957888523) (lf 24740957888523)) (node (lf 8707709976289488486540) (lf 11141341222) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123159329702032) (lf 9445840948013237714992) (lf 123159329702032) (lf 123159329702032)) (lf 3219847)) (node (node (lf 936845489248239752) (lf 105563317338136) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 30239992635415) (lf 1062958374113345606) (lf 30239992635415) (lf 30239992635415)) (lf 1728715) (lf 3195187)) (node (node (lf 7895918115861830975622) (lf 100067101294636) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228309023) (lf 107761669537806) (lf 4228309023) (lf 4228309023)) (lf 7852630117) (lf 3211639))) (node (node (node (lf 4765048839) (lf 900827139937992756) (lf 4765048839) (lf 4765048839)) (node (lf 11879637157) (lf 882790748511567884) (lf 11879637157) (lf 11879637157)) (node (lf 128107132035209) (lf 108864805060676) (lf 128107132035209) (lf 128107132035209)) (lf 2023543)) (node (node (lf 95118293082253) (lf 954842291477266448) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450033) (lf 17180917787) (lf 1450033) (lf 1450033)) (lf 134705007206597) (lf 3457291)) (node (node (lf 29139004465157) (lf 1008892084880785436) (lf 29139004465157) (lf 29139004465157)) (node (lf 35737953558581) (lf 9445408580458776805384) (lf 35737953558581) (lf 35737953558581)) (lf 1810589) (lf 3440961)) (node (node (lf 84122707067016) (lf 12214255662) (lf 84122707067016) (lf 84122707067016)) (node (lf 106115624304816) (lf 114359142055956) (lf 106115624304816) (lf 106115624304816)) (lf 7449944167) (lf 774708755769425936)))) (node (node (node (node (lf 1138821) (lf 963859940656201752) (lf 1138821) (lf 1138821)) (node (lf 990895282651873428) (lf 123157382692916) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 117111478853765) (lf 891795194289520662) (lf 117111478853765) (lf 117111478853765)) (lf 197919140266084)) (node (node (lf 9740205143287027277830) (lf 12886237248) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11611234443) (lf 1071941932995690510) (lf 11611234443) (lf 11611234443)) (node (lf 14832672909) (lf 134156257230956) (lf 14832672909) (lf 14832672909)) (lf 17181884660)) (node (node (lf 86871083442314) (lf 7822122132363240767512) (lf 86871083442314) (lf 86871083442314)) (node (lf 16308953267) (lf 1107976778201088038) (lf 16308953267) (lf 16308953267)) (lf 135804116066455) (lf 3490077)) (node (node (lf 7822122132367603810436) (lf 774706000413687838) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564827) (lf 9445831918823750402056) (lf 1564827) (lf 1564827)) (lf 140752589668572) (lf 3277145))) (node (node (node (lf 2483101701) (lf 810734798842003486) (lf 2483101701) (lf 2483101701)) (node (lf 319523) (lf 123158187999296) (lf 319523) (lf 319523)) (node (lf 4899528773) (lf 140748495257636) (lf 4899528773) (lf 4899528773)) (lf 1941613)) (node (node (lf 13490135177) (lf 5756068777307456864272) (lf 13490135177) (lf 13490135177)) (node (lf 90673421238059478307651620) (lf 738675561106538518) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12322848423588385046542) (lf 9445669805729839185958) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 140753998954686)) (node (node (lf 10035389090457605750792) (lf 1008889885857529880) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 846776247694688404) (lf 130852286480440) (lf 846776247694688404) (lf 846776247694688404)) (lf 1549291054011318296) (lf 3227943)) (node (node (lf 87421443301511) (lf 8265105202209998159902) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953559221) (lf 792710503989641228) (lf 12953559221) (lf 12953559221)) (lf 1892547) (lf 3309923))) (node (node (node (lf 13221666949) (lf 13087637548) (lf 13221666949) (lf 13221666949)) (node (lf 15369412773) (lf 1062934733338279944) (lf 15369412773) (lf 15369412773)) (node (lf 5436416009) (lf 127555160834096) (lf 5436416009) (lf 5436416009)) (lf 2007157)) (node (node (lf 9887580933094851559428) (lf 6346391609265000529936) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 26941189349391) (lf 1269816) (lf 26941189349391) (lf 26941189349391)) (node (lf 14295916691) (lf 9445669822222513602628) (lf 14295916691) (lf 14295916691)) (lf 3350935)) (node (node (lf 82814444134824463330082835) (lf 116558433779736) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93694038668630720082395158) (lf 1062963871671484496) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1810525) (lf 3424567)) (node (node (lf 13745439023113) (lf 8265042159511796252716) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581247) (lf 134149948997646) (lf 1581247) (lf 1581247)) (lf 7852564517) (lf 3449251))) (node (node (node (lf 13355786375) (lf 1008905279020367907) (lf 13355786375) (lf 13355786375)) (node (lf 15637815463) (lf 1062934733606715404) (lf 15637815463) (lf 15637815463)) (node (lf 1044949476249747592) (lf 134153572876356) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16577880279)) (node (node (lf 10537246853) (lf 7822230214356251344912) (lf 10537246853) (lf 10537246853)) (node (lf 35737416605713) (lf 882795697320525860) (lf 35737416605713) (lf 35737416605713)) (lf 990909030104334484) (lf 3293453)) (node (node (lf 99516071190675) (lf 8264952078723155656732) (lf 99516071190675) (lf 99516071190675)) (node (lf 1405154423445291032) (lf 108860778528776) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 6510338079) (lf 3547567)) (node (node (lf 10268885128) (lf 963880277192015918) (lf 10268885128) (lf 10268885128)) (node (lf 140750441922736) (lf 6125057704176870785044) (lf 140750441922736) (lf 140750441922736)) (lf 7449927751) (lf 878307490117713936)))) (node (node (node (node (lf 1138823) (lf 10201096216) (lf 1138823) (lf 1138823)) (node (lf 10551960965571011592206) (lf 109963377180726) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1630279) (lf 9445669796933746163734) (lf 1630279) (lf 1630279)) (lf 197919140249672)) (node (node (lf 110510650499207) (lf 963880277192015939) (lf 110510650499207) (lf 110510650499207)) (node (lf 1417261) (lf 698140415546802196) (lf 1417261) (lf 1417261)) (node (lf 990906280788394124) (lf 135256305746036) (lf 990906280788394124) (lf 990906280788394124)) (lf 8658002029)) (node (node (lf 9346855575561) (lf 6641539518842936737816) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339638579221) (lf 882802294390292528) (lf 31339638579221) (lf 31339638579221)) (lf 1108003719927611542) (lf 3440927)) (node (node (lf 7822230220957885309060) (lf 963857187447619614) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 855787295240175770) (lf 91268860657676) (lf 855787295240175770) (lf 855787295240175770)) (lf 843877) (lf 3473755))) (node (node (node (lf 4630618117) (lf 963857187447791646) (lf 4630618117) (lf 4630618117)) (node (lf 1368227) (lf 117661971955796) (lf 1368227) (lf 1368227)) (node (lf 57729796874311) (lf 108862791794726) (lf 57729796874311) (lf 57729796874311)) (lf 15906676909)) (node (node (lf 80396297311661228071944203) (lf 6715299469142098378768) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 130303739125925) (lf 882790749182656534) (lf 130303739125925) (lf 130303739125925)) (node (lf 1712209) (lf 1098975073886732336) (lf 1712209) (lf 1712209)) (lf 8657838145)) (node (node (lf 97316511015049) (lf 98966247473176) (lf 97316511015049) (lf 97316511015049)) (node (lf 1098981675319459988) (lf 1044942876092203076) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 12765570287955020955674) (lf 3391789)) (node (node (lf 118207768879239) (lf 1008900880973807660) (lf 118207768879239) (lf 118207768879239)) (node (lf 12685058205) (lf 9445795892225754628108) (lf 12685058205) (lf 12685058205)) (lf 1925283) (lf 3309929))) (node (node (node (lf 1006706695) (lf 123158389325870) (lf 1006706695) (lf 1006706695)) (node (lf 30239724199943) (lf 698136016963354636) (lf 30239724199943) (lf 30239724199943)) (node (lf 128106595147973) (lf 140749300564016) (lf 128106595147973) (lf 128106595147973)) (lf 7852433461)) (node (node (lf 95117487743115) (lf 7822131135164449013776) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026184060943) (lf 13288824902) (lf 61026184060943) (lf 61026184060943)) (node (lf 1744981) (lf 9445831958406169002064) (lf 1744981) (lf 1744981)) (lf 3547567)) (node (node (lf 14161207443) (lf 6641539521041959993372) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418967) (lf 1071984265065775208) (lf 135801968418967) (lf 135801968418967)) (lf 761941) (lf 3277113)) (node (node (lf 1677910025) (lf 8265105209906579554348) (lf 1677910025) (lf 1677910025)) (node (lf 1581121) (lf 9445615749340171108366) (lf 1581121) (lf 1581121)) (lf 15638241477) (lf 3391869))) (node (node (node (lf 11208417415) (lf 864791194952532022) (lf 11208417415) (lf 11208417415)) (node (lf 15637717129) (lf 698139315632504846) (lf 15637717129) (lf 15637717129)) (node (lf 1925323) (lf 127556637229126) (lf 1925323) (lf 1925323)) (lf 2023607)) (node (node (lf 1171471) (lf 7379562399781945344016) (lf 1171471) (lf 1171471)) (node (lf 106114751766673) (lf 1071946881670430756) (lf 106114751766673) (lf 106114751766673)) (lf 1098999269653250196) (lf 3490065)) (node (node (lf 117110136283283) (lf 100066027552796) (lf 117110136283283) (lf 117110136283283)) (node (lf 499763) (lf 140746616209416) (lf 499763) (lf 499763)) (lf 15101321431) (lf 3293509)) (node (node (lf 221203) (lf 14227767342) (lf 221203) (lf 221203)) (node (lf 614467) (lf 9445669795834234535956) (lf 614467) (lf 614467)) (lf 16040927463) (lf 10939924496))))) (node (node (node (node (node (lf 155655) (lf 810731499300347928) (lf 155655) (lf 155655)) (node (lf 1269899) (lf 8265006135112823734324) (lf 1269899) (lf 1269899)) (node (lf 1728707) (lf 135249997512726) (lf 1728707) (lf 1728707)) (lf 16040911047)) (node (node (lf 13745036271623) (lf 12214362166) (lf 13745036271623) (lf 13745036271623)) (node (lf 127554490237064) (lf 792718756098211854) (lf 127554490237064) (lf 127554490237064)) (node (lf 13624713357) (lf 140750776959046) (lf 13624713357) (lf 13624713357)) (lf 16577781975)) (node (node (lf 3154370575) (lf 109960827043856) (lf 3154370575) (lf 3154370575)) (node (lf 3691405331) (lf 882796796832153638) (lf 3691405331) (lf 3691405331)) (lf 5839052823) (lf 3211543)) (node (node (lf 117108257235077) (lf 8265042150715703230492) (lf 117108257235077) (lf 117108257235077)) (node (lf 11584834534455200006170) (lf 9445525674049088651272) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 1826975) (lf 3293511))) (node (node (node (lf 1335435) (lf 900827138327379996) (lf 1335435) (lf 1335435)) (node (lf 122606218043535) (lf 7822320312737077985344) (lf 122606218043535) (lf 122606218043535)) (node (lf 1035945575462789314) (lf 108862657576996) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1925227)) (node (node (lf 110510650499205) (lf 14362632278) (lf 110510650499205) (lf 110510650499205)) (node (lf 33538393350181) (lf 882790749048438804) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436432455) (lf 9445615761434799013924) (lf 5436432455) (lf 5436432455)) (lf 17249001695)) (node (node (lf 44533509398543) (lf 6715389545532692463640) (lf 44533509398543) (lf 44533509398543)) (node (lf 64325255864341) (lf 1071953478740197424) (lf 64325255864341) (lf 64325255864341)) (lf 6510272585) (lf 3195173)) (node (node (lf 30238650327059) (lf 7822239229252087496734) (lf 30238650327059) (lf 30238650327059)) (node (lf 532541) (lf 129751768203276) (lf 532541) (lf 532541)) (lf 942147) (lf 3408225))) (node (node (node (lf 10000343173) (lf 810742501865848876) (lf 10000343173) (lf 10000343173)) (node (lf 10773348927599370608674) (lf 698139315229851656) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 5436416069) (lf 134151559610406) (lf 5436416069) (lf 5436416069)) (lf 7986913395)) (node (node (lf 13624270987) (lf 702640709794234384) (lf 13624270987) (lf 13624270987)) (node (lf 6936768500368374268044) (lf 1107970730551590934) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15101206729) (lf 9445624775231123537968) (lf 15101206729) (lf 15101206729)) (lf 3162371)) (node (node (lf 936828446616682632) (lf 7379562404179991855128) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339772698647) (lf 1153029267149291588) (lf 31339772698647) (lf 31339772698647)) (lf 1827027) (lf 3506479)) (node (node (lf 118208171532423) (lf 98967589650476) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362592303) (lf 91268994875406) (lf 4362592303) (lf 4362592303)) (lf 7852597349) (lf 3539315))) (node (node (node (lf 2617368583) (lf 864790095440904244) (lf 2617368583) (lf 2617368583)) (node (lf 12282290311) (lf 747682759690207244) (lf 12282290311) (lf 12282290311)) (node (lf 128107132035269) (lf 16375513144) (lf 128107132035269) (lf 128107132035269)) (lf 16443547829)) (node (node (lf 86321394720901) (lf 94567664025616) (lf 86321394720901) (lf 86321394720901)) (node (lf 91277957880799342247591950) (lf 16375832692) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 102762974726246480931749908) (lf 3293449)) (node (node (lf 29139004497941) (lf 7822194192156302082076) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107989974220161174) (lf 9076428662987640897544) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 15101304989) (lf 3350935)) (node (node (lf 3825410057) (lf 954863182198259758) (lf 3825410057) (lf 3825410057)) (node (lf 11806492703664705601584) (lf 91269397528596) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 16443547813) (lf 3383707)))) (node (node (node (node (lf 548883) (lf 864780748853870616) (lf 548883) (lf 548883)) (node (lf 103914386137229) (lf 116560312827956) (lf 103914386137229) (lf 103914386137229)) (node (lf 11953940565910645915652) (lf 7674638250666331865110) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 15503777959)) (node (node (lf 79791760533807327459983364) (lf 963875879145463872) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3154485291) (lf 936833944174329870) (lf 3154485291) (lf 3154485291)) (node (lf 14832771213) (lf 140751448047696) (lf 14832771213) (lf 14832771213)) (lf 17249001705)) (node (node (lf 711647915559436422) (lf 702645107840745496) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12148170899) (lf 1062940781927301158) (lf 12148170899) (lf 12148170899)) (lf 118211661586583) (lf 3391773)) (node (node (lf 117110136348821) (lf 8265105201110486532124) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548443) (lf 9445624753240890982408) (lf 1548443) (lf 1548443)) (lf 12987084341976450695248) (lf 3375445))) (node (node (node (lf 1089541) (lf 774708756708950046) (lf 1089541) (lf 1089541)) (node (lf 999903581552459918) (lf 116561118134336) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1035945575395639430) (lf 130852890460196) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16040943819)) (node (node (lf 10268844169) (lf 15033720928) (lf 10268844169) (lf 10268844169)) (node (lf 59927477723173) (lf 1071941933398343700) (lf 59927477723173) (lf 59927477723173)) (node (lf 7449747471) (lf 9445525690541763067942) (lf 7449747471) (lf 7449747471)) (lf 16040845503)) (node (node (lf 44533509398537) (lf 900803493190025240) (lf 44533509398537) (lf 44533509398537)) (node (lf 134702322573477) (lf 107762541953080) (lf 134702322573477) (lf 134702322573477)) (lf 6510256153) (lf 3326245)) (node (node (lf 87421443301523) (lf 105563719991326) (lf 87421443301523) (lf 87421443301523)) (node (lf 4094009373) (lf 9002749775282748817420) (lf 4094009373) (lf 4094009373)) (lf 1876163) (lf 3539297))) (node (node (node (lf 11074117765) (lf 900827139401121836) (lf 11074117765) (lf 11074117765)) (node (lf 11611185285) (lf 882790748243132424) (lf 11611185285) (lf 11611185285)) (node (lf 4899512329) (lf 107763951239216) (lf 4899512329) (lf 4899512329)) (lf 16443662515)) (node (node (lf 24740152582149) (lf 7379400270195359711248) (lf 24740152582149) (lf 24740152582149)) (node (lf 8707709974640019669132) (lf 11811553307) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839151123) (lf 1153029265336860728) (lf 5839151123) (lf 5839151123)) (lf 3260675)) (node (node (lf 1204243) (lf 7822320290746845429784) (lf 1204243) (lf 1204243)) (node (lf 65424633258023) (lf 1071965573368102982) (lf 65424633258023) (lf 65424633258023)) (lf 1728667) (lf 3424565)) (node (node (lf 7896026202252887867526) (lf 7822284272944942678060) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228243487) (lf 114358739402766) (lf 4228243487) (lf 4228243487)) (lf 7315693637) (lf 3252619))) (node (node (node (lf 9597689991) (lf 954862082686615587) (lf 9597689991) (lf 9597689991)) (node (lf 11208532105) (lf 891797947766325260) (lf 11208532105) (lf 11208532105)) (node (lf 1044949476249747652) (lf 114362363281476) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1684411689229664342)) (node (node (lf 10537279629) (lf 963849490866225168) (lf 10537279629) (lf 10537279629)) (node (lf 35737416622125) (lf 747687708499165220) (lf 35737416622125) (lf 35737416622125)) (lf 121510330671253) (lf 3178765)) (node (node (lf 46732801187861) (lf 10469359644) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772813337) (lf 90169080578056) (lf 31339772813337) (lf 31339772813337)) (lf 1826911) (lf 3473729)) (node (node (lf 84122707067016) (lf 1008911876090232878) (lf 84122707067016) (lf 84122707067016)) (node (lf 1153027620231151792) (lf 134150351650836) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 7986815079) (lf 89619861717008)))) (node (node (node (node (lf 1204357) (lf 963853888912908312) (lf 1204357) (lf 1204357)) (node (lf 990895282651873420) (lf 7822284278442500816950) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 15369674949) (lf 1107967979624529942) (lf 15369674949) (lf 15369674949)) (lf 1621353597059760200)) (node (node (lf 9740205143287027277828) (lf 12885450816) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 15772000427) (lf 1098963530759962638) (lf 15772000427) (lf 15772000427)) (node (lf 15906414733) (lf 135255768875116) (lf 15906414733) (lf 15906414733)) (lf 16510779624)) (node (node (lf 86871083442310) (lf 7895909108658213191704) (lf 86871083442310) (lf 86871083442310)) (node (lf 8929043885775664726162) (lf 1153012774474874918) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1108007568553951430) (lf 3522845)) (node (node (lf 7822230220957885309074) (lf 8264916051025648255006) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1466539) (lf 81373255860236) (lf 1466539) (lf 1466539)) (lf 1153045214564942032) (lf 3359067))) (node (node (node (lf 4630585349) (lf 864777994370547742) (lf 4630585349) (lf 4630585349)) (node (lf 352291) (lf 116561655005256) (lf 352291) (lf 352291)) (node (lf 57729259987013) (lf 96768163708966) (lf 57729259987013) (lf 57729259987013)) (lf 7315693613)) (node (node (lf 7379382255801213173892) (lf 5829855753602429288464) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 90673421238059478307651596) (lf 747682760361295894) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12322920488879407054862) (lf 9445795906519405789222) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 140753462083774)) (node (node (lf 79724190736521) (lf 10200924184) (lf 79724190736521) (lf 79724190736521)) (node (lf 1098981675319574692) (lf 135250333057080) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 778333) (lf 3260711)) (node (node (lf 100615985504407) (lf 117658348077086) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953559213) (lf 9002803818478277361676) (lf 12953559213) (lf 12953559213)) (lf 1892515) (lf 3178857))) (node (node (node (lf 13221798021) (lf 98966985670702) (lf 13221798021) (lf 13221798021)) (node (lf 125906229502117) (lf 1071941932593037320) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874249) (lf 129754184122416) (lf 57729796874249) (lf 57729796874249)) (lf 7852679253)) (node (node (lf 9887652990688889487364) (lf 711647909048991760) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 34637904994343) (lf 13153894427) (lf 34637904994343) (lf 34637904994343)) (node (lf 16309215443) (lf 9445831951809099235396) (lf 16309215443) (lf 16309215443)) (lf 3449251)) (node (node (lf 10134659219) (lf 8265105198911463276568) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 1071971070926241872) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6510321749) (lf 3473719)) (node (node (lf 31337759301653) (lf 109962706092076) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819292319) (lf 135249460641806) (lf 12819292319) (lf 12819292319)) (lf 6778560549) (lf 3187075))) (node (node (node (lf 10134610055) (lf 1008905283517022260) (lf 10134610055) (lf 10134610055)) (node (lf 15637733513) (lf 1071941932861472780) (lf 15637733513) (lf 15637733513)) (node (lf 1044949476249731208) (lf 135253084520516) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 16577880247)) (node (node (lf 11610988677) (lf 98965710602256) (lf 11610988677) (lf 11610988677)) (node (lf 1369121227842879504) (lf 891802896575283236) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 1098999269653364884) (lf 3162383)) (node (node (lf 117108257235091) (lf 98966515908636) (lf 117108257235091) (lf 117108257235091)) (node (lf 1405158271937331224) (lf 127552476479496) (lf 1405158271937331224) (lf 1405158271937331224)) (lf 778327) (lf 3178821)) (node (node (lf 10268868744) (lf 13422362670) (lf 10268868744) (lf 10268868744)) (node (lf 140750441906352) (lf 9002758786880050085908) (lf 140750441906352) (lf 140750441906352)) (lf 7449927719) (lf 900809545336029200)))) (node (node (node (node (lf 1204359) (lf 13087473688) (lf 1204359) (lf 1204359)) (node (lf 10551960982613777399830) (lf 8265096208204882935862) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 5839069255) (lf 91270471270436) (lf 5839069255) (lf 5839069255)) (lf 1908967)) (node (node (lf 10268778631) (lf 13422362691) (lf 10268778631) (lf 10268778631)) (node (lf 26941055131685) (lf 10403086356) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062963874826322060) (lf 140753863966836) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 1711438234930348092)) (node (node (lf 26939175854093) (lf 7084261376612771282968) (lf 26939175854093) (lf 26939175854093)) (node (lf 64325255864371) (lf 891809493645049904) (lf 64325255864371) (lf 64325255864371)) (lf 1108007568553853078) (lf 3473695)) (node (node (lf 1237015) (lf 1008893184392413214) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 96766418878476) (lf 1548349) (lf 1548349)) (lf 827427) (lf 3490139))) (node (node (node (lf 2483200005) (lf 10940039198) (lf 2483200005) (lf 2483200005)) (node (lf 1400995) (lf 123159530176596) (lf 1400995) (lf 1400995)) (node (lf 44535120453641) (lf 114360350015526) (lf 44535120453641) (lf 44535120453641)) (lf 130307833233580)) (node (node (lf 9597722763) (lf 7379382255796850196496) (lf 9597722763) (lf 9597722763)) (node (lf 103915728511141) (lf 891797948437413910) (lf 103915728511141) (lf 103915728511141)) (node (lf 6510223433) (lf 1107982273275691056) (lf 6510223433) (lf 6510223433)) (lf 2105569)) (node (node (lf 114908697059465) (lf 7379517368183718068248) (lf 114908697059465) (lf 114908697059465)) (node (lf 1499191) (lf 1062957274601717828) (lf 1499191) (lf 1499191)) (lf 1827037) (lf 3457325)) (node (node (lf 118209782161559) (lf 11543101484) (lf 118209782161559) (lf 118209782161559)) (node (lf 12684992669) (lf 9445831921022773657612) (lf 12684992669) (lf 12684992669)) (lf 1990851) (lf 3342697))) (node (node (node (lf 1543577607) (lf 376867) (lf 1543577607) (lf 1543577607)) (node (lf 56628540203047) (lf 698139315498287116) (lf 56628540203047) (lf 56628540203047)) (node (lf 110514274869385) (lf 13153894456) (lf 110514274869385) (lf 110514274869385)) (lf 13724904574675183108148)) (node (node (lf 9731940491) (lf 86871082516496) (lf 9731940491) (lf 9731940491)) (node (lf 25841409253391) (lf 13959913552) (lf 25841409253391) (lf 25841409253391)) (lf 7852433477) (lf 3383707)) (node (node (lf 7748434236364146507923) (lf 6715326497336932417564) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 1108013062084804712) (lf 105015642742935) (lf 105015642742935)) (lf 6241820701) (lf 3359035)) (node (node (lf 3825410071) (lf 117659287601196) (lf 3825410071) (lf 3825410071)) (node (lf 70922862534705) (lf 7674737325460087685134) (lf 70922862534705) (lf 70922862534705)) (lf 16443613413) (lf 3416479))) (node (node (node (lf 13355901063) (lf 954863187500105782) (lf 13355901063) (lf 13355901063)) (node (lf 15637815433) (lf 698140415144149006) (lf 15637815433) (lf 15637815433)) (node (lf 1663115) (lf 129755660517446) (lf 1663115) (lf 1663115)) (lf 16577781975)) (node (node (lf 25840603766799) (lf 7822284257551779889168) (lf 25840603766799) (lf 25840603766799)) (node (lf 12953460881) (lf 1098968479434702884) (lf 12953460881) (lf 12953460881)) (lf 1761367) (lf 3490067)) (node (node (lf 86321931657349) (lf 7379562406379015110684) (lf 86321931657349) (lf 86321931657349)) (node (lf 499755) (lf 9445471630853560107016) (lf 499755) (lf 499755)) (lf 1843423) (lf 3342661)) (node (node (lf 221195) (lf 14362001454) (lf 221195) (lf 221195)) (node (lf 680003) (lf 9445831925420820168724) (lf 680003) (lf 680003)) (lf 16577798375) (lf 734172511369134104))))))
set_option maxRecDepth 524288 in
private def p25569 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36d601280e31a151cfe3e2873e9b6717c430c4db1851e0ba26d7c5e904b113ae27585529b5b02fc07d4dab8b8200b26d4c15703991efe3b387be849308cc01d82b10491369e0ab81989b4b02fc0894d83870e360c3ed415d840605742a9426b8c1a09aa6d1c113052a02fc167459b85f20fd22ccc59b0a7e16623aac7d50ea9085e10082168b2716042c947c98fb21f226d0c0bf0221367e11f82950059367601085c29b370fec03684209b331cac3e5c7c30f95365e11e86090b8536561328d938f621b825b3c12d025e2d9a6c8c0910e4f1c9c3e7c7d90dc51d2e3e7874a9b1f185c1318d8d8f621eda6c5c0911b131e043eb86e09b0f007c01281108f231f543c84d858096106a6c1c7e70ebd0f8e1e383e29b030e941f2440b87f2102a6bfc7d70f0135f62a28551093935c600280d69aa708cc1244d3587f21724224840a9a570364680c6f30e513226326855298ff0c8c2e5803f049531562e4844d0c3131161ba87310fae1d62620c157032930f61ed822c9803161c1ed86b697a30f5c6804bcd8ad2104424e493f8b061a2435a47bb83f60f340d0821e8ebb07ec1e7810704411c2e1e38d708da30e9c2ac85710d9b163c1f387ab0f5a1dc2116c20304591b2e1ea86b687ef1b5c38e419d83f2138c1054197832e005c0ce43f587ee0e241fa442f8dc60dde00886cd0d95021e03f8086822f19cc35a85470ca502263ea870a810f100c28a860b085d002602f806100c6046c0448087025231fc08b8c0518a230f41bb85eb001110a62e58248801309d463e8009000209b461386d118c10dde02d827518fa08f4004800104d631841368361184e32142e585ef06ed045e08d805f00c2017402d840308522acc5e08c010c1e045c2178d390b0a0f5c1164429880604ac08d806100ba016c2148bcf187e183c6be8d38885310a409480890236018402e805b0eba1eec62286071aa6356422d8c3a8f77016c30782751a7235fc1b08bd117ae17bc6ac845b1a562f323aecbc91afe30da214cc7f025204ac04380890236018400480010852314c61f8275191209b42f68c6318521b462e583778c321ee43dd86cd0da21c9c3ae824906ee0a741ee83008853046c030805d00b63154214893f04ea35fc5e8493f9ac23102214c40318fe021c044811b00c2017402d8d35178e354c08b8c3b08b610a40e481b9127d34d608d805b0c1e34d46bfcd390c1e100c6bec117039210ba69acd5908b634d45e64c5582520224030805b186e183c6b08d5918aa116c69a8c4e9af70f6435944ed89d213b42a94d798bda186a6bbc569094135d633486969ae70c341b24d71874e0f9a6b7cd630eb535363eb87b68f2b1b443ca853299031f0c3ae4c7f80be018402d833f18fe35bc69c8c0098ff0cfc094812b01120184031805b0012000463d8c51187a08f413585eb0c12180c1368c8118fa309c2e58d350c3235343dc86cd0e4e0924158848b18fd35be09580890236018402e805b080635bc61f8acd178e045c0898227018e354c61d845b0852143c24485529aa7016c6b08c41080635c4217860b1aa535c602d8d61188214546a9cd53189135be19f805b1a7135b6200823b00ae00b26b5c4d10aa535766ae85329ad311746af4d659aca18626b3ca950aa535966b187b88efb1e8c3be4d638fb21c9a6b0c4611abf18046ac472f80a60ccc0cc46d58daa1cba064c207019135763dd8d318f861e5238ccd310e31356e20184289ab3100c2154d4f8806353a6abcd25150d1b76391858f0dba1eba6a2cd450e31355636c871e9aa717bc6954d5184d6182430686b89a9f183c2154d4d98da34e461d4d4b847a09aa6a4c1570395351e1df82149a8b1f9c3d24d43831a05ec0164d4182ee061c01642158ad6085269fc56909e934f6201842e9a77100c307842e9a5f08046974d39847a183c1354d37876e0fc23bdc77b0de71f3c3794d358bda34aa3c4c7e70f111c0e3e187028f831f3c3e04d338fb21de23c5c6fd0f4d1b6636c878a8e7b1f7c39e46df8dbe1e2425c4d318fce1f6a36bc6d70f2534be2b683b9042d33b63be87a30e591d3e2b68cec8e231d3c3ea87109a5b189434c4d2b801600042e4840b1a531864693c7790fb21ee2692c203040e0442691c62b0c7d34863a787d50fc1347e67487e286fb0df41ab4d1d81ea085a68dc23f04820e7268cc90705ea275a683c3c51a0d345e68783e49a2b1b6437d81328e1f1dac37ec7df0e1d1b6e36d86fc8ff309341dd82c682bb05741164405880a101c2a947f78ff21fdc0164d1382c2195427b4d1183f215841054d0f8fba1daa686c3bd03020fa2685c21704260ef40cc4d0985d20e141ab4d07860a0d5a682c5610d3d340e0c481f69a03080c0db822c99ff179420d4cfd8e4a1ec63eb8730822b03fc5e4401d822a007408b47738dba1dca3a4c6dd0e911b2636487b10b511d163e287448e831f9c3a04cfb82ae00b2117c203045d33e626884f68fbb1f7c3ee4cf78ed233d63f387188e431eb43904cf381960b32678c3b507d933be1dd82c899db080407c83bf042d33ae1e383a503f20bbc1f380d10ee20834674c6db0e29339e0fc80d1041a04cc37cc70f0fbe1be21f5c5730b1d0856100818304290fa6100821486f70fac1bd83e899cb07e42ad83a50415338e0fd85750792087a670c0b503ed337e1b883c507d1) (q (ReplayFast.packedGroup 6 0x92a736c069068e385a72ece5d0f7139ae29f851a9cd306cc0af4e678c1e389a732c0430bae398c191877f0daa092a731c4e10819236e2f98e568f2b241445f81a311b51e1603585070f2a1e12730cc7f1acb172c6b24e5f9ac61ee430a4e5d9ac6092a72dc181077a39662b683e89caf010c2e58e558c2e1ee4699840a9ca7172c30c47818086103412584dd0f0136362f98d8c894b01846c2449f893e150c2524e398f62044c6ee80251c7136a63048d4a9a4f055c6938da88fab0f5c1b3406b80d61f52060c63101820a6a728c3d307e5393e2fe8dde8ef7173c05d803d055a035c3bd840a9c9b0f641ce4c2f985e2f126a8c38d042d30be6a88c2f178937ae0348dea985f01d461484af1a7a181c6174e4b8ec21c32724c6071a7936366c68dc69c8f1ee430d4e4587b6390e2c3822e9c831edc6d94e3f8f7a186a71ec5c904c938ee69987b918a938e619f81ce9c6f00f469a4e358ba61032719c1a5084138c62e487c29b9f373c30d4e2f861e057a716c56d0425384627a854d09391876391853c8c3718742ce861a9aa335446144cff89e233fa6fdc0751ab5374e03a87d89b9711fc0644dc995ee154a6c6cd8d1b1d371e0338e109b8717cc1314d8f8b92185a6a8c4ad184d34a650e895106de283268ec0db0059342e2c0822e9a0f1b141fa4ce7807a2f6e2e48d291a691f9e25684ab17b5165e2b285968fbf171430a40118e0600423ecc601085906762ad819c8faf01846e147d1888a371a368c6bd0da11f1e1008d0a8f8b0ebc67347c38be6363a3dac5f30c351eb60368dd28f5708f46a847a380ba38423d0c0611bb5167e034859e8bcb10042f2479f80da37223cec06d1bf510a61198428841707e4105421b83f6086a110c1fb04411e662b68d1c848f08cc123424584660912125c233049508360fc820c881f0fe4207479786da341a111c1fb0445087e0fd821e843b07ec10e4261846a0982210c3fb0841098e11a82628eeb11346e541558eea0552391c7750e451c5e3ba87168e9b1eb43a646eb8f5a1baa3b3c7ad0f551ba63b386e88da71e8c36947878f461e1a37ac7a30de91b3e3e286ce8df71f1437d47018fbe1c02376c7df0dd91d863f38760817b1f9c05e47518fce1d423b2c7c30fa10c2e3ec830a8de31f6437846c78fae1b1a324c7c70c9116a63da85a88a7b1e8429e47638f3a14f23b0c7970a791d363cf853c8e031e6429e43878eca0e1a37fc763070d1bb63b0838686171d3418541558e020552375c6ff02a902f637580bc8d9f1bb405e40118d9e0042363c6c700211b4e36980109be308046f84ddd80da37726f0c4431bc10cf6201833c9b5f08ec6d742498ba209223aec57b0eb9057e102815e853708fc14d421184020842109c20104250866100821884b308ec12c442d880610b218bc241062d136e20384da8457080c1154231840608c2114c203045134161d98d048a2b182c28a493f87b224fa69cc0811a7138ae1cb839306c938a60d7802c9a4f042c01642d1889a349a132c5f3046a386413242cb85960e341684e2788be3562712c0751a79372e0208dca9c4701d46a6c6071ab11cc62f887311a9a36ca710c15b039d1c5638a83870f5a1d923c0c31903311cc611a83fb0e621e041328421067e13fc0e74d8f846a0b6c6c74e1f839e009408946138b8e184a70ec3dd06f1386e302862b0b85349e0208c551a4e372a70ccd8d0c3136d62b68db49b970fe42e48dca9a771c3c1f047d587f61f52277c0811a7513ae27784ea881b0fe42064e17846a09926f5c2350be637aa70ac6051bbd384e08e809084d701f411e836104d5361601981e301251f5628384208f3708d46c247938a7a1e4c3ea879a9c2317cc6ed4e0f8186154a706c5c90bda185a705c12901211efe37487bf0c2d38263df86e89c0f364c0464e058c0210c46ac4515880601fc28a842c9c0715a427b4e018c0210ae201807508551bde3eb86f69bff009408c475f8fce1d7c1c34ddb846a376a6e9c5071ba51c263b387089bfb16e43224dd387f617ec6e98dfb868e37726fcc625016d37de201860108ca10aa27ec68306d113e627c854109f937d61db82c69be71a0c28e441b8802106a6e9cdd3084137c62b582129bdf16b43224ded8a9a152428b47058fae1c122cfc59f0b3a37ae1a382649bd316d42db802c9b930fec1a98dc91bba374e6e987869bcf125424385529bcb06fc0fa4de38ce6170a6f0c0631bb1025e05f81390225000e00181ac812b025400080969bbf18ac32247cf8dfa1c6a3bcc7cf0ef1377611a85fb04c9365611a81db068e365404a4ddb85b2098a6ecc3fb0bf214142104dd78f6e185a6eac3db0b0e08b26e9c7a30e7137462e286189b9f35fc3db4d8585b6098a2a3c3f90ba6137c206451f8806117c6c2451d8a3a151c28f4d4f8102353a6e6c4d10a35179632585e50b85372e270840c99ff100467f4dc186a637026e4c5f90a1610826e3cdb300c61ef4373c09306d71e8c373436986d20e441b54c7f846631fa6e0c2351b81371600b80130395370e11a82631b26024a6e0c5f300d20992213c403084d0cf603d842a8323094c0c8833b867a0e2c19d4dbf8372161428d47cd830615ac27b47b38b5219bc3d987d90f9936f629f8dbb87b21ad26bdc67d1af536e66dc8beb03be2f8a6dcc1e503b2300a6dbc1570325) (ReplayFast.packedGroup 6 0x3a72314c02f15f62d2c59286e3108a01545548b5b151a18a41a84b258b8a1544102854b0a8a153c1038d331ac609246e48d6d167211442054afb8aa215143038d5908b6128a558ce3f1c2520be396836b0011001641782f705c21744738872d06d61ca43798129055a00bc06b800501763b3404684310886079c5988e35151129d62218455169120be2a882050a8a081c4178f5f14e92a4e32e816f156129d604282808ef31de4048482f84e22d6c4178129055a0b840178a83017629d437186f101ad29d601781e706a120be1388af28e9715442a284a08c53078459842f79ec22b2c3148f6115ca20bc12487290e960bdc103820302322a02314c2e11ec22b94417862914ca17440178d530e521f0431c4a558096128a17bc2dd023e0bda170cf6105c121162a28551094520be5498f5b14e90b86170882f071e0e6c1668551040a151410384a3080200b411e8b5b10aa21145498a5514e92a4e15482ad15f5215642a82dd05b22c4242ac5510a9615142a78a8505b6359a170c82f071e0e6c1668551040a15141038203164a29a45938af10562128c200802d047a2c0c42282e102322a1a417c38f07360b342a882050a8a081c1018855164a29a47b08af10562128c200802d047a16dc4178b031526092458f87250bf601b43d882630232041c5434f618aa208142a282071ebf35b42514f5d960e0b645454a5594ce297453282d90556211242aca55040a081c42a82ab055a299411d802d0b7616d43224b5b840e080c08c4b559b26024242ac38f07360b34102820710a621540164b4d87920f92587c13f1a492956102820714ea2954016823b15f60aa45874b3f8d221ad2587c38f07360b344294a939ab2117c22e828494ab3d745878a75040e080c2008403167e2d3401e85fb00da295457d82a90bae354c549872494ab2c3c2018b4d00da17ec2008b3f007a081c1018b5516b609f452a8129087202443708a938f62376c08c8a9296ab2c3c2018b4d08022cfc01e84370b923d7c5aa877d08152d562fd820704061ce43de8dc71cee2a4c5aa813f021d3d7e30882889ebb15441028545040e08f40168401094521161028207108a210c0164f5b855629927acc207040602541a8811b022229727abc18903e53d5635e85591a2e1a827a9c5850d06072428d4f518eaa1db27a7c62f0aa53d362b580c70aa53d2e2ad8eec9e93070c0e3802c9e8f0ccc2f34f4587ae16140e4822c9e87156c79c4f418b0a06e41164f3f87ae07141144f3d898615cc3c5c55b1e721e2c2c74f3b8a9a152428d4f39875e03441064f37899a127a798c3a305de3cc22f3c5e704b13cd633d85830d693cce0c18df09e470ef47914f31851e0ada794c6891e513cbe0c184f49a1b159c6864f2d81de084a795c65d06551b0e2b386c31e4d3ca60df83669e4f15fc2ca4f2581960aca791c18104211d261748749096d3be60b08ef89e430ed41f84f1f8e8e0ba278ec67d0d691d4e376875306a91d1e39087469e370ee476a4f198d820fd278bc3b907e13c563a082e89e2703bc6974f118afe1afc2ca4f0f8cba3482369c0af03ed16a636985a881d30eb432e869e81bb03a406e802c9e1b0bec12682808bc311fc250849d0bc2106a785cd0f0d413c2627b854d09413c1e0c484f69a430eb4690869e9e0b1d5438e415f89aa057a781c3d507e134de1ea86c11a6d3c061d985610c6a1a8277fc18106713bf612683369df7134428c4ef98caa0ce277bc0ed04213bd6265859887e70f5436083f29de70f441f64ef18b022f42777c60b084d3bb60b3820a9a4334841954eeb872e0b22774c4d109e53b9e0c783e89dcb1b1476e4ee3860a1d7a770c6bb07e93b7e2be85949dbb158c2ca4edb85fe0fd23a4c7490f193b6607682169daf159c10b4ed587a20fc2769c061088617ec0498d8908413b462eb8e709ba722e408388b68dff11946e9447b9d0e0c946b7435180ba048c04642a783c239bc3938094853f010c7438ced0a8d06a611983fb0dc61b846b187b11afe354c6ee8421054e0a7c1a8834d03521bfc1bb847b0d9d33ee03b8cfa9d9f17ec1314ecd9ce204a46c84ecb86d60252764c159062d36a603c8da89bff01dc6ff81d09d8f172c01a86e30dc2358c3d884290496370c1d4828f1d853b1601a81291b223aa2004c09300120252761c5f300c2370c70b830507963b0617487450dfd3afe2f98e529d7b02441b587bd1b6538d603d8d4c89cb139471a4ebb8be6186262ac5f318a937f62d98dfc9d73115c30d42458646091274dc5e91d353ade2ea8329011a3ad6393824a8f03175c3c04eb38c9e0c5a758c04d080213c401680e303353abe1ef83789d5b0244755c36b0f7a363a754c5cb1ce13a9e71f80949d4b024471fc36b1c7d3a8e2f88445006a3a5e2e58e969d4318c414d4e9f806e024a74ec7bf1c2700c402e8e129d37015c20d4e99806217b40958e978f7e024274ac1e701293a4e2e4840a9d23175c7314cff80aa33fa3cdc5f70f353a3e15480d69d1b02046b44e8b8bee1e82743c3251d0d3a2603f8d5e9cf3180473c4e7d8bee00c408e8e7c9d0f17541254e858bae102a319c47d0c653a0e18683669d03092c6b7cd6f06e939fe2fb8061024a39f61708e7b8122364c1314e7988c20cf273bc43d0c2d39d60378e73826e3692738c03b0552354a737c0410646))) (q (ReplayFast.packedGroup 6 0xb442198ad114c6047c587400585a2094405980ad15a20e6c102838f040e0014016823b058e29143f6400588660b441288463000a122c05a80b308da10c456887eb14c62b645708add0b9237841c7839504de2b341f68ad500da1fd41b8826484a30014168843309160e3c1cd87f7058e093c3bd825104762ab431d85c3080609f411988a08fef0014168843309162b441028395040e2b2c11d85e3009209bc13e8259005a100c3fb8cf10466222c17a884e8fef100c2458205040e391c11987f69c8f04fc5408233159a0b644fb4acb800a10cc2458ad915a20b442198a63007a2b2c1548ed10e521bcc17b8b0e9bc32b2c56c8dc98086175c6e48ed0961f2c3c54047e795fa12c4541423384662b62219c2d10aa21514219823d0fce12726e4cced081535966b28ea89adb2b7c56e8a5189562b92219cb5b086529165288a628efb117c71a47758aa2152c2a2854f14de0aa46e44433886635b456f82d115a200143ba8a4510aa393c52b803b05522cfc75487290e5a1bcc3be8de11c6e3d726f0c2f7151a012c3bd8e26967f2a4416c8b0c94af2bbc16c8a82948b2b443ba839b08660e3c6b682c705a229142db884305522bdc7138d7c948b0b446be87e7840a081c200804b00591dd62198adf05a22b445378a6714ba049c16c8403040a081c3ba877b005a356405987ee8eeb15442a2804b093910ce56f8b5b0eea0e6c5ad8551148a0e3c6b682c715be0b445688545093a10cc0968205040e012c3bd802d0b7a1f9c32288548fcf1fbc059885a88670814103843311c6012c3bd802d0b7a191442a884305521f9a528c2a9159529162a8854508021272471c4ad15151dd62568a5c85a3081c1018a451bc20b445a4877516ae04642588a8e85a300141688a451bc2391c4718e4f14a212ac52b4a478bb2348a471ca451bc229d46f088e314de12b45ad8a5c91c729142a88545093a397c7388401071e0e6c12182c715a2291459f8205040e238c016814d0fd9238e1c7839b04860b1c5688a45167e104c52388e29ce329141688de11c8e00142a8839b071e152c2a2854f1d3a0b1c6e485d9095639c274eca451ad9397e56882a9053a291400282d11bc2391c2ec8e5f095635b4738cd2315f935b62a882050a8a081c6b64e5f855215441028545040e35b457b4e4796a62d2c1038203095a04645484de185a237845704e07889e115459d4de18aa229142a28d69093935b66b6849c9b1702446c9879a964b0184703879a94972d5c2258b40948f2d6c0a44a4585a22b843ba839b071e292c1638a47164a294452b84b116b62912536cb11161212c45424a478eea2d6c5688a470736081c102838f14960b1c11d824f04e200b442a8a6c964b08ec10282070806093c0164a6d828a1fc2529c031006e29b2525cad114962c945298b5b15a20514680c8f112022a4e17788e694a70e541c783ec949f024474a80631661292e3ba8a5716b629142588d6114a1226e68080d68eeb001431587751136290e2ec863e91370b44570486d80a63d1a3bac2d10eea2b82413c0631b1637823bac38f07360b1c521854b072a1dd435a854f0bfa081c102838f07360b1c6b680050bc608ec315854507321a4427986530b86006c348839b0ff2209a3bac0050c560e3c1cd82c70bc6290c10382051ada08ec2a283990a9e080c34684f3149600b441383390eea07d433d867d03a1209e10282010336189444d886d1526209a525c5fd0476006c6f14a43840e08146b684311a9a0b745288435149d0b76227844316710b4600282d105ba290c24584311a9a11645288437149d290e1688a4308a6294a521c45905a1217e42f845108ae2cea42fca530892293a16ec2d108b20b745688a4314ae292c2f685cb1cbe3aa216ec2d1040a081c6b682dd089a293a16ec207040a35b411d8ad108a211145368b39080600b45ad8053154e04a40188b4104022a2c05d805d05ba218c4b7885f04a627940b2816706ee37a6371808c9b5712c45454b618f621e8a59fc12f025229c2592c12914c529660318ea2948f048c0948a5c85a32b44102820705a2291c5218a4f1ada29645254a47948e29b430d80310f7a0dac0048a6583ce2cba523cad1040a08041038d6d148e29942e580350c361ee43de8d6306d6092c7ac831903a607740f18a6114be2bee02a8db6948f291c52ccea91ac6391a523c207040a35b471f80310012079c57942d185a22b42306c60d0c12181458a460d96c2183458842d185a22b523bac2050402014c0ca42d18b92081410087750c320b443dc87bd1a66358c1b58afb1486291c01e8ed1081a151c52584dd14b2014c526c33303351dd672385f30be208141038d331ac61dd430d87bd06d62bec5218a51149a291c768823d1496014c201802c95f700dc0f380091eb12be63158d96955b081410385bf1b552956031884583ce024a417c325069221923bdc205040e37a23a5c673167e194a314c4b1150d0b864178248800b2b4457182e10aa2151452a800485ef02ec08f80d6800b0014524423395ba10dc57040d3886e36ca002ca6305ee0b840178129000a1d2c31480d302c62d6c548416380c617142228ebc81a7018c1fd8129055a00bc05d88450ef62cf402b805515f22ab411982490e4a1ca439686c70de60dac069816301191dee09484390ef521162e284450be2) (q (ReplayFast.packedGroup 6 0x17960f1809486c315442a585450a9e359c2f28b56850b075404182850c1a004c5338b5b00260144534804f009a100c571836115ea2a9c54585cb00ba0244371836b1ac61ef41258617065217bc2f68b43168a29cc5a04361802629a469a82030efe34cc37487b9012202546c7805d00be074c2f78a7f15320d846e24a738c56192c2ef8d9694d3080c08d812f024a36845434a678c1a004c533811b025e04946ab4a6781061834026828514ce024404a806103c62a82533c0830c1a013c026805100320a140ea836b0f7a299c53480611d2d29a61b587bd0dc634cc2018ae3160e2cf4550862b0c0e13946c78b130bde177c58a864b0b85299e57a8aef149f172475d460d850a0754201808315c6081410386f7092e29a45278a6701221b8c3708d330f6229cc69a8af5160e08ec3d1802d00f61832533c205040e016c030802d04762bba527c083050a29a40ea84030dee299c5274a6995c60804103811b025e03ec5348ced14e5299e57184970dc60dac69987bd1a6a3afc5834a4f81220184566428583aa100c042802f0dee0a220eac08315c60a140ea8827806e125c56c46d58f3e2b8a0eacae30402081c0ea8a4f104e046c24880fb14ce0a74162877f0daa30a2413ca4f15c6209c031809115231b8c6998a679d261e7a527c12f14ce1b8c5274a679a66299c69a8ad894cf125c57141d595c6004c028804d009e03ac0ea8d331d262ce43cf8af514b304bc52c41d594ce081410186e30f060244049812303a62b742f8842109fe34940e68a7d03aa29fa533c2070406018c02e810f15190a165718b1f00c6299c14280910dc634cc539c491092e2c8469a8b1c94d32b8c14e82c508522bc2533cae3050a046c5718201040e299c24880fb092e2c8414e82c5163a34d4578877f0dab1b542144a6780a22c742f88ae309222f6c5904a5d8f7229166998e92904f2b8c2488b488f3f124424b8b3a8c1b125c54545e582763492142c037092e2c72041cae3000a02b402d8285010601e403b85e5158218343cf8a6716122adc01885f114d202423cfc005010601e42f28ae3050a2b04306807700b602b42f9879f006229846ca8a6a8f3f001403b805b015a024437087b11b861e7c16d8b1f04a22ae23cfc00500f201dc723460d800a016c0568b2314e62c345ae80311b1517961428ae31582020c571862b000a01dc03c828500b602b42f2860d14de2c2455f803101221b843d88dc11d322d42306c0ad000a016c142808300f201dc571862b0bca298c571862b006202443708d7f15223a644138ac68bcb2d2c5868ac30f3e3a645af4083850a020c5a58a8d163e29bc5718a951c261b843d88dc716123d1c5378a8d15c629145a48ab108a21792041c285000a016c0568083088a17c4306807d14ba00c404886e11afe2c0c0358a7e9607001403e8ae309622a447a38ac4952317c40354a5d8be2111452e8a61165229a637087879afe01aa306c5f1088a001402d8ae30c1a00c45348a5d14ce1e8c258873914ee1e1c31584211d32141453c460d800a111402d80ad15c615442a585450a9e024437087b10c1a2a1c542879b1ace18ac4138e9915311836222800500b602b404886e10f622b8c258860d164e18ac74c8827165518362228ae31b8e29b43158645104e1832041c00500b602b45918a73152200c422180910dc21ec40418ac300fa2c343d0c5fb0f41020e5488005050a02140cf808315c612c47a38b5c9583110c5a58a9588ae11445a485e589162ce2142c005010a0204142800500f6020402d8ae30bca1fac2458a95164e2c745818a87164629a42288e7c952b2b045a98a9515222a147188a8a96a72ca4370836b0f621ef459e87a31d162d7259ecb0d162238345834ac195c6122c22c8a97889e2cf22f2c085000a01ec05681490bca2a5c22c845516a52a5e03d807f0102016c54b8a7315862a445868b3f1b212a5e02d808100fe01ec0848203152e215446b88eb084a23bc5608a8514fe2a5452e81a300622c92560cb29095e1b845b08b1082132a3c5608a7116162ca401880bb05b2042254bc02115c618ac2f180230c0e170c03d807f0102016c71b8a8514fe29742f9803101221b841b587b10f7a370430b8a990b8e192c54b4e3781022ca437087b11b8e2b32594ce1314c51796002807b010201fc0108ae316062a1c5918a6915722c842f9803108ae39fc7098b270dc61b841b5862b0c0e34cc3d887bd1c6e370458e8b2b0bca184c5944f5b8c0e19127accb0b05b22a3a59ac41109e52a265448b349e8f18246ef4ed1837e07c2544c4b115113af64278a451d5b12c45ab4ea3826e04f40024e9d840a081c2dd85bd00593a663028644949b13c45264d918062384c05d810982121b82130c2d903b60d1c1a88d9304c133f667e8d528def0814103823d010200b20d3cd911aa5042611a86f70f62098c13081090b46069c3634e9788ae17cc74b4e71895a2b7242fc85f1d5a2cea72fcb2116ae1e6c5854e47969e37865628251162133c62b083b30d412c3e67b83e495ab29144274acb88ae172c74c4aad8e7e1dba522c4af111712b45a7484f8aa2152c2a2854f151e359c2558a8c8fef38246e847f587be29ea008c01102e11fae3038dde886719ec28b42d188861eb2128c1dd0a0e3b4a056c00515a2298c08f8129150201bc5244005800a) (ReplayFast.packedGroup 6 0x14056807500e601bc038851900a20a9c04f8b23163e2ae411985071209027e02d8005015a01cc03782a700a201d42a5854f00e214645718203167e08cc16e809f0f290b7655b82d914fd08ce119848b08a60b72153c0750a96153c038851911d623bc04f852b1171014602d800500ea152c2a780710a322b8c1cc805104fa0a9a028c07500a10a9e002807500de01cc0568855054e23ac477841f0ee9016e2108ae30a96153c248839b092e12bc3bd807500de01c428c8c2f071e08cc2fe805a871f081c10080fb053a07541c744af95c610841cd849109c212bc1b084030dee0a0a1b0cae3040e080407d863b06c107562eb81d4895f10845718207040203ec31d849100ea01bc25744e195c6124421584e1073201bc02d44e195c61084248842b040636845718207040203ec31d84af8c8a016a230c1a115651086009804500090e6e1008207058a03ea1c7c74b16710d863bd8d2506c1075602181d4850b2bc458e804305090d863228ad5109e3ab45a442dd9eb22c82153c0ad07360e3c470827d058d016e02d85510a9615142a78b57169e12b46b341099676049c54540839852049c5414051963e2c9c037862880472b8c011805105ba122c53a405b8406007456a884f09622d22028cad100a2020c0428ae308061bdc02d8005015a01ec15381090292215447841098806014437b8ae30046122c084844f160d04260418ad10046016c0568ae3054e122c210844f16822994592405b80462b8c24b808300b639e4703405b95c6020c153802315c6125c3068a4b15be112c2578a8a80472b440288ae30106008c02d84030dee118473c87eb10aa27da011c02300b70d8456e402380b62d6c20180510dee008c030805d1509008e20180510dee2b44103820500b600b411d8e9d0046020c57184970c021914084405b8046020c57184970806014437b8ad100b601fc03d86e7054e2154270803701221b8c3708d330f62102c72f859d04c62a142578b1089c32af45838b41165e17dc6ca42a78c02377a084c6e702120a9c59d8e5f006e2d52084cafd02122d02153c2a70f361ce41b58091095e00dc54542a795de2c1c084c0350ef23a12011c05115a20d8400280ad054e016c0118b490dee01fc03d8108854f00140108023015a2b440288ae30106176404284e509c2180437b807b029223ac42a862b054d1386002805b015a0d84568808309c22b8a272cd7d000a016c056836115a2020c571845d09c329bc01880910dc21ec4727805b169e1e6c584807915a90d86568805115c60814100806306c200c4019842109c202b452f8a7114d6079c04a86e10dca35fc6408dd914f213940cd8319095629dc35287f506f1139627083610062018c0568a6b03ce02543708d7f1bb229e43728d310f622b8c2108a71000a2b4426e85330a6a141c2c68a6114f601dc03e86a509c91386571882706c11086245849114a50d86571842109221e7c210841d15a2014404183611d7a09c411e8205040e080c03c8da1005a046c2008a5100c602443718d3316763a14614436180c6080c1b0801d0236024437087b109c10d8620e884f15aa0d84585479f95c6393c041474b91c62cea373c12f14cd16460118d9c88432b8c0418e4f00c602b404886e10f62001456880830b22139403e84210b3a17d453b8ecd04e21f9a210c06301221b846bf84210dce141c56246e78962141c53f459180c602b404886e11afe1ec4002807900ee164421086e70f36141c55b46e7800a01e403b8de08b2317d42fd8b1089cb107453688551d9d1386572879b15990e6601080230bb218ac2fe82a78b86152c1ca83990a9e1d2a142cae30402081c07d829d058a2bc42eb81d5881633b46a940518026001402881d5163a113c0098005009a0754551804f15e2014458e8e65163507560098005009e0134028802f03aa0a1427084e5054e018c54486e70f3e16443f3479f9b562d02373c013000a013455784b114f916462f781e10dce1cb2153cb3915522bdc5468b310bae048c15344e5802600140ea828509ca080c6d044e5827635b2270c013000a014416e42858106004c0028ae30bb218ac142436180c2096c09180910dc21ec43cd888b1cbd0a1607b863e83ab020c0098d6103aa004c002804f009a01441b0812f05090d860418013000a013c0ea8051005e0d840f180950dc61b946998d63190213845978e9115e51386009800500a2013402782850a9e151427a802f0f3e2bd427084e515fe1a441c7854b072a15141f7859116020f7c2c68a2c8f3f0c8c2f78e8716861a447578b468dab175c15345ef8bae39ba204c409117605a4464440982de05ac45a4361802600140268a9e850b2cec5558c291cca2cca0eac0131c0a020e0ea845903aa020c5718497152d0756570808315c60a140ea80370f3d075604182850daa0a140ea808315c617bc1b0805b00f6124459087a316150d860ea840906c11e8e547812316aa1e8a204c7eb15c50d862f785c908120a1404183610c1a2c821b0c85f10aa0d8402e8a6914e7048c0484a698dc20dac3d887bd1b862cf21b0ca8506c201843e1485f810a03f46928361023604ec2f68b0b00c2217a2f7c28503aa020c2f7808116b618345908a6782462a3a306c49115c517be04181d508061bdc026828515c617bc2488aaa8bdf020c1428ae31522)))) (q (q (ReplayFast.packedGroup 6 0xc261e580ff04360b8c1a98347197d0ade2b083b3162a082a05ec10307960a3c17883b103f2158406887c514ce1c3438987410ebe1bec39f82e305d20c1c1848131056e0acc2fb825d0c8612a431b8035017a16a253ec0ff079e29f258dc3d9040614cc0db839d08420a5403c8112962b347c6824b1381a2299c798873f0e252c4600e8aab17952c365848f229617195434f4b09845e02fc5534b079976330434e8cbc9607161c5e84aff873a2bf611780c5154d2bde0bc818b00592bd62bd87ba95cb1c3c1f34a938ad22a4a534ccf707cd1aa667b82208d4f0f1c1e4899e891f099c6cf4359942a123c1ac86bb15ca19b435486a70cf61a2c347867d14d12bc623f8aa68f5709ac3d58079084129a61be83a715720f9c3b586fd0ed21d4467a839b14822bc44f08a6714d2264c72d852512b52bc655c8af1016a09341438af38f5601e47214af1944a256c56681a506ae0c0c4134ae595160df450089b915c71c2c570c769156f33d43ae439b940226e45128a4101fe2ada1bec2f314010d666bd8ab918020e9c50089b9144a0bcc0fd80ff1a5a19b433d8a410af206ac110837d0e3e1c7467a872112b61d143aa876907360d6412d8625016a0e64143824d13c11a962d58dee891f2854352848e95b3096c4f08a01078e0a3c3858a5f05c91a9635286bb15b10a9e304823d054e170c14b839d059e013474e4ad9874e2804179870b0ed61f74310876f8c4a1a5a310c6550cd21a7c2ae8a3e891f188424786ad151e19044f089b9140203fc1478ac28d5b153c33e86ab95722a3c32089e114020a3c08182e90e861d1437e876f14ce1dd44c98e5b1599123e312869b15b2198c34c86ad0d56123c4dc8a0101fe00745404adf87760c341ec8add873a0a5c3224ad98406161c1ed854f022e123c34d4495849a0cea247c67b0c0a19a456383bb0c560a5c317839d061e0cbc26d82cf0aa612542478a9695ab0e5c1c6833695a30424116415d845a05740e746538622194a566c95b06e22892563c8b3115e170a08bc3110cc6045a4c5c6550cd21a7c682855d131518862d685b10b5e199c3104ac5861e00b2535c569082229ac2794ac38eba0f3c78f434d85c60d3410d4ac18312299255fc17900591b6e36d8770853711f423f829a95730f1c55c4abd8e1e0dea55cc3c513d52ade0d5821a95670e7468d82970b852abe00e8aae956301f43d54aaf97922aae0818101133d2aa658787ba954f08b4117807702252a8e67b83e09533161c1ed854f045a08bc33d80771c3d2a5e23b8e2508dd29a64c98a69147d2a5607c89929527104424d4a91820215ec1104a8f85ea2782546c54f1d323002545c58707b61ae2544c18f04312a1e179870a8f0315ac3c04a85852e18ca310c69b0d2a18842424a83878a345a53fc77307c929f62bc822094f303f41174a7781fe068410d4a758ee60f9a538c19f03e11f461de87d094df06ac536c579043d29ae2a6849a94d3063c5324a678ac23ce2532c41109f11a061cb82ce865b0cb416746778cee1a042e14a6185d2297e3a087688fab0c343ea4a57877a0fa252ac24d0515294e01f8eb684cb00fc132426180c20982528c5f31ba1292e1008f4c94930e9c7aa484580c22112482c44314a90b8601d82e091df17c473b48eb8892339a471c4491b1923862268e3c917300546da48b58bda3742056c5d50159222e1798a9290bf0f64794485b89a23cba42ac3bd1dfd213e1d58eec801300c4004482787763bf2252c4590949091601f82448feb010473141fd80ce376a0aac1fd02a91bae0fe86ea817b07fc05e46cf83fe1b3a185c239061513861d984e08283050400e47f180863a123f5c06d1d9d03a62ae80e88fcf0efc76c47d18ad63b9a3ccc3d31a15178e100879886c30ee410a43318bc60d820acc33102b11e8e02b8dae8d970f543658e1b0d691e7e1e98f408f2b16042ca478187d2085c05f8d428ef70ecc2b086fd0fba082c77c8d048ef315fc6dd477587460bd41f0474b81da3c8a37bc0ef1e651b9e1eb830d036e18a633e83668c1b0ef410a4011817600e400845518af2068c10f437d99ea1da438e875506e20bcc1be83e08a9f161c1ed86b48a6b19a47834533836e0f5c1b14519872e0e2c12682c889cb0eec7758efc89c3158410644af8cf61a52249c56d042d121633c8de288430f6c114439b870a0f141c783e087330f14177828f07c20e1c1c7c34105c50d8602782c504b10b7624284930aa50a9e2ef8af8850b00d42e587d084cb138c194817082b3056475942339a66358c3c041d588d63802084c07102ae07ac0e740ad8652092a051c0131ab1027e2088476810738641314073868e099202dc07703a1014603b81188047008c524805100b601bc751405b95c6014402d809b08621084002877b0922125c6ac80731692111c59c4073886a10ec59d405b80a210845718205040e026c002849101662a0456f805b005a100c738405b95a22a0411e885b05b22b32028c42115c60814103805b000a1244028823d005a100c1b0405180b600141018da100b600142108ae3073601442188497050a081c10080fb053a124410280730106295c3f787f10059020e028843115c6108402d800509220e6c24b8207040203ec14e828500e608141c784030ffa00b2039c10903aa020a02dc0a300a32b8c2a5854f00b6) (q (ReplayFast.packedGroup 6 0xba417380850796096c1438a250bb60c345638631073925b600d892907a619a43608f3513b214944ee49698b0a072411843f1869a0ed432a896d07aa0fc435d89b913160f3c07f801b125225a468287db0fc633d46748a770436265c4e5819f0d123a0a4b6c3b50caa006c4b686bb16520fc21a6c3b5069a0f4c1f88c2f0d7619544c5cb1513250d361ea8c2f137228041e780ff051e006c5a0834d061a217c629898b0e3e1d14579825b05c5314e533870d19ea29f4520434d80362d044c983b1079e03fc1478a670e1a0d345124c2f80362782217c42f01252d0617889e0962b2c54533438f8e361c7c3768745071d2ca61e88b4092db25b458a8b2897b707e438a4b4193d6267c5a08b2897131c3c1f24133820604ca5a0c3cd16812a562af8a949703157c1d28a9582d2082a28cc3d307e1006e00d851914691be61d98d108a331be41c982f90ff20fd435d851915292d8626b86750cc6194a5abc0cb16ad2d561168077045d215616d8c9a8a3309341dd83b30a32209c19a865502c2341468f8d108a3315841d983970a321fe431a88548df3006c5aa83bb07da28d2098c4e10df204c25afc7510e192d766ef8da296b705840f94b5799d213825aac01b05f228d2579c30d0dbf19f41b246218c4a0a1a12bc25709c9123e2c38afe80370f7400d43598cfa153a00dc01b04020eec1268359061a0cd40c5817907b219f4459839d091e0d921acc309159a1b7c1be8c4d15720df41d383e10eda02243b587dd0ed21d4467a811b06120c641ac801b12b618840458a3a8c430934310895b144a2bcc5aa46218c422b525aac9b914ee2802579c2010776161c1ed8af3073a09345aa827f17162e04348868f06762e240b0835303d12d561818b550c421a5a5aac66d0cf60d5c0d28a4095bf1a0c0e48366951315ac544401b86fa006a54cc3c506e20f924bdc5691e1124662b48cf88037006c35d86df061a0f6433e8d7b0d6a0d942a5860915bd1b7e1848acd02360c2435d8a9916211b6e6cc865e854f161c1ed8af280370eec18486df049a1b6c186867d07b218ac413833506ce0d94334866302ae01f40ca81cd0036160c15386b88db71a9c18489870ed21dac67a83a70db624644b6897b14ee258a36fc24d04060c241dd858707b608b468d8b550dbe0c3433e839d0c56209c19a8a8b06ca0a5c33486630c12170c00d81948dbf0eec126830907b6161c1168b55045e01dc55c8987039e19ec36f4b55861e055c19a46df8b0e0f6c116819f045e1b7c545498786f60f9c1d289868dbf0c243b586df130e0e9436d498792320dc44bd46df8eda02243b5811b06120c641d383590db638d436f8919130e31840b0844303d12d4e2c38c010a9e08b411786410cda067c07e8d0896a33004721864101fa0ba25a7c3a70d3d2d2e34486b89693046c00e8aab17b12d1e334818906751a061dd868106692d16333825506752d0e0688b9e96831f3c5484b1182362c4259fc06f00ee07ba59ec70d13722cee67a8b0a967306f4212851c965f0f9c591c769163733d45484b0b87922a42568c5410a9a128a4eac6fd05ea26f63b583e6931f0904562485581961a8439ecd1f09c11b6e3ee86fd1a2234140b0865509291aae14b839c8c570eec12b8667066d0d360fd8cf50e820d343af439b87c21b6c09a4399836a38a2184c37d0c560c241cc86bb1402278433e8d7b051e153c32089b915562b0a1ccc30d07b20df41d38b030d4e0f9c3b4876b19ea1cf43ee839904020ef40c08855073a0cd432a828d04861a7c2aa85370432032c4dc82b3044203fc4de43998ed61bf44ea4309823618ac180837d074e2ae43558a01144a26e44f08aab03f60a3c1cc89d50302263c38d8743073619ec184498f877a1cf43768303165d0e661d3870d0dfa33a43a0876b07311aae315898f0d761aac600498f9cb6046c315830106320d644c749d593c2299c4c9498f95720df41d383e70ed61bf44ea811b099a1304629462b823618ac58d8aab02360df458d86a7061a217c1ec898f0d7635ec50089b9148219f43208a7d06ca1c7c12d874505d5263e35383bb074e0f9c3b4876b19ea1f743bd898b030221545918b0a9317263c4b647ab81f20842315c11b0c560c641ac811b003a2aac2668bcf098228ea315c58707b629e431546df95720df41d383e70ed61f744c5462b94020f6c2c3837d02360c641ac83a7161a1eac320862b02c22b4438586bb0a9e28ec4c9867b09823444520870d083e15dc36f4ad182c20e9c3b586fd167118ae08d831906b20df43d583db0b0e2c34266862b0e161aec2a78a3b0c0a19ec26084271482107c63d462b8c822ae41dd837d0ed21dac3a086fd0fba0ba4146898b0d76153c4c98e9909c218ac065824d059d262e1d3898b09291eae1ed8587151630043d5868f0d1619ec126828715a20cea59ccd111325297e1e382eb14be1c2a599c3db01fa390a58dc3bb061a2c6a598c65510a92cbe19a856d04863c9410c453b9a2a1c7a25ac57b035612d420f853b0a192cae26087c4932f265c4c78a7d14ce27724cbc99714ce258a594c9bd14ce25b2593c1af02bd12d6260841f096927564c38a6713a92c961268282931f258c53e898e8f9b13443e64b238aaa03e410c4b21819635da58fc5610d412c76181875e8c870d6451a4637879e0882254c7dd0d41) (ReplayFast.packedGroup 6 0x28542f38d6703e628d439fca2506da2c422f3c01b142a0ecc6b381f305da0b3c353848507ce1dac3258b1089f719f435c44858766006c08d86bb140224fc4dc8aab148229f438d801d16221bf42f38d1102c20c8c39f8bc4859f359c51a41f39326006c0f98a14857315a41e5858707b6080c600854f0c8219b43cb819f084203f4174828d073a32ec7a78e9883e702f46b38d7d16a20eac0fc82ed057213ec0f9848509c234440658a3515720f9c3b4876b0fba2c7c68286350caa0c843af828d059e09ec34b44858dfa1dac51a8ab907cd07ce68a83ab05da006c336868b1286138468880cb02c2220c2428ab9060a0eac0fc82ed07ce1da43b587510ebe1f743cb828d163e067c31a81f304f20b3a242c3db0406346c44984851459220e1ed82031a36006c4418a1f090b13e4701841719761aac242494387561bf43b5894313de2ae45da49438e1628d227dc561075607e42c383db04060bb46b38b55045a0aec4a1884f12a60c1449a8d6d0ad20f2c3b4876b0ebe1f741468a671c420e7215dc6fd0ed635b450c8cdf14690ae66b380bd0a9e0eac0fc82ed0036349414682bb052e0ae427d86fd19d21dac50c8305070e0f146c544fb9a2a0eac0fc8d1102c213ec55c83e70ed21dac3af87dd18a5362e1e589ee943327ac3858a1896a31aec1d581f907b60bb400d8a01144a0f2c1828d25051a1bb43a18b509b070db41f04d258a9e19cc1ed82030b0e0e7469283169afb006c50a80bd0cfa2a2c08d8d7d036e10841b4826704d209b45ae4d7d9ace0d6435d82ed0036179c43a4d6d926a1c2c4a54875997a1bf43b588749ad71044266435786de0d5a6b3cd370179356631a82ca9aaf0f2c7714b718d123732388c3ab0abe1c445b84d358c96264a698cdf9050134960ad822c9a3f19742ae816b1a41254e1d589531a2132f61d58cbd12b5250e1d58cbd1285027e312809e94cf3444682816114cd34562af8d1f01d1343e1b98b89109d342e3258a7e9a1308ec11e828299cf0df451a45e78bce2852195c16f06550c4e1898366997b059c6884c53864234123ebc4430bf61f5a5edc36d18990e0e14183830511179e2f38a3496970f645a54bb587c20f9c1b686bb06b227aa599cb3305d125a61eb896892a7059c0b78952817b02f44c94b3d87b219f4557c6c10d6902f605e89e094cf195467c40bd817a2abc59e8a66955f02f45578a670e1a33d44dc89dd14492abe05e8a3507b21b0479a8a0118a626e2494c36f06e62862325c3b317b502f605e864b132521d61bd8a348c972c4c4948bb5076607e4325801b0782080c43a86bb07b628d451283c506f60c143b4876b16561d7c37e87dd155e0a346888d050ad20e740b0865509ee32ee26a84d3062d21d6494801b0782080c1ed8c01176a21d2617c36d14492ed6512836d146921d6500864b02360c044f080d1176a03041ce830310ea289256cc20307b6161c7228c011e6a08b45aa81cf02b6178c1ce49298c960f5c49481b70b0e0d6433e86bb0d720da451a864115b124a632583590d7628d458989290dfa1dac1bd85e786e6256a1c1c0490bcd02f64b689e1003602f45128993060a21d450042eb81ee03940168d41062606c40af42e785d60e0c1734bdb8dfa1f7468883271a092d065a0879689f7224c4488a2d090a105c33284fa96e305bc79549298ac224a25a0cf5107c12cd61948d049407199434d40bd817a280a2afc3ab0abe05bc1054aaf93b228b45578a66965715840b78f0e96531dac58ec3c507c924a64278a67125129be1e68a6e93c70c8406586350ebe0a341664975835e0c5a43cc1ab0af20d5c782821e90eb0a3c1d88a6707962f6a05ec01b10ea21e44ba89e3017a2712195c71106552c566c18d049627006c50a4adf8cca170a55fc66d06ad0ad61d182b489f715a4251854d09f52abe387877495231344547c4111a7d29de2ef863e94af13442b48b34945307140e0802c93bb0f34548404f809a013c19d49978ad235aa45cc3db16111ab600981128bc70314750440589b2154a098c3a307cd006e09883bd0402006c2c383db1a362d5420285e28037046c00d86ad060228045a08aae8bc71f441de82010ada396c2f188b9132d1ab636086ac932f2afc52b498b87ae2b7a202c2010ada10120c7c6690ad6063a356c98b0036192c4cb811b060227443568c0093a3046c55749cb87b23c724cbc98b1469192e547864b13dd063e0c78cf8931704c41de8f028e7f09e40fb469d8e420e1a14dc29b0739192e17982f113a116a612d83648263264c2d48a0102360f7400d8a8f026215841808c59185e2c4c34e8cea8b53192c51a425d84be09742d4471380ee072a325ca01076a04c400d864b061a0cdc19c824302c22d041d98d110e261cfc4f080d105670a3c159496d8d820d62325ca01076a04c4617828f01a20ebc00d8b4103f2299c38687130e7e0acc1218a25066e0f2c58e43f187aa0c263608f208263264c098801b02360c241808a01168231341f88bc913c203445cf8dad009a01145f48b7103c2256a321cd0f07cd0fc607e80ff1c8a26e21a6cd0f1a090c2600d831902360c244f789d10ac20bc43218a2902062caa098c993069a0fc4500896d01a20ebc147801b1682080c1da83d30caa2c5453386bb0e1a1c4c600854f0e821cfc320864b0c0a0acc12181030262))) (q (q (ReplayFast.packedGroup 6 0x16962d280351d0e1ca439686f306d6110c01a8cc7177604a41548d710119169619285d5170e2da45c9826b84920aa4132c7290e561f043e5865f0b4a18e2003cd7d000e2dac13280ac800f00d40038e8684cb1cac381800716d609940a8826b16d9001e396836b0e561c0c4828cc717f62eec1328129000e294a66ccb950886336a5c8cb910886115466c4b91972210ec5c74d7d83ce07945b54ca996fe110c6544d259a4a33642238cd297ff0c8c1928bfe99ab33545c684471721335622a844f19a935b621a84431719349620e843b1a4935ae67c84269acf00c47054d61806a02426acc06101211e4e3c9850c92870f2c4a14d458bf6366a693c68f18d5349666a843519b1333e6678cd7194e306465881df068e0c941ba4d118cbe16847364cf39b32092a676c0751ac12b965728ce499cf15947884cdf8aca3b7a668c57f197b15942ca4c53899a3342617c54d0a8613ca5dac95512b614b44a84b8b8ad213ca5aecb5d03ce113c6674b5d971a2e2c21a81df171e14545b64b5180863a1c676840e969332a421a8ca696831be43e7821e8aa3213c3e7855091973d144654b358ab6234a593c3ab04152c7e3b9837a920b00d44824b1382ee2c9a588c5630f2902b601f80ac960f0eac7a541a980da06a2398c06d0e612b3603b8e38944f01dc6934947959a289c2978946959b14c429689488bb70e9456642578bb6095a57fc5dd08ba106a578c3b10d3d2b7e1d7820c95b306fc6f944a9874e12a2566cb8904190c3e0ba830e958b0f242a84abd8ef613841cb8cf2931f0f246c0463781fe18da093c5750e1a1bf467a87a70442049c2c74903931e240a559c3a50d992aae2a6854309ed2a8e1c88389066d0b2611d82c8818b03141ce4a89877a2a22481c903117d297e57b83e8945b032c50fc3a504190b2611f82c8931f14c429688c0861f136418748dd916e14bc46e4339877a263c19c833704762bda50cc23b047a0a1a4f7c23b13dd1fbe2ba86dd04391fb642187ef05de1fb2421c2f505e6210a075c0eb00590c3e1878e68940f2a2c1ed8515045927ee1dd8ab28d730e2435c49ef847a0a024f5cc23056231924cac30d1c9901ce034807291af0ef41008d1b158a0e72321c3a70c862d3a249c0ef0925235646b899505e6235246bc2ef05ea235a4f1c575079227462c78d450441261e5878220920714bc48149638ad61f9a4a9c55f0f9e29ba087c3cf03f6043a494c66115bd1ad61c486b490eb35040fb42df87661bf43ee84e1163e032c6ac410f99ea1d443af821b05be0d5205ec10f017a339a42dcced0bdd1cfe2b5885a8053224c01485c2870701f46a5410f8706043c4e8471386ba0e7202dcd8700b50e0e05e811b10ea0c0218acd870e2502f605e815b87723c0a087c0bd021e0c5467380bd0b0e300408788b31c8a0d646d483db045a08040ad83831e460ef412980bf1a360e621c1c0bd021e0d642c38c011c8a36a41ed822d0a9e080408d835d12520efc1c186230d1a348c4a9873f017a043c18a8a3492a7043c583492987b6123a0adc3db1e6a02f42c38359045a2d54100811b039e056c49483bf15fd24a61ac80bd021e0c5456c83bd125231324a1c28f1d8124a6494895a821f250c05e811b06020efc08746ad81e605fc108410f87b6161c1168c010a9e043c356835c92970f6c1ac8f35039d194608d830086bb0d74328492992522b3450342eb878a0baa4a1c2cf01791ab62a78c010c0a161c1ed8b551c8a0eec1268b5c821f0f6c101810e8b230054356410f8d563a62014c5910052043a029c25900a607da1c1c3830d3519460ad836684a7094c054828086cf194418b422386ce067c1114879879a21e249ac1f903f6258a07ac56d02fe03d23d5c3bf0f5521d63a780bc90bb16146e647438d060732195c305065503d607a82128e7f30bc50a45a9874e1a82251c2d306a912162a48af086fb0a3c1d486ec862b0ee472842e38e361c7c3768745060616a417142cf8772146215fc373157a213a15dc36d154507ce701854d057102f64c98b13057602f40f98315059e1a9c35d839f06fa0afa18acd6705760b3c39f837d13a212145a442bb803628542c382bb17a20c5435d80bd03e60e7c6b38a3506fa2ae415fc3e70ed61bf43ee864b189a0afc173cc23166a344215dc3150d7607cc1c4838b1ace0b9c6b38ce71ace0aec55c89870ed61bf465e42bb9296158415d884e85cf391407e86bb0cfa2a2c1b2864104b60b9c1be84a285cf339c17344a385ce21d452f837312690b9e4f782e710ea192c3a14315803628540f98d670b0e0e2435a822d033e19b41cf8359146a0df455c8a2505d70db45a042b98ad2128c6b584a083e7264c16782b903e60df44e842b996260b3c1d281f3017a0bac55c82b90d7621744f5836d062a2c7242ec2b9059e0bac0f983a515721aec17983e712861daa18ac76b0fba1bf43b481f909c2344468289e3163d0ae650082cf05d6006c1798ab9074a28946c187690ed61d043a886fd0abe0ae451f42eb859e07cc05e835912a6217435d8d1513f6286433e81b704060f6c68d8a8b06d20d9c1338397062a0bac166863d15f1286649a837306fa31324a9c2f3074a1aec1e383e70ed61aec4a1c64b18990cae1d5832b0abd224e0138021021d220e012801f022507ce0f989928bcf19ec6e641f38036) (ReplayFast.packedGroup 6 0x2d3a52dc3db1e69294e2ad87c4949b0f5c0db8e829143191460048999a421f941c08a7e90b70bbc3e5c28f020e2b0a3e4c0ef15111e1e3e7855e8f0b06845f147658ada03bc10c475b87b63d0239bc56d1e5918a618683d90c5116fe21c8b768b6b0f6c55345af816207da2cfc3a71531111e1e8836284cb1d6c13244038fba03a2200c3d915e50f7e3478a8a848f0f7c123859e87bf091c45084030802131c23742659142091e12383df0f0e16d413f8d06848f0f7c1328441086a111c2188401099a3b6c35d824684cb0f7c1328787088e09fc2d784311a0e13322d7c4cb0b5d0f7e44c8737088216fc1ef86bb0802091e1238c708e6f10042df840318d916fe1ef86bb086a1d922d7c0af0b5d0f7e1ef8403190e100421a8c788b2b159c2ca43df8f0e100c1ef8c61080210d462f426b8ba209aa1efc3df0b7e16d639b8265880609942da4737880210d43c245bf880209fc2df8435189d16fe2018c50888f16fc2018435088e31ea2dfc40308021cdc63745bb8a7e0fa22dac403080231b22d7c5bb0b6a16bc2df8ac70a62207a3e0c5830aa5101e2c184068f0f10043c38443086a2dca3c3c40316ea1004201844f18d91e162208c708ecb100c1238265889a31f2123c403048e1d9464386910006320c6428c610c8e113c5ba827d184e0c941324765886a091e201840118f231b4348800318ea31dc62f86470bf2110c5b98277187601b41a482471c2d1cde21d8c6c848f1cdc3b28246886708dc11c86ec880f100c20384328eb7100c2008625016a11ca3acc6fd0fba1be42718d048e7b19540b082b68e6b032c207c73d19e1010602085d710b6103a132c5d5008633cc132472b823a0232393c05d024a115c048405f80be1c9a394c7b11afe38cc70b41a780c600d40d34727806a076c04947058596275a288c5cf0a21141e2838c050a123212283c5070a0a301a381c4ad17ad1bfe1d98d1719e117fe2f9812f0bfd1bce09480611cf5151e71d85468ceb077c3c24109867e13fc084467180c600cc0f080928cbf186c70483788bff185c7048d588ba721b434b45a18e720dac422459f8c4a2282288c03d0815137e70e83008857015c526437988a23a7a1bac6130f0e1eda184c67f0a2d09ae1558d528107019c16c808281a71724069426589be174c32f42478a0a17e433840838be6020a087c3c907420c141f0810f0ed107fe1e485750d9905c608084c313c503663b580698dfa1f740ce8d04805f0f6c184400d87aa2aba003c58107a608b2002c3bb15b9000e3478003000a09dc6254005800a10c43478b5d0d1e1a346938005000635b466a8007089e2df2003ccd719622e34669827104ea39e46538cc317ba00d41a887271d0d000e347800518f21a3c3468d27000a10c42278435000614545c78cdb04fa174c26f8b511691000e347844f0006001c13e8b7c80071a3c3468d27000a000c21a844f19b633746768b94800f1a3c6938005086a137c0038b4918360c9400640078d1e1a3469380050006137c2e9844f000e010c1928e87001a1c943958c1d16da1ec43e58e7904fe197c5e18c130b4207f2003c68f086217fc2158b7e800710c425e8cd51a4a09f413b86ff0a2a13fc003844719ae329c6678c190eb20d1c03481df0e0a000c23d4007888e32c2002c68f000a001c017843b01b22e4413b8cb281b3075422a8e8d170900be65a82771d1a2e42003c0050d1e001c647400d83be028a003c68f000e10ec6434007800a1a3434780d9000e00345ac8b0108aa09f452d400d8d1e1a3400280d9000e10c428a802f1a4e188c2ff81df02e21154614823b1d361374051832717fa109c200800c82e30754347868d000a036400384310a2a00bc2008d270c4617fc5bf823b1d361374051832716d6109c006c6750a2200342e140a3868e0dd43ac80a30f62167a06cccdd08aa07545ca40079a4e1a3c00284310a2a00bc1a38623064a17540ea80070836137405181df06e9028e3ad87590f921ec4688402f983a11540ea8b6c801b11f42754007805e01546be847a800b03640038e79086214542468d270d1a1a3c0068b6315922a6c0ef8e8d162e028c52d827f00ea0012051c3470062098423d8b2d04f62c02006c431000e003400384310bfe028a06cc007091a1a3c06c8e8d17650366246868f1a4e10c400385151732077c53d868d177e0d1c006802f00ae11ec5d8400d801a188c34685ff0836122424184eb1ad500362888eee800f12342188d270c461a3434780d9009609f413f848b083613740038bbf17622ee45de83250baa0aac1328246800f188c21880d90096106c26e848b04fa09fc347868d1a4e001c0068cb9195e328465b83250baa09aa006c0d904fa09fc02584311a4e1a3c0068c5d03a630d4643803b055217ec0ef863918122f64038813f016d003606c827d0d1e003401d8c34801b188c21880d90096106c13f868f0d1a349c0b88c9f09ba31741928e870e5632043e587030e521bcc39287b1190e0de403687eb05e600320b8c27d0d1e30d206cc0d90e69003600682630b3a168432f400d86ea0d141a082d3001903663478443190d00361bc83a705de035c06c81ff001a15843af81710e1a082a39ac68f16f918e60fe82f70de61cd22d2cc451bb9001e246843104ee09c413a8ca919b2001c02a841b091613742d281e716f9)) (q (ReplayFast.packedGroup 6 0x169608d820f047608f4120836307ae169236fcb9b064a2e82299c23d048210b408d8019004202dc299820f0476169644985a5020208ec107811b1126169408188308b4b2f2c1928bc4885b083c067811b047608f414082870c4a0c0411e8019048208ec013833f07a20d941b1868f0a2a3b541dc80fb17362e745d08b6517460c940f385a4841f046c11e823b0dbe0f44470820f0dbe0f4408d823d085a0da434689ea885b2b9c08d8019004202dc0e9833f019e1b7c1eb83890b6e090411d81eb037e0cd4216885916de2e845cb8ba317360c8c2d24b6f8032009c72c80fa90b3046c449823d047630e460f8bc710b22f9a573c11b0dbe0f4431289eb86023422470c30105012166191885890430c8c63f81e51add1b7e11e82410dbd083e067811b003208fc01082410476009c5d48ae718ce30c407d88e1067227ac62c8821073a083c5f78323108e0bd44334821847a311c1eb889310422f524f5c0270032046c0678ba901f623841804859906603fc42b48218fda0b6442c4805908e20140b3882091c308045ee411585e20452067c853019e16f42d8823b0c7e27aa3a1c3630c431d0c1b24111816a1882067c853067e033c470811116dd30265bc8c2d0552315a5bcc2b1055a30825b7c11b004208ec0138b6f0562044c5e24b6f8042009c0898bd291c316f42d8863e8223048408e811f023616f42d8863f047a0064010823b02220ac46108c1f16de30a403380b704fe11a461588e11849044611e801900422de462b8c43191602dc13f806708d232444708c72819f03444158c09019608f4120853303a6033c08d80210476009c19f847b18162dbc08e81111789302e11e82410ada38b410b81eb07120d8a604c0cb1e4616c42e08f330cd616f411d8c31056218fc64a4bdd87a20ee468d4bc38ffe03444024357860a0d5a195c36d0655093e054824f05012efe25f8906965f130c4614b0f961e087a55bcee50cd529a61e482f314d218da3ccca1b0d7a339c512441f8aee130420f84b88d172adc3864007800e286c0ad8a2517861e6447d868b13522a262ac8170943b15644de468b93da056c512879911f6130c0038a1b078e0bcc345479997862cbc3cc89451e4628147998a2101d21f943b987e30ece056c5128559000e286c1d085730b1e148429684bd144628740588493029a0e241768f4107ce0f244d4479997862cbc0038a1b181228845448a0517ba056c5128559000e286c5e18573165e1dac3b887dd0ece16a43cc8635097a12fc5df849e9813056c2978a24980b0ef4249468b82b628940038a1b0da2288c1ed868b1e822512345c15b144a001c50d852f14421a2c79a4b2f965e26a407780e30b6b161c2da4b2f8e9e2cbc07788fa965f27340038a1b05ea0e8c1e48b2f1787056c512800715f71af450d43e385de0f8a0adc6bf1771001e0038f1311f5001e3618a250986001c4d486c3144a15d40ad87990f4a33d431b89ec82b71aec0ad4007910a001c57d8a24800f0ee42b38ed7000e0fa257dcafb128a0f4c1dc8885178628845fd85850a52288a5fdc22f16aa1e025e1cafb0a5e251257dc3b9042a1e7c510852114451e662ac858e8d0f13640e1851a8d0b1a1c34285c2800f001c026879895bf0e9c78583e693ab0e9406889d515bd299e37e87dd14cd13ce27b8afb09e51a2e2b5868a8f9b19ec34c440387420dcc1f284030ed51a2e2688bfb128a1f343458dbf135213442c186bf1786146c51287db033e2ff667a8ce297f7063c50286bb17861f943b98bdd96020f1c4f64bc389a2080444285830d7e19ec2a9851b0a2e289403f855914f6195467c847f170d2efe2088a1c977b160c3584bbb8dfa1f7437c8d130d3d2ee62b38f26858700d40308cfd1c2d0af615e82c307392ece1a58347195902ae60883491815028605580a10059016e02d822709da11fc0894bb1855a035a026c0bf009a091a5ccc44f1d292e561178b938712085a3bcc67d0ef129ce02e8a728e0f371c6c9835086173224276866a824b32345eb812516f5054e0a9834306161c1c0d64b918cfa1a62008c6f900221382123c24719f5297e1238a5e8673091c19c49fb848e27ea43ac24710e9235e12388d695ef091c57b4929848e24a2514c24714510e6612383988f03091c3c04af9848e2be233bc2470ced1b2e12386ca971f091c7a44b8d848e35025c3c2471a85037612380dc944f091c5134b85848e367a2e1c2470b8500b6123802c96ff17cc03085cb006a2dfc70b8b8501260dbc72e8eba970b172c3df4b7f8be6172c70c450f9ab6144c28782dc96fb01847638b6296ef160c33d86b096db01d47134b6b825e3a9a119cd330fe1011e0ab81eb008e08ca5b4c5ed16d12c761b68b1c96d3358c3dc87de8faf079c3eb4b6380c235825aec37d0ed52d66192886a937b130c1f5412787920e942ad820d0dfa049c4de4b5186e6101a075c397071a0cd206fc24701be03aa5a4c24701ce3472596c2f502612c5e26186cc96030e841b983e495e715fc35848b387b21ada132c0ed058d091e123826511651ace1ea86b295bb130c2c74ac984b20a2a561c3c707cd22ae1d782ad0419207e1dc83ec880f2b1467b8b4c84cb0994203881f0a5222aa557c6bd02e12a6e2ad83a503fd2a662ac83a703fd0f7e1ef8c0094ff0f543608f169297252c61e4a7b8d7a) (ReplayFast.packedGroup 6 0x1be43868cf5110a20fc53788a6841f16dc35f8c010b7a1912056c24104760cdc39e8334815716041f34041804616c411e80190042090411d80270082074c3888d0913de18942a280ad06322d1c20d820f06722a8c19d81eb06c60d24055868f1a4e000c6528ccb053e330a1a4c019004e03ec41287f316862122107c23d04761a443468caf194a33046668cc30692175c0218e80815b008c02087111a121514312823b05ce083c0b084030d1e02b2201c4610d290b9e3488c5c841f008c02087111a121514312823b041e1a3c6938003194a2d64665420f804601043888d090a8a27bc11e8be903d60da405586510fe501062018019005608ec10781930db630d462e8bf3100a0b9c15482ab09ba2eb464c849718f2010463546db841e1fa440443298d223422056cc2118b2316c5f485d50c8e138c19486db01592026011844706a631323f4cd090d1e1fa2107c403047a083c68483891012313462e868f1ae622141b8881a9013008c1a946df98121fb45d344038046006401080270806342436f83388fff15642c0440380460cac11d84031032214443b8373189a308c15585bd1a12290c632440390f6100c40d47ed96f21fb2201c3730b7a16c431f84031a111fb65cd82ab173d100e11d862518ca313461182ab0a6221321c0c4030702347a3f4c23d04821e161ec83648dbf1a441a98c5c8d87156453d46b185de0f821a6c34d07c918861d28b891701166e2ba855b07ca176c3b48771019633d43b382210b1e03f425e81488b33156432145818ee213f63b389bc85cf13f4173881289fb13f42cd88708a8b1fb444a4461804608ec693800310d622245ff8d191949111e230886510fa0dcc405435390c2214c17788948157111c1a980ab18190d4e1a98bb31955111e65f8bb318210fb62ba863680470f5442983ed13de008c1da83b907ea0064015823b1a121a4443d882b0a8a02bc0c984471035151641580190476009c07d87fd0a8a034436f45458a8a0ac41568ca28a8b2ebc1558bb6888f059c5f482ab17c9008e0118d1b13de0ee41da85bd047a006411d80271a120fd42238691148603ec09b8c5718ca30b46218c9517a60c9416c8856888f16f4521823b174e31941fa8c2d18121a44423832519290b9e404816f0ffd066619581990d8a3bd20ccc32b0d8a06640e5c5811979066619582e7088e166400c8027065606641dc80fb00560b9c0c980210476072c6dc88090fd22f0c5cd8b9706462e820ccc32b0d8a0b9c00c823f004200ac1208ed50c42064c7888545073a0f4c0e58db903311886361832a8b330cac36283b7047e08ec2cc82f905921244163459581e20b1a195c15b05ce16c400c802b0b82064c40a866b065621ec2ca816b0b37059c4144595804200ac5f7865d0d7e1de42ca81cb10fe1e1441d432b85ce0cac40945638b7a16dc2b14595804200ac2c0894a8ac7191435842e785ce18842cd42e78b36165411d83a70ac621ec173876b150e2182173c6fd0fba192c173479586da203a2b1c5630e9e20aa2b1c5950b36210c2b18d090c42194611e823b019e31746268c3718421a443478c59105e316a2b1c5630ca216522cdc8950ac716c42e086c51a0e158c13f869b0afe2ada2b1c6c50b361654010802b03ea07dc2b187951dbe033c0e845958ffa165438882ff1129158e00c802b0ac6159c0cd45959046216441f86bf1de216042ca8b1110f620ac44288a3060a0db459548598b7a16dc35d88a1107d208e41187fd07920e9c31083e705da1c4605789ee8c431aec310877910f615fc4428edd060a0db438888a290471dac41188590d761de443d836d1109216643d836d0c961afc5dc8779104920ce0cf8831815e07d2411c76b0dfa208c35d862110f615fc2af8edd1145208e35f8c6a902b158c78846218d762ee44154447847a0084015824107a2188422341998332202a407c2df165120063fe80ff10c11d0e11e8019004208ec6988d08888f08f412084468bcf0c14388432b90121ffc407865d1a2a0cac35d8779101513f60b4816b104510b60df84fc8333066468d83db041e179c404842d005600840e588330342300a2f3c82b1036059c0158019041e064c2168bea8b4b0eac68745338b06179a216c02b041e0664010842d039611841e98d1a88c311841b7836d101d1186404837110cd10b60158019041e064c0cc823f048210b41ce846110120dc443383d30f0a20ca230c02b0032064c5f1836f06da203c1e9823d04760d1c1a58bf517f20c945fb868d1a120bfc42c87e8885b10b41b7881a885b083c0f2880883330064010802b0406080410781930332072c2168533101211844194533805600841018199039608f42998b0515762a941a98b3703b220040d5867b102914ce11e823b0a660c8c55a834715dd14ce5508347153910b60158199003208041078193101620944328167153d06661ca82030331083e00c802b048208ec19b83350cd206520e6c4c70b31066611e8021005609043a140cf823616f42d880190042090411d8027019e083c32a8199066e0ce41da80fb173618fc5d3885305560c045cf419990f610b41078655019e046c00c802b0476009c18c8533016a1b7c07d856d039a16941c48b6f0332104477445a5847a09043418364839b046c0158021085a14cc05a85a5039a008401381131c89))))) (q (q (q (ReplayFast.packedGroup 6 0x35a46428095029f09ec62d413d908a31a204ac08d186609f45bd827118922fc40f1803300c22ba41288ed30886301c27f85030a02024c37087b11bba0cfc6ff8225044e02546468489090607dc0ae409580c2024c37087b11bba0cfc3f58dff044e089416983fb05da08d407e84bd094e07dc0e78acd029e053421780cb090e1b3c0ae85550ec502365f8813d189209d462d8095191a123473c8bab190a10a4154803f0252078c031808d0dc6358c1228c68812b2fc409e8c49012a09d462d843d08520214097845503c607dc45f443d97e2025413a8c5b08d62dec09781e319c2230a04ac27518b60254214c27716f5025608d84bd007e021422a81e3029a025424b86e3192e358c135413d808a316c13f8b7b0852321422e87d91cf232346348455027910a60228c5b04fe2dec09c8c8d091a2eac0f1844305c204ee2458c968273011462d827f16f604ec21f811b02722d8c2558bab0dc6326c6b18e4f0492325a157c04518b609fc5bd803500ee01ec6038251190904ee0228c5b0212324c13f8b7b08aa0424649804518b609fc5bd8c6903ce00d403080930dc6358c7438c9d055e2fc467f845d190a044c05f813a855f0424649804518b631a413f8b7b006a01840f380930dca32043718d630646091414e84de827b011462d827f16f600d403081e701261b846bf84ff1a8a35a4642413b89562eac64d82e11c9e325a084c109175604ec73a8b7a827704245d5804518b604e424b8c970b9603f4574803508ae29443dc87b71ac61ec4214824b055e0a9476184ab190a01ec6d2410981fa0114574810916f6018422b812b15962df2084c5f30b9601bc09d8c85087a042463487ad1cc2301c5f881570e610426642843d18d217cc3d68e61021104ee025804518b604f403785f30b96117c05b8c6908a63984039810997e207ac603404582762dec0848c85008a206463b4045808a175c646404588da2f5c09d8b7b021232140228c9b1c6a10c423288db192501162368bd702762dec0848c850bee11246e48bab008a04dc72b8c9308ca208a224c109190a04ec5bd8075086211246af8c928baf11b45eb804302762dec0848c851cf21e346498c9b0bae10a46b187b9089a38322ebc2ab0552325c2488baa88db04ec5bd80430212321403a846d191a238c6fb8c9288db04ec5bd846d1756019c0848c850f1a326c3cd87331ac609ac2488c9688db175c21dc2a9023e02ec32844358f1a326a0fecea904d606a65d58143892e325a09dc08505da090c12d82808213042409d844316f504ee084813b086a31da09dc1090276050c0d4413b821204ec0d4c43b191904ee08484310bf60bb4121848b091a325c5d587ed007618e45eb801d099a1afc2a7410983520bb4121813b16f61c14646846d021231dc245848d192e0b2c3f689d6821304ec5bd841d0f3a0424634413b835201b40fe8c8d02762eac38881290ba21fcc64b8e4f193507f601a81a9095604bc64d8b630bfa1b8c6b1826b1bbe325a09dc48d18ee04ec3bb87f0827717ec3d881fd17ae04ec05f801d022601dc6ea41a980da324c2e5881b0e522dec01a85ff0e2206a464647299926206c2fd8705191a3594394481b8882324a394cc93088206a65d585cb0bf601b4574881b16f600d441287b10f422f5c09d80bf022601dc60387290352024a412c5cb1bad206e2e58e410f071ec473a8dc717ad1c162fd84ad17ae1c146498d650f051c162568bd70e0a1e0e73a8baa8e0b12ac64d82ed0486032c6e482a918ee11ac7278704828717ec0a1813f17562f5c154803b0c71042640d85fb00da011c39987831c2e04246a248239c021e7403880b703d6206c634479d990a301c634879d04661cca40dce6517e12066176824304b6075414147f396c6364c3f9481580d6301a409c5c904f209cc6348c33189201cc7328c55180e2fc402387b88a0f01dc03d8506901f078c0ee8bf1009a301a34dc62314051a56100858309a2379c39f40038d2a000c34d480b845608a429f8b928027005c00981ce837f160c0df48098caa1f6c5a741d9874a1da43b58cf50dfa338c0ec820a88c3130c230480587422d42400c0611acd06fe0df8b708fbf17b43ef47f380c21e6a343c5850d0d1fa61e88d72800f001c4be47798d7e1de23cac63b15091e362318e228f0b0f2c5a9425d846a09721c7c3cb071d05765aa815c8e930ef452f42eb87420baa388c03b1d9917662c38a0684af176412b46b787aa1b0479a459596123cca29bc3c70a6e14e425b87490f1a0dfc53a434985e20d2207cc8530b2a0bb41db823f04760b1c07c86b68db708fc12083d507391ade176823f04760edc16380cb059218d4354c40f1055165642988950b2a218417987fc8b2b0bb411d823f04ca165441583bb0d5112a6254876a815b20ac11d82ed015a1aa643d86a906562212354c3a50f2909961df82648b2b08fc11d85948ca300ec44d8d528afb16f42db88a085770f2415d8a6e8ac70d8c5e44121874a0f242ba8a9b07ce0484354453b874a2b92099c4c302651186178810314a5100e4158f4310a50d8e400883e86930fb407f853a8673083c44a432b847a090433e8784853f19f434a420f841e15f435f867b0ac502b61dd80ac841f1afc2bf882b041e0a7c35b85bd0b6e191214fc3dd06561afc2bf89cb071208ec120833502c2) (q (ReplayFast.packedGroup 6 0x324c01a808500aa055c03e8c69005a241404680b90dc632743788cff08ce3234381823d04ea013462d8bab16ce3a3a048c03300e6324c22180350bba015457582510bf6301c0488c8d091a119c24584831756106c64b84eb0ba20ac417082c3034e074c19f811b023a2f5c1138314812300d40398c9304a2301c2568bd700ee04e2046c5d5006a24141928eb480e701cc624808d190a049464680c51866024403c8702818b01cc624808d190a12b45eb8079018a296462d412580b610c4019848d09162eac64b813d18660b840e981dd024a301a09ec489091a016c20880731892021401980550122007c03e81f50f8e0652092c15700aa104424684890f8e3102039c05b086200cc634813d16fe316c619823b028604fc5d582c110da32742e38073180e01342468431010a049474a41438be6016c21880330dc20dac3d887bd1bd6184c6038c9d02ae21b43a7842a827f00c42188844827b31a4308808505da04fc5d582890062016c218808d190a018c7628c33012201e403e8bd7180e076c09e413f827e050c046c081011904fe1768611010a0a22048c0c518b6023464280630be208f402d843100662bac2f48c69027e326c0a18bab006204a40b18091192e0dac57c87bd0c263274436864f0c9a0b7435782bc8287021402d8611091a11d209fc5f100b610c401981e71af21edc3de8d7f06d601ac2588009180e04fc5eb40c5811a321463481e7050a09b4619408d847a016c218803308b632340468c9b0bda031462d826d186600d472987bd06d61c9c5eb8c6903ce017c0048c07027f01345d540c580b6116c646843116d602560f38c68811b31a402d845b191a08f4218803303ce2dac62d826d186634e42e58035067e11ec64e8f47192e0b8430d8bab0f721ef46b1836b0496017c18c8c0702ae3ac202dc61100af00cc67f8696806731a402d8c85011a324c02b8b7b08b22fc40198c3316fe2084624833f1a7100ce0468c9300ae2dec22c803318b62fc413681a880b72fc402b8b7b011a324c22c8c691c7e19c202bc05718660254642808d192617c402d8bf11cc231a204ac05718662fc40468c9300b631a473085eb16d9023e6a78c4880b702346498bf10882114c6428c8d09161e3464b8c9b18d22da463f4057806600fe13c8c5a80670234649803f186600cc02b8c8500b613fc220826f1892373c6a2405b80ae3214019803f186602545eb808d1926110402d826f18d231243d6861b180e023c3db40b782260894062408f816609bc05a8acd1891016e02b8c85011a324c22085f1006600fc619809517ae2fc45748aeb1d3613742b4808f09ee195463481e50cea301c1378c49016e1e8c3a786990d76016c497893b12260b4c16b83ab063a2c5202dc06f015e016c0db801c816f35d474d408f807e30cc74d808d09d21a5a02bc033007e30cc2f4809517ae02346498bf115d61df422f851f1936015c64684531bf6137427f8c6903ca35746bc40578bd2147c22f806f00ae04fc24180b71bf607c428984d109da380a019c09517ae02346498bf116f600cc04781e3190a11646248b7b192609140fe81430c0e326a122cb7b189201841228c9283c7078c5bd4245991a04bc75241e3811a324c222808d19262fc404781a9989212941b587bd0f69050e2f9806105b61f0c37985c50351023e0468c9317e2023c64b85c5048a326c2f68143190a111403186170f7a0dac6c24143811a324c1228c9b0bda023c64b85c5012a2f5c5f8860f03c607f430b8c8d0f7a0dac0a14245811e325c0468c93012a2f5c5f8860918d207841308c8503c607f41224261888a17c43fb867083fb116c19e408f811a324c047836b0f7a122c75c8c8c811f02346498bf1011e050e22b812f0bc900fe04a8bd7011a2fc401f814304860bb414541e388620cf20a1c0451892324c0fe8d630f72050c1a38c84828701e4733409583c6050c5bd845f08d202520a1c1e30862050c619808d1926017476282ad0351078e0a18c33008a31245f8803f04c2325c1358d630f72023464981e3068f172c2f88614855b0234649814318662fc401f826b0e5a0dac22c8a7284c3050c619808d1926172c24b843b1755078e6a78c84828702346498bf1028600e40198bab16f609bc62482d91b8e1ec43db81e3190a12b42468c8c8287050c5bd826f02862dec0468c9318920b646e387330f621bc43db81e3190a12b4646848b091a325c5d5811f01762ec20f1c08d19262bac5b6807508be181c64d81e30fbe143c64b41e398d231245f88c0706d2075c1a381f11259050e0468c9317e2078c09ec143086204f4642845b048b2dac646413d824604f20a1c7071892048c6a78c85027b058c2568c97011f122c646408d97e202345eb808f18b604f464281d516f600cc7468c491ad201fc603826118d104f60478c5b011a2f5c5f8813d191a12345d58039028631242468bab0176047c2458c9717621bd43968271049230ca0a1c48d175617ec2458c97055a18e209ec08d0e05023e047827f16f5023e0468bd717e2021402e803303c609ec63481f718660c8c09d8c8d024a115404784ad0dc632146b1845d049622fc2e88143028d04ee5eb805d091a2eac39586e31ac6092409d4095990a12b4646408d97e20234037807b00f22dec6428c490066141c221813d1b123512046c08d1866) (ReplayFast.packedGroup 6 0x8ec6fa80228033006417f80431baa16f42db864515160084015832b0cf601240e7404390c2225402182ed15c620fa024c0190b7a16dc2be864515161a3c024404d833234341074049815e2862023c3a10575010e00c82ff0d7600fc5dc8338807f16f42db85b10b822b1c35e889480531af454c40278aea29a200cc01907660ec4415874f10a5006600c88af004e2254107874f0602009e00c88af004e0ed40cc40278b7a16dc2d885c10db6080c1ca802906c600fa00cc043112a01140218895008e0be441587fd0032009c07d885301a2298c36d4047905607e402188950ffa16f42d8823d003208ec01383b5076e21ec31f80fb019e214c201888501a21c341828ba717362e845ce82a5068a1d7a022c20107721b6a021c5590ffa0bb435e80ab078e218201fca811a3500f657083e6806b156435e8ade806724a4018c56b170e33e200fc35f06b60e72004c15100ca1b1a000c0311926007c63b844d0062007c019800108ee00cc004801f006211cc0004009806a316c00f8c7700662dec0188c93001217ac2f98c4918d202040f38d391a7a3d140a08bd700ba197a004c03316f600f45eb807b007e010c5d580950011010e01a809718b500fe00f8c7700623aac649403d8062324c00f8c770b921efc0198b7b0062324c00f8c7700ba02541bc40378b7608b201ac035189200cc5bd801f18ee00dc01e87bd06d629cc5eb8079007e046c0948da5175500fe01e801f18ee00cc5bd87bd06d62e64634403d8062186c6494035803e31dc0188c930b923aec0198b7b003e31dc0188c93008a30cc11d80610f6e1ef43d8836b1b8e0de44008bd7101e2eaa019c0311926007c63b80431892315401f8c8d0062324c0218c490be600cc62d801f18ee1edc01a8783007a2eaa01fc047192e00cc62d8043189201146198049047600c464985f3003e31dc475803f11c62eac6428bd7026e02fc19882c500ea36b424c8748808f00c46498043189217cc0198c5b003e31dc2e4861701061ee45eb8d3300de14447398baa808700c4649801f18ee186c3dc8d3304de1fc46194035803e31dc0188c930b921ee4699840d09ba1edc6bf800108c632142a387f500d632745f88c0703d6011c0ab872f186500ce0188c93003e204c63b4001803e31dc0008b7b006e00c46498a5d003e31dc0188c930b9236cc30c8c850062324c2f9808e800300c46498033190a17c40008c49003e31dc1378c3318d239940698bf10f721edc0238d7f102900ce0478001806a325c0188c93003e31dc2e48033186609e462d8001190a00fc64685f309222eac01e8e54807f00c464985f3003e31dc2e488ef0f6e23ac3c18baa800300cc619827918b600fc0008bd6807f007c63b8031192617244718067191a1f0c21a4001806630cc13c8c5b0062324c2f9801f18ee172471a8c9b0f86000472a4035803e31dc0188c930be6172430b87b91a6614445d587b7006630cc3c1803e806700c464980350f7200ca01ac01f18ee010c0188a45192500ce00f8a4f18ed00c601a8b7b006200cc624403598d200c4624801f18ee00dc02685a10062312400f8c77006e00d402f877e806b00d461980311892018400f8c77006e018c2ce85cf04c6015c64b4063803e102c63b405f8dd2211202dc077016e0c5202bc031189209ec727885518b500d600f8c77009a00d40188c49003e31dc02680371089013600f844f18ed00c600f8c7704ee2dec227801f18ee09c46198031006b08cc371403180622fc400f8c7704ee2dec01b8c6904ea316c1388c33047a29cc02f8bd7180e01346e48baa8063007c63b827716f600dc634827518b609c461981e10bde1cb41b5835117ae00d46428e79191a00c422586d4806b10e43384031991a2dec097811c803f007c5bd8031192600d413b8c48806b00c4649801f16f600ce13f827d18b601146194031806a30cc00f8b7b00b611a46468431006232142f8803300ae1edc6bf806b095a301c5eb8109189208f4139804d18b635945d54057806a30cc2e5805b086200c46d98c84806b016c00f8b7b006600d464e84f110da0ccc3a780b5032d00d602d8431006232142f8803506ea301a01ac01f16f600d41378c48806b007c5bd805b0066055c0f58035193a171c038843100621cc4642403589e21cba018c01f16f6075422f8056803f01cc649801f180e00c4642807f1ad100c60198073192600d46198c6915d6015400f8c0704e23124030823502ae079c11d816115d20fec221806317ae01dc0268247175602e40638031001210bc3eb8ed30dc61b8427f85010de21ec46ee833f068a0d040e886eb044e13ac74d8467191a04ac06a80d7075e0a3c1c34063806a30cc0398c9304e231242218c6903ce053c3d081231d961ce200fc073192600d46198c69003e321416882711891007e0198073192600d46198085033e07d463481e70bba015422e8d691d1a33fc20d801f1892327426e80a306321e8c3a78192806b01cc6498063190a11747468c491d12301c0ee8035055e357a01ac035011a04ec646408d806601cc6498063190a3a34624806108ba33fc64e803508aa024c3718d631d0e31a2031c0731926110c0318035012231240468c0703ba024c37186e11ac635fc03585f5018a326a08ec27518b5031613a8c5b1c9e09ac64b408d8122312411e803300e6))) (q (q (ReplayFast.packedGroup 6 0x1bb43aa84a282f7093416f413b85de2b8a09cc5610e1a1f6c4558cf0825f05ec54740b38ad201c420c8e1080f7182c03d408f80f2069a005c12f011e002c09d855b03f20ffc1fe83b3016604e2097c13b0ae6002c1d9808f0276156c0fc83ff07fa1d84097870d0f4a1f6c0b084e10b1e341435080cb097a195431a897a835b06b401641398a7a1d3438b87e31a0a06744524137833e14ca094c66914ad02ce2b9813a80f734f4043807b0841023e0e781cd0276225c35b88a90ae2023c33680b3108204e409440b3827615c41ff83fb0165023e09d81cd112e1adc4548571039e1aec1fd83fd0a9e023c420864114de163409b41cf8d76002c09d855b03f20ffc1fe888713960d642b7853d0e4621043ae8862839b1af409d412f801607e41ff83fd025d06b626b8652825706e42994129801615840fc83ff07f60ff43c940e38b0a013411840cf89522c02005cce7001622c2061c669158102ce0d58a6f07ee1432005c00b105902b603c8f5b177901de20884c9185e1272005c00b00ee033c40e40778ab202b435d86bd0b16225c1dc8ed5103a0ffc1fe852900ee1adc41e888103f618743dd40ad8ab202cc1dc80c30a5201dc35b86c1107a2bb476a8575015a220438d87ba81870ee435b86c1102e2bb41678ed50ae202b4401880d0e3629ba059c0b3103a14a445485870186034e33d84d10256145a059c7d1016615641ff83fd01c607ec2ba8761015a1da438d80d31022205c6718a6f0a12203433e800081c7200c294883c81a714a4447887306e60372059c5590a66067c2b9884101660f2444b400f8d7a0e9c2ac88990d85002e07188a501c604a435e855907f20ffc29685210016227472d88730cba03a43f0879109ce0584670400b81c604a435e85210a5a15642d385a30eb619ec000866f0fa61c242b983a703a60fe41ff83fb07fa002c41c8e5b106a03a43ed876115b62b5c22f80d28017003c00583ff07fa07ec1e4876101661da40d6834b07c904a6094875b039a15d435b8836839b1d6c2c1855907f20ffc1fe86b7111a20dc2b6874f1cb607ec42588690ec219ec1d8865d0f1e1f6c273869f02c21aec35a83e8825329fc0e640e386c2225c0c1855901c615d41e48a710165038e09485730d7a060c2ac81cf042a0e2479980f501c610440ea883d0b0e018411641d58a4e227a0e7c3f907fe0ff456b84f90ec2202209ec73701de15b407a8173027907364478521111906ee0c0830f1e4601cc0de809903dd034e1fc83ff03f620d4074865d0fc21e4406984e6831b12fc2c740cf8a5e2292061c5850fa213442b58201019e33e41f484f5042619941c48415061608b4061804c819f1614268817b031a06ec525804d0056109406741bb8b0a13442b5820104562e54707804c83530efc77b41a7809a2172018c1c70c0e019c23f803082f313640e181791c5d06663b38a1c832b06c40dd8072832705ac405413d842e0e240b58229172a06d409e806082d70434085802a829f060c10a80f5029d058e58d87a482af0bd41e48b230261053e799838b01c62c4c030802b07122cfc114414380c23752050c14107ae15ac114822f0382152403980a1027d05060868f3e80ef161c03b4125824a391209fc0451be104f62a480a0824b0434092407787720f4c03b413b99ce22c209cc19f1ba904de6aa84b2825f1be42b08e4a8257391471a85d882531a5479941258216011439b4123809200ac20c84f4823b0e941b98d3b109d04260d282ea81f70c344c540f9861a217a055c411015619545358c2f0c6a1cd45e640df8caa1a8431a8a6a816707ec1ff83fd0a7a1c8c10f409f8166027a06ec3a71699035635f81cc81a705840fb40cf8b0a3bea062c1030202268205fc103078e130c2b985370d9a26f41bf8f150f4902de4278b5f06ad02b61fe83ff0e0102ae2b482b71a0a05843f18b571c21028e1d38a83169d02860398d510191025630f824d19de095c27282970cc600b2013c6bd004d024e1e382f30d9902461828f0e811f1b04359408d982a141460b408381060234489816f129d02360b3816b1309020e4b8893b02d2282a019c5df0c5a00b200cc019006500c600c803081030064050407980321a1203bc01917f501ce00c8b4880e3006406f406f803221d2035c01915ed019e00c892880c70064514406180320e6202fc0190f01017600c867680af0064365404d80322e3a024c0191719011600c8b868087006406e403f8032289a016c0190b8500ae00c802c804319ec54540198056008400c8589007d00ae01080451129006601580210086159c00c81991a1a1d0c26585928087011401f8890808318d456f403f808a00643a7803f008100ae00c823f004208ec01582650b7a16c431f8021005603bc00c804318ae08ec61080210056046c1048b9f009200ec69582488093006411d86de8087008400c823f047600ac132804506a500ae022802b0e9e1512015c0191126158a011c4c90299008600c802b004600841db80cb059218d435480191dc100ae4158049112a006411d8043009a317461a802b01f1013600c82410652209c020404380922254021801900820cac14e844701f23132024c339007d010e021804d1129010e01f8895003208f411d8283048201040568c21189a0b9c62c8827064a21ea015c2a90556103a010c019047e) (ReplayFast.packedGroup 6 0x1a04176804084a30f141e388e883af02fc48140d389a2145c03f8dcc817f02fc0694197810619a426883bb04e6380c0c8817d0cf6160c299851700fe047e5c2802b1a92081c00f840080f31614101866909a2380c2b48b8b032213ac13f8078817f020c05f80fb0b0a080c33484d1077604ac299867b1c8a0f6c54585170c0e016c5848ddf0552125205fc0bf01a7034c2ad811f074a065c16289a0832f034c2ad8580817f034c04180fb0ab626f43d787730f4e1bf43d287890ae6130c1d2867b04a22a2c320819717020aec1f380bf078a24b20cbc19707ce02fc1e289e681a71d3c2ac89bd0f5e1dcc543896e8107020c0eb82e70e9e034c46941d78e9e034c0eb88d31a2a24220ebc8f701a7020c06982d105d6156c4de87a70dfa2c9c0b08a9081a70b44158874f05f215cc261830b0ab626f43d287a719ea1e2437e855f01a604044ee87ef142e160c0cf81d6861715cc261898112c2155c08089bd05921fbc3d283cd033e160c3c481d712f10be615882d10ae6130c175855b137a1e943d387890dfa157c583825112910bae3a782b113050b461588a08858b0bcc56141d78d12075c5a542b18986020c3a782b1058a0b442ad811f137a1e9c3d786fd0ee633942af8b0704de058454889211da2269a173ca570e7a2a42168c5590ae605c42c787a70f5e1f743b98b4f04de19544af86830edd0b161588083058a156c4de87a70dfa33940b08a910ab626f43d386fd0f5e1dcc1378b070abe1e943c4857304a23d144a042c58ab20ac44de87af0ee609bc7a2800685631d3c15882c50ab6047c4d242c595122572158c2b10ab626f43d287890ae6020c16282519c8a03f412842c58ab626f43d386fd0fba1e943c483a50ae62d3c2d486550b9a295c16284ff0cf63914545800101fa190432384b7097211e42fc8224858b21bc54a880685631d3c4bb4251837219ec54581d78a3a190420e84b881071d3c0418b3503ae23f447988cd097e15cc2c787a70dfa157c47f83ab0ad2299a0ebc083177e1d3c04182b1166a15d42c787a519ea338c3d787730f4e1bf44f181d704a2041c46341d7833e23241d28ce5169a05840eb81f111750ac63a7808311ee0b1459a85730b1e1e9c3d786fd0ee63394583826f02c20ac445b8ed111b10ac613786fd0abe0ac42688f53025622f2158c2d111f206e41588df2858b2cd446488c50ae6163c3d7877304de232a069c9ad1346157c4b040838986020c2c484cd003a0b1203cc47f009a217433f8078810716140698082859f1d6c4a3419785e627f2041c589099a1d3c7a2875b059e065c5f680830a5a14c44aa42e18f4e1ebc3b9825085bf1c6c67a876904a10b7616e82df086e16fa16fcc7d08a22dd216ecc6d18e211145b94205840a101216dc36d0bcd0b0e33d82c285af248c169c52f136509f613e80e500550b4620488d11182059c47a42cf898a283451b8d2914560e044a84297852e0b32164c57513a10b160628bce85871474160ca8b1c6a108215dc2f3126d0ac66a7842c855f12f42c742ad83be374a155c5411cd50aa61cb832c854b18f431d802c84fb09f401542858c5627ea141c1c7009a2e14064427f9e9e1e5203cc4d100ce01e420b8b8a84fb2e146e542798a860322137c3a1163903ce0de826e81c3038407941638aea058c2c7427787262d545c2427585e62682139c4d10ad214d203ac1f500ea1472137c1b3005509ae212847084cb2e141ce42638c820082130c5750dba0fb212ec9590a5e28f212bc55b02e103ce079802a848318945c8412f89aa04ba005c90b001609044ff82f113bd0906120800b076e0bb41f94251874e192c5a64037835e05cc01b42418016242c4ff82f31465049e1d5820c802b18d4568400b99ce00545208a3300160904093890a848b104c24f41278b0e2f4412283c7024d092e1df86ac8483242c1d386bd042e0902123c4bd0941091635e83a704831ffc1f3421384260c5a11fc6fd157904ce38c875c802b0054099423d8c6e08ee3e78f42833718d415c401580160f4c01786c10b0e375453f800d180206bc70a8e99154e2c242d6862f002a0ae40cd8ce108363cda119c24d050e1a4419d42138b6616e406ac6451515002e4ac8213012627fc48582f3078e0e9c06a87791472288c081808b09820dc41cd400980160022008c00b002108c6005825c845b002c363422980161b22113c00b06ed089600587b2842f0f241e3899c8427084c519421599ea04e2109c1fd0125083e3ae89fe83fb1b146684169834205a45a041ef88de182c54b41eb8ac2213a049c0931481049e1e289e88127242c26181270d7a0e9c485855913fe15cc0494127824e28ca0f3c3cb06ad078e17983c7051e29843ba41e18f4e1ebc3258b1e83bb1af451941cf8b022a1a093ca41039e049a0edc0cb0571073e0e6895912da27fc5118991076600bc4c881f90796076c509870d060a1d7c14781ce83b7284c5838990824f242c099812712ae28c44da801b0792284405e86bb03ab2c8c5804127921615644db8aaf024d04b61b88aa8824f04cc51940df81be1a7a090c6bd0ffe2a1a013c3a7004d047e0938121023e04b44f141339482242c4db81d513fe1d3c48583ed0e3e1bec4ef82f1026634ba0eac9ff07da264438d86fd1e86073e69b89de8267032c09941cd8d820b3a0d3c71b0e3a)) (q (ReplayFast.packedGroup 6 0x28e05183a70d7a15642c48225127a230c49b80fb05762a1c1e380930da21dac25e84c50fba254429080df12a90896051822504be2792112c5890526089447b4293878e1af42c482f3150e1da43a0852901260ab407d89690b0a271c07e831d0c8236c212fc589044b03ec29480928147028c4618121126d028e35e8559014623ec00389ed19d6273429482ac81471af42ac83dd0b12167c294877101260ab43b3830103ae0a9c33d80a3137a23c2051c6bd0b3e0f141b88a490ab2028c2e685290ed60e9c58c8cab197e10cc12f834f0c8e1bb41498224843715a414b41a183f606840d3821b05b20b543a9428983f60f34537871b0dfa1bb415084e08503080c1ed8c010a9e391419c8dd480a70a24140862300a504762b0811c824715a4091419385fe064a168cddf0b56348a0c9c193146906c61ec867d03620c4a111c41104462f320c9c1931429088e23e849f14ee01da0c9c2fb0326088c19e837305a204f44ad42d193c22804168822a867b064c11182ed06f61dac3ee80e9067a049451f433d86f60b463b587dd0dfa1da41d089e11402264c1e3828f03f2341416886f88327088c17686a707420f9c3b587dd01d20cf40c98373147e1bdc4ad433d87421a9c1f3876b1a6a064a193c6351641088e50a86bb05da0bec1118dd51802153c1ac819f0c8219b455c89e11402289414787970eae1d14599422385f60e8435d82ed13c226e4500827903f60a3c19383d904450c9e17d89b903f60c9a033c0670edd0ce62f187128667068408740a79bfa1a94335409d814e02740154193874228040c989b88663004c6db432f814a07da196c4770f460a2a195c2ff1de50ca607e8ec086431d1c6d8423986420df20dac28f04562ab415a419395c208e2050c0a10eb902b6076816b032606d405643279402278450a8295144907c67998183032b06540f8409585f602bc04a431d87b213ea127c2fb1c8a375458182a7021a042c0d7824e812b025452a42238cfa35ec4e586410ade041c76082e30606088a18ac0990055093e127802a8617067c0fa4309844e37a20bac175030a00aa118c19f16b505961d9830502ca1964193865b0dda0d541498230823f0bec08f4239969a0f941e3899e846f08dc11c875e85f30eb41d98910847f08fc4a642f187662eea175c24d0ff2037439e80ea85a30c843af4295878e0db41828b5d00c5079e23b860108e105460a8801083171aec1ac41419baa050472281c100e6062c0b5415f8d8235ec31881e6814333dc031c3a3078e1ac202fc1410142042c02f813f008a0e2c073807300c6057a0ebc1d71a0100fe1df80ed007d079e74c86450c121fa20f2c58707b62bf204dc1a503cd00fe6ea8e45002600fc108406b81da0bec12687f901d60a54035809b04ce3c3209cc769027204c2096c3c90259077e35d8a5a83b30e940f281d9169a1c340ef8bfc83cb33941d281d903ca2d32167c19f16810b360fc87151e7103de21180f681930324298852f13e503862c48bb50a620382056cb85015901de2b48076858f1af42cc41d98ab60762117c3730701075e117811b03ad0ac62618bbe855b010400542a987b61e1214bc3b314cd043e1b6810e85070e941a6427d87922c3a06cc3b301b109e61e383c9134109960b38b4084a305ec3d3423f85de24aa115c3c705de04c2106c3a307c505e62c28179041a039c06d816b009a08aa106c58502f2062c0c9804d02d60832119c16b0505062e1de818b042108be4f882f113a50836117839304f22e52102cb610cce00b20ebc88b05ea26fa0e4c3b30419065e0e4868910b906463ee8f01047d05f61b3826481c7377c07141358b062d2a08fc24d01d61fe2071c2970c89009648d852f1319005e01280171106038a07bc5410a7e0c22034c0690e3503862978a3680831adc02040dd849a2b543fc40c9926214b449740ad8056038406440a99a721a3c30183830a3901d6345855e8083010403a80858d7a240203ac0410d76160c33d8f35072a01d4268856904fe145c05480ac80eb19ec2c480410d76296c3a786bd098601d426680dd010a020a06eca2f00b628243c3898281531994311869280eb010435d8a5b00e9016e4f883ed135d010602089010082016c05440bf8a5e28ba054ca5b003a02fc5ec4083945e01e6297894c80eb007406e405b80b60104480405b810619ec020807900b602140be8074810b1d6c1878b39003a02a203ac58900ea01e60418079032d016e2618083023e15642c1867b16c2010402d801d01ee067c05f87ef135a14bc48f405b8e9e020c2ac85830cf60eec1018f451c8a0f6c6ea82a7151603f42c8805b1612310415482ed0466021409a86fb0f5226f208fc041023e05f62628a2a823f162403ac0750082007426680dd979e02fe0808103133501d602082ce809711bc02584748083020c33d8041061e1d6c00e80a9037a01d2054c27d030a02a40fb4041810619ec2c183bb0082134403c86690a66034c701819102fa047a020c67b0e9e02fc59a81d70082037207bc2ab1e76147428d8205084a108c13e82a501ee104c56840dd8c4a1a5c32a857311ba0f245a787db0fca33d43b98ce304420ab406e40418e9e020c2c180bf166a0eec1018f451c8a0f6c6ea805b0b222c241cb8c4104a20102154c39707760b1c166832f1c9e1a5a020c24d0ff2) (ReplayFast.packedGroup 6 0x2ce35e89ae804b057c0068025001628cc4db80b3132204ec07089de81671f2472d825c80f3054c3af4025801a057c03c80b301ba2d840e7818f004a2b8438582ed015e02541098a550c060a92012c12915c60bb41dd875d0e360644012418f874e063c1398ae1045625ac4ed875d0e361bf43ee819d0d85063e094829881bb00340af80790166063c0e781bb01de0a6457182ed0eba1c6c3ee86c30caa037214ccae305de08fc29789da839f15d41e380411116041c1108cf50ed21c2a059c079016625940e7829904e626cc06c822b01c2266214cc9230a5e04a44d941cf8ab6010446f8ceb133102ce0c780b303760b5a059c079031e26cc2ab81cf11bd01e64d7807913061d741d9855b0e361bf43ee80b3033a1a7a11ec041047a274a03cc9af031e28bc14c81bb00f10a660c78a2f0aae0f3c2ba81fb008224044e98637051e0ec438d852f0dda1f744a6830316621a7a118c7db0fc633d4674821f04621be2094c5830cf604a426880d30a2e357c6ba423d8aea240411e898284ef12fc4d8424b935e0bbc4cc41e58986237a0cac3a314d1057e02689e4804702c401140c78b5e02c40b082cf03e901361f8804c803f18a459e840102be152c00f4093815e189452a404d812605d40268195018e07943a5830f0cf614b44b789f71672035602180d4842702bc78641e5855a14840cac31313f90136049800d0099013e0c081951e4501364d0857513e20f240268669009e18340578f57033e087c67a89bf027225ba027c3c90ab2075c0148adf097a18d453582b0809b268402689fd018e27c40dd80f907920e9c0fd89bf12de27b409c80d9131e33d40988ce306861d7c15182a1081d01364d089f107920e9c2ac81d700520f9c56f82c7097a1da431a865519ea338c0cf804d0cf6147434b8f3b0556128424d804f15fd05f6110815180ca0544105409393ca0fc404981758d7a27c2049c937001a024c4d089f103b225ba049c7d102e900d612b890e801b003401a89e4809b0134005403587e2003401a89f0801b003414c802f8d823b6a006c00d012600bc01a8a09076e2c0c6ea81af07b6161c5aa8e45040607942c8839d02fa084a064c6c10a3100de101824b077e00dc5e88b55117209dc0be8211073a2a2c6fe8ec8801b024c01a802f05d628243cf800b0b0e0f6c2c486c1001a30043028b09154e191416884810572148406442eb805e00d453f8a08853300bc01a8a08812700bc01a893d0b1214a404986b7141103264b989c308c223d2017c299019200ba159c07b1c922a2a017c02f056600d414c82eb06270624334849485d71d6c16cc25f00150ace0178299006a161c1ed8b0d1306240423089d2853300d41f8894d07e20a642948a3285330fc405f85870406008433d8224802b138467880cb00290a06519825f8a4228ba127ca2f0187030c515421b8a52002a0fbc0df12a102ce517821b1465012e262878a806b012c01a89e4811f106420b808e806b00d4025825f0d7a02cc6ea8e4502160184052897702fe07da059c04b006a097c1ed858716aa37540d78e4502160184059824f138d02ce2b9855b078e0bbc115853b156603640b084bd0166283a0d4c3c1050102b60d487e7049605cc2a180ac84bf012c12f893d052714a4509425f809624f4025816b046714bc507416b8b0e080c268899708fa19ec01086450c0e145a025c035009603261ed858702d5031e29089fe809b14844fe404b806a031c0258c0512dd012e06380350096013435e80c9099224dc294853113e9013602685290a5e27e2064c0c9126602ac293892e819314a429880ab13e9013649885211265012e06380350b0a080c33d8021044a008433d80c90d0e132402682d11bbe393c0788423009614746f6823282eb14bc4fe40c7806a161c1ed80c702d739146ea8b55021605d41978060818f031c0b5825f0e9e246c3a785291321097e1018587004219ec112816b0e9e00920b5c6bd01c303c406a40c78d7a3014070825f01ee0e9c385876b0ee21f743b380250ab215cc2c784bd01be05ac063891684bf03841018587004219ec1128179004903de177896a81c303842b980f70cd20e942ad83c707ba097c11f8adf0a760f9c366863502c21dac25e8aab0dfa28b46bb425f82d6091626480aa82d714a42988a3881ef156c1e383dd01ee08fc321853b09c6255207bc52904b903862c382030cf6008411282d101c20136010867b09921a1c0b58421038e01c424f8413009a11fc6e58299094203dc322416b899204340b58071048908964cb812901a6053e6a68dec81f70e8c17782b281ab0bec17540c78ab21484293891501be244a051c0af1a0501766ea81af1c8a1d6c2c382030ada053c2da80c70aa6136c2d985b90ce6035201ac0a301f6279435e822500ba0ab415389ed078a00d41768b250a4e18944fb4035874e15642b886cd0c8600d42938521097a195431a89f714d627f202ec3bb04060f5c1868a4d0c561aac02e422591e226fc2ac86bd1cb625bc4ea83c50dce27b207dc0fb055a089447b83c705e6156435e86d10c8600d425e84c50caa18d42908a0d14d6283a112c0fb055a028c112824d168e1484484422581f60ab41e382f30243130c36840fb824223dc09083a7078e028c1ee808503ae0f9c2ac86430caa396c46985730d9a03645df8ac11211)))) (q (q (ReplayFast.packedGroup 6 0x237c17a81e5001609e43684067809a015c01588df0aae269407484fd0fc500ae01e86f70056156402b857309260e3439b817301ea03bc0268a2f135e282407487db0fc633d43b3858f0a5a12f45158067016203f4185821c813314b4517402b807a124c1c6839f0e6e05cc07a80ef0dee15b402b80c70aea0f242ac802b01fa08841648cf5097a1da41f382ed0046053404c85e1023100ae6e58067005612f404c86cd05da0512063c057007a1bdc2ac812b009a26cc4d2865d04f2190a033cdcb062a051a01ec03d00ce031c4c18067807a019c09d804d04ae23dc68a890904ae15d42ad82e10b1e12f40558bbe8277015c4cc80a79e7a237a033c0a700cd031e4e98f3d1201029e4b5815711a50126182869d14dd00f606380a7007a260c4f881310ab628cc0248079145504c629382451455031e02b89af014f00f40538131018e26fc2ad813b13be012403c89d68277149c12289d6818f00f4053813102de031c0a58049027627fa063c13b0ab615d4063815e82df149c122814b827627da098c96f027625aa024c0b10992104423884d10b062a44024842502ee036610382aa818f0b840c64049816210442648a9108e2109402440a780ae013409589a51332259413c89a1074207e42ad83e70a761dac11c864280f30f3c08384bf059100f601e8a2f007a260c02680699a2a2822032c2df0eb900f6053803d00ca01a44ed855b079215d4026855f02de14b437e853b0f4e0bb42c784bd13ae02bc0634069814e00f40328d15027627f2032c04d138e013450783a5079215d40fd81d30a4214b450680b100d2036409c8ce304422d340988065046201e2063c625065900f6053829507420f24063803d12dd029e02b804d134a019c4d9855f0dfa1dac05389988257092c4d040a784562682033c96500af019c053814b0b12080c2c383db16aa37540d782ab09a61534360869b00ae2c2415c4067814e052c2c383db0b2a04ac0a580a700ce06dc25e82b1082207bc1ef868d148e29aa0dbc067014e052c54584bd07b60ac41688485152503065688d3e80cf019c02683c1029637541ed820306ba123a033c14b0016029c026858915160f041ed820305a20c040eb8dfd018206dc21082b31106164418b8dad06d20ae4134847d00cd06de0db897481830e7414d80c105710ace16084cd198a33242858c0e855715a42a9847f0245066e2a6819a82b332ec0ac8d3e8533061c20c84f8852b01344bb41b99baa39140858061014a0f6c2c38b5500dd052e6ea8e450216018405283db0b0e2d5403780a681f712f40a540f78a4e2622053c0a700bb04f402e40a781f6013407b8571014e002a07bc0fb0372003414a80f70532273c4b386c10ab631ac32587a715b903de47288d111fe0ea40fc8b0311f20c1407b4295809a029c00683a1037203ec0058571052a23944b389bb0ab60a8e1e382f3162d0a6607d81b9052b242411ecf3d131906e611e804d014f06e433d80210586029c3b74261809a271a11ec0fb036b14840054189937a24020a8c30507960b3207dc02f02a203ec517800d160627f40fc8a21052a276a0a8c98d01f70544017800d0abe1bf43b58b030eb6148407d8a3282a31d6c11e41298bc637f418b83c1073903ee13789e90456272207bcb0311f2391407e86c107ea30041768641128623b2063c0f712dd01362ac812906320094006852113660c64012852707e201340a881290ae2003406381890cd22d1c5558243049609841e383a30d9a06d407d84bd064d098653289aa846f13fc12e415182520c64006899882530c640638e5b0ab20c6402683cf018e00942b8826107e214840948151131a08dc0cf821f19ea1da4115898282a30c6401285210a4e01341e780c70ae20ecc0a88237033e087c38d8cf50fba1da43d2822b0b1e12f414c8a2a82a3074c0a88a2e82530c6401285210a4e0fc41308571009a031c09482a303123384467802712fd0a8e4c088d1074e29a2094c319018e074c11d8129054306246708906825323fc3fd812882a308ac387815084c30c6401280c70a4e09840c4866914ca275a07dc22b155a03ea11dc23b14f908de0578f5682a315641e4857502722ff467a81fb044208dc0a842998762037a139ca650561098629089da84bb26cc29089b6847b14844c84079875e34146788657054601e20b1c4c302c508962648bcc84270c64063408f89a2080c2b487c108fa023a0e7c07f0565031e1f880c6803f0ed400f40c7804a0034294818f129a031c491891b04ae230c2908527037725540cec24512a106462908954831f1af44a640c78a421f444aa40a394de2512012c00d02be00940a989b7031e0f3c2ba8191001626440638a390a5a028c51e418f804a054c0c7800b0d760ed41ea82ff07dd0646789800a831f063c005895904ba14c41228a38831f002c789899082fb1aec76d4169898609820a9c6b7004904a635e83a50aea0f1c11581390ed6036467a86fd02fa338a06ec75d00d30ecc034402582be003401281dd0d7a02cc2ba86bb1e6a0e5433d858316ee08942ac8641078624fc50d8a2f01ba08f44c183b302d2253425786990caa17f46ef875d0e361f7435180e1012a274a070c75d0e361bf445587ca81bb02cc35d8b770c8203744a681bb0082075c3e589d281bb1aec79a83950cf6160c5bb8225017d) (q (ReplayFast.packedGroup 6 0x27344ed895312d503061d68559018a03044b789bf098627b43e28305051103060fd83ad0ab215c41f683cf0e361c7437e87dd0eaa031c4e6896b035601245a081270522149c0b0816d019605944eb86a3082218d406040c787da1c6c1e781fb0476031c1be413380c21adc005801d018a19f435d8d7b0d6e01842c48b910bfa34b426682b1084e2f842828bde826334dc03088f111be1adc48588e7051e0f3c1d486bb009204c447d404983f60122098c8f111ce237c6bd86410f960bb41fa412b875607e47a1828f1aae1c3203ac28f02a101860be806100ea009408c40758d7a01840ee81df016615d435d8f35071224fc57d867b0b0601d40c787bb0a5e1c6c51786fd0a66034c5838d490eca036203ac6bb00c207744f88f350712077c05980a7145e124c03a80d88247012c50441198d7a2822086c527145502ee4d48945000e0f3c0d18264816314a449b406182fa0182054c9a113da057c4a989fc80c302c405480f100c102a635d80a90d7a149c1208a2a815302a435d80bb016603642ad8afb14de1c6c37e81c90196018207dc6bd0f9627c2030c5270a421af45158061145d037635e89d281b31af44c140d794de06ac0fd83a1008e0db4182802e80f701ec2a740bb801a0c640d440a981523c4c058c529031d004e0098da681531af478986f704bd02962948069801a00cc0348125032101a603483db0b0e13fc019894d0a4225542b4896d02ba11f43608a8c80d315642b88033123624dc68a806912aa12fc0ce40998992027a037c033129901a62c783c701ed019e2c3831c8087084c006891c806700540548002805701a451740038056000c021806f13e20374517402b814e000c0378131146500260af8d1513f9000e02183c900de0e942ba855b03f2000c08d8009000601bc021801500ce12f407883c90aea00cc04c80b10056052407e82210e36192c3ac817b141d026605d80988067010c001806f002a019c25e80f1014a00cc05dc55b00f203643ae8a0d02f61c6a052c4bd0156026625f89f680cf0f241d285750ab607e4033400985da14ec1f387690ed633d437e8ce30442287c05d80390012035a033c9e31536163c3d287a719ea1bf46718a1f19ca02ec01c82f700131bbc2198008806702c40194043802a0bec021406181621324019c41100ee089424f81e70cc200ca021c043135e15cc00a806f1342018413b809900de2694122806704b9026668a8245136501862ad858f00c209444d24061878e156c02cc0f70b1d010e00a8203001a39146ea83db16060c64085810d035e018402180a501f601640118099145503ee052814d097a00540068319040601bc2ad8059004603ec1e380f707d503ee4fb852d13f903de1d587a71a161eba07ac00d13490146030805081b30e941e785750eba041c38d864b130d01be00a806f01530bf478c406f80de1d3c00a4093826603a2037c983012601bc0548964815b15641e4857503f60e844f181ff0b1e0b543d387af0dda1f743b98b4f063e2d32054c3a112de15643ae80790e3626243ee84c901be03a44c6406f9c8a37543ad810d021601844c880a50a4201bc4c64093815225dc0af8559002a2b8c03c82ed01262622054c00d12c9029e2c184d10a6606cc0de80d9024501660c38419053201640608159057902462ae8090807f02b401f407f831e256a033c4ff02a5000e14e80028097074c109402586320092017c3cb034d00ae1d2859a802b03d4025807f002a01fc033802f0096156c0158003009a16244e089bd09861e9c32586c118a50056208855b137a15a43d386fd0fba005203fc02f0006239a033c0f5005e012c2ad85690a4e002c2b9818d052e1e9a02bc0cb0335012e001802b01ea0d844b54003814e012c2ad80f5000615d4029858f0f4e1bf43ee85690822005600a82f080a712f4055404b814e012c01585750d82130c2ac858f0f4e058c3ee83cd15e2001c32a829e809703d4015804b06c2234a025c0f5000602c42d781f502ee1324208822308e201fc038400380063cf40298907014e000c02980f50aea012c02b85270015015e2b4855b052e1e9c5df858e800700ac07a8361131215640158053014e15d407a836111a613142c787a70fba2bc432a86c10005014e01580a70aea03d402b804d05fe02bc054839f10621b4c0cf816100a6156c105870d0dfa33d43d3821d0b1e03f407d405381ea00ac057804d05fe014c418807d0da60d844c480f70516187c0338d4a81ef1e8c08c82710a2a0b72033c06701ee2642053c02b01ea0d8402b802f014e259208cc2710ba502a676d82ff015e0cac02988310da601f40c3817703a2352c05485ab159103d607a89db005629fc07a82611a2a25aa07ac02b14fe03d411e80f5005e242207ac02f00561adc0da40f38202107a063c305000d00be017802a80cf37942168ad90162353a01ec1990fc500ae01e806700562874480406780ae00f403387a519ea016a033c03d0056240201ec03d143a019a01ec067007a015c3d28cf516162662033c03d0056239a01ec06702ae00f410080c70b0619ec079853309a2034c0d982aa81e7019c1e4802b009a23dc484865d03ae0b1a063c067007a00ac00585211212060c0eb83c900520b1c32a827280cf015c01e820100ce031c2c189b30e7e14cc4cb841908fe03ca063c0570056) (ReplayFast.packedGroup 6 0x5412f82ac805300ec0078982803b000400e803312461564000801d005215d401b8d1505c2163c25f8001006606ea01bc001006600d6007891a803b00a40008559006a0ab400a88c302e2007201ac029001e00dc01a8922806f15c42ac83a1000200dc0f2858f0f4e1bf43ee869f0d42195431a803d164e049c0b080cb00c100f60078964806f156400081710ae200042908559006e0b842c782b100a6242201bc00f11a500d600088c3004e00d2014c03b000201bc01440318a9a076a014c03b135e240402489f0801f000400780ef0066011418c8559005214bc01881251baa27f439b8da7078e015458080cf0ee218d42b98767055e127a018c0450052003c0188019006e15cc1b98559000203bc1d0821716021dac3b885310fba1d9c34f858f0caa01d403b8987020e27d201bc529005100c6014852f008a00c44d980290a5e0114007856d01de28f433d83730ab20e84000857507922d3413e80cf0ee2067c31a87671e76091c2c740318002201411b40298002003c0198045007600a4092874f00b60f1c11f89550cba0b1a014c001001e00cc014803100322562018c001001e00cc000892312aa024c49b4029801e00a40228559000200cc4918937015a01e425e809f12a100a60008521001e15b4019804512421f9c040400f8e9e00a42c380450402010401883730a5e00dc294800e806f000403f808e806300a42c38201007a15ac01b800b0cf613444cb853300423d3c0188516806f00f401480370e9e011403d8041074224dc0008559150e0f1c3b586d10a4e1f7425e81f6807b00a401b80410002255401e80e8808300a401b8587008a080446183730a5e2424020800f801613444cb847f001d0106014803700d900a6020804500021d3c01488df003a0dcc043808f8ffe0dea043c2f5133100a60008015008a15d4041807b165e00a2041c3a106e6201413e8137001501060418041008a0214169801c810b156400083c902c6000400a8909045e230a041c00b008a14843a782370103000400a880512a9011604080850106006633d8583040213444cb851708fa11fc0698019008a181c35c8764810700ec04080bf01050216040803b146600ec00080330109020e000806e806f0f6c2c38319000200dc00a40818402020404185830cf613444cb80d308fe011409f8de71a7d020e01d800b01060216294894c810702040008d470029020601d80810082000400a8082810300ec16c407f92120bd44ed407b91860bd44954007800e26442c18b7080eb03bc25e8277044a11fc4db8a91082204bc04e826b0089003e1018583132e023c6178d3f02c21954007403b8076074c10980750d6e0a4a03ac0751e2601ec03f86b7132101fe000803b00ea3c4c0e9821302ce1b0435b807f06b237541988bf280ff1adc01d8b070e1a33d403d820f136d01ee294803a80eb00ec35b821a807734dc01d4061800200cc2c481f3046d01262ac800102d100ee01d81cd00b600ec0068001002a013417c892b1236012446180690d6e2562024c1f9051e3d0c3868d570d820d644a2403b8d821adc2b98001002a013400e805b00ea0a3c02483b112b23c6c01d893c8093000400a804d127a000400a891b003a016c03a80490c82018203ac001002a24aa030c75d042a1f2a024c05b0d6e1acc6bd866d0091016e0008015126d0126000801512360eac00e857312b2028c01d871b070a0a3c3258879124d00ee1e780490175007600080151245000601d801d00020034059403b8076130c00e8061010900ee35e80610076084c00e8085000201d41de874f0ada060406e82190196016a03ac0610076084c00e80d900ea0374156801d0a42149c127407580c20074042800101a2016e1a4815e807700740008118803b0fc400e800101e9007669b803b003a018400086b7001629fc4bb823b02bd00ee00089c6803b000403088f68003162401d800100fe018400e81df0435007601d8175007602cc2c48061000201fc04283ed0e361bf458380d90e9e0374180801d0229000601d806100ea0ab435e8521145e00ec35d80011802153c33c85870406018403a82ad0082162403d8a8d1bbe18bc2938a2b082215a413f82b909aa0394040862508e5000601d807500c20ab405986bd13e2021402d871f0db2000457d81ab01fe010435d801d021a189405a82810d3210442398087178100060308085016603fc15685710d7635ec33e84c30c8212e4282800080eb1aec03a835900762bec1828c010c8203741d480610602075c35e89f107960a3c7228acf065101d601d80b300ea2bec01d80dd00c2021435d81d7012e002c5bb8641015205d204bc3cd060a07ec01d8a6f008e1c6c1be89f080eb00ec35d8d7b0c8202cc06e806103ae03ea01dcd3700761aec03a8359039a1adc030800b012e03040588529123604ac495409780c201b629488c280771aec03a854f0cda0d6460085870d6e0f5418c80610b12032400583f5076e37547228b55054e0b440cf81cf012e16440898a8d0172189c2d68259022213341588c3f191630a46318c7b174a08d42e88249064600ec03685fb0e4a08b4114831b064a133c0aa864881832734003846113d902a61f680ff079e0c8203aca7f1a6e018435b800b026215641d68133015226a44b2899900ea2682054c0c1018a031c054896e818b))) (q (q (ReplayFast.packedGroup 6 0x54087802f006500160028027008a013c00e805f0012007c00c8059001e006c16f8b0a80b3007c00c804f003a017c00483c9008a001401381d50075007e002802700be00241d0804f003a011400f803b00b20dcc0cf805a803f013c00e857b003e006c0028043009e007402f800907920114013867d036207c400680e90fb633d410f8221033e03f41b48267015e01cc0a2401f809e007402f80090792011400280270412012468a801f007606fc006405f80be00140218f1880bf0064360802a809f25b4581803b002a0114002802700120f1c027822f0092003402f801a809f002400a8005004e0114581803b078e019c02486410036006400a8005004e2c0c01d83730206078c3a78028808b062c00286bb0056006402183f50d7624fc00e800500560064004867d1af636f4320801f0fce013a00fc009079200f4013801b004615842a8803a800b0c3400f8009008a1aec0c58d7b13960f64200801d0c8218242a58005009f00a442d8014808b009400c80610036013c01d804502820072030c061003a01140324061802a19f41eb8d7304b61f540e281c1004a006400f8009078e0354014813905de0a3c3a082e50c82019a022c04500c2006a022c0250032007c0048045007a2b1467a876900d600a41158014808b0ef4100830d132a1a2409a8e2b0c1218c41028045066d018600f8009079218a40cf830d00c201a62bd821e80cb009400c801f00120c3401d8b0301f2013c00e803d00360f24314819f14da018638d8cf50ef604e41dd802880b3009c0218dd5003a01641e8881f003607ac02ec0570e1901666ea801d004e00241b980590d7624fc33e803d06d2068c277808c80b715ec13e4059874e101c117803d0a66003202bccf5006501561dd83110cc60cda000c001074e0f843b48cf500660072029c561016d006600c85651e220062026c1a10665012e68a83dd05b61e62024c5610b4900c6722810b02861d6c0c2817f0061011e0b08090808b09540d640338eba0052013c0270d7e009c01981cb134900ce01386bf004e00cc66f8a128067011447b80270afe00cc2cb871d0dae1c7c36c80270afe131c5068101008e190457988b30cda12d45024033808a23dc0198b0b1411011e38f86d901e5011677a80268003000435340438002064a020c001115900f60008a40807700044ad40378002289201ac001147500ce00081fd142900c60008a35004700046738023126a264c52089b90002285401a8a25006600c201ac00101ae2802019c001032600041ec867d142a28043ae80650e361aec37e8d7b1722138472785fd0196038c165838b04e20d92018c001142a0e9c4f08031144a0c141448046806300044f083a70cfa0f6450083c9020e1d74177828f05c5008e0008ce7148200046ea81af0b0e0f6c5aa819300e2008c51d8523037228fa00dc0011325003e000890d0017056c004815b0e9e003c005802b0d76029c00d8001001e002c3ad89b880370f24000801b161633d43b48b2d138a03a44ec402b800202f2014c00113c1006e59d87da801f056c000800f004e006c00c402780022852012c0010035003e02e800f02b6007600089b8801f056c00a801d004a15e41d6800e804b00040ad890c803b056c53f800880330004486401580022802007c001017a1aec534400d800228fa004c0011469001e1d082c4800700c417840018006000400680090066084c4d28001001200cc1098003000e003c0ec89770a52284c00c8232801f0004019893c8013000c006800900962694004804b001d0026001815f000e0f1c00680010012010c00a82ad11be09d409040098006057c00380270006057c0038009001e084c15685210a4e0a84484400f800e000c0af802711ed00262ba8001009a005449281951175001e001803b0002001c01982131411001e001803b0246001c27f800300762534504852701860a02003c0030076000401282ad002a24e2001c00f000e000c000855b0b4a0f1c58386fd0ed609bc0ec8529001226844ff819713d9003e001800702ce000429481d3001e0c6401d82b70caa00742b48a3309a213cc299401d800200aa003c007003a0004001800f0a5e26340b580a51321001e0078965001e00a41d0800306e60004297898d0aea2014096827d033e001a00ec00f0076000c00e83db1c8a080c18c88830a52002c15680211e8a04a200ec01d0006000401a855b03b214a415f82ad11a900d6001801d001e000401a82ad12ca15d40418084806b00044028964803b00ec00180010ab200a458386fd0f4e0622001c003003a161c1018001006e01a401a8d1512aa256433d80210a66265c17381c7029d00de01b8003003a0f6c101800f063200ec0008dd51c8a00d401e82bb03c2010400582ad00423d140e181288083000468a855b0ae2149c2c78951097a02ac4aa403d8006230a01ac003006900de001803b1299000e01b803d0ab6000400a803b00060e8415685710b12011402480410b1e1e9c37e87dd164e049c34f86a102c2032c32a863503e501260008009078e03dc50e40458002005415685210ab615c448488f1078e0164020c00100a60ac201ec0010076000c00a82ad0ab20e842b8800f11a60a8c4b74037807600a41d685590002000c2c48037120215a450e87a70dfa1f74178812700ae1a8201bc0010006) (ReplayFast.packedGroup 5 0x375439b8125002500460048005006e002c000803b00520bbc199801d07b6161c1e2836f041a1da43a08751003e00f404d866d15161904008401f8ed21d040048005006e002c000803b00520bbc199801d07b6161c1e28263002329e46d8400b804e0fc4005400f9db60062005c027004a0064004800f007a001401b800100760dc41e280110016006c310800d013214ac01a40118012003c01e8005006e000401d81a50d76007c18180110052001401b800100760dc41e2801500c602843b4801d0ea22afc2a74011803e009400c82fb072e004200fc6bb0012003c01e8005006e000401d8371002a007c3b48cf50e821d44562801d04060f6c600854f022e1814142802905de0aa200fc015000a00dc000803b001e00f4004837100c600a441386690a4a0032007c025003200241d38005006e000401d8371078a003c2cf83e10d760bb479a80150726018c014801181e21fe2007c005006e000401d87690ed633d40078af50039003e37e8005006e000401d800906e20f14012801903be05e400d862105061be4006865502c22462005c025180a0062001c01f0035000600a800b000600640008043002200740078c050035004601886d2801f07e400780030032000400582fb015e00a41478005006e00241e283b100860c6417681d30082028402b870d0e7604e437c84e10d7600e40668023048609ec15a87cd007a29bc38d871f071e1bb43a28105060e0d041728011044e0c2429187b9116a2e0a011c0570e1a1be40b08b45050e187c2b083b100ae1c343ed86f902c203ac19d86550cc61a8c01686350c661904070400f800a0a9c00e80330016001415380030032000402182fb015e09b4007801b003a00dc00483c500520ec417687210e361dc437e804707c1003e0c083bd1e460cd407581ed01b6039c1c8807d11ad002e000800300320fc4021400380561b0400140019e320004001c02500561aec08d8005006e00241e2802700160c141b6826f00362cac37f876b0ac2003431a85db0ad2000a000c0191e320024011801b005e011400e800f004e000402e8047800a00dc00a81f9074e1be427081610196047c014828f0066041c1c7400180323c64004802f000201160078027000a0f6c2c38dd51c8a2ac4085825300a100be78c800f004e002400a82ef015e00a404a824d14aa015430f82a48047003c6028026803f001401b80ed12c60efc10880470019003e78c800f003604f400e801f000a00dc78c8bdb0011007e0048005006e0db418283a7078a20cc0348ad3000a00dc0178014801f0024002803706da0c1418c83a703f20824011875b003a012c0068533033e)) (q (ReplayFast.packedGroup 3 0x1e0088005006e00241e280010076002c1b7800d000e00640ef811d0005001e0048011001a0f6c101800b023600ac08180170d76001c3b487410042001401b83c500160c64000803b0c8237f41748317051a0e741df8012801b002c1d08005006e0f14000803b007a007c00c802b0d76001c08487690ed61db43c487dd0112047400d80010076002c01586bb0a4a00343368a8b0c82001401b81a506de1eac0b0850503d215dc08184b90976022c25e853901be00d200fc005006e0f140058001007600fc009c11d00350046002803700120f140058319000200ec01482ef0666007400886bb005600640ef811d0036) (ReplayFast.packedGroup 2 0x19ce000c360800080070004015800e80030054004800100060072000c00b0742001401b83c5000200ec1b783050099000e0088005006e00241e2800b000200ec00382f30032000c35d81df0a9e00f401f866d034a014c00d4003800a00dc1e280010076002c1b780490005))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25569 : (runProg 6 (evenMask 217) (s25569,get4 s25569 0) p25569).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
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
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h16 h39 h44 h56 h62 h80 h84 h87 h92 h102 h103 h108 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s25569 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4054,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z5577 u56 56) u87 87) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7294 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2604 113)⟩,⟨⟨(R u65 Z130 65),Z4491,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u84 Z1036 84) u92 92),(R (R Z6110 u16 16) u80 80),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨(R u109 Z1917 109),(R (R Z7457 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u124 Z3034 124)⟩,⟨⟨(R u39 Z309 39),(R (R Z4855 u56 56) u120 120),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R (R Z1251 u87 87) u120 120),Z6398,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,(R u44 Z2191 44),Z3410⟩,⟨⟨Z497,Z5141,Z497,Z497⟩,⟨(R u29 Z1473 29),(R Z6807 u92 92),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u109 Z2412 109),Z3642⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4130,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z748 u16 16),(R (R Z5689 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1789,(R (R Z7399 u16 16) u80 80),Z1789,Z1789⟩,(R u124 Z2668 124)⟩,⟨⟨Z176,(R (R Z4576 u56 56) u120 120),Z176,Z176⟩,⟨Z1098,Z6182,Z1098,Z1098⟩,⟨(R u102 Z1974 102),Z7500,(R u102 Z1974 102),(R u102 Z1974 102)⟩,(R u62 (R Z3182 u61 61) 62)⟩,⟨⟨Z357,Z4930,Z357,Z357⟩,⟨Z1317,Z6462,Z1317,Z1317⟩,(R u44 Z2243 44),Z3465⟩,⟨⟨Z518,(R (R (R Z5231 u56 56) u87 87) u120 120),Z518,Z518⟩,⟨(R u29 Z1501 29),(R (R (R Z6935 u16 16) u80 80) u92 92),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2496 49),Z3741⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4239 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5853 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u44 Z1826 44),(R (R Z7417 u16 16) u80 80),(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z2787⟩,⟨⟨(R u65 Z226 65),Z4744,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1133,Z6262,Z1133,Z1133⟩,⟨(R u39 Z2037 39),(R Z7642 u92 92),(R u39 Z2037 39),(R u39 Z2037 39)⟩,(R u127 (R u124 Z3297 124) 127)⟩,⟨⟨Z389,Z4995,Z389,Z389⟩,⟨Z1362,Z6554,Z1362,Z1362⟩,(R u109 Z2314 109),Z3536⟩,⟨⟨Z550,Z5433,Z550,Z550⟩,⟨(R Z1552 u126 126),(R (R Z7053 u16 16) u80 80),(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R u113 Z2519 113),Z3813⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4406 u56 56) u87 87) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z957 u20 20),Z6038,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1850,(R (R (R Z7435 u16 16) u80 80) u92 92),Z1850,Z1850⟩,(R u124 Z2975 124)⟩,⟨⟨Z281,(R Z4799 u87 87),Z281,Z281⟩,⟨Z1167,(R (R Z6326 u16 16) u80 80),Z1167,Z1167⟩,(R u44 Z2151 44),Z3351⟩,⟨⟨Z459,Z5062,Z459,Z459⟩,⟨Z1406,Z6694,Z1406,Z1406⟩,(R u62 (R u45 Z2339 45) 62),Z3591⟩,⟨⟨Z579,(R (R Z5499 u56 56) u120 120),Z579,Z579⟩,⟨(R Z1627 u16 16),Z7150,(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u113 Z2554 113),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4070,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z671,(R (R Z5604 u56 56) u120 120),Z671,Z671⟩,⟨Z1712,(R (R Z7306 u16 16) u80 80),Z1712,Z1712⟩,(R u113 Z2614 113)⟩,⟨⟨Z148,Z4514,Z148,Z148⟩,⟨(R (R u84 Z1040 84) u92 92),(R Z6126 u92 92),(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨(R u102 Z1961 102),(R (R Z7462 u16 16) u80 80),(R u102 Z1961 102),(R u102 Z1961 102)⟩,(R u127 Z3044 127)⟩,⟨⟨Z321,(R (R Z4885 u56 56) u120 120),Z321,Z321⟩,⟨(R u29 Z1267 29),Z6414,(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R u44 Z2199 44),Z3430⟩,⟨⟨Z501,(R (R Z5153 u56 56) u120 120),Z501,Z501⟩,⟨(R u93 Z1484 93),(R Z6837 u92 92),(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2435,Z3680⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4162,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z771 u80 80),Z5712,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1813 u103 103),(R (R Z7403 u16 16) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u49 Z2682 49)⟩,⟨⟨(R u84 Z181 84),(R (R Z4679 u56 56) u120 120),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1107,Z6198,Z1107,Z1107⟩,⟨(R u39 Z1980 39),Z7538,(R u39 Z1980 39),(R u39 Z1980 39)⟩,(R u127 Z3244 127)⟩,⟨⟨Z365,Z4961,Z365,Z365⟩,⟨Z1327,Z6482,Z1327,Z1327⟩,(R u44 Z2249 44),Z3491⟩,⟨⟨Z528,(R (R Z5254 u56 56) u120 120),Z528,Z528⟩,⟨(R u29 Z1505 29),(R (R Z6943 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2505 49),Z3761⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4322,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z906 u20 20),(R (R Z5970 u16 16) u80 80),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1830,(R (R Z7421 u16 16) u80 80),Z1830,Z1830⟩,(R Z2916 u61 61)⟩,⟨⟨Z244,Z4755,Z244,Z244⟩,⟨Z1143,Z6290,Z1143,Z1143⟩,⟨(R u102 Z2069 102),Z7665,(R u102 Z2069 102),(R u102 Z2069 102)⟩,Z3318⟩,⟨⟨Z402,Z5005,Z402,Z402⟩,⟨Z1369,Z6570,Z1369,Z1369⟩,(R u109 Z2319 109),Z3543⟩,⟨⟨Z557,Z5448,Z557,Z557⟩,⟨(R u29 Z1556 29),(R (R Z7070 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2525 49),Z3843⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4427,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z971 84),Z6054,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1857,(R (R (R Z7442 u16 16) u80 80) u92 92),Z1857,Z1857⟩,(R u124 Z2988 124)⟩,⟨⟨Z285,(R Z4814 u87 87),Z285,Z285⟩,⟨Z1172,(R (R Z6341 u16 16) u80 80),Z1172,Z1172⟩,Z2170,Z3359⟩,⟨⟨Z472,Z5097,Z472,Z472⟩,⟨(R Z1410 u92 92),Z6730,(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u109 (R u102 Z2360 102) 109),Z3614⟩,⟨⟨(R Z586 u16 16),(R Z5526 u87 87),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1631 u16 16),(R (R Z7190 u16 16) u80 80),(R Z1631 u16 16),(R Z1631 u16 16)⟩,(R u113 Z2558 113),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4079,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z718 u80 80),Z5638,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u102 Z1749 102),Z7341,(R u102 Z1749 102),(R u102 Z1749 102)⟩,Z2628⟩,⟨⟨(R Z164 u20 20),Z4534,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u29 Z1056 29),Z6146,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u102 Z1966 102),(R (R Z7474 u16 16) u80 80),(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u124 Z3089 124)⟩,⟨⟨(R Z348 u103 103),Z4908,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1287 93),Z6434,(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2232,Z3454⟩,⟨⟨Z505,(R (R Z5179 u56 56) u120 120),Z505,Z505⟩,⟨(R u93 Z1489 93),Z6862,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R Z2482 u108 108),Z3710⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4198 u87 87),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z776,Z5738,Z776,Z776⟩,⟨Z1818,(R (R Z7408 u16 16) u80 80),Z1818,Z1818⟩,(R u113 Z2720 113)⟩,⟨⟨Z185,(R (R Z4695 u56 56) u120 120),Z185,Z185⟩,⟨Z1114,Z6222,Z1114,Z1114⟩,⟨(R u39 Z1996 39),Z7596,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R Z374 u16 16),(R Z4972 u87 87),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1343,(R Z6498 u92 92),Z1343,Z1343⟩,(R u44 Z2260 44),Z3498⟩,⟨⟨Z541,(R (R Z5273 u56 56) u120 120),Z541,Z541⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6958,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u113 Z2510 113),Z3765⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4350,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z922 84),Z5994,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1834,(R (R Z7425 u16 16) u80 80),Z1834,Z1834⟩,(R u113 Z2934 113)⟩,⟨⟨Z261,Z4761,Z261,Z261⟩,⟨Z1147,(R (R Z6302 u16 16) u80 80),Z1147,Z1147⟩,⟨(R u109 Z2110 109),(R Z7711 u92 92),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3324⟩,⟨⟨(R u1 Z408 1),(R (R Z5017 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1377,Z6594,Z1377,Z1377⟩,(R u109 Z2326 109),Z3572⟩,⟨⟨Z564,Z5459,Z564,Z564⟩,⟨(R u93 Z1580 93),(R (R Z7076 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2529 49),Z3855⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4442,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1019 84),Z6070,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1866 u108 108),(R (R Z7447 u16 16) u80 80),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R Z3023 u60 60)⟩,⟨⟨(R u102 Z289 102),(R (R (R Z4822 u56 56) u87 87) u120 120),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1204,Z6354,Z1204,Z1204⟩,Z2182,Z3373⟩,⟨⟨Z483,Z5117,Z483,Z483⟩,⟨Z1419,(R (R Z6781 u16 16) u80 80),Z1419,Z1419⟩,(R u45 Z2383 45),Z3618⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z5538 u56 56) u87 87) u120 120),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R (R Z1655 u80 80) u92 92),(R (R Z7200 u16 16) u80 80),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,(R u49 Z2578 49),(R Z3996 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4102,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z722,Z5658,Z722,Z722⟩,⟨(R u102 Z1756 102),Z7361,(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R (R Z2652 u20 20) u60 60)⟩,⟨⟨Z172,(R (R Z4540 u56 56) u120 120),Z172,Z172⟩,⟨(R u93 Z1088 93),Z6162,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u102 Z1970 102),(R (R Z7482 u16 16) u80 80),(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z4916,(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨Z1307,(R Z6449 u92 92),Z1307,Z1307⟩,(R Z2237 u108 108),Z3460⟩,⟨⟨Z509,(R (R Z5218 u56 56) u120 120),Z509,Z509⟩,⟨(R u93 Z1494 93),Z6931,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R (R Z2486 u80 80) u108 108),Z3735⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4215,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5775 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1822,(R (R (R Z7412 u16 16) u80 80) u92 92),Z1822,Z1822⟩,(R (R Z2757 u38 38) u56 56)⟩,⟨⟨Z194,(R Z4737 u87 87),Z194,Z194⟩,⟨Z1124,Z6246,Z1124,Z1124⟩,⟨(R u39 Z2002 39),Z7631,(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z382,Z4980,Z382,Z382⟩,⟨(R Z1356 u92 92),Z6534,(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u45 Z2299 45),Z3505⟩,⟨⟨Z545,(R (R Z5303 u56 56) u120 120),Z545,Z545⟩,⟨(R u93 Z1529 93),Z6981,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2515 113),Z3794⟩⟩,⟨⟨⟨Z87,(R Z4378 u87 87),Z87,Z87⟩,⟨Z934,Z6018,Z934,Z934⟩,⟨(R u44 Z1838 44),(R (R Z7431 u16 16) u80 80),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u62 Z2953 62)⟩,⟨⟨(R Z273 u38 38),Z4772,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1154,(R (R Z6310 u16 16) u80 80),Z1154,Z1154⟩,⟨(R u109 Z2122 109),Z7775,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3335⟩,⟨⟨(R u65 Z440 65),(R (R Z5043 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1386,Z6626,Z1386,Z1386⟩,(R u62 (R u45 Z2332 45) 62),Z3581⟩,⟨⟨(R u44 Z569 44),Z5489,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z7081 u16 16) u80 80),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u113 Z2549 113),Z3868⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4451,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1027 84),Z6094,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z7452 u16 16) u80 80),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,(R u127 (R u124 Z3030 124) 127)⟩,⟨⟨(R u102 Z293 102),Z4842,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u84 Z1238 84),Z6378,(R u84 Z1238 84),(R u84 Z1238 84)⟩,(R Z2186 u108 108),Z3393⟩,⟨⟨Z491,Z5127,Z491,Z491⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z6788 u16 16) u80 80),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,(R u45 Z2395 45),Z3633⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5566 u87 87),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7225,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2589 49),Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4055,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z5593,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z7296 u16 16) u80 80) u92 92),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2605 113)⟩,⟨⟨Z139,Z4496,Z139,Z139⟩,⟨(R (R u84 Z1037 84) u92 92),Z6114,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨(R u102 Z1951 102),(R (R Z7458 u16 16) u80 80),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u124 Z3035 124)⟩,⟨⟨(R u39 Z310 39),Z4861,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1254,Z6402,Z1254,Z1254⟩,(R u44 Z2194 44),Z3417⟩,⟨⟨Z498,(R (R Z5144 u56 56) u120 120),Z498,Z498⟩,⟨(R u29 Z1474 29),Z6812,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u127 (R u109 Z2420 109) 127),Z3644⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4138,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z750,(R (R Z5694 u56 56) u120 120),Z750,Z750⟩,⟨Z1799,(R (R (R Z7400 u16 16) u80 80) u92 92),Z1799,Z1799⟩,(R u124 (R u84 Z2669 84) 124)⟩,⟨⟨(R u84 Z177 84),(R (R Z4658 u56 56) u120 120),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1099,Z6186,Z1099,Z1099⟩,⟨(R u102 Z1975 102),Z7509,(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨Z359,(R (R Z4933 u56 56) u120 120),Z359,Z359⟩,⟨Z1321,Z6470,Z1321,Z1321⟩,(R u44 Z2244 44),Z3467⟩,⟨⟨Z519,Z5236,Z519,Z519⟩,⟨(R u29 Z1502 29),(R (R Z6937 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2497 49),Z3756⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4314 u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z883,Z5954,Z883,Z883⟩,⟨(R u44 Z1827 44),(R (R Z7418 u16 16) u80 80),(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u39 Z2803 39)⟩,⟨⟨(R u65 Z227 65),(R (R Z4747 u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1139,Z6270,Z1139,Z1139⟩,⟨(R u39 Z2039 39),Z7651,(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R u127 Z3300 127)⟩,⟨⟨Z392,Z4997,Z392,Z392⟩,⟨Z1363,Z6558,Z1363,Z1363⟩,(R u109 Z2315 109),Z3538⟩,⟨⟨Z551,Z5436,Z551,Z551⟩,⟨Z1553,Z7067,Z1553,Z1553⟩,(R u113 Z2521 113),Z3823⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4407 u56 56) u87 87) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z959 u20 20),(R (R Z6042 u16 16) u80 80),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1851,(R (R (R Z7436 u16 16) u80 80) u92 92),Z1851,Z1851⟩,(R u124 Z2976 124)⟩,⟨⟨(R u102 Z282 102),Z4803,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1169,(R (R Z6330 u16 16) u80 80),Z1169,Z1169⟩,(R u44 Z2152 44),Z3352⟩,⟨⟨Z460,Z5068,Z460,Z460⟩,⟨(R Z1407 u92 92),Z6706,(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u109 Z2356 109),Z3594⟩,⟨⟨(R u44 Z580 44),(R Z5516 u87 87),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1628,(R (R Z7173 u16 16) u80 80),Z1628,Z1628⟩,(R u113 Z2555 113),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4074,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z694 u16 16),Z5610,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1735 u38 38),Z7320,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u113 Z2615 113)⟩,⟨⟨Z159,Z4516,Z159,Z159⟩,⟨(R (R u84 Z1041 84) u92 92),Z6130,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨(R u102 Z1962 102),(R (R Z7463 u16 16) u80 80),(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u124 Z3079 124)⟩,⟨⟨Z328,(R (R Z4890 u56 56) u120 120),Z328,Z328⟩,⟨Z1278,Z6418,Z1278,Z1278⟩,Z2209,Z3434⟩,⟨⟨Z502,Z5173,Z502,Z502⟩,⟨(R u93 Z1485 93),(R Z6838 u92 92),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u44 Z2441 44),Z3684⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4174 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z772 u80 80),(R (R Z5713 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1814 u103 103),(R (R Z7405 u16 16) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u113 Z2708 113)⟩,⟨⟨Z182,(R (R Z4680 u56 56) u120 120),Z182,Z182⟩,⟨Z1108,Z6202,Z1108,Z1108⟩,⟨(R u39 Z1983 39),(R Z7567 u92 92),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u127 Z3254 127)⟩,⟨⟨Z366,(R (R Z4962 u56 56) u120 120),Z366,Z366⟩,⟨Z1330,Z6486,Z1330,Z1330⟩,(R u44 Z2251 44),Z3493⟩,⟨⟨Z531,Z5258,Z531,Z531⟩,⟨(R u29 Z1506 29),(R (R Z6944 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2506 113),Z3762⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4327,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z907 u20 20),Z5974,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1831,(R (R Z7422 u16 16) u80 80),Z1831,Z1831⟩,(R u113 Z2921 113)⟩,⟨⟨Z247,Z4756,Z247,Z247⟩,⟨Z1144,(R (R Z6294 u16 16) u80 80),Z1144,Z1144⟩,⟨(R u102 Z2071 102),Z7686,(R u102 Z2071 102),(R u102 Z2071 102)⟩,Z3319⟩,⟨⟨(R Z404 u80 80),Z5007,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1370,Z6578,Z1370,Z1370⟩,(R u109 Z2321 109),Z3547⟩,⟨⟨Z559,Z5449,Z559,Z559⟩,⟨(R u29 Z1564 29),(R (R (R Z7071 u16 16) u80 80) u92 92),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2526 49),Z3847⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4430,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z988 u87 87),(R Z6058 u92 92),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1860,(R (R (R Z7443 u16 16) u80 80) u92 92),Z1860,Z1860⟩,(R Z2997 u126 126)⟩,⟨⟨(R u102 Z286 102),(R Z4816 u87 87),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1173,(R (R Z6342 u16 16) u80 80),Z1173,Z1173⟩,Z2171,Z3361⟩,⟨⟨Z475,(R (R Z5098 u56 56) u120 120),Z475,Z475⟩,⟨(R Z1411 u92 92),Z6763,(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u109 Z2362 109),Z3615⟩,⟨⟨Z593,(R Z5527 u87 87),Z593,Z593⟩,⟨(R Z1632 u16 16),(R (R (R Z7191 u16 16) u80 80) u92 92),(R Z1632 u16 16),(R Z1632 u16 16)⟩,Z2575,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4094,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z719 u80 80),(R (R Z5639 u56 56) u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u102 Z1751 102),Z7342,(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R (R Z2649 u56 56) u60 60)⟩,⟨⟨(R Z165 u20 20),Z4536,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u29 Z1057 29),Z6150,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u102 Z1967 102),(R (R Z7477 u16 16) u80 80),(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨(R (R Z349 u87 87) u103 103),Z4911,(R (R Z349 u87 87) u103 103),(R (R Z349 u87 87) u103 103)⟩,⟨(R u93 Z1292 93),Z6438,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2233,Z3455⟩,⟨⟨Z506,(R (R Z5183 u56 56) u120 120),Z506,Z506⟩,⟨(R u93 Z1490 93),Z6877,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R (R Z2483 u80 80) u108 108),Z3719⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4202,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5739 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1819,(R (R Z7409 u16 16) u80 80),Z1819,Z1819⟩,(R Z2731 u125 125)⟩,⟨⟨(R u84 Z186 84),(R (R Z4696 u56 56) u120 120),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1116,(R (R Z6234 u16 16) u80 80),Z1116,Z1116⟩,⟨(R u39 Z1998 39),Z7604,(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R Z377 u16 16),(R Z4973 u87 87),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1353,(R Z6502 u92 92),Z1353,Z1353⟩,(R (R u44 Z2266 44) u60 60),Z3500⟩,⟨⟨Z542,(R (R Z5294 u56 56) u120 120),Z542,Z542⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6970,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u113 Z2512 113),Z3767⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4354 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z923 84),Z5998,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u44 Z1835 44),(R (R Z7426 u16 16) u80 80),(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R Z2942 u125 125)⟩,⟨⟨Z268,(R (R Z4764 u56 56) u120 120),Z268,Z268⟩,⟨Z1149,(R (R (R Z6305 u16 16) u80 80) u92 92),Z1149,Z1149⟩,⟨(R u109 Z2115 109),Z7740,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3325⟩,⟨⟨(R u1 Z420 1),Z5037,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1380,Z6606,Z1380,Z1380⟩,(R (R u109 Z2328 109) u125 125),Z3574⟩,⟨⟨Z565,(R (R Z5460 u56 56) u120 120),Z565,Z565⟩,⟨(R u93 Z1582 93),(R (R Z7077 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2530 49),Z3857⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4447,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1021 84),Z6078,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1868 u108 108),(R (R Z7448 u16 16) u80 80),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u127 (R u124 Z3026 124) 127)⟩,⟨⟨Z290,Z4827,Z290,Z290⟩,⟨Z1209,(R Z6358 u92 92),Z1209,Z1209⟩,(R Z2183 u108 108),Z3375⟩,⟨⟨Z486,Z5120,Z486,Z486⟩,⟨Z1425,(R (R Z6783 u16 16) u80 80),Z1425,Z1425⟩,(R u45 (R u39 Z2384 39) 45),Z3619⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R Z5544 u87 87),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R Z1656 u80 80),(R (R Z7201 u16 16) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u49 Z2579 49),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4106 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z745 u16 16),(R (R Z5659 u56 56) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1762,Z7369,Z1762,Z1762⟩,(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,⟨⟨(R u84 Z173 84),Z4564,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z1091 u87 87),Z6166,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u102 Z1971 102),(R (R Z7484 u16 16) u80 80),(R u102 Z1971 102),(R u102 Z1971 102)⟩,(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩,⟨⟨Z353,(R (R Z4917 u56 56) u120 120),Z353,Z353⟩,⟨Z1309,(R Z6450 u92 92),Z1309,Z1309⟩,(R Z2238 u108 108),Z3462⟩,⟨⟨Z510,(R Z5224 u87 87),Z510,Z510⟩,⟨(R u93 Z1496 93),(R (R Z6932 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R (R Z2487 u80 80) u108 108),Z3737⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4226,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5779 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u44 Z1823 44),(R (R Z7413 u16 16) u80 80),(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u102 Z2770 102)⟩,⟨⟨(R u1 Z195 1),Z4738,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1125,(R Z6250 u92 92),Z1125,Z1125⟩,⟨(R u39 Z2003 39),(R Z7638 u92 92),(R u39 Z2003 39),(R u39 Z2003 39)⟩,Z3264⟩,⟨⟨Z383,Z4981,Z383,Z383⟩,⟨(R Z1357 u92 92),Z6538,(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u45 Z2306 45),Z3527⟩,⟨⟨Z546,(R Z5424 u87 87),Z546,Z546⟩,⟨(R u93 Z1531 93),Z7008,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2516 113),Z3797⟩⟩,⟨⟨⟨Z88,(R Z4382 u87 87),Z88,Z88⟩,⟨Z936,Z6026,Z936,Z936⟩,⟨Z1845,(R (R Z7432 u16 16) u80 80),Z1845,Z1845⟩,(R u62 Z2964 62)⟩,⟨⟨Z275,Z4774,Z275,Z275⟩,⟨Z1155,(R (R Z6313 u16 16) u80 80),Z1155,Z1155⟩,⟨Z2133,Z7795,Z2133,Z2133⟩,Z3337⟩,⟨⟨(R u65 Z446 65),(R (R Z5047 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1400,Z6654,Z1400,Z1400⟩,(R u45 Z2333 45),Z3582⟩,⟨⟨Z573,(R (R Z5490 u56 56) u120 120),Z573,Z573⟩,⟨(R u127 (R u93 Z1595 93) 127),Z7091,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u113 Z2550 113),Z3873⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4454 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1028 84),Z6098,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z7453 u16 16) u80 80),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,(R u127 (R u124 Z3031 124) 127)⟩,⟨⟨Z294,(R (R Z4845 u56 56) u120 120),Z294,Z294⟩,⟨(R u84 Z1239 84),Z6382,(R u84 Z1239 84),(R u84 Z1239 84)⟩,Z2187,Z3395⟩,⟨⟨Z492,Z5133,Z492,Z492⟩,⟨(R u29 Z1468 29),(R (R Z6791 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u45 (R u39 Z2397 39) 45),Z3635⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5567 u87 87),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7264,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2591 49),Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4062,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z5594 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7298 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2612 113)⟩,⟨⟨Z141,(R (R Z4498 u56 56) u120 120),Z141,Z141⟩,⟨(R u84 Z1038 84),Z6118,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u102 Z1956 102),(R (R Z7459 u16 16) u80 80),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u127 Z3037 127)⟩,⟨⟨Z317,Z4862,Z317,Z317⟩,⟨(R u29 Z1255 29),(R Z6406 u92 92),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u44 Z2197 44),Z3422⟩,⟨⟨Z499,Z5150,Z499,Z499⟩,⟨(R u29 Z1477 29),Z6817,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u109 Z2421 109),Z3647⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4142,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z767,(R (R Z5698 u56 56) u120 120),Z767,Z767⟩,⟨Z1800,(R (R Z7401 u16 16) u80 80),Z1800,Z1800⟩,(R u124 (R u84 Z2674 84) 124)⟩,⟨⟨Z178,(R (R Z4659 u56 56) u120 120),Z178,Z178⟩,⟨Z1102,(R Z6190 u92 92),Z1102,Z1102⟩,⟨(R u102 Z1976 102),Z7511,(R u102 Z1976 102),(R u102 Z1976 102)⟩,(R u127 Z3242 127)⟩,⟨⟨Z360,Z4953,Z360,Z360⟩,⟨Z1322,Z6474,Z1322,Z1322⟩,(R u44 Z2246 44),Z3488⟩,⟨⟨Z522,(R (R Z5243 u56 56) u120 120),Z522,Z522⟩,⟨(R u29 Z1503 29),(R (R Z6938 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2499 49),Z3758⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4316 u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z904 u20 20),Z5958,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1828,(R (R Z7419 u16 16) u80 80),Z1828,Z1828⟩,(R (R (R Z2836 u87 87) u103 103) u120 120)⟩,⟨⟨(R u65 Z232 65),Z4751,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1140,Z6278,Z1140,Z1140⟩,⟨Z2048,Z7652,Z2048,Z2048⟩,(R u124 Z3309 124)⟩,⟨⟨(R Z400 u80 80),(R (R Z4998 u56 56) u120 120),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1365,Z6562,Z1365,Z1365⟩,(R u109 Z2317 109),Z3540⟩,⟨⟨Z555,Z5438,Z555,Z555⟩,⟨(R u29 Z1554 29),(R (R Z7068 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2523 49),Z3830⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4422,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z960 u20 20),Z6046,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1854,(R (R (R Z7439 u16 16) u80 80) u92 92),Z1854,Z1854⟩,(R u124 Z2986 124)⟩,⟨⟨(R u102 Z283 102),Z4806,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1170,(R (R Z6334 u16 16) u80 80),Z1170,Z1170⟩,Z2156,Z3355⟩,⟨⟨Z465,(R (R Z5069 u56 56) u120 120),Z465,Z465⟩,⟨(R Z1408 u92 92),(R (R Z6716 u16 16) u80 80),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u109 (R u102 Z2357 102) 109),Z3595⟩,⟨⟨(R u44 Z581 44),(R (R (R Z5517 u56 56) u87 87) u120 120),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1629 u16 16),(R (R Z7188 u16 16) u80 80),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u113 Z2556 113),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4075,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z695 u16 16),(R (R Z5613 u56 56) u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1736,(R Z7332 u92 92),Z1736,Z1736⟩,(R u113 Z2616 113)⟩,⟨⟨(R Z162 u20 20),Z4527,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1042,Z6134,Z1042,Z1042⟩,⟨(R u102 Z1963 102),(R (R Z7466 u16 16) u80 80),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u124 Z3080 124)⟩,⟨⟨Z331,(R (R Z4894 u56 56) u120 120),Z331,Z331⟩,⟨(R u93 Z1281 93),Z6426,(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2215,Z3451⟩,⟨⟨Z503,(R (R Z5174 u56 56) u120 120),Z503,Z503⟩,⟨(R u93 Z1486 93),Z6847,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u44 Z2452 44),Z3688⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4175 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z773 u80 80),Z5733,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1815,(R (R Z7406 u16 16) u80 80),Z1815,Z1815⟩,(R u113 Z2713 113)⟩,⟨⟨(R u84 Z183 84),(R (R Z4693 u56 56) u120 120),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1111,Z6210,Z1111,Z1111⟩,⟨(R u39 Z1984 39),Z7576,(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u127 Z3255 127)⟩,⟨⟨Z369,(R Z4967 u87 87),Z369,Z369⟩,⟨Z1341,Z6490,Z1341,Z1341⟩,(R u44 Z2253 44),Z3495⟩,⟨⟨Z536,Z5261,Z536,Z536⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z6945 u16 16) u80 80),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u113 Z2507 113),Z3763⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4330,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z920 84),Z5978,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u44 Z1832 44),(R (R (R Z7423 u16 16) u80 80) u92 92),(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u113 Z2927 113)⟩,⟨⟨Z255,Z4757,Z255,Z255⟩,⟨Z1145,(R (R Z6298 u16 16) u80 80),Z1145,Z1145⟩,⟨(R (R Z2081 u103 103) u120 120),Z7687,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,Z3320⟩,⟨⟨(R Z405 u80 80),(R (R Z5008 u56 56) u120 120),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1374,Z6582,Z1374,Z1374⟩,(R u109 Z2322 109),Z3555⟩,⟨⟨Z560,(R (R Z5450 u56 56) u120 120),Z560,Z560⟩,⟨(R u29 Z1565 29),(R (R Z7072 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2527 49),Z3852⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4432,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1016 84),Z6062,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1863,(R (R Z7444 u16 16) u80 80),Z1863,Z1863⟩,Z2999⟩,⟨⟨Z287,(R Z4819 u87 87),Z287,Z287⟩,⟨Z1201,(R (R Z6345 u16 16) u80 80),Z1201,Z1201⟩,Z2179,Z3366⟩,⟨⟨Z476,(R Z5110 u87 87),Z476,Z476⟩,⟨Z1414,Z6778,Z1414,Z1414⟩,(R u109 (R u102 Z2364 102) 109),Z3616⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R (R Z5528 u56 56) u87 87) u120 120),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R (R Z1653 u80 80) u92 92),(R (R Z7194 u16 16) u80 80),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,(R u49 Z2576 49),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4098,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z720 u80 80),(R (R Z5643 u56 56) u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1753,(R Z7344 u92 92),Z1753,Z1753⟩,(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,⟨⟨(R Z166 u20 20),(R (R Z4538 u56 56) u120 120),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u93 Z1076 93),Z6154,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u102 Z1968 102),(R (R Z7480 u16 16) u80 80),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩,⟨⟨(R (R Z350 u87 87) u103 103),Z4914,(R (R Z350 u87 87) u103 103),(R (R Z350 u87 87) u103 103)⟩,⟨(R u93 Z1293 93),Z6442,(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2235,Z3456⟩,⟨⟨Z507,(R Z5208 u87 87),Z507,Z507⟩,⟨(R u93 Z1491 93),Z6882,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R (R Z2484 u80 80) u108 108),Z3729⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4203,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5743 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u44 Z1820 44),(R (R Z7410 u16 16) u80 80),(R u44 Z1820 44),(R u44 Z1820 44)⟩,Z2734⟩,⟨⟨(R u84 Z187 84),Z4733,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1117,Z6238,Z1117,Z1117⟩,⟨(R u39 Z1999 39),Z7611,(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R Z378 u16 16),(R Z4974 u87 87),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1354 u92 92),(R Z6518 u92 92),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R (R u44 Z2268 44) u60 60),Z3501⟩,⟨⟨Z543,Z5298,Z543,Z543⟩,⟨(R u93 Z1527 93),(R Z6971 u92 92),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2513 113),Z3773⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4356 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z924 84),Z6010,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u44 Z1836 44),(R (R Z7428 u16 16) u80 80),(R u44 Z1836 44),(R u44 Z1836 44)⟩,Z2946⟩,⟨⟨(R Z269 u38 38),Z4769,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1151,(R (R (R Z6306 u16 16) u80 80) u92 92),Z1151,Z1151⟩,⟨(R u109 Z2116 109),Z7747,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3328⟩,⟨⟨Z429,(R (R Z5038 u56 56) u120 120),Z429,Z429⟩,⟨Z1381,Z6610,Z1381,Z1381⟩,Z2329,Z3575⟩,⟨⟨Z567,Z5468,Z567,Z567⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z7079 u16 16) u80 80),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u49 Z2531 49),Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4449,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1022 84),Z6082,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1869 u108 108),(R (R Z7450 u16 16) u80 80),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u124 Z3028 124)⟩,⟨⟨(R u102 Z291 102),Z4831,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1215,Z6362,Z1215,Z1215⟩,(R Z2184 u108 108),Z3378⟩,⟨⟨Z488,Z5122,Z488,Z488⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z6784 u16 16) u80 80),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R u45 Z2386 45),Z3620⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R Z5545 u87 87),(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R (R Z1657 u80 80) u92 92),Z7202,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,(R u49 Z2587 49),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4107 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z746 u16 16),(R (R Z5668 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1765,Z7376,Z1765,Z1765⟩,(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,⟨⟨Z174,Z4567,Z174,Z174⟩,⟨Z1095,Z6170,Z1095,Z1095⟩,⟨(R u102 Z1972 102),(R (R Z7486 u16 16) u80 80),(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R u62 Z3169 62)⟩,⟨⟨Z354,Z4924,Z354,Z354⟩,⟨Z1310,Z6454,Z1310,Z1310⟩,(R Z2239 u108 108),Z3463⟩,⟨⟨Z511,(R Z5229 u87 87),Z511,Z511⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z6933 u16 16) u80 80),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u49 Z2490 49),Z3738⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4231,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5839 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1824,(R (R Z7414 u16 16) u80 80),Z1824,Z1824⟩,(R u102 Z2779 102)⟩,⟨⟨Z218,Z4739,Z218,Z218⟩,⟨Z1128,Z6254,Z1128,Z1128⟩,⟨Z2030,(R Z7640 u92 92),Z2030,Z2030⟩,(R u62 Z3280 62)⟩,⟨⟨Z385,(R (R Z4987 u56 56) u120 120),Z385,Z385⟩,⟨(R Z1359 u92 92),Z6546,(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R (R u45 Z2312 45) u61 61),Z3528⟩,⟨⟨Z547,(R Z5426 u87 87),Z547,Z547⟩,⟨(R u93 Z1532 93),Z7030,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2517 113),Z3799⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4404 u87 87),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z953,Z6030,Z953,Z953⟩,⟨Z1847,(R (R Z7433 u16 16) u80 80),Z1847,Z1847⟩,(R u62 Z2965 62)⟩,⟨⟨Z276,Z4777,Z276,Z276⟩,⟨Z1158,(R (R Z6314 u16 16) u80 80),Z1158,Z1158⟩,⟨Z2136,Z7816,Z2136,Z2136⟩,Z3339⟩,⟨⟨(R u65 Z447 65),Z5060,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1402,Z6658,Z1402,Z1402⟩,(R u62 (R u45 Z2335 45) 62),Z3585⟩,⟨⟨(R u44 Z574 44),Z5494,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1606,Z7136,Z1606,Z1606⟩,(R u113 Z2551 113),Z3874⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4470,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1031 84),Z6102,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u109 (R u102 Z1905 102) 109),(R (R Z7455 u16 16) u80 80),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,(R u127 (R u124 Z3032 124) 127)⟩,⟨⟨Z300,Z4849,Z300,Z300⟩,⟨Z1241,Z6386,Z1241,Z1241⟩,(R Z2188 u108 108),Z3397⟩,⟨⟨Z495,(R (R Z5134 u56 56) u120 120),Z495,Z495⟩,⟨(R u29 Z1469 29),(R (R Z6792 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u109 Z2409 109),Z3639⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R (R Z5568 u56 56) u87 87) u120 120),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7271,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2602 113),(R (R Z4034 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4069,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z5603,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7305 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2613 113)⟩,⟨⟨Z146,(R (R Z4499 u56 56) u120 120),Z146,Z146⟩,⟨(R (R u84 Z1039 84) u92 92),Z6122,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨(R u102 Z1957 102),(R (R Z7460 u16 16) u80 80),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u127 Z3042 127)⟩,⟨⟨(R u39 Z320 39),(R (R Z4864 u56 56) u120 120),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u29 Z1266 29),Z6410,(R u29 Z1266 29),(R u29 Z1266 29)⟩,(R u44 Z2198 44),Z3424⟩,⟨⟨Z500,Z5152,Z500,Z500⟩,⟨(R (R u29 Z1483 29) u61 61),Z6828,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u127 (R u109 Z2424 109) 127),Z3649⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4152,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z768,Z5710,Z768,Z768⟩,⟨(R Z1812 u103 103),(R (R Z7402 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2681⟩,⟨⟨Z180,(R (R Z4678 u56 56) u120 120),Z180,Z180⟩,⟨Z1106,Z6194,Z1106,Z1106⟩,⟨(R u39 Z1978 39),Z7530,(R u39 Z1978 39),(R u39 Z1978 39)⟩,(R u127 Z3243 127)⟩,⟨⟨Z363,Z4954,Z363,Z363⟩,⟨Z1323,Z6478,Z1323,Z1323⟩,(R u44 Z2247 44),Z3489⟩,⟨⟨Z524,Z5251,Z524,Z524⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z6941 u16 16) u80 80),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u49 Z2502 49),Z3759⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4318,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z905 u20 20),Z5962,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u44 Z1829 44),(R (R Z7420 u16 16) u80 80),(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R u49 Z2895 49)⟩,⟨⟨(R u65 Z233 65),(R Z4754 u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1142,Z6286,Z1142,Z1142⟩,⟨(R u102 Z2067 102),Z7659,(R u102 Z2067 102),(R u102 Z2067 102)⟩,Z3317⟩,⟨⟨(R Z401 u80 80),Z5002,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1368,Z6566,Z1368,Z1368⟩,(R u109 Z2318 109),Z3542⟩,⟨⟨Z556,(R (R Z5439 u56 56) u120 120),Z556,Z556⟩,⟨(R u29 Z1555 29),(R (R Z7069 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2524 49),Z3841⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4426,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z970 84),Z6050,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1856,(R (R (R Z7441 u16 16) u80 80) u92 92),Z1856,Z1856⟩,(R u124 Z2987 124)⟩,⟨⟨Z284,(R (R Z4809 u56 56) u120 120),Z284,Z284⟩,⟨Z1171,(R (R Z6338 u16 16) u80 80),Z1171,Z1171⟩,Z2161,Z3357⟩,⟨⟨Z471,Z5095,Z471,Z471⟩,⟨(R Z1409 u92 92),Z6729,(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u109 Z2359 109),Z3613⟩,⟨⟨(R u44 Z585 44),(R Z5525 u87 87),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1630 u16 16),(R (R Z7189 u16 16) u80 80),(R Z1630 u16 16),(R Z1630 u16 16)⟩,(R u113 Z2557 113),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4078,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z714,(R (R Z5634 u56 56) u120 120),Z714,Z714⟩,⟨(R Z1737 u38 38),Z7335,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u113 Z2617 113)⟩,⟨⟨Z163,Z4531,Z163,Z163⟩,⟨(R u29 Z1044 29),Z6138,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u102 Z1965 102),(R (R Z7467 u16 16) u80 80),(R u102 Z1965 102),(R u102 Z1965 102)⟩,(R u124 Z3083 124)⟩,⟨⟨(R Z347 u87 87),(R Z4907 u87 87),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u93 Z1286 93),Z6430,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2230,Z3452⟩,⟨⟨Z504,Z5178,Z504,Z504⟩,⟨(R u93 Z1487 93),Z6855,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R Z2459 u16 16),Z3707⟩⟩,⟨⟨⟨Z35,Z4194,Z35,Z35⟩,⟨(R Z774 u80 80),(R (R Z5734 u56 56) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1817 u103 103),(R (R Z7407 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2719 113)⟩,⟨⟨(R u84 Z184 84),(R (R Z4694 u56 56) u120 120),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1113,Z6218,Z1113,Z1113⟩,⟨(R u39 Z1987 39),Z7577,(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u127 Z3257 127)⟩,⟨⟨Z372,(R Z4969 u87 87),Z372,Z372⟩,⟨Z1342,(R Z6494 u92 92),Z1342,Z1342⟩,(R u44 Z2255 44),Z3496⟩,⟨⟨Z539,(R (R Z5264 u56 56) u120 120),Z539,Z539⟩,⟨(R u29 Z1508 29),Z6956,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2509 113),Z3764⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4332,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z921 84),Z5990,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u44 Z1833 44),(R (R Z7424 u16 16) u80 80),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u113 Z2928 113)⟩,⟨⟨Z259,Z4758,Z259,Z259⟩,⟨Z1146,(R (R Z6301 u16 16) u80 80),Z1146,Z1146⟩,⟨(R u45 Z2096 45),(R Z7696 u92 92),(R u45 Z2096 45),(R u45 Z2096 45)⟩,Z3323⟩,⟨⟨Z406,Z5014,Z406,Z406⟩,⟨Z1375,Z6586,Z1375,Z1375⟩,(R u109 Z2324 109),Z3566⟩,⟨⟨Z562,Z5457,Z562,Z562⟩,⟨(R u29 Z1567 29),(R (R Z7074 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2528 49),Z3854⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4441,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1018 84),Z6066,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1865 u108 108),(R (R Z7445 u16 16) u80 80),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R (R Z3020 u60 60) u63 63)⟩,⟨⟨(R u102 Z288 102),(R Z4820 u87 87),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1203,Z6350,Z1203,Z1203⟩,Z2180,Z3372⟩,⟨⟨Z478,(R (R (R Z5111 u56 56) u87 87) u120 120),Z478,Z478⟩,⟨Z1416,(R (R Z6779 u16 16) u80 80),Z1416,Z1416⟩,Z2382,Z3617⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z5537 u87 87),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R Z1654 u92 92),(R (R Z7199 u16 16) u80 80),(R Z1654 u92 92),(R Z1654 u92 92)⟩,(R u49 Z2577 49),(R Z3994 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4099,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z721 u80 80),Z5656,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u102 Z1755 102),(R Z7351 u92 92),(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R (R Z2651 u20 20) u56 56)⟩,⟨⟨(R Z167 u20 20),(R (R Z4539 u56 56) u120 120),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u93 Z1077 93),Z6158,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u102 Z1969 102),(R (R Z7481 u16 16) u80 80),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩,⟨⟨(R (R Z351 u87 87) u103 103),Z4915,(R (R Z351 u87 87) u103 103),(R (R Z351 u87 87) u103 103)⟩,⟨Z1304,Z6446,Z1304,Z1304⟩,(R Z2236 u108 108),Z3458⟩,⟨⟨Z508,Z5217,Z508,Z508⟩,⟨(R u93 Z1493 93),(R (R Z6902 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R Z2485 u80 80),Z3733⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4211,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5770 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1821,(R (R Z7411 u16 16) u80 80),Z1821,Z1821⟩,(R u62 Z2752 62)⟩,⟨⟨Z189,Z4734,Z189,Z189⟩,⟨Z1119,Z6242,Z1119,Z1119⟩,⟨(R u39 Z2001 39),Z7626,(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z380,(R (R (R Z4975 u56 56) u87 87) u120 120),Z380,Z380⟩,⟨(R Z1355 u92 92),(R Z6526 u92 92),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u45 Z2297 45),Z3503⟩,⟨⟨Z544,(R (R Z5299 u56 56) u120 120),Z544,Z544⟩,⟨(R u93 Z1528 93),Z6979,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2514 113),Z3793⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4370 u87 87),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z927,Z6014,Z927,Z927⟩,⟨Z1837,(R (R Z7429 u16 16) u80 80),Z1837,Z1837⟩,(R u62 Z2952 62)⟩,⟨⟨(R Z270 u38 38),(R Z4770 u87 87),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1153,(R (R Z6309 u16 16) u80 80),Z1153,Z1153⟩,⟨(R u109 Z2121 109),Z7767,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3333⟩,⟨⟨(R u65 Z434 65),Z5042,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1383,Z6614,Z1383,Z1383⟩,(R u45 Z2330 45),Z3577⟩,⟨⟨Z568,(R (R Z5469 u56 56) u120 120),Z568,Z568⟩,⟨(R u93 Z1591 93),(R (R Z7080 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2532 49),Z3866⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4450,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1025 84),Z6086,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1870 u108 108),(R (R Z7451 u16 16) u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u124 Z3029 124)⟩,⟨⟨(R u102 Z292 102),(R (R Z4834 u56 56) u120 120),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R Z1224 u20 20) u56 56),Z6366,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,(R Z2185 u108 108),Z3382⟩,⟨⟨Z489,(R (R Z5123 u56 56) u120 120),Z489,Z489⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z6787 u16 16) u80 80),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,(R u45 (R u39 Z2393 39) 45),Z3632⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z5547 u56 56) u87 87) u120 120),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R (R Z1658 u80 80) u92 92),Z7224,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,(R u49 Z2588 49),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4108 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z747 u16 16),Z5688,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u39 Z1770 39),(R (R Z7398 u16 16) u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u124 (R u84 Z2663 84) 124)⟩,⟨⟨(R u84 Z175 84),(R (R Z4575 u56 56) u120 120),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1096,(R (R Z6174 u16 16) u80 80),Z1096,Z1096⟩,⟨(R u102 Z1973 102),(R (R Z7487 u16 16) u80 80),(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R u62 (R Z3181 u61 61) 62)⟩,⟨⟨Z356,Z4926,Z356,Z356⟩,⟨Z1311,Z6458,Z1311,Z1311⟩,(R Z2240 u108 108),Z3464⟩,⟨⟨Z512,(R Z5230 u87 87),Z512,Z512⟩,⟨Z1500,(R (R Z6934 u16 16) u80 80),Z1500,Z1500⟩,(R u49 Z2494 49),Z3739⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4238 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5843 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1825,(R (R Z7415 u16 16) u80 80),Z1825,Z1825⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨(R u65 Z221 65),Z4741,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1132,Z6258,Z1132,Z1132⟩,⟨(R u39 Z2035 39),(R Z7641 u92 92),(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u127 (R u124 Z3296 124) 127)⟩,⟨⟨Z386,Z4992,Z386,Z386⟩,⟨Z1360,Z6550,Z1360,Z1360⟩,(R u109 Z2313 109),Z3531⟩,⟨⟨Z548,(R (R (R Z5427 u56 56) u87 87) u120 120),Z548,Z548⟩,⟨(R u93 Z1534 93),Z7035,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2518 113),Z3800⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4405 u56 56) u87 87) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z954,Z6034,Z954,Z954⟩,⟨Z1848,(R (R (R Z7434 u16 16) u80 80) u92 92),Z1848,Z1848⟩,(R Z2970 u60 60)⟩,⟨⟨(R u102 Z277 102),(R (R Z4780 u56 56) u120 120),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1160,(R (R Z6318 u16 16) u80 80),Z1160,Z1160⟩,(R u44 Z2150 44),Z3341⟩,⟨⟨Z455,Z5061,Z455,Z455⟩,⟨Z1403,Z6666,Z1403,Z1403⟩,(R u45 Z2336 45),Z3589⟩,⟨⟨(R u44 Z575 44),(R (R Z5495 u56 56) u120 120),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1624,Z7137,Z1624,Z1624⟩,(R u113 Z2553 113),Z3875⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4486,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1034 84),Z6106,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u109 (R u102 Z1906 102) 109),(R (R Z7456 u16 16) u80 80),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,(R u124 Z3033 124)⟩,⟨⟨Z308,Z4852,Z308,Z308⟩,⟨(R u84 Z1244 84),Z6390,(R u84 Z1244 84),(R u84 Z1244 84)⟩,Z2189,Z3408⟩,⟨⟨Z496,Z5138,Z496,Z496⟩,⟨(R u29 Z1470 29),Z6805,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u127 (R u109 Z2411 109) 127),Z3641⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R (R Z5573 u56 56) u87 87) u120 120),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7291,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2603 113),Z4050⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25569 ok25569)
