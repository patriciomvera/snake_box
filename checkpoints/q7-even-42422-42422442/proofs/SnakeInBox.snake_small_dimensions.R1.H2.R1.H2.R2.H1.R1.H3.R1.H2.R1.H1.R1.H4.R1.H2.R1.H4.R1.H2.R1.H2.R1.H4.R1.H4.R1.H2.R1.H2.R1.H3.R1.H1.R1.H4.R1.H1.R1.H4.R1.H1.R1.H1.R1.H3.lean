import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s34486 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178857) (lf 1062968272603676742) (lf 57349)) (node (lf 1400875) (lf 9371909846634584522782) (lf 1400875) (lf 1400875)) (node (lf 972888033719779464) (lf 118757658820620) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13429720636300764741676) (lf 140751984984072) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 13490004101) (lf 13087604776) (lf 13490004101) (lf 13490004101)) (node (lf 64324987297813) (lf 9371846803936382615596) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443449493) (lf 1130531059885998102) (lf 16443449493) (lf 16443449493)) (node (lf 140204444672243) (lf 8781388847497343172622) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1946329107) (lf 15033172035) (lf 1946329107) (lf 1946329107)) (node (lf 516147) (lf 139650057355316) (lf 516147) (lf 516147)) (node (lf 2056395) (lf 138005085356148) (lf 2056395) (lf 2056395)) (node (lf 140204310388927) (lf 7305793441184017317910) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1302685) (lf 963856087936253980) (lf 1302685) (lf 1302685)) (node (lf 17248559289) (lf 136353133035596) (lf 17248559289) (lf 17248559289)) (node (lf 7047258181) (lf 1130538761970434152) (lf 7047258181) (lf 7047258181)) (node (lf 3457327) (lf 14497022000) (lf 3457327) (lf 3457327)))) (node (node (node (lf 873778601320824964) (lf 3309941) (lf 140753326932048) (lf 873778601320824964)) (node (lf 95119232770189) (lf 100066832859176) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947084) (lf 137998239137806) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13503516619794991923246) (lf 738667307924226060) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 42334217805837) (lf 878301994975412276) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702322458773) (lf 7896017207143898185774) (lf 134702322458773) (lf 134702322458773)) (node (lf 12617996332616565440534) (lf 90170356006948) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 9372063017957968363734) (lf 1044913185855504398) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 2080563207) (lf 6715371533333206204444) (lf 2080563207) (lf 2080563207)) (node (lf 2056371) (lf 9150548930943806783542) (lf 2056371) (lf 2056371)) (node (lf 8523620447) (lf 1130534361507938372) (lf 8523620447) (lf 8523620447)) (node (lf 3162371) (lf 882795691481890852) (lf 3162371) (lf 3162371))) (node (node (lf 88255274414894044227608610) (lf 9371702681051725103134) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 13758963909) (lf 698134917183275016) (lf 13758963909) (lf 13758963909)) (node (lf 16443547813) (lf 972854494452875272) (lf 16443547813) (lf 16443547813)) (node (lf 3375425) (lf 130856380121136) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000375941) (lf 711654507528044572) (lf 10000375941) (lf 10000375941)) (node (lf 11142328850567662002218) (lf 1116985074618318888) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 61028197556239) (lf 1130537656418992142) (lf 61028197556239) (lf 61028197556239)) (node (lf 17181819112) (lf 140749837533196) (lf 17181819112) (lf 17181819112))) (node (node (lf 112711552835717) (lf 13087719478) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819308727) (lf 9371864819434403758126) (lf 12819308727) (lf 12819308727)) (node (lf 9076770979996205891734) (lf 12349300784) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141303956299993) (lf 118759605043220) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 963870386419851398) (lf 7527055294175667142684) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12684992669) (lf 112163071557696) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401457348688) (lf 1130534361642156102) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3211529) (lf 140749837729828) (lf 3211529) (lf 3211529))) (node (node (lf 1026915284316102788) (lf 8264952079822667284510) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 127008023060679) (lf 137997836746760) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781959) (lf 738665111048454152) (lf 16577781959) (lf 16577781959)) (node (lf 3342663) (lf 129754720993360) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122439) (lf 878307491057238046) (lf 1122439) (lf 1122439)) (node (lf 1369129474381430828) (lf 7527082324569524437036) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 12470512451469747699730) (lf 1130533258775068692) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 136905641320629) (lf 140751985016844) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11745353871) (lf 13422362691) (lf 11745353871) (lf 11745353871)) (node (lf 136902151184567) (lf 9150449850652492824628) (lf 136902151184567) (lf 136902151184567)) (node (lf 761931) (lf 135250333057072) (lf 761931) (lf 761931)) (node (lf 9445854497302812360888) (lf 9076861015148939018260) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10478164998020038606868) (lf 864776895597117468) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12819292335) (lf 1144024264971239496) (lf 12819292335) (lf 12819292335)) (node (lf 876579) (lf 135250333057104) (lf 876579) (lf 876579)) (node (lf 3490077) (lf 118758262308900) (lf 3490077) (lf 3490077))) (node (node (lf 1384489) (lf 105563719991326) (lf 1384489) (lf 1384489)) (node (lf 57729259970569) (lf 698139315498287116) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241481) (lf 1153029265873731592) (lf 15638241481) (lf 15638241481)) (node (lf 3490135) (lf 1062957271447371844) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 548871) (lf 3342697) (lf 9076861042636729712710) (lf 548871)) (node (lf 15772000427) (lf 6420241649148895789096) (lf 15772000427) (lf 15772000427)) (node (lf 5302231115) (lf 1130533258238197772) (lf 5302231115) (lf 5302231115)) (node (lf 15906676941) (lf 9076861008551869251592) (lf 15906676941) (lf 15906676941))) (node (node (lf 1138699) (lf 918841537910636588) (lf 1138699) (lf 1138699)) (node (lf 101716973740197) (lf 112161729380396) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269854691524) (lf 1130538756467507222) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 140204444672215) (lf 891790796242944014) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 29139004465157) (lf 17046683715) (lf 29139004465157) (lf 29139004465157)) (node (lf 94905178124558540946620442) (lf 7896107283534492270646) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321741) (lf 17181925560) (lf 6510321741) (lf 6510321741)) (node (lf 9445881521099197104318) (lf 891795194960723990) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1843357) (lf 8265105201110486532124) (lf 1843357) (lf 1843357)) (node (lf 614467) (lf 15033172046) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 1099008061853302892) (lf 7315693605) (lf 7315693605)) (node (lf 3277107) (lf 891820483057057840) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2483101701) (lf 3424633) (lf 140753059381352) (lf 2483101701)) (node (lf 130304812884133) (lf 7896107275837910876200) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960629957) (lf 1130511268139532302) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040911023) (lf 738667310071709708) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537246859) (lf 1116999922052169780) (lf 10537246859) (lf 10537246859)) (node (lf 9002839869819446395028) (lf 7527091332868290822190) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881943) (lf 1044925283906158628) (lf 122610110881943) (lf 122610110881943)) (node (lf 9372063017957162926262) (lf 9076861011850404134926) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 47832447049751) (lf 6715389547731715719196) (lf 47832447049751) (lf 47832447049751)) (node (lf 9224227824150015983770) (lf 123157516910646) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6376054815) (lf 1130538759554515012) (lf 6376054815) (lf 6376054815)) (node (lf 3227907) (lf 1044925280483147812) (lf 3227907) (lf 3227907))) (node (node (lf 99517413531813) (lf 7895981169550786134046) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490495621) (lf 698139315229851656) (lf 13490495621) (lf 13490495621)) (node (lf 7449944167) (lf 972858892499451912) (lf 7449944167) (lf 7449944167)) (node (lf 3506497) (lf 107764488208452) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221666949) (lf 878301993364799516) (lf 13221666949) (lf 13221666949)) (node (lf 16040452267) (lf 117659019165736) (lf 16040452267) (lf 16040452267)) (node (lf 100949364644900102929465358) (lf 738675560972320788) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7986896979) (lf 8707745985290935238668) (lf 7986896979) (lf 7986896979))) (node (node (lf 25840603750411) (lf 963877535526600768) (lf 25840603750411) (lf 25840603750411)) (node (lf 16577405111) (lf 117659421818926) (lf 16577405111) (lf 16577405111)) (node (lf 14564384969) (lf 108862053597232) (lf 14564384969) (lf 14564384969)) (node (lf 136905775325369) (lf 8560172037099036901396) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 18790662164) (lf 95667980976156) (lf 18790662164) (lf 18790662164)) (node (lf 4362592303) (lf 1144019866924728384) (lf 4362592303) (lf 4362592303)) (node (lf 193520556802128) (lf 140750777180230) (lf 193520556802128) (lf 193520556802128)) (node (lf 3178765) (lf 8560172045895129923620) (lf 3178765) (lf 3178765))) (node (node (lf 11745435783) (lf 7527091324072197799966) (lf 11745435783) (lf 11745435783)) (node (lf 1035937878814244998) (lf 1130531058946473992) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66527500738601) (lf 74772159791112) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391821) (lf 17181638840) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13355835527) (lf 107212987547678) (lf 13355835527) (lf 13355835527)) (node (lf 3691421747) (lf 7084369473998944649260) (lf 3691421747) (lf 3691421747)) (node (lf 16309215443) (lf 738675561106538518) (lf 16309215443) (lf 16309215443)) (node (lf 16712114357) (lf 6051207674188580175886) (lf 16712114357) (lf 16712114357))) (node (node (lf 9597722761) (lf 963882483530252364) (lf 9597722761) (lf 9597722761)) (node (lf 136901614280873) (lf 8265042163909842763828) (lf 136901614280873) (lf 136901614280873)) (node (lf 1827037) (lf 138001864130628) (lf 1827037) (lf 1827037)) (node (lf 9445854496202495295672) (lf 7305649325995941199894) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14832345229) (lf 105563585773596) (lf 14832345229) (lf 14832345229)) (node (lf 17114325167) (lf 9150593976835685220424) (lf 17114325167) (lf 17114325167)) (node (lf 1990885) (lf 127557845606504) (lf 1990885) (lf 1990885)) (node (lf 3473695) (lf 1098968476817162276) (lf 3473695) (lf 3473695))) (node (node (lf 57727649128457) (lf 9371846796239801221150) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754491495030974873608) (lf 738675560435449868) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15638012073) (lf 9002902895471056437256) (lf 15638012073) (lf 15638012073)) (node (lf 3490139) (lf 1062968272469459012) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3309933) (lf 129756868477008) (lf 1204357)) (node (lf 1053937981860438154) (lf 774711500119310376) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1053954476615417994) (lf 1107970729880502284) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1957999) (lf 666609713886167052) (lf 1957999) (lf 1957999))) (node (node (lf 13624254603) (lf 11543273516) (lf 13624254603) (lf 13624254603)) (node (lf 103916265447589) (lf 117659287601196) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098999269451923604) (lf 90170355744804) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 136905775308983) (lf 140749837549582) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 99516339626117) (lf 7084261378811794538524) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548443) (lf 918834384776822838) (lf 1548443) (lf 1548443)) (node (lf 15101305037) (lf 138001863278660) (lf 15101305037) (lf 15101305037)) (node (lf 141304358969537) (lf 1062931982679932950) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 303139) (lf 123155772080156) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 123159664394326) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 140753327317100) (lf 15906709733) (lf 15906709733)) (node (lf 3424565) (lf 118760543928368) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630618117) (lf 3219847) (lf 140753998905462) (lf 4630618117)) (node (lf 1062944631225090188) (lf 9371846801737359360040) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 990904631520952460) (lf 137998239399950) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1144045712696983726) (lf 9076536751577721241612) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10537246853) (lf 878307492667850806) (lf 10537246853) (lf 10537246853)) (node (lf 1396149973036711958) (lf 9371765740242601426990) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 118211661586583) (lf 1071946881670430756) (lf 118211661586583) (lf 118211661586583)) (node (lf 206716307161204) (lf 7305649324896429572116) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 100615985488007) (lf 774704903049543708) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362575901) (lf 7527172407557188288576) (lf 4362575901) (lf 4362575901)) (node (lf 15101321431) (lf 138001997496390) (lf 15101321431) (lf 15101321431)) (node (lf 3326211) (lf 1107975676205858852) (lf 3326211) (lf 3326211))) (node (node (lf 125906229469349) (lf 7895990176750040891422) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412634141899923931268) (lf 85221278351368) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986798663) (lf 828744803935240200) (lf 7986798663) (lf 7986798663)) (node (lf 3195205) (lf 140750643200068) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1006706695) (lf 107212853329948) (lf 1006706695) (lf 1006706695)) (node (lf 16040452239) (lf 136350717116456) (lf 16040452239) (lf 16040452239)) (node (lf 53331750412361) (lf 1130511268542185492) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577880275) (lf 8707754992490189996044) (lf 16577880275) (lf 16577880275))) (node (node (lf 9961448981879698046982) (lf 918844280247222307) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 135801968418967) (lf 7084369478396991160372) (lf 135801968418967) (lf 135801968418967)) (node (lf 136903762043081) (lf 14496784432) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905641238745) (lf 118757188567060) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 253979) (lf 7084369465202851627036) (lf 253979) (lf 253979)) (node (lf 4228309023) (lf 123158187999296) (lf 4228309023) (lf 4228309023)) (node (lf 17248821469) (lf 127553751547984) (lf 17248821469) (lf 17248821469)) (node (lf 3211535) (lf 9076680879959936892964) (lf 3211535) (lf 3211535))) (node (node (lf 12282355847) (lf 9150404802561591132190) (lf 12282355847) (lf 12282355847)) (node (lf 44535120453701) (lf 1130534357481406472) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282128667113555558440) (lf 118759604944904) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3211601) (lf 140753461772398) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1122313) (lf 878301994170105896) (lf 1122313) (lf 1122313)) (node (lf 12148170899) (lf 9371765739143089799212) (lf 12148170899) (lf 12148170899)) (node (lf 16443449555) (lf 882790749182656534) (lf 16443449555) (lf 16443449555)) (node (lf 69827109511283) (lf 738668407435853838) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 9530605704) (lf 117660831105102) (lf 9530605704) (lf 9530605704)) (node (lf 1116994424628740264) (lf 9371864822732938641460) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1810587) (lf 14497022107) (lf 1810587) (lf 1810587)) (node (lf 2056435) (lf 101165136478230) (lf 2056435) (lf 2056435))) (node (node (lf 10551960965571011592206) (lf 8265042150715703230492) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1441187619047702576) (lf 139651399532616) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892547) (lf 17181925592) (lf 1892547) (lf 1892547)) (node (lf 3195173) (lf 1062968270321975332) (lf 3195173) (lf 3195173))) (node (node (lf 12416524425) (lf 9371864810638310735902) (lf 12416524425) (lf 12416524425)) (node (lf 128107668906183) (lf 101165472776204) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040960235) (lf 1044909887320621064) (lf 16040960235) (lf 16040960235)) (node (lf 3440993) (lf 1153056757691367492) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597575) (lf 3309935) (lf 1099005860212703312) (lf 1597575)) (node (lf 59926672416805) (lf 7379517376979811090472) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162573) (lf 1130485979371716622) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826438291503) (lf 972858892767887372) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1155085) (lf 918841538044854318) (lf 1155085) (lf 1155085)) (node (lf 134702591025317) (lf 139649520484396) (lf 134702591025317) (lf 134702591025317)) (node (lf 47834326425623) (lf 882795697320525860) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204310323415) (lf 891790796914212878) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 810733704834072708) (lf 7895918118056491204636) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564827) (lf 963870381587415094) (lf 1564827) (lf 1564827)) (node (lf 14832738461) (lf 1130531062973005892) (lf 14832738461) (lf 14832738461)) (node (lf 17249018081) (lf 9076861016248450646038) (lf 17249018081) (lf 17249018081))) (node (node (lf 29140078370853) (lf 7379454321087469649950) (lf 29140078370853) (lf 29140078370853)) (node (lf 11953832472922519257092) (lf 136354475212896) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16443613413) (lf 1108016360619688046) (lf 16443613413) (lf 16443613413)) (node (lf 3506487) (lf 127550328799280) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9463472261) (lf 3408255) (lf 1153056760375722092) (lf 9463472261)) (node (lf 1433647) (lf 112161460944936) (lf 1433647) (lf 1433647)) (node (lf 1062970472097415308) (lf 1062934733740933134) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 17248919785) (lf 118756651433996) (lf 17248919785) (lf 17248919785))) (node (node (lf 13758603405) (lf 963870381587324982) (lf 13758603405) (lf 13758603405)) (node (lf 1396180759832092694) (lf 9371810776238875213870) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 135804116066455) (lf 1107975678689460260) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775554793) (lf 891794094777827348) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 819742003734659206) (lf 94568469331996) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559221) (lf 9371846814931498893376) (lf 12953559221) (lf 12953559221)) (node (lf 17114587295) (lf 1130531063107223622) (lf 17114587295) (lf 17114587295)) (node (lf 3514795) (lf 101166076264484) (lf 3514795) (lf 3514795))) (node (node (lf 125905692565637) (lf 7084360459103108497438) (lf 125905692565637) (lf 125905692565637)) (node (lf 98530627489893313900199942) (lf 1130511267736879112) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908967) (lf 8559964864919107715080) (lf 1908967) (lf 1908967)) (node (lf 3162439) (lf 1071965575314260038) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4764852231) (lf 13087506460) (lf 4764852231) (lf 4764852231)) (node (lf 35737416622125) (lf 7527055302971760164908) (lf 35737416622125) (lf 35737416622125)) (node (lf 1513262256791076940) (lf 137998642053140) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 66528306044981) (lf 1062926485121794060) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 10671480971) (lf 109964249645128) (lf 10671480971) (lf 10671480971)) (node (lf 106115288719541) (lf 9371765743541136310324) (lf 106115288719541) (lf 106115288719541)) (node (lf 136904298930377) (lf 129752774836272) (lf 136904298930377) (lf 136904298930377)) (node (lf 141303956185273) (lf 1044953870738718740) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1269899) (lf 8264961085922410414108) (lf 1269899) (lf 1269899)) (node (lf 8523341855) (lf 9150503904843137646664) (lf 8523341855) (lf 8523341855)) (node (lf 876645) (lf 130852286480464) (lf 876645) (lf 876645)) (node (lf 3424537) (lf 8560181053094384680996) (lf 3424537) (lf 3424537))) (node (node (lf 126456052433064) (lf 7527136360068471586846) (lf 126456052433064) (lf 126456052433064)) (node (lf 44535120453641) (lf 140747891343368) (lf 44535120453641) (lf 44535120453641)) (node (lf 16712016103) (lf 7305793433487435923464) (lf 16712016103) (lf 16712016103)) (node (lf 3342675) (lf 8560181070686570725444) (lf 3342675) (lf 3342675)))) (node (node (node (lf 9740205152082650513412) (lf 92364211552291) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16308920467) (lf 9371810775139363586092) (lf 16308920467) (lf 16308920467)) (node (lf 16443482329) (lf 85222218137622) (lf 16443482329) (lf 16443482329)) (node (lf 66528440148023) (lf 738668409583337486) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12013723795) (lf 1597518) (lf 12013723795) (lf 12013723795)) (node (lf 499763) (lf 117659824472116) (lf 499763) (lf 499763)) (node (lf 1826971) (lf 129754721378412) (lf 1826971) (lf 1826971)) (node (lf 14093884496544902398014) (lf 891813891356016662) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10671546511) (lf 7896125283639350624284) (lf 10671546511) (lf 10671546511)) (node (lf 175926223011888) (lf 1144026463994495052) (lf 175926223011888) (lf 175926223011888)) (node (lf 1089999768121016514) (lf 1130534363923857512) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3326245) (lf 1153049058962374692) (lf 3326245) (lf 3326245))) (node (node (lf 128105521160357) (lf 1144001175227056158) (lf 128105521160357) (lf 128105521160357)) (node (lf 119310502109321) (lf 891797947766325260) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943787) (lf 140746615816200) (lf 16040943787) (lf 16040943787)) (node (lf 3539297) (lf 1098987168514834502) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 90117) (lf 3211625) (lf 140751985492038) (lf 90117)) (node (lf 3154485291) (lf 123155906297886) (lf 3154485291) (lf 3154485291)) (node (lf 1044945627757707400) (lf 1044920335097200652) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726093) (lf 9003056017858387312648) (lf 15906726093) (lf 15906726093))) (node (node (lf 110512261111941) (lf 878300894926897196) (lf 110512261111941) (lf 110512261111941)) (node (lf 11363464594523139899412) (lf 918828887218683948) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 16443482309) (lf 1062934734277804054) (lf 16443482309) (lf 16443482309)) (node (lf 136905775538391) (lf 9002749776382260445198) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 29139004465171) (lf 15033983072) (lf 29139004465171) (lf 29139004465171)) (node (lf 516123) (lf 7527136373262611120182) (lf 516123) (lf 516123)) (node (lf 1663131) (lf 135252279517302) (lf 1663131) (lf 1663131)) (node (lf 9445881521099734106334) (lf 882787995705966614) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1581215) (lf 1008892084881047580) (lf 1581215) (lf 1581215)) (node (lf 1153027620231151800) (lf 139651667968076) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258149) (lf 140754334580840) (lf 7047258149) (lf 7047258149)) (node (lf 3211569) (lf 127555697705008) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1089541) (lf 3162487) (lf 140753863868496) (lf 1089541)) (node (lf 130303739125925) (lf 105564391079976) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871749) (lf 101165472792590) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114718443) (lf 828752500785184780) (lf 17114718443) (lf 17114718443))) (node (node (lf 9887652997285959254020) (lf 900827139937992756) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 6936804533563976614036) (lf 98967723868206) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12618104422856248672278) (lf 137999715794980) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9372063017957968363702) (lf 140747018469390) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 3691241495) (lf 7527028272577902870556) (lf 3691241495) (lf 3691241495)) (node (lf 1400987) (lf 117659958689846) (lf 1400987) (lf 1400987)) (node (lf 6510338079) (lf 1098986071620747332) (lf 6510338079) (lf 6510338079)) (node (lf 3187075) (lf 891802890870849572) (lf 3187075) (lf 3187075))) (node (node (lf 88255274378863047984037892) (lf 6641602572536254922782) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840344261) (lf 1130480481410842632) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369543845) (lf 7305550239107557474312) (lf 15369543845) (lf 15369543845)) (node (lf 3408193) (lf 140753058463792) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074117765) (lf 878294296783290396) (lf 11074117765) (lf 11074117765)) (node (lf 91277957943850287122169870) (lf 11274928168) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 61028197523471) (lf 1107970730014720014) (lf 61028197523471) (lf 61028197523471)) (node (lf 17181802728) (lf 7305793435686459179020) (lf 17181802728) (lf 17181802728))) (node (node (lf 112711552966797) (lf 900827140743299136) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015777091735) (lf 963865983540903982) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061472918) (lf 16845832240) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956299961) (lf 140749837598740) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 7896026205551422750854) (lf 783712102304301084) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 864795044384964764) (lf 9371864829330008408128) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 193520556818524) (lf 1098987171132375110) (lf 193520556818524) (lf 193520556818524)) (node (lf 3227913) (lf 7305793448880598712356) (lf 3227913) (lf 3227913))) (node (node (lf 1026919682362613892) (lf 98966650126366) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 118210990497927) (lf 118757658787848) (lf 118210990497927) (lf 118210990497927)) (node (lf 2023655) (lf 8560027915313891016712) (lf 2023655) (lf 2023655)) (node (lf 3375433) (lf 130854232637520) (lf 3375433) (lf 3375433)))) (node (node (node (lf 13355786375) (lf 900827138461597726) (lf 13355786375) (lf 13355786375)) (node (lf 1369129474381430824) (lf 810742496161595436) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1761491) (lf 1071941933398343700) (lf 1761491) (lf 1761491)) (node (lf 16443662517) (lf 1153049057351761932) (lf 16443662517) (lf 16443662517))) (node (node (lf 96217938911371) (lf 13423370312) (lf 96217938911371) (lf 96217938911371)) (node (lf 136901614297257) (lf 105565196386356) (lf 136901614297257) (lf 136901614297257)) (node (lf 1007709) (lf 17181138992) (lf 1007709) (lf 1007709)) (node (lf 9445854497302812229816) (lf 738672805482364950) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10478164998020038606860) (lf 7896071240443822080028) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819292319) (lf 8265105225299742343240) (lf 12819292319) (lf 12819292319)) (node (lf 106994141370981130044981282) (lf 138005219033168) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359007) (lf 1044925280483409956) (lf 3359007) (lf 3359007))) (node (node (lf 26940786647049) (lf 9371810767442782191646) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729796874249) (lf 1130484879725854732) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241449) (lf 891787498379329544) (lf 15638241449) (lf 15638241449)) (node (lf 3539287) (lf 1107993268392165444) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178861) (lf 1153051260267364422) (lf 77978150488493595035746308)) (node (lf 11745452171) (lf 6641602578033813061672) (lf 11745452171) (lf 11745452171)) (node (lf 15772262603) (lf 1071941932861472780) (lf 15772262603) (lf 15772262603)) (node (lf 15906676909) (lf 1153051256106614792) (lf 15906676909) (lf 15906676909))) (node (node (lf 1006739467) (lf 107213927071788) (lf 1006739467) (lf 1006739467)) (node (lf 101716973740181) (lf 9371864818334892130348) (lf 101716973740181) (lf 101716973740181)) (node (lf 990910679371776148) (lf 140747891458070) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 140204444672183) (lf 891813890819145742) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 99516339626131) (lf 17047249022) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564861) (lf 8265042165009354391606) (lf 1564861) (lf 1564861)) (node (lf 6510321693) (lf 891820488761327684) (lf 6510321693) (lf 6510321693)) (node (lf 9408965512754617893054) (lf 8560181045397803286550) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15101075613) (lf 9150548916650155622428) (lf 15101075613) (lf 15101075613)) (node (lf 680003) (lf 16643981390) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 1130537662727225452) (lf 7852564549) (lf 7852564549)) (node (lf 3309875) (lf 107757508788272) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 1071986468182671468) (lf 4630585349)) (node (lf 130303739076749) (lf 8265042157312772997160) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793800333) (lf 891797947900542990) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718383) (lf 972867688861040652) (lf 17114718383) (lf 17114718383))) (node (node (lf 11610988683) (lf 12080144436) (lf 11610988683) (lf 11610988683)) (node (lf 9002857884217955877012) (lf 819750794927980590) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415303) (lf 1130531060825522212) (lf 135804250415303) (lf 135804250415303)) (node (lf 9372058511608756486326) (lf 738671705970737172) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 100615985488019) (lf 7084324429206577840156) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548349) (lf 9371954895824997842998) (lf 1548349) (lf 1548349)) (node (lf 8523604047) (lf 140750642962500) (lf 8523604047) (lf 8523604047)) (node (lf 3260675) (lf 1062939679261065252) (lf 3260675) (lf 3260675))) (node (node (lf 95119098552453) (lf 94568603549726) (lf 95119098552453) (lf 95119098552453)) (node (lf 15369609413) (lf 698140414741495816) (lf 15369609413) (lf 15369609413)) (node (lf 7986815079) (lf 8559955857719852957704) (lf 7986815079) (lf 7986815079)) (node (lf 3522881) (lf 118760410644548) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221798021) (lf 878307490923020316) (lf 13221798021) (lf 13221798021)) (node (lf 131403384971407) (lf 9150593959243499175976) (lf 131403384971407) (lf 131403384971407)) (node (lf 100949364644899552838074382) (lf 85222083657748) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577896691) (lf 1153029266142167052) (lf 16577896691) (lf 16577896691))) (node (node (lf 43432789794827) (lf 12885450816) (lf 43432789794827) (lf 43432789794827)) (node (lf 135802102669463) (lf 9371909855430677545006) (lf 135802102669463) (lf 135802102669463)) (node (lf 16711885015) (lf 138001997414448) (lf 16711885015) (lf 16711885015)) (node (lf 141303956283625) (lf 891794095449096212) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 18790662152) (lf 9371729701549977747484) (lf 18790662152) (lf 18790662152)) (node (lf 4362592287) (lf 9150548936441364922432) (lf 4362592287) (lf 4362592287)) (node (lf 15101321433) (lf 140754334302278) (lf 15101321433) (lf 15101321433)) (node (lf 3195149) (lf 8707745998485074772004) (lf 3195149) (lf 3195149))) (node (node (lf 15503581353) (lf 819741998834958366) (lf 15503581353) (lf 15503581353)) (node (lf 8486466154191170060422) (lf 1062934733338279944) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500509225) (lf 140746615554056) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359055) (lf 1062977067757174888) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1237127) (lf 10603749406) (lf 1237127) (lf 1237127)) (node (lf 7717953587) (lf 819749695416352812) (lf 7717953587) (lf 7717953587)) (node (lf 14430134419) (lf 85222217875478) (lf 14430134419) (lf 14430134419)) (node (lf 16443547829) (lf 7231799294908138962958) (lf 16443547829) (lf 16443547829))) (node (node (lf 1171597) (lf 13690830915) (lf 1171597) (lf 1171597)) (node (lf 136902151184553) (lf 109963242962996) (lf 136902151184553) (lf 136902151184553)) (node (lf 1810643) (lf 108864000450630) (lf 1810643) (lf 1810643)) (node (lf 2056315) (lf 738672807629848598) (lf 2056315) (lf 2056315))) (node (node (lf 14832607389) (lf 9371810766343270563868) (lf 14832607389) (lf 14832607389)) (node (lf 17114325151) (lf 123158724870216) (lf 17114325151) (lf 17114325151)) (node (lf 1876163) (lf 138004280311912) (lf 1876163) (lf 1876163)) (node (lf 3490079) (lf 1107975676206120996) (lf 3490079) (lf 3490079))) (node (node (lf 12416524453) (lf 918821190637289502) (lf 12416524453) (lf 12416524453)) (node (lf 119310502125765) (lf 1130493675819008012) (lf 119310502125765) (lf 119310502125765)) (node (lf 136904835670185) (lf 9076689871766028861448) (lf 136904835670185) (lf 136904835670185)) (node (lf 3318163) (lf 140751985475652) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3162479) (lf 130856380121168) (lf 1597573)) (node (lf 1417261) (lf 7379481348182792060968) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 1130538755796418572) (lf 1679437) (lf 1679437)) (node (lf 69826438324303) (lf 828743704692031500) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 11476787339) (lf 13087637548) (lf 11476787339) (lf 11476787339)) (node (lf 103916265447573) (lf 9371909854331165917228) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098999269854576788) (lf 137999715532836) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 140204310421719) (lf 7305793436785970806798) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10537312389) (lf 7379409283991684235292) (lf 10537312389) (lf 10537312389)) (node (lf 2056381) (lf 7896125297933001785398) (lf 2056381) (lf 2056381)) (node (lf 15101304989) (lf 118760410406980) (lf 15101304989) (lf 15101304989)) (node (lf 17249067233) (lf 140747555340310) (lf 17249067233) (lf 17249067233))) (node (node (lf 352291) (lf 9371954881531346681884) (lf 352291) (lf 352291)) (node (lf 1728707) (lf 9371954913417183887446) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 140754334613612) (lf 16443580645) (lf 16443580645)) (node (lf 3359031) (lf 1062958370958917680) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483200005) (lf 3416479) (lf 9076861061328427384936) (lf 2483200005)) (node (lf 1062952877763674252) (lf 7896125290236420390952) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062962225558880396) (lf 118757658837006) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040960233) (lf 101164465389580) (lf 16040960233) (lf 16040960233))) (node (node (lf 11610988677) (lf 900827140072210486) (lf 11610988677) (lf 11610988677)) (node (lf 1396180759832092722) (lf 7527136368864564609070) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 135804653068487) (lf 1130534359360454692) (lf 135804653068487) (lf 135804653068487)) (node (lf 206716307161192) (lf 738671708118220820) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 118208171532423) (lf 7895981168451274506268) (lf 118208171532423) (lf 118208171532423)) (node (lf 4094074925) (lf 900825483825446976) (lf 4094074925) (lf 4094074925)) (node (lf 17114603743) (lf 118760544624710) (lf 17114603743) (lf 17114603743)) (node (lf 3350935) (lf 140748494602276) (lf 3350935) (lf 3350935))) (node (node (lf 125905424130181) (lf 9150368773764572102686) (lf 125905424130181) (lf 125905424130181)) (node (lf 1630279) (lf 101165472743432) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 7231799291609604079624) (lf 16040927463) (lf 16040927463)) (node (lf 3227973) (lf 108863999836230) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1543577607) (lf 963877533110681628) (lf 1543577607) (lf 1543577607)) (node (lf 131404458745999) (lf 139649252048936) (lf 131404458745999) (lf 131404458745999)) (node (lf 53331750395977) (lf 891797948303196180) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880243) (lf 1153030365653811212) (lf 16577880243) (lf 16577880243))) (node (node (lf 9961593105863866925062) (lf 918844288233209928) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16577454263) (lf 7527091336166825705524) (lf 16577454263) (lf 16577454263)) (node (lf 15101272265) (lf 16846094384) (lf 15101272265) (lf 15101272265)) (node (lf 136905641238713) (lf 1044916484390387732) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1286299) (lf 7379517370382741323804) (lf 1286299) (lf 1286299)) (node (lf 8523341879) (lf 136352327729216) (lf 8523341879) (lf 8523341879)) (node (lf 17248821465) (lf 138004279394384) (lf 17248821465) (lf 17248821465)) (node (lf 3244303) (lf 1153029267752779812) (lf 3244303) (lf 3244303))) (node (node (lf 15503646895) (lf 100066161770526) (lf 15503646895) (lf 15503646895)) (node (lf 57729259987013) (lf 1130537656016338952) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751456828358694338600) (lf 1044936277747367944) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3244369) (lf 140753998643318) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2751537159) (lf 900812289282998307) (lf 2751537159) (lf 2751537159)) (node (lf 16308936883) (lf 7896071249239915102252) (lf 16308936883) (lf 16308936883)) (node (lf 14564352149) (lf 1130511268676403222) (lf 14564352149) (lf 14564352149)) (node (lf 69827109511271) (lf 828752500919402510) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 1204243) (lf 136352529055822) (lf 1204243) (lf 1204243)) (node (lf 1116998273120780456) (lf 963869282075787316) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1827027) (lf 16846094520) (lf 1827027) (lf 1827027)) (node (lf 2056427) (lf 882787994900496406) (lf 2056427) (lf 2056427))) (node (node (lf 10551960982613777399830) (lf 109961632350236) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 175926223028284) (lf 963882476215320652) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990891) (lf 1062977065811017832) (lf 1990891) (lf 1990891)) (node (lf 3227941) (lf 1071975469576732708) (lf 3227941) (lf 3227941))) (node (node (lf 15637881001) (lf 963857187447881758) (lf 15637881001) (lf 15637881001)) (node (lf 119310502125705) (lf 138001058463756) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726091) (lf 1062924286098538504) (lf 15906726091) (lf 15906726091)) (node (lf 3473761) (lf 118760544010310) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204363) (lf 3342703) (lf 1108013059601662032) (lf 1204363)) (node (lf 59926672416781) (lf 7527091329569755938856) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928551661581) (lf 738675560569667598) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826438094895) (lf 6051207673089068548108) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 24740957888523) (lf 963865983540813870) (lf 24740957888523) (lf 24740957888523)) (node (lf 134702591025301) (lf 6715425586424339398702) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426781003799) (lf 1130511269615927332) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204310323383) (lf 8560181040999756775438) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1237015) (lf 9150296715071022415900) (lf 1237015) (lf 1237015)) (node (lf 2056383) (lf 12214452278) (lf 2056383) (lf 2056383)) (node (lf 1826911) (lf 1062957274601717828) (lf 1826911) (lf 1826911)) (node (lf 17249018049) (lf 1153051257046138902) (lf 17249018049) (lf 17249018049))) (node (node (lf 29140078338053) (lf 7527028273677414498334) (lf 29140078338053) (lf 29140078338053)) (node (lf 97926681079912863791333380) (lf 9372063005305799114848) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 1130538762373087342) (lf 15906676933) (lf 15906676933)) (node (lf 3359035) (lf 129749620490288) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000343173) (lf 3441023) (lf 1153056760509939822) (lf 10000343173)) (node (lf 61026184060943) (lf 9371864816135868874792) (lf 61026184060943) (lf 61026184060943)) (node (lf 61028331806791) (lf 1130533258372415502) (lf 61028331806791) (lf 61028331806791)) (node (lf 140753462198504) (lf 882806691430170636) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 13758734477) (lf 1116999922186387510) (lf 13758734477) (lf 13758734477)) (node (lf 12416639155) (lf 900815588220796974) (lf 12416639155) (lf 12416639155)) (node (lf 9076798002144061571270) (lf 1130538757407031332) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775554777) (lf 1062930883168043028) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 963857191810515078) (lf 9371720694350722990108) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953559213) (lf 918839882334961728) (lf 12953559213) (lf 12953559213)) (node (lf 1144037465621446814) (lf 1062958374113345606) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3547567) (lf 118759605174308) (lf 3547567) (lf 3547567))) (node (node (lf 125906229436549) (lf 7527082316872943042590) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217785703672605851654) (lf 891797947497889800) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577847527) (lf 1153003977105915912) (lf 16577847527) (lf 16577847527)) (node (lf 3211591) (lf 140750777417798) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4764917767) (lf 1144021518205829148) (lf 4764917767) (lf 4764917767)) (node (lf 35737416622121) (lf 95669054717996) (lf 35737416622121) (lf 35737416622121)) (node (lf 1513262256791076936) (lf 118757658886164) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 13724918087124272316468) (lf 140746884251660) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 11745222795) (lf 963880277192015907) (lf 11745222795) (lf 11745222795)) (node (lf 101717107974313) (lf 7527136372163099492404) (lf 101717107974313) (lf 101717107974313)) (node (lf 1117015867454570696) (lf 138004547862576) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 141303956054201) (lf 1062968269248233492) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1286173) (lf 100066027552796) (lf 1286173) (lf 1286173)) (node (lf 12953575607) (lf 112163608428616) (lf 12953575607) (lf 12953575607)) (node (lf 827427) (lf 138004682096720) (lf 827427) (lf 827427)) (node (lf 3375389) (lf 8707755005684329529380) (lf 3375389) (lf 3375389))) (node (node (lf 126455515512966) (lf 864777995108745246) (lf 126455515512966) (lf 126455515512966)) (node (lf 57729259986953) (lf 140754333794312) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257865) (lf 882780299124572168) (lf 15638257865) (lf 15638257865)) (node (lf 3359063) (lf 1153030369411907652) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11342520455) (lf 107213658636328) (lf 11342520455) (lf 11342520455)) (node (lf 1089971177462849682) (lf 7527172396562072010796) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14832836757) (lf 137998776270870) (lf 14832836757) (lf 14832836757)) (node (lf 69826975260759) (lf 972867688995258382) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 14161207443) (lf 139651063988302) (lf 14161207443) (lf 14161207443)) (node (lf 499755) (lf 9371909858729212428340) (lf 499755) (lf 499755)) (node (lf 1728715) (lf 138004548485228) (lf 1728715) (lf 1728715)) (node (lf 14093884496544365527102) (lf 101165136740374) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12819095703) (lf 9150503880653881835548) (lf 12819095703) (lf 12819095703)) (node (lf 12953559225) (lf 117661435084876) (lf 12953559225) (lf 12953559225)) (node (lf 1876069) (lf 1099005862830047336) (lf 1876069) (lf 1876069)) (node (lf 3391789) (lf 9076861023945032040484) (lf 3391789) (lf 3391789))) (node (node (lf 128104447385737) (lf 8265105202209998159902) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595131529) (lf 1130512367516958732) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224444023324234301610) (lf 1044953869933412360) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162467) (lf 1107994367903793222) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 286725) (lf 3228009) (lf 9003056051943247773766) (lf 286725)) (node (lf 11745468587) (lf 136350046027806) (lf 11745468587) (lf 11745468587)) (node (lf 1044953874296258696) (lf 1130531059214909452) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15906726061) (lf 9076842994153359736840) (lf 15906726061) (lf 15906726061))) (node (node (lf 13490266249) (lf 878307491996762156) (lf 13490266249) (lf 13490266249)) (node (lf 11363716799950764785684) (lf 7896125292435443646508) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 14832672917) (lf 1071941933532561430) (lf 14832672917) (lf 14832672917)) (node (lf 136905775538359) (lf 9076536752677232869390) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1946329093) (lf 16643981379) (lf 1946329093) (lf 1946329093)) (node (lf 1007679) (lf 7896071254737473241142) (lf 1007679) (lf 1007679)) (node (lf 9224371956932425629850) (lf 138005219573878) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445881521099734106302) (lf 8560172038198548529174) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1843359) (lf 10469621788) (lf 1843359) (lf 1843359)) (node (lf 565315) (lf 14362001486) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 1071986464089030764) (lf 7852630117) (lf 7852630117)) (node (lf 3244337) (lf 129754720993328) (lf 3244337) (lf 3244337)))) (node (node (node (lf 872488965) (lf 3252619) (lf 140753998102608) (lf 872488965)) (node (lf 130303739125901) (lf 7527172394363048755240) (lf 130303739125901) (lf 130303739125901)) (node (lf 112713566560397) (lf 138001058480142) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943791) (lf 7231862344203410636812) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887797121270128132100) (lf 918841538447507508) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9002857885867424759972) (lf 9371756733043346669614) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104422856248573974) (lf 118758262923300) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9372063017957968232630) (lf 140751985033230) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 5838725143) (lf 8264898035527627112476) (lf 5838725143) (lf 5838725143)) (node (lf 2056363) (lf 9371909859828724056118) (lf 2056363) (lf 2056363)) (node (lf 6376054863) (lf 1130537660042870852) (lf 6376054863) (lf 6376054863)) (node (lf 3195139) (lf 90165322580004) (lf 3195139) (lf 3195139))) (node (node (lf 88255274414891845003001860) (lf 7084324430306089467934) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 112713432342661) (lf 698136016694919176) (lf 112713432342661) (lf 112713432342661)) (node (lf 9003074085041038983332) (lf 7305577260705321746440) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3440961) (lf 1108015258624950320) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221601413) (lf 878296495806578716) (lf 13221601413) (lf 13221601413)) (node (lf 11142328850567594852366) (lf 1144006672785195048) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100949364644900102929465414) (lf 1130538755930636302) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1990771) (lf 972885281047347212) (lf 1990771) (lf 1990771))) (node (node (lf 7527046286980775231620) (lf 918841539252813888) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135802505339063) (lf 11677581358) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798001593970114710) (lf 107762541953072) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775456473) (lf 7305793440084505690132) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1543675913) (lf 7895990175650529263644) (lf 1543675913) (lf 1543675913)) (node (lf 1564735) (lf 963875879145553984) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348688) (lf 1130537660177088582) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3293449) (lf 882795692287361060) (lf 3293449) (lf 3293449))) (node (node (lf 1026919682631049348) (lf 9371756724247253647390) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1035945575462789314) (lf 138003205914632) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892551) (lf 1153011673687425032) (lf 1892551) (lf 1892551)) (node (lf 3457353) (lf 17181376592) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10134610055) (lf 918841536971112478) (lf 10134610055) (lf 10134610055)) (node (lf 1369129474381414440) (lf 98967589650476) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1990867) (lf 1130534358286712852) (lf 1990867) (lf 1990867)) (node (lf 16712114405) (lf 9076861010750892507148) (lf 16712114405) (lf 16712114405))) (node (node (lf 96217938911367) (lf 1144024269602144328) (lf 96217938911367) (lf 96217938911367)) (node (lf 106115288703145) (lf 9371810779537410097204) (lf 106115288703145) (lf 106115288703145)) (node (lf 761883) (lf 17181925424) (lf 761883) (lf 761883)) (node (lf 9187586568371679461560) (lf 828752501456273430) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10537312397) (lf 8265006121918684200988) (lf 10537312397) (lf 10537312397)) (node (lf 17114325175) (lf 117661166649416) (lf 17114325175) (lf 17114325175)) (node (lf 1892581) (lf 17181139024) (lf 1892581) (lf 1892581)) (node (lf 3408159) (lf 1062939679261327396) (lf 3408159) (lf 3408159))) (node (node (lf 57727649128485) (lf 8265042151815214858270) (lf 57727649128485) (lf 57727649128485)) (node (lf 12101532530700077023300) (lf 698140415009931276) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16712016073) (lf 972886380290555912) (lf 16712016073) (lf 16712016073)) (node (lf 3359067) (lf 140750642348100) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1106053) (lf 3195245) (lf 1153056757825585222) (lf 1106053)) (node (lf 15772016811) (lf 7379472340983537303592) (lf 15772016811) (lf 15772016811)) (node (lf 13758980235) (lf 1130534357749841932) (lf 13758980235) (lf 13758980235)) (node (lf 15906480301) (lf 6051171644292049518604) (lf 15906480301) (lf 15906480301))) (node (node (lf 9597722763) (lf 963864884029186092) (lf 9597722763) (lf 9597722763)) (node (lf 99517816152213) (lf 963864884029276204) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269854691476) (lf 140747555692566) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 136905775440087) (lf 101164599869454) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 10537312403) (lf 6346391615862070296604) (lf 10537312403) (lf 10537312403)) (node (lf 1548467) (lf 109963377180726) (lf 1548467) (lf 1548467)) (node (lf 6241755165) (lf 1130512371275055172) (lf 6241755165) (lf 6241755165)) (node (lf 17249067257) (lf 1153030366324899862) (lf 17249067257) (lf 17249067257))) (node (node (lf 1843393) (lf 117658213859356) (lf 1843393) (lf 1843393)) (node (lf 1614019) (lf 17046683726) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 1108015261108060268) (lf 7852564517) (lf 7852564517)) (node (lf 3375413) (lf 1044942872669356080) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1409392645) (lf 3539321) (lf 1108015265201700972) (lf 1409392645)) (node (lf 846771849111306380) (lf 9150485872852442087464) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130305886822541) (lf 1130512367651176462) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203773485231) (lf 8560027917512914272268) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13758472331) (lf 13087703092) (lf 13758472331) (lf 13758472331)) (node (lf 9002857885867424645268) (lf 7896026214343152943150) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441649815) (lf 1062939682415673380) (lf 119311441649815) (lf 119311441649815)) (node (lf 2039929) (lf 828752501322055700) (lf 2039929) (lf 2039929))) (node (node (lf 118208171532435) (lf 7379472334386467536924) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362575925) (lf 136351656640566) (lf 4362575925) (lf 4362575925)) (node (lf 6375989279) (lf 140754334285892) (lf 6375989279) (lf 6375989279)) (node (lf 3293443) (lf 1071946878650023972) (lf 3293443) (lf 3293443))) (node (node (lf 125905692598437) (lf 9371720695450234617886) (lf 125905692598437) (lf 125905692598437)) (node (lf 13758931077) (lf 738675560167014408) (lf 13758931077) (lf 13758931077)) (node (lf 7047274567) (lf 6051207670890045292552) (lf 7047274567) (lf 7047274567)) (node (lf 3547567) (lf 1044942878038360132) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7231862348606289805445) (lf 900827138327379996) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12819226767) (lf 123156577386536) (lf 12819226767) (lf 12819226767)) (node (lf 44535523156041) (lf 138001058529300) (lf 44535523156041) (lf 44535523156041)) (node (lf 16443662547) (lf 972886380558991372) (lf 16443662547) (lf 16443662547))) (node (node (lf 43432789794823) (lf 13087801408) (lf 43432789794823) (lf 43432789794823)) (node (lf 12282388631) (lf 123156980039726) (lf 12282388631) (lf 12282388631)) (node (lf 123709622509769) (lf 10402529328) (lf 123709622509769) (lf 123709622509769)) (node (lf 141303956283609) (lf 8560181044298291658772) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 18790645768) (lf 8264952078723155656732) (lf 18790645768) (lf 18790645768)) (node (lf 8523358271) (lf 117660629778496) (lf 8523358271) (lf 8523358271)) (node (lf 17248821471) (lf 14496784464) (lf 17248821471) (lf 17248821471)) (node (lf 3244301) (lf 8781532974780047196196) (lf 3244301) (lf 3244301))) (node (node (lf 12282306695) (lf 7896026205547059920926) (lf 12282306695) (lf 12282306695)) (node (lf 1035945575395639430) (lf 1130533257969762312) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282196222757368004680) (lf 891813890416492552) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3457359) (lf 140753059119208) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13355901063) (lf 13087522846) (lf 13355901063) (lf 13355901063)) (node (lf 92487031301390908245950482) (lf 7896026213243641315372) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16309182611) (lf 137998776008726) (lf 16309182611) (lf 16309182611)) (node (lf 1117027414004498612) (lf 675618014800035854) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1171593) (lf 13691805772) (lf 1171593) (lf 1171593)) (node (lf 864792845495992488) (lf 918833285265195060) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1810635) (lf 138001998348358) (lf 1810635) (lf 1810635)) (node (lf 1040507) (lf 8560027923010472411158) (lf 1040507) (lf 1040507))) (node (node (lf 8117414155484147122316) (lf 7527172387765978988572) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1581121) (lf 9371954905720602493000) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 129756868862060) (lf 1925351) (lf 1925351)) (node (lf 3522847) (lf 140748494864420) (lf 3522847) (lf 3522847))) (node (node (lf 11342749833) (lf 9150503881753393463326) (lf 11342749833) (lf 11342749833)) (node (lf 128106595147973) (lf 85221546786828) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150634525732254580904) (lf 1153030365385375752) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3375457) (lf 1153049061109858372) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138823) (lf 3244399) (lf 134154915053648) (lf 1138823)) (node (lf 24741897609229) (lf 7379508369780556333096) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162629) (lf 140754333827084) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826438324271) (lf 7231790286609372577804) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 13624270987) (lf 878300895061114926) (lf 13624270987) (lf 13624270987)) (node (lf 134702859493557) (lf 123156845821996) (lf 134702859493557) (lf 134702859493557)) (node (lf 1761367) (lf 101166076878884) (lf 1761367) (lf 1761367)) (node (lf 140204310421687) (lf 8560172033800502018062) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12147990677) (lf 7526983236581629083676) (lf 12147990677) (lf 12147990677)) (node (lf 1564851) (lf 112162400469046) (lf 1564851) (lf 1564851)) (node (lf 1810637) (lf 138003206406212) (lf 1810637) (lf 1810637)) (node (lf 17249067201) (lf 140751985098774) (lf 17249067201) (lf 17249067201))) (node (node (lf 417827) (lf 136349911810076) (lf 417827) (lf 417827)) (node (lf 1613893) (lf 136353804124246) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 1099009161364930670) (lf 15638241477) (lf 15638241477)) (node (lf 3408183) (lf 140750776483888) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630683653) (lf 3359103) (lf 9076870070726705397868) (lf 4630683653)) (node (lf 8707709974640019669132) (lf 8265060171711282511912) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970472097464460) (lf 1044920335231418382) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17248936173) (lf 891789696731316236) (lf 17248936173) (lf 17248936173))) (node (node (lf 13758472325) (lf 918841538581725238) (lf 13758472325) (lf 13758472325)) (node (lf 11437512784544503578646) (lf 7896071250339426730030) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122609976533143) (lf 1098968479434702884) (lf 122609976533143) (lf 122609976533143)) (node (lf 206716307144808) (lf 101165002260500) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 118209782210711) (lf 8264916049926136627228) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074909) (lf 8265042170506912530496) (lf 4094074909) (lf 4094074909)) (node (lf 17114587351) (lf 138003206422598) (lf 17114587351) (lf 17114587351)) (node (lf 3449251) (lf 882806693040783396) (lf 3449251) (lf 3449251))) (node (node (lf 99517413499013) (lf 95668115193886) (lf 99517413499013) (lf 99517413499013)) (node (lf 47834058006599) (lf 138001058430984) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577798375) (lf 7305586267904576503816) (lf 16577798375) (lf 16577798375)) (node (lf 3293509) (lf 118760544862278) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4764803079) (lf 10469269532) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176664260750) (lf 6641611587432091074604) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12396644407632502292552) (lf 1130512368053829652) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 9224480056519836713138) (lf 118756651696140) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9961593105864873598986) (lf 109956397858851) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16577388695) (lf 7896026217641687826484) (lf 16577388695) (lf 16577388695)) (node (lf 16711950553) (lf 127553751547952) (lf 16711950553) (lf 16711950553)) (node (lf 136905641107641) (lf 1062930883168305172) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1302683) (lf 7527091322972686172188) (lf 1302683) (lf 1302683)) (node (lf 4228243487) (lf 139650862661696) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564942040) (lf 129752774836304) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326223) (lf 891802891542118436) (lf 3326223) (lf 3326223))) (node (node (lf 15503581319) (lf 9371765731446508404766) (lf 15503581319) (lf 15503581319)) (node (lf 40136939708425) (lf 1107970729612066824) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196222757367775272) (lf 1062950676256882696) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3342673) (lf 891820483728162884) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4899020807) (lf 900827139132686376) (lf 4899020807) (lf 4899020807)) (node (lf 12282388627) (lf 9150449846254446313516) (lf 12282388627) (lf 12282388627)) (node (lf 16443400389) (lf 891797948437413910) (lf 16443400389) (lf 16443400389)) (node (lf 69827109511255) (lf 7231862345302922264590) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1543675923) (lf 639011) (lf 1543675923) (lf 1543675923)) (node (lf 1116998273120764072) (lf 12080234548) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1827019) (lf 127555698122856) (lf 1827019) (lf 1827019)) (node (lf 2089087) (lf 140747555078166) (lf 2089087) (lf 2089087))) (node (node (lf 10551960982613777399822) (lf 9371846795140289593372) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1441187619047702576) (lf 1117004865827618892) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925315) (lf 1130533264412213352) (lf 1925315) (lf 1925315)) (node (lf 3260709) (lf 8781695104366632828964) (lf 3260709) (lf 3260709))) (node (node (lf 15637749897) (lf 1116979577060179998) (lf 15637749897) (lf 15637749897)) (node (lf 128106595147913) (lf 882790748511567884) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726059) (lf 1098953083654373384) (lf 15906726059) (lf 15906726059)) (node (lf 3490145) (lf 1044943972181082182) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597579) (lf 3482023) (lf 140753058463824) (lf 1597579)) (node (lf 59926403915789) (lf 819747496393097256) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947140) (lf 1130493675953225742) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13503584176538450182222) (lf 675616913140924428) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 42333143932939) (lf 11677491246) (lf 42333143932939) (lf 42333143932939)) (node (lf 103915996881045) (lf 7527082325669036064814) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426780905495) (lf 891802896575283236) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310192311) (lf 1153030365788028942) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 2080563219) (lf 86871887822876) (lf 2080563219) (lf 2080563219)) (node (lf 1466539) (lf 1144014369366589494) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 1130533261996294212) (lf 6510338135) (lf 6510338135)) (node (lf 17248821441) (lf 1153052356557783062) (lf 17248821441) (lf 17248821441))) (node (node (lf 55528894341157) (lf 756691604051656734) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953940559313576148996) (lf 139653010145376) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906676901) (lf 140754334629998) (lf 15906676901) (lf 15906676901)) (node (lf 3391803) (lf 17180524592) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074084997) (lf 3506559) (lf 11074084997) (lf 11074084997)) (node (lf 61026049810447) (lf 963862685006020648) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535523106831) (lf 1071941932995690510) (lf 44535523106831) (lf 44535523106831)) (node (lf 15973843176) (lf 101164465651724) (lf 15973843176) (lf 15973843176))) (node (node (lf 95118293049477) (lf 12214255651) (lf 95118293049477) (lf 95118293049477)) (node (lf 101717107957911) (lf 109962840309806) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191327264458147414166) (lf 140748495478820) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775554745) (lf 891813891221798932) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 963870386419851410) (lf 6715398554930970476572) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12685058221) (lf 7896125303430559924288) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 1130533262130511942) (lf 1843297) (lf 1843297)) (node (lf 3383707) (lf 1044936279626416164) (lf 3383707) (lf 3383707))) (node (node (lf 810742502202318980) (lf 810734799580200990) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 98531217821732469624815622) (lf 1130512367248523272) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 738665108900970504) (lf 16040911047) (lf 16040911047)) (node (lf 3227975) (lf 14497022032) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9597689991) (lf 774706001822973982) (lf 9597689991) (lf 9597689991)) (node (lf 35737416605737) (lf 6715425585324827770924) (lf 35737416605737) (lf 35737416605737)) (node (lf 1513262256791060552) (lf 1044920335634071572) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1675403390463279156) (lf 1044953870201847820) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 10671480967) (lf 963880284506996808) (lf 10671480967) (lf 10671480967)) (node (lf 136901614297269) (lf 7896071253637961613364) (lf 136901614297269) (lf 136901614297269)) (node (lf 778333) (lf 138004682096688) (lf 778333) (lf 778333)) (node (lf 136904835801273) (lf 140751985082388) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10478020865789331144716) (lf 9371765730346996776988) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953575599) (lf 9371864833728054919240) (lf 12953575599) (lf 12953575599)) (node (lf 876647) (lf 134150821412944) (lf 876647) (lf 876647)) (node (lf 3391773) (lf 8781541981979301953572) (lf 3391773) (lf 3391773))) (node (node (lf 126456052383878) (lf 7896071241543333707806) (lf 126456052383878) (lf 126456052383878)) (node (lf 57729796874309) (lf 698136016963354636) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257833) (lf 972885280778911752) (lf 15638257833) (lf 15638257833)) (node (lf 3408215) (lf 118760409792580) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13490004103) (lf 963862685005930536) (lf 13490004103) (lf 13490004103)) (node (lf 1482805) (lf 900814488709169196) (lf 1482805) (lf 1482805)) (node (lf 16443449541) (lf 138003206029334) (lf 16443449541) (lf 16443449541)) (node (lf 69826975031351) (lf 8560027918612425900046) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7748434236364146507923) (lf 14362001475) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 499739) (lf 123157382692916) (lf 499739) (lf 499739)) (node (lf 2056403) (lf 130854233006190) (lf 2056403) (lf 2056403)) (node (lf 115457101795695841518534718) (lf 118759605059606) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14966579351) (lf 112160655638556) (lf 14966579351) (lf 14966579351)) (node (lf 141300197728441) (lf 9371909871923351961676) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315726437) (lf 1130537662458789992) (lf 7315726437) (lf 7315726437)) (node (lf 3457325) (lf 1153052357497307172) (lf 3457325) (lf 3457325))) (node (node (lf 128105521160329) (lf 9150548917749667250206) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107668906121) (lf 85221547048972) (lf 128107668906121) (lf 128107668906121)) (node (lf 1941613) (lf 1062968268442927112) (lf 1941613) (lf 1941613)) (node (lf 3195235) (lf 140750776565830) (lf 3195235) (lf 3195235)))))) (node (node (node (node (node (lf 90119) (lf 3309929) (lf 1153049061244076102) (lf 90119)) (node (lf 11611234443) (lf 139648580960286) (lf 11611234443) (lf 11611234443)) (node (lf 1044953874296242312) (lf 1062934733606715404) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 130307900154029) (lf 1153049057083326472) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 900812293645844612) (lf 918828887084204067) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11363716799950764670996) (lf 9150503889449974857772) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 16443285653) (lf 1130534358420930582) (lf 16443285653) (lf 16443285653)) (node (lf 140204444672231) (lf 1153011674090078222) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 3557007381) (lf 16644595832) (lf 3557007381) (lf 3557007381)) (node (lf 417835) (lf 105565330604086) (lf 417835) (lf 417835)) (node (lf 1810525) (lf 17181376667) (lf 1810525) (lf 1810525)) (node (lf 9445881521099733975230) (lf 1153029266813255702) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1581213) (lf 1144000075715428380) (lf 1581213) (lf 1581213)) (node (lf 581699) (lf 1144031961552699470) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 1130534364192292972) (lf 7315693637) (lf 7315693637)) (node (lf 3309873) (lf 17181376560) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1409359877) (lf 3375481) (lf 1062977069904658536) (lf 1409359877)) (node (lf 103915460010125) (lf 900812289685913640) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871693) (lf 882790748645785614) (lf 130305886871693) (lf 130305886871693)) (node (lf 17114718439) (lf 7305649320498383061004) (lf 17114718439) (lf 17114718439))) (node (node (lf 9887797121271134789636) (lf 107214463942708) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 9002857885867424759956) (lf 7084369475098456277038) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748119) (lf 138003206144036) (lf 119311441748119) (lf 119311441748119)) (node (lf 9150697582724241866934) (lf 1153049057485979662) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838921751) (lf 92369446043676) (lf 5838921751) (lf 5838921751)) (node (lf 2056347) (lf 9150593966940080570422) (lf 2056347) (lf 2056347)) (node (lf 8523604055) (lf 1107993270875504708) (lf 8523604055) (lf 8523604055)) (node (lf 3219847) (lf 118758262046756) (lf 3219847) (lf 3219847))) (node (node (lf 88255274414894044026257412) (lf 7527046288075924013086) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15369576645) (lf 1130481580922486792) (lf 15369576645) (lf 15369576645)) (node (lf 1892455) (lf 666607517010395144) (lf 1892455) (lf 1892455)) (node (lf 3473729) (lf 891820490707484740) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074183301) (lf 878297595318222876) (lf 11074183301) (lf 11074183301)) (node (lf 11745452175) (lf 8265105207707556298792) (lf 11745452175) (lf 11745452175)) (node (lf 100948774286038799349235726) (lf 140754333843470) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7986913395) (lf 8560172032700990390284) (lf 7986913395) (lf 7986913395))) (node (node (lf 1171471) (lf 107215269249088) (lf 1171471) (lf 1171471)) (node (lf 12416639127) (lf 1144009971320078382) (lf 12416639127) (lf 12416639127)) (node (lf 15101272279) (lf 138001863180336) (lf 15101272279) (lf 15101272279)) (node (lf 136905775456441) (lf 882786896194338836) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 153933104447496) (lf 9150368772665060474908) (lf 153933104447496) (lf 153933104447496)) (node (lf 4362592311) (lf 12885540928) (lf 4362592311) (lf 4362592311)) (node (lf 193520556818512) (lf 1130538759688732742) (lf 193520556818512) (lf 193520556818512)) (node (lf 3326217) (lf 972885282657959972) (lf 3326217) (lf 3326217))) (node (node (lf 12282355881) (lf 7379517371482252951582) (lf 12282355881) (lf 12282355881)) (node (lf 963880284776317062) (lf 1044920334828765192) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1908841) (lf 101164196954120) (lf 1908841) (lf 1908841)) (node (lf 3375437) (lf 127557845844072) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1171591) (lf 86866653634590) (lf 1171591) (lf 1171591)) (node (lf 1466419) (lf 9371756731943835041836) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 140754333892628) (lf 1728659) (lf 1728659)) (node (lf 136905641205941) (lf 1153051256375050252) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 783713206178758790) (lf 112163272900684) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 136902151184565) (lf 7527172400960118521908) (lf 136902151184565) (lf 136902151184565)) (node (lf 104576584825608356753915930) (lf 107764488822852) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9445854497302006923448) (lf 7231862349700968775702) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12684861581) (lf 9150449837458353291292) (lf 12684861581) (lf 12684861581)) (node (lf 12819226783) (lf 9371909869724328706120) (lf 12819226783) (lf 12819226783)) (node (lf 1925349) (lf 17181925456) (lf 1925349) (lf 1925349)) (node (lf 3440927) (lf 1071946878650286116) (lf 3440927) (lf 3440927))) (node (node (lf 57727112224777) (lf 109961766567966) (lf 57727112224777) (lf 57727112224777)) (node (lf 12101424440460528091144) (lf 1130485979237498892) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16712016041) (lf 8560181037701221892104) (lf 16712016041) (lf 16712016041)) (node (lf 3391835) (lf 1044953873959944260) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138821) (lf 3244397) (lf 127557845188688) (lf 1138821)) (node (lf 15771984011) (lf 7527046293573482151976) (lf 15771984011) (lf 15771984011)) (node (lf 15772246155) (lf 1130537656284774412) (lf 15772246155) (lf 15772246155)) (node (lf 1067481769849749676) (lf 1152999579327774732) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11476770955) (lf 963877534184423468) (lf 11476770955) (lf 11476770955)) (node (lf 134702322573461) (lf 11543363628) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098997070428668052) (lf 140754333909014) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 136905775440055) (lf 1071957875914293262) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 12147925139) (lf 6420178592157042720796) (lf 12147925139) (lf 12147925139)) (node (lf 1548459) (lf 9371846809433940754486) (lf 1548459) (lf 1548459)) (node (lf 1843421) (lf 107762542051396) (lf 1843421) (lf 1843421)) (node (lf 141304358969569) (lf 1044917583902015510) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 123158188507292) (lf 9371909845535072895004) (lf 123158188507292) (lf 123158188507292)) (node (lf 1630403) (lf 9150593984532266614870) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 1130538762238869612) (lf 6778560549) (lf 6778560549)) (node (lf 3391797) (lf 108857020432432) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483134469) (lf 3187075) (lf 140753462034542) (lf 2483134469)) (node (lf 1062952877763674276) (lf 109962437656616) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1062970472097464516) (lf 85221681266702) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140203773452463) (lf 8781388846397831544844) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112710479093899) (lf 1144021519816441908) (lf 112710479093899) (lf 112710479093899)) (node (lf 1499191) (lf 100067235512366) (lf 1499191) (lf 1499191)) (node (lf 135804250415255) (lf 1130533259848810532) (lf 135804250415255) (lf 135804250415255)) (node (lf 66528440393833) (lf 7231862348601457147924) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 118209782145171) (lf 7527046286976412385308) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575917) (lf 139650191573046) (lf 4362575917) (lf 4362575917)) (node (lf 8523603999) (lf 108862053679174) (lf 8523603999) (lf 8523603999)) (node (lf 3318163) (lf 1098968476816900132) (lf 3318163) (lf 3318163))) (node (node (lf 99517145063557) (lf 6715398556030482104350) (lf 99517145063557) (lf 99517145063557)) (node (lf 15369543813) (lf 1130493675550572552) (lf 15369543813) (lf 15369543813)) (node (lf 7449927751) (lf 675614714117668872) (lf 7449927751) (lf 7449927751)) (node (lf 3178821) (lf 1062957276547874884) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1105927) (lf 918841536836894748) (lf 1105927) (lf 1105927)) (node (lf 16040583343) (lf 9371954888128416448552) (lf 16040583343) (lf 16040583343)) (node (lf 53331750412365) (lf 882790749048438804) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443662515) (lf 8560181039900245147660) (lf 16443662515) (lf 16443662515))) (node (node (lf 43433863667727) (lf 1144021520621748288) (lf 43433863667727) (lf 43433863667727)) (node (lf 16577388723) (lf 139649654702126) (lf 16577388723) (lf 16577388723)) (node (lf 136904298930391) (lf 16844980272) (lf 136904298930391) (lf 136904298930391)) (node (lf 141303956283577) (lf 1153030366190682132) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 237595) (lf 98966515908636) (lf 237595) (lf 237595)) (node (lf 4228309039) (lf 9371909865326282195008) (lf 4228309039) (lf 4228309039)) (node (lf 15101305049) (lf 16846094416) (lf 15101305049) (lf 15101305049)) (node (lf 3162383) (lf 9002893903664964468772) (lf 3162383) (lf 3162383))) (node (node (lf 15503646889) (lf 8264961087021922041886) (lf 15503646889) (lf 15503646889)) (node (lf 1646665) (lf 1071941932593037320) (lf 1646665) (lf 1646665)) (node (lf 13282196222757368004648) (lf 101164197216264) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3178833) (lf 1108015263054217324) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1630343) (lf 1144021518340046878) (lf 1630343) (lf 1630343)) (node (lf 12282405043) (lf 100067101294636) (lf 12282405043) (lf 12282405043)) (node (lf 14564352197) (lf 101165472858134) (lf 14564352197) (lf 14564352197)) (node (lf 2023543) (lf 1153003977508569102) (lf 2023543) (lf 2023543))) (node (node (lf 1155209) (lf 1144026468625399884) (lf 1155209) (lf 1155209)) (node (lf 1116998273120780468) (lf 112162266251316) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 2056413) (lf 16845832272) (lf 2056413) (lf 2056413)) (node (lf 2089211) (lf 1153011674626949142) (lf 2089211) (lf 2089211))) (node (node (lf 1302559) (lf 900805692616146972) (lf 1302559) (lf 1302559)) (node (lf 1441187619047702576) (lf 136352864600136) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990887) (lf 130856380489838) (lf 1990887) (lf 1990887)) (node (lf 3178789) (lf 1044953871812460580) (lf 3178789) (lf 3178789))) (node (node (lf 15637749925) (lf 112160789856286) (lf 15637749925) (lf 15637749925)) (node (lf 110514274869385) (lf 137998104920076) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449976939) (lf 118756383260680) (lf 7449976939) (lf 7449976939)) (node (lf 3408225) (lf 9076861041537218084932) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 17181638736) (lf 1204359)) (node (lf 26941055082509) (lf 98967321215016) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 698140415144149006) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438291535) (lf 666609716033650700) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7453250302387237781643) (lf 878307492130979886) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716973625493) (lf 9371954890327439704108) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426781003847) (lf 138001058660388) (lf 65426781003847) (lf 65426781003847)) (node (lf 135805995245751) (lf 1153029266276384782) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12147925125) (lf 711654508266242076) (lf 12147925125) (lf 12147925125)) (node (lf 1564843) (lf 9371864823832450269238) (lf 1564843) (lf 1564843)) (node (lf 1810589) (lf 1044942876092203076) (lf 1810589) (lf 1810589)) (node (lf 141304358772929) (lf 1153049058022850582) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1351717) (lf 139648446742556) (lf 1351717) (lf 1351717)) (node (lf 11953940561512800755778) (lf 139652339056726) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15638241445) (lf 1130537662861443182) (lf 15638241445) (lf 15638241445)) (node (lf 3424567) (lf 14496170032) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630814725) (lf 3383707) (lf 9076897092324469669996) (lf 4630814725)) (node (lf 1062952877763625100) (lf 9150503887250951602216) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854107422429315212) (lf 1130531059349127182) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17248936169) (lf 76971183046668) (lf 17248936169) (lf 17248936169))) (node (node (lf 11611119757) (lf 107214598160438) (lf 11611119757) (lf 11611119757)) (node (lf 1396180759362289686) (lf 105564793733166) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 135804653068439) (lf 1130537657895387172) (lf 135804653068439) (lf 135804653068439)) (node (lf 141303956300021) (lf 882786895388868628) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 118209782145159) (lf 9150359765465805717532) (lf 118209782145159) (lf 118209782145159)) (node (lf 4094009373) (lf 109964048269376) (lf 4094009373) (lf 4094009373)) (node (lf 14967038111) (lf 1044943975603830854) (lf 14967038111) (lf 14967038111)) (node (lf 3482023) (lf 891813892295540772) (lf 3482023) (lf 3482023))) (node (node (lf 125906229502117) (lf 9371729702649489375262) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768226848834) (lf 882790748243132424) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15638257863) (lf 675614716265152520) (lf 15638257863) (lf 15638257863)) (node (lf 3342661) (lf 1044943977549987910) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1543626759) (lf 10469531676) (lf 1543626759) (lf 1543626759)) (node (lf 26941189365801) (lf 7379481350381815316524) (lf 26941189365801) (lf 26941189365801)) (node (lf 1513254010252525640) (lf 85222083919892) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 2007157) (lf 1044912086343876620) (lf 2007157) (lf 2007157))) (node (node (lf 9961593105864873598982) (lf 109956397858883) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 9076653869361651925142) (lf 100067638165556) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885001) (lf 138004279394352) (lf 16711885001) (lf 16711885001)) (node (lf 141303956185305) (lf 140747421122580) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1269907) (lf 7896026204447548293148) (lf 1269907) (lf 1269907)) (node (lf 8523341871) (lf 918844280381472840) (lf 8523341871) (lf 8523341871)) (node (lf 843877) (lf 138004547862608) (lf 843877) (lf 843877)) (node (lf 3375385) (lf 972886382169604132) (lf 3375385) (lf 3375385))) (node (node (lf 100067236446342) (lf 7379562407478526738462) (lf 100067236446342) (lf 100067236446342)) (node (lf 57729796874311) (lf 1130538755527983112) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282196222757233557544) (lf 140749837500424) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3293523) (lf 972886384317087812) (lf 3293523) (lf 3293523)))) (node (node (node (lf 4899282953) (lf 918841537642201128) (lf 4899282953) (lf 4899282953)) (node (lf 16308953267) (lf 105564659515436) (lf 16308953267) (lf 16308953267)) (node (lf 14161584277) (lf 1130512368188047382) (lf 14161584277) (lf 14161584277)) (node (lf 69827109511223) (lf 7305649321597894688782) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10134659219) (lf 639043) (lf 10134659219) (lf 10134659219)) (node (lf 516157) (lf 1144013269854961716) (lf 516157) (lf 516157)) (node (lf 2056415) (lf 138004280049768) (lf 2056415) (lf 2056415)) (node (lf 14093884496544902529118) (lf 882806692101259286) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 86441664369572064459407374) (lf 918820091125661724) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 175926223028272) (lf 13690847308) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990851) (lf 1071984265065775208) (lf 1990851) (lf 1990851)) (node (lf 3309861) (lf 9076843009546522525732) (lf 3309861) (lf 3309861))) (node (node (lf 101716168319113) (lf 10603839518) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107668906181) (lf 1130511268005314572) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943819) (lf 1107960283043332104) (lf 16040943819) (lf 16040943819)) (node (lf 3514795) (lf 1062958370958999622) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597587) (lf 3277173) (lf 1108015258624950352) (lf 1597587)) (node (lf 90673421238059478307651620) (lf 8264961092519480180776) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344237589254090412032012) (lf 85221681004558) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13503584176538450182190) (lf 1153003977374351372) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 42333143932933) (lf 13087653934) (lf 42333143932933) (lf 42333143932933)) (node (lf 134702859460757) (lf 810743595673223214) (lf 134702859460757) (lf 134702859460757)) (node (lf 12618104422856248672326) (lf 1130512369127571492) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 135805189939383) (lf 118756785913870) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 5838659603) (lf 9371657643955939688476) (lf 5838659603) (lf 5838659603)) (node (lf 1466523) (lf 8265105215404137693238) (lf 1466523) (lf 1466523)) (node (lf 6510338127) (lf 1071964473856475204) (lf 6510338127) (lf 6510338127)) (node (lf 1157564758855778496) (lf 101166076002340) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 88253503491431971867082756) (lf 92369580261406) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11953940561512599404548) (lf 139654620758136) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16443547845) (lf 140754334695542) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 129756868476976) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3539327) (lf 13221568645) (lf 13221568645)) (node (lf 11142112670088899674126) (lf 1008898681950814248) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 61028331806735) (lf 1130534357884059662) (lf 61028331806735) (lf 61028331806735)) (node (lf 17181819116) (lf 1062950676525318156) (lf 17181819116) (lf 17181819116))) (node (node (lf 112710479093893) (lf 12214362166) (lf 112710479093893) (lf 112710479093893)) (node (lf 135802102669491) (lf 112161863598126) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798002144061571222) (lf 140754334023716) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956300009) (lf 101165002522644) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 963870385950048390) (lf 7084333436405832597532) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12685058205) (lf 9150503900445091135552) (lf 12685058205) (lf 12685058205)) (node (lf 1585320401457348688) (lf 1071965573368102982) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3178761) (lf 1062950678135930916) (lf 3178761) (lf 3178761))) (node (node (lf 1026919682631073957) (lf 7896017198347805163550) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 98531217821735768159698950) (lf 85221278613512) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1958119) (lf 828752500516749320) (lf 1958119) (lf 1958119)) (node (lf 3293511) (lf 127555697705040) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10134560903) (lf 878300893987373086) (lf 10134560903) (lf 10134560903)) (node (lf 1369121227842879528) (lf 7084360466799689891884) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1728595) (lf 1062934734143586324) (lf 1728595) (lf 1728595)) (node (lf 16712114419) (lf 1062968268711362572) (lf 16712114419) (lf 16712114419))) (node (node (lf 11745222791) (lf 1117002671837872200) (lf 11745222791) (lf 11745222791)) (node (lf 106115288719529) (lf 8265006135112823734324) (lf 106115288719529) (lf 106115288719529)) (node (lf 761939) (lf 134150821412912) (lf 761939) (lf 761939)) (node (lf 9445854497302812360920) (lf 1153049057888632852) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10478164980977407000588) (lf 7527136358968959959068) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 17114341567) (lf 13422411848) (lf 17114341567) (lf 17114341567)) (node (lf 843811) (lf 138005084799056) (lf 843811) (lf 843811)) (node (lf 3440925) (lf 1153030367264423972) (lf 3440925) (lf 3440925))) (node (node (lf 126456052433030) (lf 8265006123018195828766) (lf 126456052433030) (lf 126456052433030)) (node (lf 44535120437257) (lf 1130481581190922252) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712016101) (lf 8560172030501967134728) (lf 16712016101) (lf 16712016101)) (node (lf 3424599) (lf 1044942872669454404) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11342520453) (lf 1116999921246863400) (lf 11342520453) (lf 11342520453)) (node (lf 64324987412517) (lf 109962706092076) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564237461) (lf 1044920335768289302) (lf 14564237461) (lf 14564237461)) (node (lf 113038991888536552793096246) (lf 8707601871202370748430) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1220629) (lf 14362894422) (lf 1220629) (lf 1220629)) (node (lf 1007677) (lf 9371954894725486215220) (lf 1007677) (lf 1007677)) (node (lf 1728667) (lf 138004682702958) (lf 1728667) (lf 1728667)) (node (lf 141304358953199) (lf 140749837615126) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 8191210140077751713934) (lf 9371864809538799108124) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17248559293) (lf 123158993305676) (lf 17248559293) (lf 17248559293)) (node (lf 7852597349) (lf 1108013062084804712) (lf 7852597349) (lf 7852597349)) (node (lf 3359023) (lf 12348686384) (lf 3359023) (lf 3359023))) (node (node (lf 1044936279962452104) (lf 117658348077086) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1044953874296258756) (lf 137998105182220) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1639370194860933196) (lf 1071975467697684488) (lf 1639370194860933196) (lf 1639370194860933196)) (node (lf 3309923) (lf 1044953874094161990) (lf 3309923) (lf 3309923)))))))
set_option maxRecDepth 524288 in
private def p34486 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa4c1ae832904923d9c2c287b18f7620c43d890a7103516162d784430775124e2c28dc11ec6124c8bac38f0b6e0fd41e444939ec645648ba448f891e13ac24951759eaa16146e08f631e7245d48a88eeaa2eb45d41fe8f60a2eb016c0fe8387010e008c01f8f450b7207742f682c90af63dac8a1912aa2e70eec8b8c0d30ea61ef28b7c579041a189412a516387f6458a8aec38d008a4572853c47f0902429c7a2516d85960bca8b5c29305160ca28b4c5ef0c0144862db838f07e244828b3c5710041457621683b08c3f10ac21285048b0b3d8c2c2861ea14f162c7b442d38d0215e2167c2cf05a60ca22c2d15d1eca161c7a285851ed211f47b0461f9ec6429c30f47fd90621ff42b1472f8e5e1ed2411c82f1045429e8538f60a2cb16dc1f691638b2a17b2853d1531eaa078479c8055070e16e485381dd1dd60b247b5912b0f7620c43d88f61070e453c0a2881b1d6545668ac8f38a2c30b240ee461f9ec6457430f515f895e426a8aec6391ed9187e7b1861f22a63d828adc38500560e728acc6d91ed9455e3ae8764a2ab083419451538b6e0e3c1f883c88c3f3d947b18f550c3e3d828a8c5b9214d187e02a914f00f21d1c3cf87c1070e187c7b5912b1dd616e48538f38903711fc1ce8f448c3f01548a780790e8e1e7c40d87c10d8a187c1648f388c3f16e40ef82391eda187c2d786371ecd187e1c383bd092a1a9437a86ff1ece17bc30f514f8056009c759914d88fe3d128a5cf670c6e3db28a4c23901cd451e2a984daa28b1ab4257913ba276136a8a1c39d2283419c3dd513f8db63db289bc7bf226e173289ec4f5085d44ee2a98f6ca27315cc31844a78952129c28245d3a26a174a89bc7eb100d44d6868880089870e142c5839c8983130427984c2a0f701bc83d513388c612fa898c64b0b3e15e2897c3cf07d6174c2c08f44a25b00a40128e28a25716c424e83bca2531fac3a2512780be021a892c5930da217b2369c5930da617b2891c0570116002a3a9c8250ea5448625683caa23f00440068138a23b003409d46bd8c961af435343c5871e0f1288dc06907910ab60d7811705530ab418682a8a2330544376852106b21be48238172a0cb01bc832511789560f1288acae302830cb41978a64827b050400b813ca2271a2c2415111808606f2887c0f702311df640e877ca21b16b42e942438406090a885c5a30389442623b8504a20f192c33642c5858a0afe15f8328a20b0d8c1b381dea20703dc09d510196e604944f550ff88da141287ec79f1011068e0c8802f043a068a878c64b21e143ee08a82a6a1f317c430746a98dde1c7a352c6a50ade1aa287bc5c303bd43d61ae9076a1e70ad441d879790561e5a878c5bb0dfe1a8a877c4650ca943b61038020a1bf015486f43bb870e0eea40fc817103d43ae1378328a1d316fc2bc50e783e243962df806103b51dc603c877110621d02871c8050f0b20943c250e1a1a21f3a86fc387077601e43dc882f0e7d43761f183d71779436e2bc86f10ca2141286cc34906e1435e1a4837290530cc41b947358e6a20a21cdc3850735385601780371c2943561c383b6a1a71dbc868c82f0f71433e2788503086143360c881a28c9b1bc432650cb870a16041ee839aa1931d343b9464d8c9a1412863c53906d61c2285bd0b70a85431628a83a10861430e37785350d3a1c1a860c2c90e0942fe0a88351024605ca85ec15106aa033c0ba50bb8bca190a85cc6ed0cea1bda85bc375216b1fd43fb87a8a1670d7c38450b189461f7c3b341f7807a168414c81f703851c9e00587270e4942be2fb8410879b01b41e650ad8a8a1bec855c8350fd91d664158758879b0e3c25c85c1079942a61b4870aa14f0b1c0f981dca14b160c0d1448386ca1c1223ac47509061412851c2770651428628a8434a13f19a4372509d895a0f3284dc0f7027d1c2e377870aa1330e340258020a12f118c282482187da1de2409c82f10251cbe3978820987b30fc61e8504a12b423c40150938b46012c1d850918fd61ed2847c8310ee1423613e82ee8ef316dc84147338e661de204bc159012d422e1c783c6a1070e3c1e4507b871e420a3b1d07b0ec542263088254a10f1cdc3b450858dde077c2df85c30e15420e2e283c8a103170c0ee507f81f204e283ec0f7027141ee41b87eca0f3044c0868020a0ef081412a50758a2a122a839c38f079941c61c785c5079941be2e281dea0db1444218506b8f661d36412874ca0d31c4c5bf47cb906e1f2a407c825101d419e41887b0a0cb17140ee4009801200042c386010736203c41287b28fb720dc3ed47cd8eba1fba39bc7370f991dee419877a8fc31fdc3f047df8e6a1f7a831c7e10fee1e62830c7b50fd61dda82fc33b20b141763c8882b0ebd1c163778704a0b71ec44188802a0b308141195057881a141282ac7a30ebb20cc3ae505383520cf4116478f90661e3a828c39107261412827c26f0f551fee19889728f57081419e83288e7b1cf43ed84a28e771cec3d547238e461fec2b14781903a1e023bfc8370efd4136231848ca0971e84824c8370ec5411e41e876b8fee1daa41ac8371069411619e822e8ec30dd439cc835106e1e821bcc7390ec10dde1bc82f706ed410e0a7850b06620582820c1510a460d2c0b94549881610ba2a3c54909ba151a81fc34706ed40f62fd83230a09) (ReplayFast.packedGroup 6 0x1bc432a47038dde1c0a383c6ef0e0d1c26377870888230e44208416d82a605b22fdc6f30bf50f2e1c783ca82ff05540bf43b1871a0ec27aac06b21013d1603591509e730d948614f258dde431a73cc06f20dd0b2e1c6909282cf059c7aa82cb00b239e22e9c13d01c2075a1dbc5ad070e174c1db4eb388c612ea1e3cf650f5d059e0b383c707e63d821e3c38f02ce3acc02f83c7095a3d8273cd18b1cf13bae2ac8620851f07c43a74237851e0ca2118c231061e08da759c16700c23d847598e2905953ace0b38f6100c23bac02d8f551c5317141f99082994716042e84ca180c6420a40cc08b01a5158603184938b7a420a165c4931eaa46842b082cb079e0f4c7b08f4508fa3da4357914485973d8440c8f6b0ac2468479c82cb1d66124c3578f6908fa3d1401a919f1eaa0e1c8a1917890333ce48ce81668ac346842498f5502ce3ce47b0856107a63d1423e8f690d5e46747b545618ac23c92392d14107751586775912d1d663d8479c80f523421ab42498f550b5a0e1c0b38ca3194245e48ce81f10f761efc7b588310fd61abc39288191eda3da41c0847d05ea3d1414a8035232a3d9c07680ef1cf238a4891844304761584310512da3423ce4356816703e246748968f6aa2bb166c8ae504f86c2413a8d0c4931eaa059c03091a1079e0f4c7a2803f010e07c479c519583e2018487385bf0492093c8ca519b81ee466a8d0c4931eaa16b479c91790f7e1fac4038f610926467c2e6517982ce46747b581f100c2124c7aa85ad070e0ef489584951dd60b1c0ee81d70b7e45e47b3519f892615fc2c08f6908fa3d128cec06103e2129a8afc6ff0d490b2e0b3849300be12047b486af1ed60b2c8af519b85aa04fa8cbc40d086946560ee918f85760ca28c5c0ed02cd37062dd8dc0a2f700fc1fc9126a2f308e409e816f01c239e42c284430f7a1d4c06b51618a6a42a2840c2d52101453689a85d0a28f101c841513f847204f40b780d6a2770b24897c5c303b1445e36d9146a21b170488b439d870a16041ce5109a0aa0dba853c5c305921af2242c4852211059e0b38f24a13b0e141ce4dc18dfe1a82404c06b05aa43da3d8c165023112a6287855482cf3d840b3913f1e71059e0b38f611b82124c25483e11e8a1ec4256917a8f633d8425483cf227512a60b38f611b82427475984a9095a45e2254cdc11ec212a40b3909d1d663ce43d88027092607a40a28eeb2276429c7b5807910121d1a853c06d0b8245b4165837b05e204fc35e80f9055520263cf8809214d42760b38f610952370424981e91e72443425584ad1ed63bac2d58053225a28b484e912ea25b124c3578f691eda0a6c1c082f4a21b46440b350a7892607a48c5509da32a0fac7a247b987d6420a3d8c0531dd61d3e16390648e8b16042d485d082cf3d846e0849303d23d541ed81671e721b2436a8f6b1ed21ec440387eb0e8a1d3c356805509260f6c0f4847f214e3d148ca910c8f6315fc357910c82cf3d546e0805509260f6c2d68387095207a479c8167092a0ef43df87eb0f0e4534775806b058e0bcc0eb836d0472098a253c5c322c1059e79c8f551b82124c2e387b11dd6129c0b384028f63370424985c7028a3acc8c7913a8953124c2e381ff227e12a23a7d19d1d6512a68cb8eeb00d612a41c785c5213912a624985c703fe465c7758dc11eaa129c20184c902cf129c02a849307b60b1c0358ca3194204fc09e801b002203dc07c816f1d6646743a3873f02f605e43cf882f1cf21f043a785851ece16fc0ef823904920344194808b06f638a417781670f560e8406244a780aa124c1ed85ad070e0b1c035919b092a0ef43dc882f0e7e467475980f7095201546518ca108f6129c82887b1004644b40488020a33b015424983db03d2009c03c519b89b646660c2813ca28b45147b55197892637040f48053229a01bc2e29083079e0fac7a28581232212ac7b585ab0ba24656015849303d2464e40387eb0e8a01e28c8c06f20e145366e081451d66014c24985c7229a463e23f8402a29b44ec8c7802b2299463e2498f550b5a0e1c1ed8495077a1ee4417873f231b07a403c47b1892616b41c383db227612543d883bca317124c1f58f450b0246261e785ab0ba143f63a390fd0ba1456687e8746a2431d1412f87eb0f0d3d8e036912088e711cc28247b58b6e0f261c783c889273d8c3da85b7071e124c1e79158a30b145424643c9879e0f228acc06f079142b629090ac8f6b1ed48ac8f628f6b1ed48c280611b81461e2f78620a30b3d8c2dc8f5509260f547a28f630b2a0f3c2f681f31e712036418880c8f6b3d8c8ac87b4a30700fc8c0c1f5010d196e2c5865a8f6b3d543da8f38a29700fc0434f65905e1d3a40ac82510291ed61c38493079e3d8c792918103fa45dc0438eb3007e00e47a28e290b721ed240dc21b0b0e106c8b447b589260f3c7b185ed0af616447b2821b0836206c3da87eb102218042f7914aa3033d8c2dc8dc11ec6124c1e783d51e8a16540f985eca2ff039c8bec23904bd45ee23f8eb322f3051477551778076021a40dc5951e8a15ec01a839e8f3720dc3cd83088927124c037849300c23d8c40d8492a29f192c350481b9b823d840338e7900d63bac79c81f30b723d54027914f0dba0514759881b070e0b247b587b12255206e1c38ca319420bc417981d90516)) (q (ReplayFast.packedGroup 6 0xb439350a5882a432a40bd0a507e6205a852cf5707de3d1a7a5c365065100b641b802d1d5d3d0e4f9812316313cd62be91369dd315f42e64eb180be440a741c5bd20e539fe14d848891b7021406848d58a1e122a40bc3f91e851d56361915e878f17c43f240d182ce23543aa8061211603447348e7700b60f1c0438023007e00e401d8e751c1a105c40b8e7d0b723ac48928e731d0646742c58e85073e45043ec481780b6462c24e8e85094e39ca1e3c1f11ce50346030908b02ce03441e3843d1cfd0f1e0b388d50eaa018484580d103ea021c011803f007216e40ed8239102e00ec51388db1d620f1c36e85ed09b616440c6823114fa097459943c780ae08e40b38f351c46448c04580d3078e0e62758c5b903ea3cec369848e91b7015c7908e211e4e022c20b912501a63cbc3a8858b20ce0e7a40bcee91dce386c21e80590116105c392d12b01a50346030908b0eaa23540b38f4b00ae205c0438023007e00e401d80d1087a1c9446d91171ef216b41dd87bd21a21f4c400845b0a7a136c35686d50b9a15fc2c08f4e91b73d1c7b785ad07761eec439d06707391c9679e8e230e4a3cd2418cf291e421c9471040d180ae3d647a18e271d620e1441b8417011603d43d787b31eca1c843a688db10e6029409280d104ae3c8a40bc16711aa1d547a5805700c2422c0f081f11e6e10f403f80ef1e763cf42d6883107761ab440b503d821e03f241bc031106d3d2e030908b1e96021c01f80391dd93d2e0f88ee49cff39fc7ab496f824e04944e3483388ae174420991a0902f136c3de853d21711d560b3875500c2422c4b7918321491d5640b88d502ce0184845883303ea16e404381db007e00e411c919500ae40f48cf86dd09b617b429e85911ebe0f4421e8e251e96022c20c8754906701848458167106600fc85780868e531ca406947558eaa034a8d2c03f104b16541d8481782ce205c01f80612116021c0fa8824a34716d436385ec8eab11643aa87d4a34315ec1d8519f9e6e0f4479a46b98b6a1ae48a7519b84ea03f28cacee907a23b9a394c7530e51462e01885ad106e45041de51798a2a4546245914589f610c2392c031106e16b43924eed9c363bb47748ee70b5a10f402c80310e4a20da896c7d30f65205e40b80630ffe3d1c1ee8f6e8baf0ec42cf848c8bab175c2ab85d49ebb10fc21e8f5ca183018c8454f5380c61ffa7a8c53902fd3ab620680969c63327464f850491ab059c02f90c10022008c01f803911aa3ab409d816f225a3d4c7188f50a287419c1cc4f519e8a39ca46bc8d70f7938c621e80591eaa16e40ed823901ae1d443a990670f7a0eec2ab85b11ea238c4898c417073544ae3a8875320ce1ef488dc39b0aae0eea7a9d12d2182004402f813b02de3ab446a87ff007200fc01181671cee389c7a1808b082e3c8c2dc81db04720e643d787b31eca1d3406a80a5087e086c7ae86331eb53ab602f88d50ffe430401f8167102e40f40b38f5f07a23d4a368c6d1092125be73b83d11ce92356860801100be059c895813f11aa0b1c739843d1e6d23560b390c1007e00e488d802311aa39f47068e75082e20dc3d988d78fa6115a46ac05f2182004409f813b2256059c01f8039223600ec01188d511ae06044b782c71e6e388c79a8ead1e7a0164045883702021c843d7511b80be446a896c07f218144ae02f908aa0b7416c65151239e6a105c711511ba11620ce4198f5907ba3d0a860c05f2302017c043805f2116059c0f090c101de07c47398f3d1e6e01642d6843d10620eec35687bd0fa63cec22d853d09b53da604884251ed143be6518581006a431e40190c3a0ce4272860c05f211642be0b381f1215d42f62d683baa1731f4c22d50b38b7a0f2a857cf3d07ae3cda852ce7d07ae39da849c6af0b9d42062d683bb21c2116a81ec5530dae136a740c5531e6539fe73f84db0dae3d7a73fc5531ebd20de20b90ca90670f5c1e88f48906316b42ea8801100a43443e983bb08ae01642098e0d082e106473a8e7f105f166c1d840a981520082415c43d08763a02412cf5707ae3dba40ec5bf03b5205e7ab83d11e8d1ffe2db83ca8ba701ac2e947f780ba420a3fac36521811fae1fb914a8fd31bcc81e47e780d6466a3f2c38d22611f661c3912a8faf064485247ad8a4e42e20b0c14f02c105d60a88174834306440d041a78322069a0cfc191033d06960c881a482c7053c0b1415d829e05720afc14f02bd0e5e1c2839687330e141cc439f870a0e7a0bbc15102ed05ce0a8817282e305440b843bd870e0ef237ec6ed0df91be637686f88def1bb437b43b9870e0ee21dfc387077d1bee37686fa8edb1eb43b6479d8fee1e723cfc7f70fe91cc63cf87308eab1e7c3aa47478f3e1d1a3c4c7eb0f111cb63f5872c8f7f1fac3df47c5903a1f123c8c82b0f211e2e419878a861320cc18447c990661f22273c83709cd1e4e41b87928e57205c39547d3904a1f4a3a5c8310e951c8641787208ac71ffc2b144e78fca139a3cec7e909cd1e2e3f384e688c31f6423047898fae1182184c79d061109b63c5826c8e571e24136400b8e56002a394c72900151c86390800a8e5b1cb400547318e62002a837c5bd0789161602c85849edb0e3c88d4f6b8de243ba0d1c589034538560198e149ed30e448574f678a5a42f27b0c6ef216503f60ab80fc8cab) (ReplayFast.packedGroup 6 0x3994012914100f13dd68af8e2d1c12389473280252282014c03c902d2252201c8af903507da40cc2d491410ba2328c7ba5183804a16a487ed0fd00f1457e1f690331c5a457c7044e2587da40cc7168e091c4a457e1f1901e9c4b38948a08e2d1c1203ac754805100f203ac754903507da40cc2d491410e7e44a440988071f4a17442ac91af230545360f58fcea247088419447b98f7240b2712d035203e389421f80eb1d5138961f690331c5a38240148f7b00563fbc0138ee1090e40dc2bf8e25201240d42d491410ba220143e9845708260b2c1f5902c9c4b40d41f690330b5245047168e090766015471290df004600ac0138fef1dc2407c87188170afe10142409036a1c716a421d90e287db38b470483ed201245348da8fef206a0fb480485af1c5a382489191411b1e36340338e0d1ef600a48af4e0d809638328dad03507da40242d78e2d1c124504015915fa1be389621d901e87db38b470483ed00a6389478c43eda36a448c80f80691c5a38248af83ed005620847f7515f9c5a38241ef91d087db448c80f8069228238b470480790e82419c1f6915f1cc90fb61f6804700923dec8988fee87db363c6c6877907da3fbc8988f7b1c1b07bc70651a98b2a46a28afc0eb22473e948a090351c5a3824754805104763f3c8e6915f21a23d942dc81f3235e034c044808b1cca471c804806f20ca076c1608255040a448c0b28041018a104c80f91b900f2115c3e98742a2473f3c7168e091e8a448a8d7c43f203d457e7e791cd1c5a382402891410e7e01e48af9009235e3b848e791d19fde11fc81651cf9c5a38241ef901ea39b38b470480230052009c7bd8ee1239707e42cb91c9852e070a8e3d15f0b0947160368778a387163c1cd51318b1e44c28d5c5af004a46aa8e0c40b0bf546fe13782d6a37b42748ddc7b70e8e01e28dcce2d1c120f3c1ef83d91fde4024816916500de132c3ff51b78b6e0fb436951b5a35e3b828d9c5af235710ec86f5141a28246ac8198e2d1c123e940f18fcf1ef63d140239123a2463c628d8c5b70dba0fc42f651af9c5a38240a28f191ec640b28d6c06b1c1946ae7168e0903d23e928d4c3ed076145d62e281daa28338b470491411ef6078c7d2515f9c5a38248a6c3d9203d45067e781e11c5a38247d281e92066165c7a281c31e320a5c891c1451dc1089e14882269c5b03bc8918e2ca27f0f5c2e84e2da03e40b4716912b807e0fe473d4e2d9cca38b478c8fef070a00c420b912b01da3aa4045805700c238b478c8e651f4a45dc0438ee1007a03d47bd8191042e1c843a480a4a25740b41e783f32012016c88d843b087a018481a847b1d5138b67328fcf205a017c891917b1fde38b41e783f307fa402480f9033082e20dc3d987d308ae10ec21e82c7206a1c947544e2d9cca40b4891917b1fde3e94893803d1ef608c47168217203e105c2198a0ea24707c47e750e3a29a0eea82dc02f042e43327bbc3fd007a07ec8934f758afe3fbc23e90369e9f16840e14f4d84de0d8416b4f4984be438c2ea4f478aca420a776c03d010d3a1619e90589cfb02ec2194e7b80c2021a73ac597038139ce84788030ba139a621e90809c5f07f40434e2d83ca40cc712cf451f9d089e11381bc9c1b16e42cb88db83ba076c0e1904f038120ce2d181c29063168c0e0482b80c645d240ec03d037910e601b909c886710cc27684389033183431e48178b5a0f5c1dd87bd21a21f4c40088328e4b09442adc5bf03bd11ee128881c88e7416c41b40d188f611ca016c02d01a239ea112c16f031d03460b380d1005a457c73b82251cd2016c1e783fd07f239f473a8e73233a3a1424e918b2281089601688db22be39dc0b380d11cf601841e783fd07f239f473a8225105616fc0ee82c71ce508960778e0d082e44aa016c02d03ea018407785b903b608e406883fb07fa0f3c0b38817087a01647a38e2b0116105c0188724805b03441e78167102e10f402c8f49233a03bc0168f771c5a16c404583bb0f7a1d4c069823921ce3dd411d8f28805b059c40b843d00b203441e785ad07761ef43a987bb20ce3d2403081f101de0ecc89f822507f23bb4418802d0ab6439c11c881901a6000c84e455b887a01642d683bb0f76419c2ad8e251c5e427400191708ab710f402c85ad07761eec833808b106e45c47a6402d81de156c2bf85811e9e1204016422582ce10f402c83cf0b5a0eec3de875301de3c9c715808b22e2034c7b9823921cd023e11285f5011d3d260b380d1079e205c79d83f922463d2402c843d234203bc71651a786b60e0a8d0c031082e446a8cfc5430f161fba88dc4570fa21f3c83390d12235448e02c843d0b5a0eec3de87d308ae03bc891517180b2161411d91709ebb09bc1514f598b86076a40bc06101a20f3c0b3919f07e6205c7ac80ef1c4e20dc20b87b30fa63c8c83584571eb63d7431a8f5ea33f457c7ab4ee784ee3daa40ccee71c4a015c40c40d7841a15e206ac0d7000e03527aed0711eb944fe163913f03ad4656163813ca26f44dc1dd5183847618828afc06120e13dbe2fc808f811e08427accf6f1eb20ff47ab4f6f87e60fd47b7514181de3832895c457222f44b441b50cba0ce0e5a835c587011600c410d80a520d60e6a85cc83720ce200c2c085cca15f05bc757c53d031d00b68338059070e3abc71280f50116))) (q (q (ReplayFast.packedGroup 6 0x460c68f8c0b179e318c20d821b125e4a3c0d79291820e2982947ca0f03d24a166bb92678b72076a8c1c4f10a0605640ab9099086e49ac01e8311064608cc94291831742076c2d385b9180607a493351838436460c946c41b1517296427c831903b6170c3858a8b0c362a0a8c1cbb703b617142dc8d0b1a2e01541ed857d03d2460a942c023250a4a2c0ac8157213207ac673528b88364a262c3881b10224a1e848839ea50b07840f78c030b52499a941c055250301e48ac8ca2a4ff08ec0738bdca4d349fc9348c06a4ff085c10d8caca4db05640aa80e6a4d70c4419182330a0613c49358cd917da49b421a8c91043a49d420c8ccca4db2fb466c8311064608cc281815709e2056484c927b004210dc66281e1071e106c2c38031199249fc469839b010a1edc5d8874724d949fe1e983d519aa07ec5d8527b82ae056493d527d810a17a4201527b838249e62b58020a4ef0d2c1b9527582ae05644448020a4e349c420c841517e949c65fe841b1a1d49ae18883230466140c0ab84f102b200841c6856b086e49ac6039271195a0704939c1eb19f149c61c68d1b042e222420b8d54a4db015403c526b89e2140c1c6843724da49aa937c1e51ce61f5a936c4f10a060e3421b8219111249b45fa841517f949b61c6926ca4d715ac1c6926b04362224936c41b0832343a935cbe9038207ac5f8526984322fa2933c15902ae42645fa803d008e2e845f083e121dd49960928170a4c70a640df52618392072c839525f8142058a92ec6292105496e30186090af149662cd85990911495e1a382b106e649563cb87a4a4a7142c8ee5251825a04cc010524f88c61312926c4630992122a925c20b04a910862848420a49314848e99247a156150a922c51d0a422d3a921c407080216dc83951d386a6474a920c7cd0a8548fe3e68544a47b176c1e083fe817f02fc0b6523b89f613d425f523982ea48de3b18542a46b148429189e2a4673f7c6f883d51fe948c62b2856d245f183c31e522d8be61042915c6890a6a1c1a914c713244f18ac912c3690e11488e23580fca44313ac25f41778a5e0d6433e8176a43f019c0eb521d86b214bc37d521b8a6a3d82143c33303320a1a90cc59d0381485e0e481d105e14856163806b20f905de09486fd208e05da844c0c72111484e17c82b0a42316740df520f8d161c1a8e9c52123a510862048420a41b1a5434d920b8c1618142bc51f18a4e47c2904c34d0df1481e3f084a2a40702cc9015205840a0da412a520381560082900c26f054d47fe27a8434a3fb14bc8ea51fb8f2e1d9a8fcc5bf03b147de315836923eb019c12a51f3906a1bea416c73b105947c633a86f8a3df14b40678176a3db08b48f5c59d038547a623184bc8893102422451e780ce00828f2c60d017608ca843d0870891478e1ac86f9208e05d28f0c5c10789418e83184a4a3bf186c37d51dd820e0582238c4710a09476e1da84a4a3b319f437c51d7824e0ad28eac35323a719dc37c51d181c209523f0c7e11079473e2e08ca0a38f16840df514d8e6a1ad28a0c4110a0940ce02381bca013046c33782d69f9f165c0df4fa580da422a7bdc58f20b53d4e2cb8f19807a0702732c3f51ea50f268e783c903e63f3a716c77120b53826033872487930f247bd914d239d0fb601487711fdd0f267168e090792402402a91c720650f2611383c901d639921e4d03307da16f41138069079238b47048029032e473c8a08fa51fde07fc3bb872522520b1c03c80531e31473e1f6847b044d47362c185d0a39714cc38351c7a28240d28afc069092511ee033847aa187010c0e05039895a41ca80fc04723953dd602180f09d5300340e14d8f83b6413c0ee47b980d60b1c0ee424f808e168415081c2844f38b47048ea900a2089c0f0824f0f72402481a8d8e8f733dd41f685bf00de1ee27f7c58320b53dd60f08e2d1c123fbc1f0802b0b0246f2770d0c30e81363e8a68f7a849f093c1f642279d523e941f68227049f40cc31b9038844f38b470481e907da16fc0288d8f1b1a3f3c11381d920ca077412782492012005c00690351ef6407c194828904f615a40e142279f9e38b470481e907da16fc0288d8f1b1a0b1c16082bb1e323dd411c824903a20ca4113802322be3dec021804b008e39947f78ee101160e141f0858101ea01e43a091290e4e201c2af85d0a2bf008c7168e0903d2160c81a900921060f3c8af42279f9e38b470481e900a2407c8049083079e089c7bd80290b06457e03c87410e8644a48478785100e069413185d504fa0db435682f4844f38b47048227052239940de91af04264482891c78504bd407e7168e0900a240d47bd8227203e399281ac5ad07b640d27bac2bb05820fb42df8e2d1c1201440ed8015001a01bc80483db0b5a3dd47bd90358052160c87e4f759b1e36347ba901f1cca089c891501f8b5a38b470483db004a437c21e901e9eeb06f40e082910ace08441944e258bf208421f6d03522820fb48198e251cca457c7ba8f7b1f4a46e62c185a91ce6416a8d7c025206f014403c4f759eea44a4403915f206a0fb481985a92282328c2e88fef0af615fc02590371f9e0a640f581c2a05b07ac3a74f759eea3c648af8e251cca40d41f690330b5245047168e09235e013c02a9009203e11cc7f7902d236b12b41f5908aa35f457c7168e091c4a) (ReplayFast.packedGroup 6 0x4c0118c07252232b402386451ae60f840f4858118723b848d746459a364a4465686451b120f3c1ea87791a7519162cb850306460c640f08cf90b72076c32285790bf611ec8b74d899a364a44656859718be4a743a09067098636240f7926319f14a760a280791ada320c02a8f631a754a460f18f7b0eee44a494e8d73252234ec02a83d500f14a760f18f7b0eee44a41f091af237230e45048d84a523078c3dacf7b0eee42443da927fa2623552938c03f00922f2c62f81451906055488f82c719f100269358009253a13fc278925d807e00ec245509581160292004c311064608cc9358009253e4a8410d80230a0613c492e8435177e1064078927124fe2edc84a8a7b22be2eec1eb8bc70c6e2f6284ac58907ee0fac5e38bbb03ca16b489f9095034549c610d841902aa054c0ac858724e20f3c1cd87b30f0a039c11c826106da134c0c7527194f6457c1e88bbaa4bb4a8428184f1007e10dc92e927f007e00ec627821b24e201fc50781e501024a4468b525d89e2140c01f84370076086c2c3841b2546315c03f808114f60f4462985bf24ba076a951c07f01024a4453d803f007a00ec8358153125e008c507810714c20e7c33487b7150e1ccc2e581a719514a4601f803b20d616cc8928153125e00ec01e8311063e07f41519290a543008c5d0803f007a00ec5fa926917d24a8460185b320d64a8c1fe912503fa2fc2951c4f109fe122a950c1e50fae1ddc84890a517f94a7e038929d80124a2e0ac8155110e03c2944c3a914f54a160808720a36f34cc1ec8d4ca1fb054c083892ea0d713c427f8490951746ec1cd4a0982b20554443c25101cd204620d906a901701c40784645863e13fc25391b6801349ac0098311064608cc28184f909e20c7c27f87e90012078450481e303d220443228cb11aee202c67e4811863e13fc5f48c0317e2202e2cb85b9094e4a12322c4f10a0649ac27c84ff0fd20c8c00481e11412078c0f48a8b086e008c00983110466191431e927109f213fc9448c9919ce342c2cb902d094e41c48d884be8c8b191468b85871036106c1ea8723902242441cd46458b5e0e1c10d85ef0b7243f464a8ce70b2e161c40d841b0af2202c44386450e4543f62dc831f09fe3d1425390fd0b2e4a162bc91b7a4c6195287ec4f9076613fc2628c9918d232e420d849d15092a2e0258a8a941300240f083230632282412a84f109f2140c27f87e924d6004c1888233063e43f49428ba104364a2c1ca927f03ca2f1c5d985b90b2a3d14253857917562f5432a86d3236e0fdc5dd84bd177e127421d8a8ca5174a145d0832324d60c64504825521fa008c9458bb6a50b0c8c18c8a09230703b412a50fd81da2f3a004c323141208e493583110466002401190fd250a2e8401f803d17ea49a45f4858723054a1610d825f0f062034847881b034649fe93f804b007e2eb293fcbb7007a326287ec50309e2302c5e7821b007e10dc9428d1e8013282411c926b0046002493490fd0b12460e8668f6da2461dca004c3230632282412a926b062208cc281815709e2056484c8437008e05640ab90990472008c0aa80091eda460c93f821b04be1e0c406881b2537313c0a28c7119ce4a56163911ea4ff2fd41ea927ea30705640ab909900f21d043a190670f0a097c10d8bf50b0e49c41cd4f6d9816347c10d841b141e07ac67e400982b2055c84c8f6d00a601540ac8157213205548c1800902724a541638ceaa52b014c004902d252900262f78be5001231c294ac5ef17e2339c004c21b083600228c1c05300aa34fc642902d19f93db602a83cf24fe460c7b68d3ea4ff0f3c7b68bf8a307086c12f8783101a206c6858f6d8b8a3db287ed26917d232c412f8783101a206c64c8a8b8092312452cc15702aa051464a8c69058e04e2504d183151649fc9498bad06220c8c119926b14b249a40118a0921fa077c94a81f319294a662919238a52b008c5d690fd03fe32a41638c6900a64a5403c83e1028a326494bc04918914a562d4857d0a0613e427884ff0e8644a43c28807251e174460d83cf07b63db471850fd8b4e17142dc8c9d195201542be83db21f928260ac8155141208ec0738c1aa5272eb40f081e903b616e4654527f951649fc0f081e303ca076c2dc8bc6a4ff49fc1888323046649ac8c18a590bde49a42c481a30ee6203c30084190f0a4a3c0ac815501ce30ba93fca8b06220c8c119926b230629649348be91742078c93f8be90b12008c0f190cd211e200c9498c0303e62fc2949c5a90ba20f841ed8bf517f2300402491b5251b2f840a28be4a4ff0c44191823302b2055493f8a0895170c44191823324d6460c52c926915162fa494681e103ca499c601528d8b1200fc2f7802325264332545c4f10a0649ac01f843706220c8c119918314b217bc9348a8b251a16240d192938ee6203c9388600a51f08ec12f528d807e3264942c41b00fe283a545c03f03c22a2c9468c989517078401f81e51516106c9338d16951707845454a59a4d2140c2788c0b19624a3c52c8bcf007e10dc68f841b141e07949424a599816008c0f181a30ee61d34605850309e22962947cc0b0046140c27881e103461dcc3a68a59886a356420c850309f213c427f815902aa29644d380a50192039c61e5183a4d60c4419182330a06055c0a984f102b2426401e8047086e)) (q (ReplayFast.packedGroup 6 0x35445e38c0302b2055c1c780210046345c5f28ca9008e3174683815902ae0e3c0108023180635445f28ca9205a33d2683c14518fd2f961ef8fef17c92086004859109f213fc4108d0703e61d3c8d884a7097e490c3ff4d07801218e468351318c722f62864c633181541ae0a28c849fdf41848984e29a52a31fa6aec02500562fd266fc1e31929334686480a4999307cc5d94c0185ba0a9a5f6c029004a2fa25f2c1e31ef50fb65dd83d3176d09961f6815702b2099484c87738ee60f841f18d0e8ee72efc1ee8bb684cb0fb4041815302aa2f945d08bad042e07947f7877317861e14132836d031e154c5ec4be582ae05641f083e307b6343c6a68d2f071a46d40108c790092051462b47259ade1d1468943ed810633440f4815902aa2f940128bed18020fb42d6903521be059c21d843d1962221c60d43ed83d2171c28184f909e213fc71883ed237201440298d3f185631d423d8725058e07fa652cd0b206a3262600c02503d2171c281815709e205640aa90990862100c6008d0b1a1e16b486f91ab087a347c4438c26980300946008d2f0b5a4a0a600c15702a6056420b847311a628944b685ad004206bc0238ae7020e314a5f6ccd101062f940ab84f109fe05641c78bed1802329484c8cc8980307a41f691b900a235bc5048c3297db00240418cd117ca171c0a9815517da30043208cdf0aa6063c1c08c9499bf00240418cd117ca30041c7815702b2426401080471aba313c66f8c71828a31c26b0c5730c1d35761c781e91aba200c833906b106e051466f8c789abb1d1465185a70b5638a46cc4c0197da0e3c01281e902ae05642f886350b7a30043a0912920ce201c65e859d213215e469588371946130c2d58d5d0c963582835c15702b24264010804718ae20dc6274c01804a46bc03c805319be282460b4bed83d2085c7f783ed0ee60144029878504be08e466f926d182d2f960f48c0120d649ac5f4858300522f943a0912920ce201c93885d117ea16a42d583eb18162fb425590b2a4e32fa4014858321392f9603c805317c949ae0f4906b071e055c0ac8021008e2f840a28be599be2f92835c15702b22fe483585ad00aa42645fa912580564a02835cbe917f240d602a903499a344946688bb71742171c0a98155177e190441b84170f661f4c5d9845d0a7a41aa934c08b088645c2892cccd0011429e02c91729c5312ac8394d8983ca3fba668cba1010600240ab815919a1338625590a699a342645d681e523722f3c666c63517b13326010804709152fb60f48c1119720fb48dc80511b32282462148d18b7e170c6cc43bd80aa0ef204dc5f121d1020e4688cd517da05546c4808319a233242d6809b176200fc66283d3198233348ce8837252a33843d78c6b21a2016c24e83bc8137079c6488cc1008e312c0aa9295013533460418d8911a233546688bb103ce44946488047189533467148cd0a24b079c6488cc1205a026a041c8d119aa3624041912517620f8c6665125807e33141ee8ccc99bf055c0aa84ad0275020e4688cd51b1248540118bed0a06054c2788cdf007e00f401d8cc51922312c6668431106e105c3db8733034a041c491808312d9337e4688cd51b1248540118cd11762449466f8078a42b16042c18cc50096324266fc741211e419c011909d198a012c66f8c90a2cf06d4116512582ae055402a8053199231ac2568143058e330287ec1e103ce33048e48c909b13055c0ac8d890041337e0d2847f08fa312c1408cdea0d70e040c74d89999a234466a8bed0a0613c41c6838f198a10c466483dd082e234c20188370f661f4c20b83dd01da115c21e8c1e99c7055c0ac916694c3164427884ff092244944d3c56d0c1d234600487b58c72338a0dfc3f70dba17b2026c5b90bd900269358009009a3314668804b00922fb466c8c91043a312c18883230466140c278831f086a333420c847d19be0aac1408a6081370514635404d80122fb466c926b06220c8c119850309e20e542c3841b086e013410e8c9119a2011c1ca84f109fe026c3da81bf0fef168424847b583d6330204dc03d1762011c188831f035e06ec04d83e107aa335466485b723621fdc153409b835e011c625803d17620e14011815307361ebc3da88d1144a25b4039809b25091ed60238c4b007a2ec40ab815302aa05146358cc1223e04ec16c84cd031d01362788503072a10dc0048bed19b2106c9358311064608cc02680470f6a33023fbc3cf224a33423dac7b518960a6487e8a608f6b0e54835404d89e2140c1ca843700122fb466c841b0b0e49ac0118311064608cc64887b517620134660841b02aa269c2c3839f0f6e1ccc0d1807714f648546358125150a132466847b59922054c49780230076312c0838645834e4a1c3bb4009a4d60c4419182330a0613c40048c0724e210dc68d8645179600f493487b5010234ec6aa841707a229ea3dac00924d619145e587b50102124a3dac00924d619145e5803d195a49c468d8c0700461fdc6c487b51ae60f746aa47b5801249ac3228bcb007a32b49388d1b180e1fdc01187b48fef0c8c18c81e103ca35cc2dc81db07ea1fdc12a4d899ef61ddc848927e8c8b00241888323046649ac9388d1b180e008c0099291195a011c62f86451ae607a41f08d89141236148b7c5a921dd36260048311064608cc93592711a36) (q (ReplayFast.packedGroup 6 0x2e843a7850309e2221c218800906460c44116888f14221714530c0812105284628184f1086229845418a11151a105c5f481e518052a3668b81e5193129865308a8d082e020453d83d107ba34da546cd0b0876347a447c15702b200842b585750c1d1d3e109888f0e9e2a32447c03d24f51d3e44387870e9e0f74601821719511d3e443878702ae13e427f81591756223c1c785c5004200ec6058217192a1d3c253907321060fcc25f4c0b97d2300c6058be103ca45ba5d5c8870f0e055c0ac83b317562fa46018a6103ca21ec5138c57810200825d5c217082e32a46589117235d2e860038323063207d42dc8ae7a306076a546cbfd042e059a3c3c78717e92a1621d8a59882e2a32447c50309f213c427f8bf9042e38c2443c15702b20e3401f8020904301fc01047c187a2345a3c3c21719311e0e2d683d708e51d2e01e8020873307dc248426581da30ba053c6351ac9001e04182651042221c00380090c723592051cc57028a31e2003c399150a029c04182651042221c00487c1000e028c20b8bf914b22982051cd0b087618cc68f4007814e0e6454287c1089a020c1328821110e0024281815709f213c427f8159071a42643198a6115ce38c469f81e3042e223c3c187870e96423c894819f00f2001c0518021020e01246294ae78a0613e427884ff02b2055402a843b087a32c461e81e3042e039c03c8239224129865308bf8950b055c0ac8bed213235723e0c39910421f045fc83d9010609944438a850b5e4a2c6054a85a1be078c5f48bf1203e3d1494647c18732029c04182651042221c00484170f82342c1ec86331a3e46ac0f18c9919ce407c7a28c708f830e6404182651042221c004832302ae0c440ac9099045a18cc0ac81572132140c27c84f109fe2b9c7188d3f03c6085c4478a850f0646dc847905b08fa1f02573c63902b2055c84c83d9150a085c65e4a8582b2055c1c68a7d075200821ccc08304ca208444391310011029e004808304ca2084443815702b2029c5d08399175a42645db863315092a361e8803108ae46843e880070e960292542cbbb07a200c40ac8155179e10ec2d79269235e2e943e887cf01ce419c40982391dd60e6a1ccc083014e2e844108bbb04ca221c0048323062213e427f8197042e08b41cc81e117663d142538bab098a2f5424e8633151a10ec5e74399814e0c441918197045a2e84041821710422eec132888725162f3c21d8cc91421029e004808304ca2084443850302ae13e427884ff02b20e641ec83df236e2fe4685847f2132314c71881e3042e029c44786331a7d223e0ac8155251e097c8a48c2a814f00943c1874b211e029c083819e8733020c00482651042221c0ab815907322fe402a888f03c62fa484c8d5d17ea18cc88d8a618876302a447c05502ae05644478be9213235745fa80790e821d0c83387d3073646bc2ab8c0b21be296621e8a0917b9223e02a8009005201e43a187d3235e43221ccc08304ca20844438009004a0e640f18be5111e342c31991ab1a3d223e530839906220c8c0cb822d111e4a2493a488f871a055c0ac83ad00411f062c68d428733298404182651042221c00485030646055c18884f909e213fc0ac8399045a38c43e081e119be3d142538c69098a32e424e888f150a29640109297219d1f068d58c848733020c1328821110e3fbc28184f102b2055c84c843114c2009402a8ae70f761ef43e090670e961f4c3a39095014e01e40f0906b08760e648a1cd1f08f6309a835c15902ae055422a850b150627ac47385230042150c0da92390fde2bb417b875d23b92b9e530808304ca2084443800903de450c80f805502b2055c84c8f450c6631c48d0843b15cd31c66388c4e95cf41ac573514380aa05640ab9099004a339c8a187d122fe1ecc3a69095184611ec67e91af8876115a8bfc15902ae42641cc8ce6a287419c3a5839b212a155c61183bb08f610ec67e4a61804a020c00482651042221c2c88213042e29843a0873f0e86419c86887d322fe18cc8d781e103f2450c67551af82b2055c84c91af08ae10ec6758d0b24c6130c6a151af9a3e33f426192631b2945fe28184f909e213fc7188c9500aa07cc7a284a718d21f6465c5143a35600940ab8159213218cc8a18d1e94c3020c1328821110e298402a805318ea3d146754a618106085c01282651042221c03c8a61193a3fbe6758f45203e318e63a814518a5298604181e1042e099441088870012055c0ac8c6308ae1f3c86883bb0b5e298484c8c858c6632c2631c08303c2085c0ab8159087610f4530909919624a4c1288c1a94c3020c10b82651042221c004850309e210c43198a6115cf32c467e901f18c52986109814514c210040ab8155099218cc09d8c8494c303fc3198a611add221e281815709e205640aa8c03178e354469b83d91fde221c10b8ca9213210c420188d30042011c62e81451c5233d2443cc03178e354469b8fef07b2140c0ab815309e205644438ca9213210c4201896d14f6234c0108047036a31740838ae6910f3fbc02a83d9004a05640aa81e3235601e46bb87410e9642544438c349fdf01541ec802502ae05640aa84171a2e426465481e3042e01e471687430aae1e1486f843d22fe30d2410c26510422f1c7f7815902ae0e3c010804918ba051463f91b51ad13fbe04182651042) (ReplayFast.packedGroup 6 0xe740aa87b720ce1d1c40180791946014402985ab182e310c16a911e98eb17c4325859921d1307e4058c4918d2011461c8cc5242a03ac60f8051237931a64398c5d871e1d52624c873071e008c3aa4873901601c461c800910e6008c0158029004e31242168ca5189e167411581c5052e339a624c15302b203141158c991892457423f840490e731d44398c39001234bc02a80790e82419c64a841318ba31a264acc3900aa01e43a0908f0012054c0ac80c5042608ac3eb816698eb21cc61c8c750e8201e402a8c8380a203ac6154c75a0ce423c641839d18e9320e0388c390012140c0a984f909e213fc0ac842d22ba0314202847d042608ac3eb8e31196a01542d6857f00f2456489f4c75987200246528d0b032e16b486f80eb087a306a439c043008a30e40aa88730e8201e402a805318ea4a546754873987221cc6524c798fae434c1dd4c7184260312634c42d1a1d306e0a98159184e306c216822b0189317e21684029017001c033880a98bb16041cd43c7878e35ea62bcc1b0b0a32c2625c44321bd30e600481e11872315c62f859d185e001c0068c3d03860a5c0358c4b03d2341c62e4c4b9872315c0f08c5f185e001c0358c4a98bf317c66a81e71921317e0f481e31951315e61c8c0303c2029c5d88bc7185e07945d64c4b987207846358cd503ce32442ce8c2f000e003487e8145189530f667a81e9198130e60f08c39185e001c601806701e130be0218c2e9873300c8988c390c7232f261cc1e30f691cbe1918319227647d4253465b8e5e196a3e0c7c11aa130be2ce822b0381304603e8bfc8f831f0469b4c0b801a00e40034c0782ae056493c4c0380c22ff60778006801300246aa4bf5879e42725e5c3cf1dc11d2e02a802b2379089e1ea83ba8013089c00480ef180d089e5e5874b19f200246038bf5008a0e341138d3b0eab055c0ac806f0041089e1138cad005233640f18bfd1872014403c873f21a210f486f8585077216c46c284951b1a3644164875497eb2ff461c8227195a0024603850306460c440a984f102b2346c217803717ea34ec21e83d1045e33640628c03001a2f2c0f18cf921be16b42d88d731b1a07cc2534bf5844e32b468d858f006e13c4281842f17fa30e40048c0718062f2c1ef805117ea46f2601c3230622054c0ac8039045e03125fac1e1044e32b40f38d7317ea33e25f4c58f006e1dc63b890cc8e970f7c5f48d1b1ada320c23f8c0a844f055c0ac822718062f2c030874b21320e3c68d83d11a75300e113815702b20f641ef8d3b1a3601bc84c4227844e019c030806f00d630e4641927319b2300c5e58cf9203e302e0a28c5e98072f2c6b981e91a7635cc2d68bcb087a289c86f8403080a009c23f8c5e844f0024603804302ae056484c8021071e34ec5fe8c39087a236411381ed03de100a113c15902ae0024603804300420e3c69d8c39087a42640778cf9094e089c6018f450805300e1c78d3b09f213fc2628c83093a23c25fec00901d6301a004c099001230e403380068e97055c0ac874a80132ff45e5809900c200225fec0c717f302644054bf59e8a16e427c84ff00de129c841907307e212fa5f4c3d907c634ec6b98f631ad92f762978174975744b41cd4ba1808e49ea573c06701cd2a36269855494c33d9c508d04b06e5223e3a7843f087a34fa410c06f22e91df63be87a68e9f140c27c84f109fe30bc61e843b185511ce1eb8e6884cb14bc8fe9047217d09861ec91aa814f001c05380671749029e06380f0810700dc2c7888f1ef5001e0038265014e0022003c007110e020c0ab81590e9e09840f081f503da11cc1c7882088e711cc68b8ca91a6e105c01882170b1e43341e8888fa0c20e6a239c50309f213c427f8787111e20dc23987b70b5a1ccc6c48e30911f342c64c85ad1b12160c7394261800e221c4478a1104c21e1e1eb83dd1a150986508888f04ca16fc0ed82390e9e1844003888704c2342c8a185ad00b2022c21e917284c305640ab8787004215ac5088083111e09942df81db0472077423d874f0a0613c4003888708620024188815309f20c6427f8155082e20dc43b87b30c6a07943c287d308ba14f40c7836d0706098425387b905b2084c26281c500591e1e5088083111e0024003888704ca18cc23d874f06460c4401e822d0f0e105c41b87b30f6e1f4c39984571b12306c21e8c9c9423001c13285bf02ae05641c78a6100411e1e01e8787151a0204506488f8012140c2788007110e10c4132863308f6020c3a7832302ae0c440ac8d17082e223c1c78021007a00ec1168ca918ba085c2c792a31ad1223e61a88871a2e055c0ac8d3707a210f44738c5716ad1d3e13280090e9e18cc601474f810609943a7847b17ba16fc0ee8007110e2fd4004815702a605640aa83dd111e167401e81c300420e3c5fc843d00b2420429e818f05b22fc2447c88717ea0f745ee815702b22fa40f2888f00420e3c5fc843d10f5223e5f481e5110e2fd401d8be117e2129c60885ab21dd1d3e00381f117e10996281800709e2221c218826506220c8c0f6822d001201fc44742659742001c041815702b21d3c5088bfd1aa209941c79175004208e401e816703ca2a0e7b68d8884cb2e845088d511ab2001c4438d0f17fa020c69783d324d20992508c00706460c64508803d19c62b9a508c083000e))))) (q (q (q (ReplayFast.packedGroup 6 0x15943534d13865208242bc4d0f80d64212685c1b70461341e50890be99fb412c1b74cf9880e0ffc031907299eb01840eb4cf1874210ba675c2890651339e29c836b0e15338608a816c99bf18bc2bc4cd98d2a15e266ac2092381333639d837299930d040618232998b18ac31d4cc186c60ca265ec1290a5205ca65cc4fb085d32d619e8115018605b20d8c1b103fd32c61029044848318441204cad83a615e2347c6850d1e15e2654c33d036e08141174ca58c4a18a42bc4c9d83c638b264cc3d12341325637690ac990b0f5c8714c838b5a44fa63cc1ef235931d61eb918a97d319a45f447c18b523ba2131c58d04c51cbe39787c097cb00a45f2422780aa089a210c44f084131c62949264837f16540df4c698a5e478a631c33523b9315e0f291b8989f079c81a478987161e22230c38b08c109b60ca826c8e5706543954c11866e304237cc52f0df12f861a98be0989700dc8e144c3806a130a624c38f22191f6602d87d89887110c2d7823b230d20c60258830987307ec7a94c3587f64692613c06f2115308e025910a98370d6482488350a5e1be40b9866f023612fa608c50d24bd300e286910924bd3006286837320aa497a5fec50b17e30cd42a187cd24a52fb6089816c97d309bc08a8c008df30d6437c4be18a4e47625ecc53306ca1c1a5eac5110aa92f3e2908542977719a42464bb78a4604a4251904109be48da5d8c7151ec12eb619e8153016e413c277816c8eab179c3aa4ba9824641025d2c51d0a16150a55dc62b0e1a3c92504d0b102e5234618b830b045d223e294812502e521ce2a190ab0df1202e29c836b0e0d1fae85a8544811b095404691e68f6b0c5c18587878c1a08ca3b9c3690c561c1224bc4970f150b4e1b585391e4a1c1c31382d28eab02dc1a081a905d2414c0ff831d00f601fc151810b21d91d3e1b58f508853108c21485048e8707ac253473f8b32026a15cc02b218d0ade15c8301056d1c9603081f50fd519ee2da86c50bd910b602f909a87db049409389d0873b055c0ac839c84c70a040d240a789a21b9a051c67b0ff90026051800918062f0a027cd331a260f446a640098012013c0318bfc8013028c61c8263079e013c1f58bb707e22f1c1c78755014e01045d4800922de2f3a004c0a3199a0022131c0a3009e0fb405180a7001245743b980a3009e098c1f6cbc710e63172131c0a30012029c8ae8bb7009e0e3c61c87550b02003439288030e8a17445e785ab216612ac5ea404f9806028c21682630012029c8ae83ed176e16045dd85ad18722efc89f8803100243440278725a0ce1604011909c809f028c053873f009e1c941dd473f8e7e1c9621e87248e7f055c0ac88d900411cbe3c38d2f07a6343a131c2630146300c5e3442d9822098c051842d014d1c960758ba4885b2f1c5dd85ad079e30e4004815702a605642018bbf071a01142168021018a013c033847f042608ac5d28ba9175a10f40198c7884c7028c004826307fa44c2131c5b9001218cc31c80a304c62f640038323063203a40fa825503b5098e004863301460c8c18c826322ba01840338bb117762efc5e78bb7174a095444783d104762aea131c0a300c2029a051c2630e9e46dc00482630e9e0f3c038872f22ba11fc00380f100ca028c1ec8c6284c71cfc3da872504c630e4004880b0e9e308c64e8029141234fc3a188d11a151d0e61c800902ae054c0ac838d085a0084062804f00ce084c03c8c2b0e8608ec89148d1990600a403c874120ce054c0ac8be911a2470a3a7c38f0e4a1d5239fc2630e7e0094013874f17da2f8480f8bf08e9f002413187250e7e00a401580030f6a1d3c0b380eb183610f48b88c848e9f002461182628e7f2824405805507661c941318c390012308c07580790e7e434462b8c270e9e223c2c28d58984f015461c80790e82419c004815302b2437c61385af04260314209842d2386347a611c1ef185d307e00c857891a3104c63847b580121ed41314725801a008c1318c3906460c6439285b91412234460f825503b607cc6758cfd184616bc6254c278e821cfc84790d10776155c2d790cd1961307e0068c1781d6001a504c2630c660022468c00d000e0114397c72f07aa0f7c697472f9a160f64687472584c61c9467884ff001a002427c81f31e8a18cc39784bf20e121ce00687788e4b00348a943c783e646c2131c0710012202c13183cf22ba1dcc131880b00120f3c8ae8d1707be35421cec0430041098e131880b02aa1c941c78755073a33d40298e28873b098c405839d1a2e1c941c78755008632a42c783c68e4b0e7468b802b187200240a981591a6e01543928ca90456010c062841300f235443a09067073603ac2ab8c350e8f10f486f4725873a345c2c78055078f00ac61c91bc873b30e4004815702a605641c68045085a0314109822b195200a43aa80211a6e013c033806b00f230d463f87410e7e423c86890cd0b0a1f642c68d771afe23441e3426390e6202c61c8c4918d2003402280410086307c1ce8a090e8e160486387451946175465885ab0d5a366467e82c921ee08e439287b30f6e1e143998263034a0db484647258e8a130c6ca8ce10e491d1e0aa929a873b01140218041071e30e4004839d1932313c613858300a201e43a09129211e201c0d285d1050216ac2d48d231a4e31d468f439d9872) (ReplayFast.packedGroup 6 0x4c1e2bb85710d4d3fbe41a9049040a0d847f7530186aa4c02954c65f255141566089055241d4bf60aa92fd02fd4c0e134835902464c0a982c12523fe223a981d28121c54c063c982b093f7118c60d49cf93f6273a87bc35121ed4bfe2d0866ca5fb03e419442d18a2e122a07cc2d101f14bee2e5923281f303e4329827a97db09a415ac3510569030e1a080c2817b145c1a080bd17d949ee1a9927aa5f314dc89952bb86c24aea97bd1c7242244446119033086d47668ec8172a5bb0d6c96e52f5865a0a12979c66f0dbd436e2e090daa5e3438c33b90f78ece1e5c87b52ef86121d92595c35106b22caa184c20306660c22664c60d199143de13490f6a37301c40a551398aca16748e0477b8ade44e213fc359237247c210fc77b061209fc10f5255a1be495415b42b384d20d1c86f9255056545c62f19170a5db025420852db8d124b6a975c5150a0a109424852e981fe1242327c64f0cd91e4619a81070f22318a965c35f0e224b2a94ac35925294a161a6928488db11b432a50f386a649ec33e812721e54b9e36092e6a4af09a492b52e78d9a195276bcdf91dae051478952e58de209e419452e3a09220d47f752e1865a4b6293dc52724f54b7e8bf8c62a5bb0b841c152c7824e4b1a96dc4cb22654af695e87a0a5b30d341b952d78f4220d48f852d5868e0d3459552d3824a0522968c5e90c854b3e32586a2a59b0d74965c2eb0705433e1b290cea59316dc2bc51fd861a0b5a8d2c0c706c70d8c8d2510da3fa1d7a125c70d2219024e1258092a58f0d4c33e90f317c14b161a5836ea587010c2cb81c2a58309dc95fc65f1ed54af68248bdca577412441a9009063a3fba95cc5c70c854ade2cb8230a56b199432f8cde9fdf0d647f74cbd86a232f2959d12f23f21c2a958c75d02c147ee02588328f231d7c3c88282856b04a429482b523f605ca957c1991e814ab62c9866ca5570d741c152a98cca15e2953c0431e9d2e6e0f281e31ba52e4e1c9838d09112e3e021804105452c7e5c78b1f16552e3e5c78b9b0cf22e4a5c7c6770cfa2e3a8dbd1b70f414a96197821e99bf18b466f52a382621d3a950c2a7008e0a9294fc6a51fa54a76297835902e52f761ac8bdca5370eb408b9074886f145421b84fb09214a5e01f8432a52b0dcc82590e2a52713cc0bf529187821012946c20b015e3ab28eac34d0a560dcc39c91d493f7049c09189faa51713242319289874241d2088c111037706ec15452878b861a9a942d0710df54a0e29a870a9c673e1478f821d1c65430e19f8ce1022a430a940d1fb0561371e0f38dc6a4ff0a8c8f181c0a4f719f437e52798cce198465651558de6455293ac463099249ce28a83a1091149c6098812b004149b60359262a36314548d8526b86f24872691c6f11a45499602080430551498e12a90978b7e0772712c515212d024e0498e24817f146419f80bea3af19e48eb525f8fc2127a90ac46b0a09483e1978374a3ff1d9c8fec759029147d63348d98a3bf19a428b91dea187478c86182a2a01314bc1ac9049106a40228f3c365241d478e15185a1054d33061378cc0a3bf04548d851dd9006173a8ecc7670eb2051a8e1c83d0df942ae85586e0a38307fc03081dea37b350c19451b9907a1dac44751b7906a1be28d8c4cb209946be29b817ea35b179437450fb84de43ea8d5c515085d469629b813502fd0de61bc883ca3430d7c38a8382a317179c32150b18c4642c28c3c4fd09de122a8c1c53920a145fe82a8372941314a450450fd867a06d487e4d559aaa1d9a835c4690d06198432d4c3d86b214bc835921c964f381c0f28dc4963f2c9c33a8b1e976730f45d9517587a6378a8b9c05f027145c62ee8578a2df0a8c8b0c31d045932d628b8cb4a2b31dac41e86f8a2a714a41ac8be1025241aa8a4c35723e1450e1468328a27f017c09f51318f2e0ada891d1f9225e1c12890c2550b7e445e03081dca22703fc155510d8d16202a885c3670f5532a63058ca8a1fb02f411650fb826a0b5a87bc1230569338628b8ce0a1c714bc85f50df868e0dca869c1270cfa0ada864c0ff2191361629c836b1b09433e34e870aa19302640ae50c7a2120572858c603238142b641882a8a15719bc30886fca11b06a4118462f8c5e42a2844c60d04610b4e792862305a5363631785c319cd36166c68d8519cd420629591dea0e3333441f506ba08e05ca804c6f9201205ca830c20506d218ac3b985c31a5d40d63158f249fdf48748448bdc9ef7106c7d44f6189d247fa7a9c6f304120ca26acc6110c79030e0618d589ea31c348894eeb87b63efa072c15704e21eaa071c0e501c502fe08880be9dc30e8492644c38c8e1abc2614e7380d6076a734c10b02220082678c51519e138b61a58a11111d38a61d084329b330cfc87d4d95a09605d26c8c33d063a0a341164d8d90124214033874e9b0b3824842806b02fd35fe09381489af70c74187832301ad35de18e830f0549038e0718020939f2c7c09289ce8cb709cc32a44c38cb6130a6b9c2a5054e011c0e04d6d8d1245826aec271004132e628a83a1197212226acc51902d935563ac814a99b31a6c66c4d2f9a5e09526a1c40b081a084269fc045080d035e06b83289a77010c73a4d3780ce129a697c06703b9349e8fd82b69a4709cc1944d1f871a0e3c1ff4d1b874e19ac2d24d178ad2)) (q (ReplayFast.packedGroup 6 0xf641ea8d108f0f2f041e88bb88af72a2c1e786d1059615ec5de8d0d07be34c2368c6d12072014c0238597038202ec3c346d1a072165c1e78053062613bc377832109fa1b442f685b30f0e30bc96190a50c7e437424682a70aa64cea86eca8b0af60a6423e8ced178a0f646a750a580a61e1c617850109de10ba3c3c0530a0213bc3c3883108611b4681c8a8b0af6014c27784fd214a47ec36893d0a14b0c4c277832109fa19a424686dd054d1e1e19283130f0d40e681c8a8b0af64f6c5e450398af62a2c7a3d0dd17820f6c6984a8b80c22a2a776cd391a320f446a94a8b879e2a2a68acd151a6a0f446a74d9780a60c9418981bd038616741194d258d5a1abc67493e11a4934166cd86af1b2d32062d185fe8af715ec2ff4a8b80a63bb22bdc3cf00de3d1a2abc5972591014e02983cf20f63412029c05303d633ba029d3e903d607bc0f681e10aae4dbc68285c50bfe4f242bd903900a617444019067214a33a2029cd19190200ac20a8053151540e603785c52072451a9f5ccf719d243bc62651478b8a01bc8a34d059a0a07ac67650a5805642929b7c1eb26de167467d536f9a0a07ac67685ff8de61bc41c7936e8aaf4fa468281eb03de1bcc37885a72792155c2ff8d391aea0e3c2ce85788bff07ac68293e90b4e4f242ab86f30de216a467d859d0af20e3c6a086351a95155e67485570aba00ac20a839b0f66203c2ff53e983d607b45da4d0583d607b46828bb4969f2d3c30d8ab4a7af12bc9f453798b7e1bcc377843d0c6209445d3512588fe4de2682c1ef1a0a07ac67b4d05a24a4f242e186f30de2168c1c690e907b616b402a81eb03c233fc68293d70baa200486883bb087633ba892c3db0b5a01540f581e1224a33a29f4c6f10dde170c16a86aaa7cb1bc437793e4a7cf16b465153e58b861a829f1c6f10dde1b249f152ff9006419c97f53e18de24f829f1c5c109561a8297fc58125fd436e6a286af1a8d0c9e19383e30ba10c9e3798501064e13dc2778d311abe436c8498d62a5ff0f848ad46d58de20a6436a92fea7c30a6497f53df87021aa29eec5bd1a714f6e69c83d91aa54f6633a8d9ea5931bcc378838f259146d603691b4a7af1abc679847d1a014f5620d839aa7a734b41ea8bdaa7a32f1469a83d51a294f3e68a83dd1a9d4f362568fa4a7974f2c1eb83dd1a194f2e69883d31a214f2637986f1071a168c2bc53c78b0215fc6924bab882a161c5d5845ca78b08648664e2b843238aa9e1c59f20994f0638d82e725554efe1e884150b0e0eec000839aa28b14548a28490a38714bc1ab8f670c361dac8e153bd979e42d486f53bb8c1a18fa9dcc12323fe42fa322c58f0c894a9e14c92a6896712cc8f053b79c02400c1ec9016a76b400c7f583d1202d4ece05c8432a7631b1c36286bf1f911c8e20d80310e46206a9d7c3b5168d4eb68849042a0e341c490453ab83323c7a276c4fb09da12229d4c4f30aa94e9e28a8488a74b048c1a88d94a09b143c263904ca747318c8ab888ea57b4af41bb53a18a8a333666687f8a73f0dcc9ced30d0f514e6e1b48704a73316dc1e253978a8e4e5685a92d8a7270d648f85391865a0dca9c7c51d0a854e360339266a70319d4252525386ae21ca754c1d903ae1594754447380b211ca878c3312701420635b90f097d30d5c8404263867e2fa2019c03304c511b619a925284f309e4236538b864600242fe83110465446e1e8911a976f19e45db5389867e39a46ae82aaa6ff0cc49bf52e582ae4b928f9c52123e6150a9b8c4ad26e14d161c79344a70f37741ee8dfaa70b142c42c5383866e058a9c0c33714ed29a66088a68a6ff45fc0b1537d8a42148c28e8a00a6f711fc8d5537988fa0a9a9bbc34b111d4dd61a58828a6e71fbc2a2537180da0f2a3b1c7630a894dbe2e28578a6db1234245866b26d701141d8536986b232529a1cf550975083e10785fa9f034d0c7c0536789f613b42465313a62620f29b2c521179e0d348f9d1f30fd94d8e2a39361a16a0dda9afc4d708094d761a68c94a69b4d34661535b8a1228e29acc50b12e54d5e18e826f1a5d4d560088271021e49fa670c33f19c1493e2f6867b0b6e493a9a9c4672079050e2338142a6a301dc0a5532d84e64cb29a7c3e11fb933060aa8cc098030cdc600534d976a07a467b534b8d9a0a9a9a4c33102c54d1e2ce860ea68b171492d4e598432085c72c53439ba207a47e353418b26165c152533f865e26aa825d04b241d4cf61ad835d1cf1300e19b825d18054cee1c0871e90e714844394d618ad2358299cc3551b294cde1a4889e934b26946088910a66b02d4010503d84e240f291bc50b124d3c662ce8f18934f15944d341718a4648dc0b85333807e0ec2998c66b05494cbe285850912f94cb63318f6aa65719ac15544799062122c150848888e311e42384d13867a344a7bdcf7b1f8129d659f8a751822259a994c75d18212ace1aa8ab2a64f3fcc80783db1bdd4c9618a830b05554c8e198832f12711d8e3b181729b2b148c91b817299d70d2c6ca4291852233aa7a5c6ef04de3d2a990c17901f94c7e18e830f05554c762cb91a2a63714244f753198a122d0298bc33f02a64c566ae8328a6271e7c2a24e399c72087479353118a460d2c2a2876302e94c3e5088174a473148c1a59238a61b1e7c2a3530b8b8e18f2984c51d093d) (q (ReplayFast.packedGroup 6 0x10f4623403580ba028c852857b00a61bcc01a83991b0e30bc2ce860f181a084c66e841714b210f461f83bd17a215646bc85ad0b0220dc8338cff100607dc8ce8d050b99156631c8d9c877b0ecc37884f709fa07a46bc8cff1e8a16e469b84c5190e482c6cd849d11d10e6601a805d214a15ec2c3841507322f44015839b0f5e419c8688803077a33fc80f8f4518ca051464343bd97a20ecc3778d79080616b47748b5d077a33fc3568675226e366a1ccc05d082a17f401a90a50c7a15ec37983250de20c4c2cb8c39076e10f461f80e904650e5e9538490806b429402e83b3072e10ec2bd80530de61bc427784fd0ab230bc2ce860f006a482c46c88e70806105c5f99039073100d602e843b00a630bc85286f30b3a183c109867b014615ec01a841717de07a45f98ba3207207dc01e85c318c2303c0e18c13098709f4261403580ba10ec0298c2f214a1bcc2ce860f042619ec2c0857b006a0e6c83385d28cf7296460240358b3a014c617803500622f8c81c8bf28ba710ec2bd87d108ad1566852805d0c7a0e5e21d85af0af6014c37983250de20c6c37785970b7215e460f88d911f6239c20a84170bca0e5c47981db047209542ac90d5092a19d49f283c88ab31eec3de9067102a18842ac8415082e30242bd915b01d22f321cbc053185e4f4202ec05d1a320e5c68e86391a590e5e68883971a4210ec2e94397872e1876029847a8ba7017468c85970b721bcc37888f90af10ede5ab88e727bd0e5e02e8d190b2e34442bd8c29087a0edc3de8397198d0ede02c86f30de21bbc1dd83b90b0a169c2d884951a4243a469488d90bca1a821cbc8151886348431b8d2c80bb3444051857b0b5a0174614858b0f7e201c663857b00a607a46748bb903ee018425393c71a5234942e6405d872e16b4051857b00a6331c0f48ce9177201740fb84a7278e34a469285cd1002434486a87d9092a31cc16385d2872f3444029843b087a348423d8c28814715ec02983971a22028c628824f0f0634642d693c7076e2fdc2e8880121a2162c0758c288b17016421e90bc876f02641cb80a318a2011c6cb829719d1028e1cb83b30af6014c0518d1d185e16745fb8cc7076e162c201861d1a4249a40768c28876f0edc30ec6351a590ede33d8d10814703fc2bd80530de61bc42fe8783014621d431e90e909de13f43fb40a3872e1e0c68c85ad0af603fc1d9840301460edc69480ff233a4faa1dbc3970aca1e0c68c857d0b5a15ec2e8880121a203fc02987d918e61ee49f540a38f060ecc201803d07fe0e5c68c857d0b5a15ec2e8880121a217f402986f30de20c4c19081c312de34a469287d918e6028c87485bf10fe1ee49a58642814715f42d68d110ba220044098803070e348421d85ef0c3a0edc43c80a292df0ecc3c183ff0bfa1bc4321863d0d8213246e04783872e15ec02985970b16344437986f110ea15e42d9867b9a4210ec513458b9a221bcc37885db1a5a15e431b8d21087621ea1cbd0a50af6014c37986f10cf6162c2cb93e1072e03fc8a386b9a30e1b54677458b872e03fc27784fd0fee0e5c2bd858b0cf6161c1cb8035214a0ecc2bd80530de61bc46a98415144a21dc1cd84030f6600f440781c1042645a48748d788cf70e5c2bd867b1aae4f6c2c58d528cf70e5c07f9187072e03fc852857b00a613bc27e84910b161ae433d8783144a135c51b478380a615ec35c867b12de113c3c1496f92de28b426a8a2a92df135c2698a4a8f07290426b8a268d7313242638a251456113c513467b8d5a15ec02986ef0cf61ae43c18a2909a6291c2278a3c8f071bbc33a8a3109a6293c2278a448d7328ec33a8a328cf7168402986f30cf630bc307821327ca36046098633150a366a33dc6ef1aea1ae41e4458b8b5a43ba1cbd0a50af6014c27786ef09fa4ba4127848927aa0e5c20b8a2510ee28ec26b84c9146e28cc33a867b0f06162a33dc6f30de2165c9ef458ba7ca36021cbd3d500a64ba412784fd09de1224852857b0de21bbc33d858b12de17f420a8a2514760e5c26b84c920ce28dc51988030cea4f9c6c18d811b8218f24b7c053049e19ec2c5857b0de61bbc4b79039052e15942ce90331aea084c66d8c83100620148338785213a00046428d8722fa18c24b7c67b267633ec2bd8053185e2e8c97f8c048e97014c6c58c2f181d162e2c0858b1af919ee029824f07664fa433d936f0e9630bc2c58d8a8cf7407c2cb857b00a613dc18d86ef064213f41fe8f77146245dc33d84c500ba0b5c514817f143225bc33e8c888e9715ec029936f185e1d2c5e653e98b2e15ec02986f30de24f8620a8a2510ee4f7e2ed8578a7ab4ba49ea8d53203e33ba9ead2e927be355c2d68053049e357c2c5857b0ba2200c833915b27aa4f845e053df8af64f7c5e092ffa5fe4f9a9f0c0ef17fd4f5601893d4a7bf014c6178bff199e4f7c6ad86351acd4f7e2bd926901da30c29edc6391acd4f4631c8c14a6df15ec5d18c09005618cc8d98c0ca67703bc5f952e989de13f424891870daa3132630c053082a105c6308c2f17c5347e2f28d1ea5932f340f48cdaa3931b6c9ef514789de13f497451378de21bbc2e182c90d45437661d8d1d00b2160489b5039808e4722545c6db19ed0016002909c8da31b443c3c4fd09de1222368c053049e461a2bdc3cf15161b44165857b0f0e) (ReplayFast.packedGroup 6 0x7122ebc38f071a175c6ee8de507a237ba2ebc38f071a175c1ec83df1fad175e1c7838d1fba0f547f945518c5621b47b3889e809f15441c783910726013c35c85530a96153c1e88d491a961412027c38f071a1e1402785d68f0b0e3c1c68d148baf0e3c1c685d7276915461c78391071a0e4c3c293b50aa2153468a804f0a091e161c685530a96153c6968d2b20a11e0e7ff81fd1f691dc61f091748e970cec96546d58fde151a368c33927811ae62a9854b0a9e35946b390508cff0e441c6861d8a2a10c2300c5e507fd17fe1c7838d24f917d62a98fe48baf15342a890508ba71bbc29990508b9b218c85f88b28b2f13ec8d5457b807234fa160c2c1231d15762f885f504a9155e030917680f301441f18078898701540148770894f1adc2cc91068107105c04143798b1a085c7b6905a84bf175c245405383ca3dfa002c58303ca320a001c00519de097c029800323f6168c27784fd094d097e029800323f60c4c19091250732359c002c00300a620c4192831304be00141fc91e505950016679825f0006168c02984ef09fa0012193c3ef218107de16e909e800b07dc002425f80060de412f8c8100064f242dc8d3884bf155c02980030b46130c81c91fb05320de49e485a71062084c1c686f30de215746a28c550afe332c0f48327100a43a43c28d4104be4a3c0a28239185a31dc163921e8abb3204001455780060de42d185ff1779130e1bc80032792171467643b782b6063a1bcc3b300064f242d1838d0de61bc42dc90e906f210141db44a7853200121dbc053000620c440c82ca86f30edc00193c90de60e3437885a321d216e4261934d19fe0de4001847d094d0de61bc80531aea35e461782611809130e1db86f300060e3437885a321d24f242dc805323f60a641cc8ce51b0607a46ce84a780aa0de41308c850afe1d2a1dbc3b30de6000c1c686f10b4643a49e485b906f2014c8fd883106261bbc1908bcd0c1a1904165840526be134c23e847f0e3e0e0415343998aa647221bcc379000617f42d1838d0de61bc4874863c8147028c4184379800616e49e440a381760b2a02ec37917d1001681c848c8007000c03785c50aae0174038907b20e61324203400380ba01c400290a5000615ec0298d0d014634e420183991a7a30bc5fd8ccb082e07a45124399800634340518d39000a01740388403214a15ec0298415144a07a466540a380ba000c686802b000a15ec1cc8d3d0b0e10541cd87b3101e028c1099169094e3502051c59700a61bcc3788e7500260e5a02ec005214a000c2bd86f3064a1bc4189805d0b2e155c6868bbd18720e6469e8233082a129c6a083b701d2028a253c6371a950e6600185570c72352a02ec003073201745de40a3887e30b202ec00300a615ec6868d3900ba34f466580a308af03bc5fd40a38b021c8c4088d4108f630b202ec0031a1a160400290a50af6014c617805d17f6084c0188417106e1ecc833874d10064254616847b1a8216a42e68ced0146467486d439988ae129c1cc8bcc894f1b44031803d00a6129a22bc4570bfa0e3c02986f30de213bc27e863d0b7a15e42d0848900c613bc27e83f322ee1242253c3f3010d115e22b85fd071e0014852857b00a61bcc3788bc917a22ee42be85bd082a15e42d08bd30986129c7748559a196200a253cbc90b562f5c03784a7269a289451b84070d82190a261c6af17ae2f149f18bb488af17f46ac40a380a6093c0514005800634c40028d57073316742ff400599de000c69885571aa60e646af80351a2216042bd805320ca01bc81682af059231ec6b186470b5600146ad847b199e30c402b85cd1002201c41191290cfe12548598d4f07e62f04015918c800b16ac3238581070a17bc3e0880320ce00143fe439980a6093c35c40a38daa461a02ec6f3268d00d63578d6319de4f8c6a740038146017400180351aa60e646af84570af6014c617859d199e07a45e08cef007a467481c8d971ac6130c62c4457806a18f400180a300ba00d46a983991abe16042d6857b00a6333c0f48bc119de46742df8d630f721abc63d85cd226a1f621cccccf03d22f040fb8cee806b000c9ed85970de61bc401a83978b7215e201ac053002639d40018325062613bc27e823319de407c1cb400380ba028c2bd8053006a0e64319863708ae1054672800308f6311a22bc6371b250e6602e80530732105420b84571aea30bc6024457806a01741cc841700a6115c61786351829115e01a805d073218742d68415014615ec9648783087a33ec86e919d03ee0f243578d8a873300d42bd80530732115c6178c050ab218745ef4457806a0174051857b00a61eec6ba8cd70ba6000e2c38059087a115c88d87d10f9e000c406906721a23d949df80d30aba095c30047bb806a028c2bd861d0ab21e0e2d6857b00a630ec61085bf03d22e9c612919d03ee1ee46228c4118321abc79a87d88ab310f446b858a873300d402e83990ab119ee2df86308ab30ef4029847b18410e661cc805d077a026401a80a3214a15ec02986430ab21ab42e981e9106e1ecc3e9845708ba14f4354847b0b7e4de46129117007a0b646cb45d388f630da2acc099064a0c4c11983b30ab235d410d8a8714f62a2c1ff4399806a18d41cc45598b5a42e21ccd0a50b3a00d40298398877b016421e8c9887331bc423d809b11ce)))) (q (q (ReplayFast.packedGroup 6 0x20d43e586fb0dee0c0c1a688c51192231c2048497088923ce19c88f296af0d4c64a485390a611b252ccde114b237b243bc87716ae0afc3088bb712152f4e0709262976f142c8f9834d030623325c9c45111f12d5e28582bf0c22242c436835923e52a2e285886d1216487441c88930eba4e0a442c84b110a30444624a5987a6381a520c0b702d928ae001822e8dab1b5442c48f181fe02640af48e9a47e304246ec5171725220619690de90eb142c3c8484f8672213a3e4c34116ad15461c7838d0aa248cc1e986bb87b6376a2a8c38f071a3f543b88ff4857f154415f87c90e1a0db429e860110ea1aec5154601871e0e342eb860111c521d63e4855111f2135c47188590a16154438687c9057e0e341c9851f08a215043f7875d208603fc24884e910e9126646988dd11b2102424c919e8f9315443e4870d14b11f260a986ef0f92145c82847c994960afc29c888111ce21a43e485090696365245dc0ed033200b2440c53911020afa45bc1251b292206525886d11da146c284844f0a8a1fb4824937711fd1f2609288f08aa31f2452588ed17c61f2445b851711f2241c22786ef02a6414428d85450fda22048248550916f06043e448ad86d22902440c6ef02a6414429a8a8b089e147c15f85450fda1fe482487db0e7621b447f834b26223d9c5db80c7113e230490281c71126220412e920e90e3113c2a247c9857e0db4377853d031e0554545850711f2147c42c833117fa150c45687ef0ff21d7439d81630f92026433f47c98662058c47690df014223044498373209e4cda35cd043020e22b22e6c36b2455108619c82e723410afe46682bf0ae2006438a8183003e0d7c915813b17ae10840ee405380a63efa210c7150ae2179c35c82eb0c8218ac8e042bf919a061c2b5801f002615dc1c6839308420afc08c866d09210afe4668183003200743a588e90c56039c43688cd0e2a061c15f85cd10a2211c0678ea28b9b14f42858bd311811086466835f0e2a061c0c187cd057e15ac1c7801f0032004c00e84e90a0e1454913870701ce22dc19c874b234204e498382e523d2132492780870c86150407885fd0fda1fbc04c90490f921734434842110c917360098019010e1f341c7838d217e173443892fb117522de3e685410fda1fbc824875d10da304c85f83551ece22dc4478f3911e1304e423846d1129303e18791a097e71fb42a34be38a1223b2474c71506be2ec43828535260d1f3628f852310d11e462a083018f9a11b215fc79104fa0afc2b5801f0032004c2bb8a4b0602233438a8f390232060c09d88e917af0d94170868b23fa4b72474c66d071a0e4c45ac51509210c0615f8791119a292c42c83350602230243dc18310d91e463c888c1119a1d2c4564791916a1e4443d48b5857e0e3444cc60d1cf921ee15f887794962162427c2e707051e4644982bf119a0cdc180c18310da142c1c8838d0a4642fc3b2875d02c6026430e42bf8a7a1ff443d88e708a2234c2ff818710ee2e9c15f8889060222d40c18bd310c90c0638a8187109e2e9c79c88e90e96229423681990eb61e4482483010306223c432474b85b21d2a15fc35f0e2a239c0c3884f0a3e1bbc19d8183070621945eb88a508da1d6c82490bf1ece22d444c9227040a1dcc27c82be97af1c540c1886506be0cec1c181870a7a2e9c16c8bd3116921ee3fe871506be14f42848453089e23642ff818710a2060c434887b06760e0c5eb846d114e0b645e988b697af0d7c1c185230eb61d7c8248759217e22dc79c82d911e2229c0928107029121ee434852310a221ec2b5801f0032004c00e80c51116070460880a10eb61d7c8248759217e22dc79c813b11e2049470e8e1b03c6052a3fec7fd11892f4e9d28902974f142c284884e91b7000c46d4b57816e4162545c6ef23052a1e0cc825d1e3d2a1603b814c94b348ac1b5838f003e00641c9870d1e7214d434481390989293e9bb812523fd292e1c8838d0a2e02e42184a4581723382520c62b04a928ee29693b8946f0c541c14a2b9016063a512c519017205b24b7c32d1c5922ce1a688b285a30e341c982d091e70b648d348d7816e338243cc33910f122ce19692d725b121fe1348679056921e613782d9054d21d6287851509de13c447689030daa21d42a387ed0fde1fe482488350eba1cec23688ad10f2227c913904f121623048e98be1120e132c47f487990f223340c1886d1ece23e243cc33121ad21d6481844f11f11b5647685750ad6004c1c6801d018a183c44980a11822392c733875d082a1b52431c2e903520aa2429c7cd0a8d21269ca8bce9047013c26988e2902b07c40ee4811869a21ca407cd2d07a2359a403c11b0cde1302402c84910b62f8442947fd889e231a3ecc1890fb2063446647d98fb21c4c29984a88fb3242c42c87d9069a1ff42f2838f07260cc447c89070a560dcc3d08835241247c433787f711fd174e0a985130ba51ff61c7838d07fe1f623fbc53109751f662eb88e28fa714c425e47d19f263c8c10e8e348f83104c1cf47bb8b124f123c1c5310aa9175e1c687830f82175c3dd81fd1f560f447de4783871e0e347eb87c10bae3fcc1ee87828f83175c1e780190026021a3dfc2171cbd1eee3dd8fdd07a6403a3ddc3d707a23f9a3c2c5350a091d2e19c91a08c8b00dc32246b98ad6004c3a592cb0672) (ReplayFast.packedGroup 6 0xc7418782a28097012c4188e85106514fe0f28217150502c600980ad266902a600980b1015114ee6e68dd307ae373a24bc0130b3a026a1c9c013073a001a1c8c01122390e3e1c783911caa105472243918832106c7ee438fa022397c20b8fe8871b2fa48238f6685a30cc486f42bf84de4022027c50b003f2f3c00ed0b511f5004e00e88cd009e06144818181003e0afc2a8838f09ae132c16880e1092e0d9c83b83910a16150c3f7875d00260e341c9904301fe124433486b887230074428884b10b62134422834d08a2151c3f687f9106a1cec402920f04ba071c42142d1803e0e3c26b804f030a240c0c082bf05a2214429f884d107a114498642d1809e061448182bf0aa2142c92382d0871f180400f42d1809e061415f889e803f007402781851206004c15f85510302055424b85710aee23e448593850e3e241c2a187ed106a227c070836704aa0c9482885370d42236433a88fe8027013c0c28903057e15440c084970a0e145400985430daa1fb441a889f003303841b390768027013c0c282bf003a1c7c300804f030a007415f871f0302240c48585150a0e13bc274855102aa125c00f801900260e4406886db0996150c3f687ef0ff220d43ae873b113e03841b3817f04aa04fc0e3831d061e081493f888502824b62027c04f05a2174c15f42d1803a208c0c7404f809e0b44263890309960074264818f0bfe151c3f690490f9a15c42b5801900260e3c463886111863d9c85f88971162071c2f68c12871f013c16884c71206132c00e84c9031e17fc2a387f90e76242c1a6853b06e60cb4197838f10bd14ee2ff85470ff21cec93b832d065e14ec1c788a28bff292c469453b865a0cbc1c788a71152220c22882650a8e228461487ed0c363fbc44a438f99c202dc44942d1803a1f64481818f0f9a0b4408a853b071e233c457832d149623bc28485d7a4ee130685a8542871f14ec00e87d9031e0b4408a89030f9a175c0278393071e231c4618a4b118a1ff428488e70a86186c3f685ff1842225c60d82f5257613021c7c2d1022a1f64481838f0dd61e843f68a4b0a86142497088a48dd7412441a9041100e482229dc01d0fb2063c168811512061f34430886f10be0d34525832d10d221941b985090fd5013e027886c893333342a1404f91fe054429484990a76240c26a84d3009e237c13f88e48a7714a400e853d031e292c5f185430fda41249bb88c88933007c00c813b003a15ac2bb87d91206063c29d81530a2e0b4446e9051022a19b45258be31a3e1bac3ec89030bae0e3c69a849918f9232600e88cf10c21a8c4644ba786ae186c8f94b9386ce4742545c5330e05227e47c889f121523ee19892d891c70d9438442bf857e240a44fcbe9113d22261ad888890f702dc116401d90f600642b8801d06761c6c96e88e303bd23b62f3864091c7007419d92dd092e15c41ae8205259a34ba460d31323a521ee0c3818d12060afc483890b0a424e142a187ed11f20634481801d106a474c5f488c1113e3fbc43d488985b246fa351c359111d13062b885770d460e3c00f80190272130429d485987023e0a423c71b0bca1b9a33fc35f0e0914fe428885b17d2211a00ec53f003a0e44862818d12060afc00e853f121623e4009856b0bfe07041e7841301d621642a381670fda412441a838f01de060c4368bdd243a110c7c78de303c619fa42cc18d12060afc0c3853f1216004c2b585ff038202641c780ef030621b41ac8859087610fc73b8e891b464a640f1923690b32a2c42c47238bca190233fc38f071a3f546f18e99189600dc02891ba8a7f00741c8838d2356238c0c689031726238c29f80ef0cfe00722a8c52111f514fe1c7838d0aa218e460a401d831a240c00e88d3112623b40c6890317c60afc48585210a7e1fbc3ae8c11030e21622bac21d042e3e6a00ec889031a240c009801d057e061c0628ba70aea309431c872307fa03c40638c3e8e47004c00e80c5079e125c1c68fdd20223e5c80987231ca930962ba88890026061c00e80c5202e004c2b585ff0382059c1e7801f071a0ff461288f3023238541c7838d1ffa396c7f28f9d1bf2163c02a8c9c984b15c400c81dc8e47161c391488b848e0b02444c18d120622242ba83fd1116031c1b68c25057e30fe0c1886d25320d64485488b8026007461f80f08aeb125c2ba856b245d22262ba856b0c1e0e341c7840107fe30e40c68903092e222c47c844f1112310421d8f9104323d5a620cfa104323dca445c497071e004c00e902b1f3e40047b8843b1116085c72f8c3f830e03125ebc00302ce08646674a2b864a28aa5dbc3d707c6376246cc497071e409481d843b2019125e24b8823120521de001822c9047208c3ec449791b22f5c43b861117c6125c5db818111cd2ede0c384978c222f5c46c887717c64d7424b8c9506b221ea24bc877174e23645eb85210c2232542a2835906ae2edc24b8861112e30ee0708362985314841a686fb261a20f2612cba7030e2332473d35d26d2218246cc877184a2f5c308818303021ff45d3936491a7234c473845311b1234e227845111a530965eb88770c2221a41ac8be323e521a6434844f10c930862688d1e983333f49bb448189020a8a60acfe51ffa0f546fc4c13810e15425ebc2bf121523ee28f88fa976f0d341a988b0892f1bb430887ed0fde)) (q (ReplayFast.packedGroup 6 0x19ea357c22f20f63d1a300c22f20f618047a38001045e171c001860103fe4d345174601837e08bc3008003064a0c4c18d80ef045a03b412a8635057229fa300c23920f6171c001850109ee13bc27e843901de098429f85879c620f5c0b34481887a429a1e4c5ab0b52366a0ebcf5905ae075a1cbc0f70f6108be2c38001037e1bcc37884810c0217541cb86d70c721abc6618673176a08bc2e9847f19de28bc1ef8ce8845f000c1928313045e285450583c907be0f6435c82191936459464f46b99a3a459469e46af802645c2339cbb50006078c64b4397837e000437886010baa0e5c2ca8786872f004c37986f1072d180600986f30de20c4c1909341072d175636592ac8ba7000c64b8d010502313215cc0030572324c5f7821d19b512062c381bf000203bc28084ef09fa169c36b84810c7210d461a849100c207d48bb45a7800233ca2c3c00119ed15f60018c928ab30c243d143998006160c2bf8cb6800306fc000839919a5130e9e58eec8873335c66783d7199509866028bff07ae2fea014c1f11cf500060008061005100d61308c36805300d4014800084c330c41eb8c2c805307c48a54001806a020c30081bf000641ec21c82610002059c6558caf175e327c1f1857d03d2320c31e880121a2162c2ac40018dde130c7a381e50b062a042c388031002423c86887d7000200a45e08bbd190a42f49bc8bd08b0f07942c38d310b5a47322c3c1e5000a17548e686ad0ce644dc6a344c39aa635d45e48d390b12078c1ec84c284c310e404186f30b36457430786350b0e169c6a98bc9180a34e46bc81e304c1169e00985870de21bbc7a381e51502283453e925b0b4e072c8e68a571006186c8478d891819161e00185d28873000c21c915d0c6a161c2e9c16719562ebc64f8beb196607a41304587842e30145d18c4f17f510e600183c90872161c6578d75189e34f22c3c4390572011400182191956327c0f4857d00aa321440b85d3087a156660e86f30dde16fc12886308873000c5d7821917990f265eb8d568573000c15c86b9195d0ae610c82171811020e0018325062608b48ae8a2a806b180401a87cd037d00d61e481bf0006020c0b38d110b1e079431a8d5b0872000c0b381e50c6a356c15c85a91a224f2c1f08bc100c600d46c487ea806b000c0b3858f006e1bcc3bb908f2122200c2e780351abe16643e0860e8573000c0b381e51a2200dc1928313042608b43eb908f10061d141f085871781020e1e481bf0ab20ae431a83dd00061abc65981e501de020a357c0030d5e0e6465346af8b520f740f286ea8107000c659808318190ae60df83c90ab20f7415c86af0c6a2f42357c003175e07942c08438857306fc1e4855907ba160400181e90d5e18d465982b90e891abe0df8c4f03d20f742c086350d5e10e621c87448d5f41ec6a045598006326c2ac821717ee1abc0778bb88d5f000c3578c9a8ab3000c64d855917721abe62786d28ab30c9418980030ab208b42c3c01300720c8427e81f10aae018489380fd240515660018c9b03ca161c5dc855903e228322c3c00319360f8c01487d70c6a423c69088030b5247321e4c601037e000c1928313045e0f2464d8d1d043229fc68c855987324f3a1e4c4ef0a0210bc30081bf00060f242c385590b4a1f643fe86af02ce357c5eb803703ca1b543eb93cb211e00d48ee46af80261ff400186f30de210541ee86d50c7a32dc2bc85bb194e32ec36d86af16b11ff60098003064a0c4c11786f30de232ac6a98219082a29ec1e8863d27ba15e23ecc0130de61bc43ec4559837e18041e484ef0a0210bc0018325062608bc36787fd0ab216ac4028807082a29ec10c91371975201e89b8d62900b0f749e593cf27c6358a3fec1bf0c021f361cc8d6a8ab313bc280842f00060c94189822f0ab20f749e583e102ce2f040f280630f9a106c3f5cbff007207c404347cd97ae07c450745598b0e000c36a8167082a29ec10d8beb0ab207a40778bae8ab315642e846d58b0e00dc10c926e8793000c6ab8caf1aea163c0f283dd0f9a1b3c36a85ab226e0f223e6c0131aea000c37986f10b4a1f343ecc5a70af11f360018caf0dd7163c36acca3087310e440146d3a0f6343235cc21b17d5180600985b903e606fc37886f30af2165436983990f0d17fe4cc8a3114260e3451345d3800632cc10c8d86837f18046c18d09037e17fc2e981e109de13f42dc86d3092106fe2ff81e10c02360c6848d710b7206fa2ffc6b90c02360c83d8d4b1a121b546478d710dd607f45ed93d3028a17fa375cd0920f6352c3008d830d7235c42dc81bf101d1b563008d831e8a342235cc6011b06342437786b9092a1b540f993e514624f6451646d58dba35c235cc6011b0641ec68486d509ee13f47a284c50d7212f236ac6011b0634240f98a288c0335c468486010d731b2489b4601a0f6352c35c8bdb07b6000c65f86010b5a47341ed8003197e015401491928d731804684832506361ae402f81f1058e449c67a8bd3223d1ae66cf907b1a9613dc27e8c8f098a127483d8d4b1a1207c40308a29010e0f4c01f8d2c8c03000c65f81e519c917fe23f8c668873419c21c448180061bc4189832109024ab22e9cce503c2000c65f81e30aae2f6a2bbc463098e12222b8c01306c209bc82780e502b24e2c5c781d1004115ae1af92828aa3) (q (ReplayFast.packedGroup 6 0x23e638c87228ec71c643b142238006088a477c15522151dc61ee877091db000c70648e7800631e23a2c4c70e89201e29b88068f9b0cec955439d86d20e722bbc50f0aed0e5e02083968b170f5c2c545ab862e16aa387c70f0f990246213809091cb0c4c51546078c0e3352199c003175d087e199821e862b0c549ab48df865a495a46ec35125e123662c891388523000c14845ab864a16aa169c70d05a5234e29a88050e0d233e2288546919b09dc32a48c9a5761e82388c35f0e2248aa463c8c7133e4d6c285892709ba02e40c38ce11446285c1a5832d108638b408d81231492288423188c914a614d41b2869d098a0e7441048c9918e267c9ad850b124e061c51180b919c2285c1a593910f4220d490e84dd209205d43d4879f148610fc2a348c78a16060449348c5840a3322461c0bb211122c61b4832890f70d0443d48af97ba08ec90e48a9805e334486648a78a1a4dfa452c26925e9228e19893ac91430cc42868160913f1d743f78ba4912f14ac9044895a4421552449c2952099221638785330ae121a6299886891071a7425f486f8a1e131c29987130aa921b6299922890d31c4c5ea48658a12150a430c523217d217e4fd87a090b7380478a81451db917fe26385fe90b33aac708821d1d7521466aa929c905b0dcc41686b2909b46dc47d484b8c663cb20bbc61b019e05da12bc19904ae3cca3d5c46f0c3d1cbe79f8f85042e38fa2ffc50f0f0515c628784d50aa913fe19a92de898314d496d448789820dda241c5a709050e76315870a851b1a7429a8f6b0bfe42a2115c15702b20082021c48706ba0ce41c1823904260814072828d0086055427f831f09f2054c9c58b8f05460a9c04681a9073a15c431b806100de42045d98d03031a02ec03584c5045613c43978a35143e273c51f844d0cf231ac7a48c7e8e5f1cbc284844f133a4e9450e472f9336286c49182a182460d442858d94845728cc51e8a47089e13c2021c48706ba0ce4102822b208a06dc69182a101ca010c21c808c89e33bec75f81451b9d08ae150835d040a0ce4691828d04560aa42cc80eb0137026c12a449784fe2cba150c487209e0d743d582050672414c11681b505421b5406d926285430ce4102835d1a46125c03390f4851b0814243833906ba0a346c8938b06510a3605d835d040a212c8228339090e0a34194839d00c206a415084f109fe15c40db804101ca02341c1818d0b7e4194426848910a2132426585ed0e5e2ecc5174851a0ca0d7419c83830da2136c31b8402909b419423f82cb0c6e1012425c20506ba0ce4243804101ca023431a8382908b211442c8dc71e3d21165cd8f3d03d236fa277c0e304a9121e19c832100060a8c152835d0706000437986f1108a045c243810f109613bc426863d0bb60682426c6f30de206fa277c6f3064a1404277860f0c6a0234218484b80060c94515822d0c6a0232422c32100064cc2421ca1102e520ce0f6911690470d2412c9054902f4b6460d87a0901f096486c480788d604b425f48058d321a4c0d04801869a47c439c88fa8ffb142c5e74497840a416424b822c8fd747fc0b9428f9e8a0a3c1ff4229858e33d2111c22304520ca23ecc5b50ca606823ebc21b0149115e2b6856f0aca115a3e6c68b17b11f06034908a8f6317c42de81a08f0f10cc61181668ec713642f286de8eab1c6447647458a623aca39fc5230ec51bae32586b70d4d02462f980910821004e00993888daf004c68946d580263572369c01326291ae600993168d5f004c73446a980264aa2347c01324e1180600992788bff004c66f45cf80264ad2071c01301c5035e00980d68b57004c6bd42d380260b4a2d3c01319b1161e009920c811b004c046439d80260e7204dc01301351616009873e8af3004c3aa44c38026482a22bc013195910e60098ca48793004c347431b80264942130c01324b508be009907883b7004c90141d7802643b20dfc01321d1068600985788043004c010408383f24c7201ad0830ada1042002c5ab0afe424a000c22f0b8e0004001800503fe18040418e730b7e00d4377934d1462284c83d8a270c3635046598c4f17a1020e11785c70002000c00281ff269a00d430084f706361bbc19081d700ce05fc2ff400580c200d43008001045e169c83d831b0642020c0eb81e1034203bc0018005192633746658ccf04c231b2002c00303b635046598c0d1ab606fc00241db8006076c0b38c5717fd076e001850109ee13bc27e81db1c622fac93480ed1839076e2c18c5717f6076c5f342618b06076e02d8c848343180435c40838d724f5c83d808303c203b41e48cc3034233fa0dfc803211e36220d0c003037e200c0d0908f193e362422b41bf8006473464b41a18006200c400908f21a2161460e8d8901de2f7a041c06103b6449c8bd8039064a0c4c001822d0b8e14042778431246100d630081bf000208bc2d386af034241ec2e380030a020c4c27b84ef064213f421c84c308fa020c152855301de11fc35482610ba6060c07680350732085c2c3439994aa298c06789a2834300042d381bf0d9a08bc83d85c70342174c23f84c283431abc0308601037e000411785a720f6171c18d8321098606840f0917b03ad068683d86cd0d82171c21c83990d5a000c07780ed04c21ae41e485cf0996200c016908f042e068235cc6f30dde) (ReplayFast.packedGroup 6 0x56c005473182b61cc2390c15b0e41158e0ad85628e5b056c396472782b61c9a45fc4d9235922e619d8388915742fc58c44ef86ce05fa060c36702aa183419e820519523a1469188e5018210e407284ee8b830ffc2e08cf88def0e8426b8a628c2f183471444fd840a0d9c0aa86ef0a722aec1ce8d8d0652194c16786a6888b0d2456542718c2e1bdc2d88444821708141a0836702aa32a469190fd08720954277810b01ca09c427e9320913b179c84f484f8e36213a44dc50b131922468ab846c911b048c590487d9d523d0243cc521089e10247b380cf0c36421a435d0f7217d217e30d92848ec30d341978be904b21d8242ec44f0c364d7242bc34b04b2412c7b347e1837a471c50f47c3821a4a221e6c31720110e2e337811b11110e2638d92dc857f0d6c16c82be85ff145405883ad22a10bf62e083cc82b7056c17e885f0a16053c1c583890f86467c18282ff0932232a3e1c85d10bd17364028882826b1a7409a87c287cb1c342e6415b82b6060c435415b85fa217c285852307ca1f842a183050fda1fbc6ca90490eba046c0ad88cb024a318c85f88fd115622fc34e888887cb215c484415b86da05bc17e815b07ca063a433c66924e9215e42f852105fa142c1c583890dda053c8cf48418bc2190a3f9c66910f10f3683983cd00d21d3a346c6a90dc2177c96081a08d071a3434181a08f8b0b6402147c399ce118c29c874f10fa12fa3d3c69d0739111e0e382f487cf0d0452043878a6e0c6c0bf43858412081c8a042fd8f4e23f442b81871082217c290885711960e14475850905f90e161a68521070a0454455832d27221e843d4928520921e7c2a387c317ba10fc47b43858a320e141c383891dc2238447b84510a8e1fb43f987cb0f8a111c1f380c700e202e4078485f87ca2402420c3e51202215c420886710bd220e29a846306d60c6c673817f25f221f626284c922bd219e28484dd121223ac0c388cb11ee14d41c3838910ce22fc34e90cf073a184444e8349148a22ac9c887a120921f2c7b3844b234a21aa433c34710ce4e441b988ab065e32d444848678f42412485f87c290bf215c0c388cb05fa217628f88f690831e9c47e481786d61a7487d47e187160e240a88523233d0c0e07f8a2481b3037406c802085fb0e2c1c4854306061fb417f82fd09cd0c0e1c5838909320c0c182919e8f4f215c3d387c3830221aa3d3c88310ae061c46543e587ca217a24fd21d087e2f721f4c40b03410f9624f88e1030a21ac47b87e107d20cc41f2890910da1c4c441886f0a5a0d2c0b783870712226c7b380cf0ed2412439b87a108960dbc3088259277621721f2c52d06961f0c1c2838710ce0e344cd9049106a05d40b9921d0df2046c21f866f11f61e9c3e283e50b961f1c44d887d11711f1e2988a2687d30fa447547c3920a0fa4475818517661444267479d800214123c5c3c52116159400683b08e2f0ec42bb44a98e260f148f08bb487d30fa42998713175e12a220fc32d102d107628684fe87d30614484849f11c20fa422688f687d31c5c5c787c70f8622341c28389083a107c2fe809903120fa40a7815110811c5e297871687d31bb41c583890f3a1e2c41e876510d62f740638385070e4874308863d01e2171c03883e8971f1bb4446838b07122e3c435488d8a1a1f8242ec88d110621725d7c4c711fa220c5d74bb58c4e2a2a5d9c8fd110621aa5c7c1510a5e139a45ccb8f0cee22e243ec1c710f92ebe0c2886a97470cc48848c62973714cc3898a2a893f061424f886a971f0d344334a8d85f2475a433c38b070e149c33a925f23e11c5e2958866893f1c5c24f85ff11f91f7629786fc893f127c48485330e2e28aa24fc6ed093e24140928c3d0c2223e238bc71712121bb43ee88fd093e1c6448247dd8fba217e0c688ca8fbb1c5c484853109a61f8442f88fa8e2f1c5c46588830fba23f2441c52926ee1d9c3ef8a8c8fbb1f743f0c18910ad1f762318717119614cc26983310fba14b447b47dda4ee1e84824834b108642fc08d8883117d127e1c3849f02a20e2c1c485290f161f74546449f893e1f849c94b598fc61db43514a8d87160e1c09284a095070ce4875422199c2045419f90c304420a8a540ca811fda0f548034a8187c20f6c7ed47838a2e08bc24844cf899e1e0a457d049106a22ba343c205115a1c343b980eb0d0e1a042618232893f137c26e8675093d29f6196810714f745fc0ae4a638bca101a2bace590ae9295e306905e94a716442f6408381061c1a525ca0b224d291e105809693d306144f449fb83da27ea0d2c1e50349070611181c0947f33c427d9288947b14c48394a358a421262519ce29010d28b618c84f90e1122a604588a89457143c5464a2788c6131c25f4a1f9062011c2474a1da0ca4d0a50dc6410be2190a3c1c7190f051b560da86d4942b03d402b87208e53015c0458728942709d49114a118aca0ec23ddc7bb04323db23a3c3d90e8d1b8e33486e284ef1a1413b82d6941f13d427990c521924a22506c2991e9d282e008800d027d27ee01e8e7a81fb0b1c15d80fc939f055c0ed938a933b1484942489f913e11b24cdc7a111f5266610288ac924708c48fd843280a7014c0b3490b86c21bc483b86f3037e182c47249079d8205146e8490386c20c7413b809a8aeb15d471b48ff8a4e4e02159c32d0565)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cce0c0801d089e276c5998985089e013c5c64b33889e26142278b33026a2aaa599c509089e13fc6008af519062a3a554caa9167611445984aa988a6113c5994a7993c24e945834a6986aa296e067929893b700745a08449889e2d1a1bbcc1114f1007664f837719321124618801d136a0d2c29185450ff21cec9c88aa30696235c5348a5a803b30c44ed8c31136e007448749db8a4615143fc873b26ea25221bbcc9f08920ddc284931b17060e345bb437795520d244ed8449194e14849ae85450c361fb43fc873b06ee14842a287f90e764e444de91df0a4215143fc873b11f6245a653cca715512fce5f48b4693b7327c22489db195a32bc98d9363115e2fca657c509170532b64ed8449195a14849ae85450c361fb44fb88af26c50dde4578376995b276c653cc9f0892281c98889e3819e2e324edcc9f0892276c28489d916860e3459d49db8892327c91a85450fda276c4f188af0a7a1c7c7ce49e3993e276c22492350a8a1fb48248f671691276e2248c9f246a15143f6883513c62fa44ed4a13942602a264fcc99193e148c1a58ca718624c442a280c70fda1fe4824873b02e6046c5d4834b27220d2c29a8aaf1546433c34e8365273e46fc873832f0662296c4a480b701e1329e64c8c9f195a0d2c653932f26c609649cf8a89065a02dc6708aee995b1424653cc99193e0d2c29185450fda41240b9811b0ff21cec98880cf17ae329c34e836517a532ae3fc873b21ad2f4e5da8bd31485329e29185450fda41245d49311019e2c6a64fc449136a32642248c9e994b15e44e14c9f8692327c53489aa993f0d2464f825b26c5328e0428404993f14d44cf939f065a0cc44e1891d035202dc118887b0c16181418b8805193b1c2c31a87069937081c104841099332aa455b4c958a464c642a28c098fda412485f8b0695534c642248aa90a8a1fb482489e11ece2d1a4dcc91118c626e2554c51f0a46276a474d31916822d544b48a770a4223a2534c32f273d1e26608878923a629e252fcc1118c6297a3c4ca6912a111262248789157e2ddc28f8aa90a8a1fb441a8be917052aa60c0932e8f1311243c48abe947304d4554478988921e2451c8a8904b24d8a51cc4490f1206040558349265e28e428f897709fe32045764a39a65e0d242a287f90e762f5c9c880ab15de326451c44498f12060422448298fde1d7464d4449889214244148c951292142428f88710ff21cec47d8ace905320a44c283490a120cc45c68521274120a61a485090a3e217443887f90e7620a44cb44498892302456285090a3e21c43f7875d1292326e6088a5a98134c8c60444498a1202ac2248c9b128604d455584ff19022a7a64dc985066230269ce90d68893142428f88710fda1f2c22487f90e761fbc3ae8c091292318c05582d119022a6a604c5090a3e21c43f687cb08921fe439d8349272202ac5eb8373066230244938c9997be423264bc32f25b132564a18ac7003b148400e8544990f0cbc86f47898302321a2b1c7890ac5321e5a38b41156e321c28f93190a82324e3f7875d12d232266088a76990f147c98c8c8710e21fb441a8be916a9321e98c851f0a821fbc3ae8c8312d2318c5714c83990202ae1b580b3015603ac1c34c81867a2f7c4608233036a06dc10382090b99112629b90cf06c61844224480f865e203a460cbdf046111260638448881f1484460420f881e083a63fd323185a445263ec503235531ee264913298f3315c3214c7783ce3cca639c6a90dc931b60f481e31ef131863118c6096432c8477f4c6b8c1a4b42472c4c311c9112628f844898cf075c1164c658bc60682630c35f11a509ee29a86ff098906ae00881ab04f53166032907e85230a4411647858dde1e1262bc591256d3156274913c98a314d48674c4f93e24e9458b446988d210a2626c0952459312e02f806323d120262348c4a897b202425e4a13825e284a625c6971199311e59693a51409311600185049887471425d4c41840a0cec8f6905e987f06a46bb9052986f08cc2ce822c9863142455f4c2d866a25a2614c535244d3096320863f0bb2130a610c5e11a352276174889c983f082485846078dfe181a5e0c66b178101b623184bb00da44ca60ec34d068e2752555c34706922aaa303c60710091e9e29a87a6982b142c4b44c138c362582606d3b7007e4ed2604c94f05a22b5a602c331132d2ffe01f882e97ef055c90a48b18dde08144584bef819e48e25f5c5f725d92f9e09b812f00412f8e0f5823097bf0dac302860b100a234c5edc63519cd2f5e12d837684f709ec2b781dc97a70b6c8df4bd18d3e1a5c60f4bcd881a08ba5e4c00322851aee91987710d763f52540c0350a0929665408a5897830eac9d3465588d219525dec01b08d645025dccb8b23a62c6a5dad39115e915ae8fc912f0ad52ece3158d6c975f0f0c2004b8f8b4e1dca590c1451d85266e21c863e833b041c863419b833606744cd4b1984ea00823e1c4670f852b2e0e5862b06d2179c3868cc50e0a1a042614a63859e194c9434a27a26220ea50fc33502c528568248f67168911161a6844493e71c5491349098a4624224cdc72d0ac5242628f89f284db09b43cd490589a632e2480c52b250923f61a68347164923de37890a291d70d341a58a0091c31c843b748cb8b4e202a0adc15b14291ca60ad87288017) (ReplayFast.packedGroup 6 0x33a460485230a120c542a145c9865a341a18acced0a7a1c7c28487ed209220d4820921d023618442e48141828233849a980a9039207541798315218505061a58523028212622e4c34b0ff21cec9c887ed209220d490e8bdd040a02dc2e4905305e6419445784431f7533b61a585230a1233b443287ed209205d406387c909320cbc54c47c986c2054c1a08205016e1f2447b8c37013533b629185091426336a604c52304e2007467787a7181233b267ac4c30f9133be1388cef16a933ce1b0924b03a208ba5d6cbad053a21ea677c01d0a4633a41388ced0fda412485f8a13160d33b6291886494270d8428b92e3061e082c0e8822f142605b2674c2711d5d339616e8f4c99b31fe44f0873b183a0dcc669c3311239334629187ed0ff2412439d90bf160e4dd44ad437786ee25aa138c18704e129763f687ef20921d7485f8c63182229725bac7ed0fde41243ae90bf18c62b5a388c75d134509c61388711003a2dd448e89f50da2270c236875d0fde21c44fb4b7584e21c4400e8b75132e1b4428485230e222fc65f88b0096eb09c400e8b750a1233449d2895a99a3148c38d89870fda21c44c24b758a461c6c36887110a12215418782050712299c4388b1b26062bd2533c7ef2652299a42ac52306ba1424971875b0fda318c4388af48a83148c2848cd116ea150232ccbfd138517269d28ad684e3334c48e8cd3003a332c4cb852319a614242a185230fda412485f895b003a1fb40e392bb05b212543f887350a12253c493899510aa2614204844f04e219642e486b499a700746658cd3140e148462388650fde1d7460889aa9347318c60889a2988f148428488650fda1fbc41a875d18c633644e991d3188d33663e289c299a70074665852319a6336443287ef19bf1d7466ecc111531336600e8ccb19a6148c66e904919b242fc28485430fde1d746088a6e99bb148c2848cdb8fda150a66cc01d1996334c29192bb05b214242a185090fde335e3ae8cd598c630445324cd38a460d74284820510ca1fb49718cd18fde1d7463187ed209242fc59787c51601299e3f687ef20921d7485f8c6314ce261c52e4ccf93ea2192665c53513e5313e39887b68ac713442b14b75889e2e32588c11b02462c541ad869105c247f41c445638d22158a576caed13e2148c6278a9d11e6061c5788bfd12fd27ae5fe891487172c544be8889162100761c58abf003a2bb40c189ea96232ff45774a9d8e2a2e0a4f5c38b16ee29a44f749778a422dd44f58265162223cc0c3897692832a74631894095db061c997497792ee2ff45764cc596ea4924588456385c2211a1c5c38b0ac6113c562438b803a158c22785090716060c4fb8b8d115e295638a8f388717060c0c3852113ee26145fe88af2672494c1c58af493eb147c29089f8937b142445749b3a0923d9c5c64563803a158c38d84cb202d261e1ad82e125ba0c348044917937a11b448b4563803a158c4c38183136a142466349878ac626cc00e898713ea295419c8183140e14d41af91a10e0e0b9489d4bb98c16342a52ac987030e333a4c3c50914a9158e4d9801d11e6061c65f81831e72151c3f688350ac6332c503456383063ce42a387ed209214247b389870a8e158c3f649b3998a007438a8bb919a226cc0c189b6936714240c189af081e26ca668c01d198a33445dc81830e2a281a668cbb913eb151c3f688350a122fa40c189cb081e27d25dcc5091772331e9d28aae97731c542848bb9198d33369d2895c998f4e945974bb98a8e1fb48248f67106a2ee2662c01d030e33142a387ed106a00740c18715198e33345034ccf83061cfa663ccc5003a151c3f68cc720923d9c4c2885315e9331e8248f6706b61c5416c8cc6999b060c665cbe913ed331e13790091719331600e81830e2a061c00e8381159e26d42a387ed003a0d6c804826f197f25244298aa28c27151c3f7875d0c2506ee3358117037529562a387ed20923d9c457d3a516351f2e03f80f08e7f270c429891c8c27214c6088a548ac722bc7ce42718a8e1fb43e588350a4209c4376815106b2487437c873f233e184c324811d0ac529c64ae8c1114e132ee08b8020897b12f425d4af78bb619024c3c9f90a464e942a18b1d0fde23cc3ae818715ee318c4c34c618a3e21c211dd0131f2e08ec74f4ab195624e944db469da722203c34e4bc9865e2a22460c0ab118106ae00681aa90bb142442e41c18b3a0702438c50910e121161c08844917f1c54630429d853a2f222c1c719117d06962c181a484430c741104a8386b62a0a616c32d185930761a58c1c997307c4895422983e208a2421c34b10852f4e1ec91b292db25b40278b5c9473245402789f0946b4e4457549db86920d341a589b6803b00745bb89db146a00744f78abf06963d9c82487a12722203c93b8caf0d3b2bbc46b8a88803b00744ed8a35089e142465b852306961a745628b8d23e6150c51c92988d3b0d2c2918509158a150c6ca93a50ff2046c58d873b06ca1a745eb8bd2996f113c4fb4ca78a121262599c32f093128e611d9360946b2ccc4ed8a39194e06049978caf196e28d45bc4cb7995e4cbc6538cb38a3e1262657c33112f928e65998b771666276c0c08caf06920d1c51c4cafa65e25f428f8b3a995b0cc49424ca786920d345604c9f8a16126264cc3491907142c59dc3310931)) (q (ReplayFast.packedGroup 6 0x26ba344cb95174a1fb4824883517c21a8c4e842af98222a4200fc01d055e007a2e7c18312d5145e0c18966855f0abc260c18316a9115e28e82bd8a3e2e1a157c50902260abc1ab8183156d0abe29085430fda20d48f991f103062d3c5a2411383062d4a00fc509003a007c089898f053b252c0a0891e8227044c48c890f12360a3633a925282270d6445b898c803f00749be801f0226281a0a0c355116d044e00e937d003e14245678355116e2e5a00fc509003e150c3f68835140a27fc8a489b4803f14241ac88b717fa21cc6ca866f02362be44448b4c803b224400f801d030205046b6862d02261a2429a86ef02a6145c2658b1882271a246b6853508c6145c26584c10b9e123425d806d0912044c24991a9074e1b9415e828c82830a740a082af003e06044b68bc9125d0a7600e801f112227b4088c69106c2054c19f82dd08ae09bc8358ce503a245540d0812f0c02478c0888021054a082c14e49ed82820abc00e801f1706060457792e10f42284c4f749c984160c3c28b816d19e6037c117496d803a007c0c088911766007400f8891055e05040ba892f065a477c577492f962a27bc94a8b829123007c0c08141055e224400f801d125e2e0c29a8977073a1a4c34c8cf5179225b24bbc347069627224b6c3730f42412458a8ba913dd25561a58d06925f2e0458a826513dd2246157801f028200740ba87a717922e0c42492d92636284c3d042af855e05045a046fba6324e9458145d78662142c29185d68367318c56d401f803a06cc5d98141055e2e0c9978b41003e25f22b1ccd119b106ce00e8141055e1bec2b1836701c206cc1b191af168625fc58b811b0a160d1c168937f0f4a02643ac91b901e10a864bf89f105422c5a37dc01d02820abc37d856301c20d8c448850b12be25ec4aa892f065e474c39c92d8912314842a187f90e7622449248b0311f62552448c7f90e761fbc3ae8a7511f625ea3c8ca3913b11bee3c886f5003a0504157932f0ac60d9c0708363235e3314096813308a21bec4b68b308f234cbc00e8205055e05042b180e117260d8c308935d16ae2c0a2b1ceaf055f061c0c1801d199605043c8897f11224cbc3688af118c61d6c82482af13e2148c85f8b170ac62d742288b788f23060c00e88910da205043c8489183060504448801d19962bb2448c18313da2244157814112ee28d4285897b122a09944aa4a3593d626ea4f6c89111e60abc0a089770a42254499789eb86b247cc21f92989123060c00e814111224cbc4dd8b8104ca2c524ddc9ed24922722448d32f0a42224451a8542912314844a8932f0a42150c5da87ec8f2325f44f78b1115de224494e42af830e0abc00e8141265e1c6c3688ccb030626ec4f8897f15e2148c3c849bb8a4215143f687ef20921d741c58987217e103e569846d12a90e2e48a8c6313750abe0a0801d1996060c4f58aed030614840c3932f0a8e1fb4824840f0a42151c3f688352092061c0c182af11e629ac94e86f9023619bc1c549eb8306061c0a0801d19962bb4290932f0a8a1fb482489eb081f103c85f8b14881f27b420789c893d7148499785450fde1d743f68a3513d529ae48a8853137528d63f682d9257627ba4f5d32f12fa318c5da89ba92a327ac4dd48e98c22189437e86a925e51bee10281db19d2498a180c7350d6505061808141003a06ce29b839d0d321a4c31587a719960f941b380e117261d3c9258f55063a0c3c2d5831b0bc606cc03f81ff05de045c99541af835e07fa224c51f0a422d22180c6fb089e112400e814101c20d8c0c1818106ce46bc08d812d02660c045c6814103020d344748c01130923a60a0801d03024c8c07083630a124ef453546fb889200740a080e106c6060c0c08367235e046c0968133060229c2224c1410306112400e814101c20d8c0c1818106ce46bc08d812d026623a4180c0e106ce1424102907703b6498c308905312a20c04290834d26ba1bec229883f01e21cec0428a3486030c0446f8b008603257458e8ad90a3e0c044384951840a414c2848b5512a22aa4674c08501e12b463f78c6092a314845ab854512a20c045684cb7868e4dfa61bc34d093129c69919397273e151c1a387ef0eba29c2604c2e525552ed61c092ba95ef0d8487548af83a6072c17842238c522bda0a0c141044632dc2a3487b8682081405b8c3684e3081443d422384e222bc0a08ce9003a1fe439d82230a6a0e74349869919ea2cce4e9933f21bd088e59989f5183a14241114b338ff21cec60e9391016e33844e14b19898201b45de8138915f09c40a08ce9003a14240ba87a7140e14841a68223966626aa0bac36102a60d0410280b710f641643e48175044509c60a0827113c11726089810d062b036c06f802082eb02f406d80df163105066748271003a050418a81750a4622bc438834b23be2bd42e48b1a915f1fb4824834b0ff21cec9c88523217e477c56b41758a461a440ba8871115e2ecc5c648af8696477c50987a1176905d61a585230fda1fe4824873b208205d49c8811b018e33943e4911524ed0c56291831510e22d1a18ac5230fda412485f8b0717662d5450987ec828330242918ce904e2142400e83150f4e150c315834b0a4614243f69049208205d408d80c7240a050218acc090a4633a400e8ced062a21943f69049217e2cba18ac01d04e2) (q (ReplayFast.packedGroup 6 0x60c14ec963053a2b72222c70d23cd0a7614e8852857b0af4284851d0a861fbc3ae844505ef0bdc39f44458a1214742a187f10eb205049698541089e11122a0c509028232fa222ca9f020e250a15ec2bd1212219215ec7ed0fde41243ae82bd137e11b448c42bd8a120af4227810a857b148c28485411ece042e4c08c6315e502de4ed9390803f0af4085801f0a12007405b84450ac614742a187ed0ff2412439d9377030226b464389d48ac72a4c19788fd164a0dcc3d0904917520604500444591ae11140c08c1c888b14242b1851d116e126419684448ac72bec42a8562816f007400f810b057a142405b851d0a861fb482493770302281a05bc0b7152621d40c088ea90eb21541978ca6816f142405b851d0a861fb43fc90490e764ddc43a885d030205d44db8bd7134121d60ba80b70a1214742a187ed20924ddc3fc873b088a4e440c089da888b06044e240b7816e2154222856319c22bea42ec0b705b606a48298551040e07343574445888a23ac07087c890ab06049be4563a7221ea43cf8871170d0af608589970216007c00e8563057a142428e85430fde1d740858cdc902314743c442bd931e2a4c15e8c110eba1fbc43245638a12158c5cb851d0a861fb43fc87930e7620444ae8347024e484c86f4811866212641a38b2e8f1332ac2a145638ac62e5c4cb83310a1214742a187ef0eba058c04c87ed20924ddc3c4826f140e2b3c19e820510ee23ba3c4c3491676265a2b1c563132e142428e8bf08ac7142457d898f18c61d743f78c61170d042e00f8509179e1fe439d8c97003e042c2b187890a12213c0c089aa8f1314245e787f90e764c8c96c45638216007c00e85090ac6325c54846e394da0b4449945638f521e7c5e7454585ba1b8a085c545003e00743c488550a12204433e8675109e158c42e8aaf0216274a42ec509179e1fe439d8bd7165a15e451045638a122f3c3fc873b069a47cc308884f0ac62f5c43a45638a122f3c3f7875d102219f433a8b2d12b6288417486690ac521562848789179e1fe439d88110cea213c42a817510f215e442e81811369217642e8bd7148521e60c08a0490ab14245e787f90e760d348f9861110aa21d647d89490032247242ac26f0a122f3c3fc873b0fde1d7419e885d17ae215416e8a4303520a8c07f88a11309215619e899514a20cc4821816303520b6c07f809922dd1e2629087890f521e7c3d6c87117091e2646b88fb13191cd652485791729151600f8509003a15145e787f90e764b8442787350302270a39ac509179e1fe439d92e10e23013c4a745458a8a113c5c245458a4214242a287f90e764b8457c46e588323682358c67d240d173e55690bf1361158e0d48c3f11e20aa22a0caa110ea2512229c91918c626fa1bbc679056d0abe0c089dc853b113c5a2411380fa03c200fc01f0302007400f8187169a2d54284884f13c1007e00e801f02260abc4b4801d05390abe157924506ee158c5d287ef0eba32221bbc37701c20d9c0aa8509040a41dc5a68ba50fde1d74631854115c50dde22985cf174a1fb43f790490eba269435183768b9f49142b1c50914e6490460844538a122d345d287ed0fde158c4878fef16a90abe0c1871b0da214249be86b1055e2e943f78a670d661d742e742af972e4df438d86d10a120abc359854508a6335c4558cce8d671fbc52e8710855f1b441c4830f055d1ac69be86d10a12081445c82af174a1fbc5ba873f0eba0bde2278916855f2e5c42a89fe822700740898969053b060c4cb850910f22632089c01f0a120074089815506ce038414e92450a861fbc3ae8c63055e0ddc57282050a8241da157c509248a150c3f7875d1822318c3f887350fda20d4070836702aa0abc3728a7514be1e2433a91f10f5a09bc17b861102c2058c5c981c701fe026418786b30d62171c32b82ab0c7a3c6407846e5840a41dc30887ad15c21506654833d06af348c21c42af96962b74539924919520cf41029077160a23dc21c429d8306044e00f853d031e044c5d2829d0fde1d746088a990a82281a14ecba50fde1d746088509109e311c4d54113803a4df4284811317fa150c3728afb0fde1f1466f4113803a4df428481130a861fbc3ae82ae82270d749be8509040a044c5ca854324921fb497189cc82274df43e288650fda3fbc32c401f8a12007400f8113030625ac49f8357182647ca089c50902260a742848879923a213e1ac88b6822724644c7894510f2260200fc01d003e044c0c18b55109e2e943f6883503062adc0c18bf2909f060c5a64113a6fa142408988910a122e5c5d287ef0eba243c63188b702820d1455c884f1549044e2848113174a1fb43f79049106a1a8c5f089d3121f1d744f085cf8e3622e447989a28227044c2e748ab90721d9490e90bf0c221c8c5844689a17e2c8a2e7c9ff0a12150c3f69049217e2ab428485430fda20d45f48517a09222aa089c5090a861fb43f7875d18222d3438d88b9130e26a200fc509003a007c08986890a2e243c2e74689a6fa1a242a187ed106a246c666891e9237492449e914912ad1a264a3898b0282246a089c01d003e142434481130982243e29092490a861fb441a890f2292060c553490f83062c12344c50926fa1a24448cab10dca050450346e5964a4e9450046898a121a2492485430fda20d4591827f2292) (ReplayFast.packedGroup 6 0x14261508181003e00742848b7a889f007c5c182a1003e0074227884f0302061c4ec444f830e2cf2150d32f0542007c00e8caf089e25e44bf851d186d113e0278b828543007c1508183168110261058020836706cc4af42a185ee007c150932f271e113c3f687ef20921d74631840913de4e3c3f690490d4605045a186d1158110261c586a315e10a8617b801f265e173c20482a1109e26ea204c01f003a4df499784090ac623ca2e7cb43109e1e422b1c53d0e3e2a74284c84f13dd113e4bf884f122910269c787ef0eba1fb482489510d4625fc6318af085ef007400f8b7a8387041c88641ab8d52135c36f410b915a1fd460740fd8ed620f493d401f803a007c07e810b0356070c0c0850905ee1424204938f0fda41249bb844f0c563d44599444f9356203c4da4409881218ac5488f51065e437c59144099522203c56441c3821606040d5810b01fa007c00e850903860bde3d4879f18c24e3c5c241c3836e14240e18ac90a3a150c3f6904926ee26d20e1c50906922f5c9c881c3028232944cf41c386924e445eb86ad0e6a2be20d5c10b01fa00740d581c30302142417b851d0a861fb43fc90490e764ddc4078b3313ee26d4227936304ba071c4cf42f7865e14244848499069627fa0e1c1ab021603f400e81810a122a4428e85430fda41249bb89aa8357042c0c081c301fa1424085801f003a14742a187ed20924ddc1a081530dde0bdc0d589b485ef14742a187ed20924ddc3fc873b0f260d245eb939105ee126417c899f138621748eb89d285ef14742a187ed20924ddc50241c3821603f400f801d030214241a081530dde0bdc56481ab840a09c443d8175055e22c48fb88ad0356070c3278a630396036c010827919e90bde4ff8bef1709042e08580fd2646007c284801d05ee102428e85430ff21cec86f85630b9e252427e895a8b9f03f4085801d003e0bdc20485632646142428e85430ff21cec86f85cf0a1214742a187ef0eba304453784fd8a7203841ce84fd0e9d173e284851d1052150a2b1d3230a122042204c539170a147c43887ef0ff21d7439d8409159203843a785cf0dc60e7427ec1c71ea9102699185090f110af61a38a8d21bd042e00e801f01fa042c15e81b709fa102222fc7f90e76117c4ad8881129d117e3fc873b0fde1d741988c6321be2b5a204c5090a3a150c3f6904926ee1fe439d87ef0eba26d448e8bd72086318c4cf80ff138619a4431430586924e4217bc2f701f90af600e801f01fa042c18282bd0a1214742a187ed20924ddc48e82af0cb10c16284801d003e03f4085851d0a861fe439d87ef0eba0bdc182894918c60b4455180d9155d0c16284851d0a861fe439d87ed0f260d249c88305132a253c24c82f923ae03644ad43058a12147459d42f786da3aba0dbc70d0c562b2c7a890608217042c28482bd036e0b1628f8b84836f06dc59d898c836f0d24564410b93fe175c4c640fd8216007417b80fd036e0604284851d1926150a0dbca730302258c1628c1081fb0bdc0db8eaf003a007c5a680fd0a1229e207ec5090a3a0cfc0a98f4b168e10244f08151116e05041828ab7233e082c22f81c703a21abc670822101fa02a217bc183036e0bdc00f801d0e2a1d2c09e8563089e3c4c093812513a50bde0db810b003e00740c382f68b9f30444c642f78e9624245c288710fda1fbc824875d0d12246460889a8836f06dc0c082f68a830f3c81b42f785ee042c0db8187003e2d1c22789e1192a147422789e10a12150c3f6904918e2031c571854114ee18ac0e388ad144627240cc911102cd0bde0db8187003a2d320dbc10b003a06dc0c182f6836f14f40db818e85ef14245a6851d0a861fbc3ae8a5f12d106de085801f003a06dc284851d0a860bdc359895b274a24722b1c9bd13ed0bde38a82f6869f0b843458f510b7e188c34642f78a1214742a187ef0eba1fb43ed904905ee18ac3b9866f069e113c39f812518e2129422182d51e390d3e2848cd513090bde28482f7089e1cfc0a0861312910bde28489f702822b120dbc9090a1221943f7875d19aa2632085c10b11ae06da14ec34f056106de0db810b053a007c757801d05ed13f638682d308a7177c305864285ef0cf427e8d84855f1bbc1b480e5040a0cf445691f701b6273c0ed91670da50a7600f801d055e007c1af833d0e2a46841729122821706dc00e810b053a14240c08a78857b18ac00c429d8ac60a72085c10b003e0074157c20506760d7c377862b0e2a28b4382868714c622c2085c187036e007408585090a3a150c3f887590fde1d740c182f702824e94969893d020e2a6a085c1870a12060c48487ad0fda1fbc824875d0b9e042c7b38452836f0abc46b82bd055e007c75780d981b206d60d481b481b31bbc19e8cc1040e0d9413781551ea6036415586630cd61b5c2d3862719cd036608b810f0d1e03643a741b58dde0cf4660820706ca09bc0aa8f53036e06d42d3868f19ce11ec3a742bd855e1d2c00f42af855e05d4157801f003a0af414e85090a3a150c3f7875d0fda41244cc80c701c231c44dc42c58eba2b445a242bd855e007c102833b0dde18ac38a91a1273628b416242af803a0af40c382af030214242a0c9e102822ada157cab5055e148c4328a150fd90af600e82bd0a820af40c185638a1214742a187ef0eba2b8c23689688a83)))) (q (q (ReplayFast.packedGroup 6 0xd6e1ad8aa28d8b291400f435b8366090c0c386c51292142c4da8523274a150c3f68aaf06b609bc16c9009159d1b160c3874b1292142c66389b48cf70b948d0445f824a117a121c1b3003e291475741b38306090c0d98ab68487060c12181b315c517361da8ff28a031b1495f424384863614169801f06eb201c05883748947049c33c84a2886b145471284630cd60eac6a1916b0921090e0d98243030606044b44243848606cc21a44c18a0246f221ac50b174e1302121c1b303062d1a0d9c24303662a8a121c1b304860d242858331196606cc57a42db875a0eac2e642438302253a0d9c1b3003e0604121894885a70374951424385a60b6c198850b04861fbc3fc875d0e76058c1688099155e0dd634a880b19ce189c31a83e90cc63b9a16dc2d305b60cc45578ac5068e1d82169c04f159d090e2858543174a147c5614241a6a6043c07d918483670b4c0d9801e836b06a446141b386ea10d433d8181130a14e41b5898d0366183446180bb211a06d495941b38a3e0d249918939273e12641b982590406137c3d081b30efe1f6c4ad82410cde4c2421e843b0485090629c82408cf70d240c0801d0ffa4c8c33d801d0ec3147c0c0939f093211449ac84c90ec119ee0c08984886b10d4198850b069232cc198850b0692126428e8b84886b0dd41a4801d086a3c94313880b0d2609843378331257220b221ac375086a19bc34c86ff0d260074130833106924c2c416443586ea339c31a801d0a1614e4377834902aa4dfc04c84331c4a0eb421a43758d5a0db429e871f06ea0a8419e860d2776479432182090b6618c21bac181264619ec1ba825912710dd61a483750f4220d44c28be9132d19ee991867b0a42147c5c6467b8692327a169c2d30cf51ff605d8c8085a7007c16987fd03022652403c12b26a50b6e1b18c51102e0b6c23d47fd9932147c5c547618a721bbc0aa8e25081a102c2318bc1100a220c036880705ff045c17f42d385a61c342ef86bf8c12190a33dc01f0ec202ec19e836d0a7a47945dc831d041219ec9dd88190e3e176435f86cb1ed606823b0c1810ffa24e44cb876113091ff6991801f0ffa2a644ce861b151d1ff63fe8b9f101e1ea43cf8ba506920964451850b01fe1e441a48b870a3e42da3fec80f0f521e7c3fe48298a16253a3fac35316591eb634292c08f2319a48d8478981761834491469b8696306234ac69b0d2a1e1e13083e88efb0d548f7473f8e1a1cf631586408c7748447e7863a8e6b059c908878687d310cc85083ab07d11cae9c38dee8e0b01241d842bd801e0af237dc08100fa0082371c5b30bd91b7e18b820911a516ee2dd81a08daf136c9b646b3801a0462358c11b11bd052624e8148860f033c1834195a09206545ee81cd018e02c475680208d5f036c925469d97ee02c2346c13d1dfd1a26058821e8153041c05481488d0f308c2194435881a220a054c1c301521d5a142d05d050d08561a3832f06de1e8c0a7810704d2085210fc433086a0eb42068020842b1e3c3ae816102ba0a0c14284e3043a085410f465984920ca2327c203101e1df49524613863a09cc04d43cd91920dca0cac31d0799064e0c981950f35002e395800a860f0c1c12245b7934e294a2d3c50f0919161e0ed823081fb03f465e43718692096c1b8455986ca2f6438485870d2a1a6c3118c650c85121e2d38bd889070d241348559101d113e3ae8400881f09bc15544018a1a4d2217bc4070b6e100215ec00d01cd070e0e18c62836719e4093851d207e121c3d080a989be1cf200fc1b30152007c00e82bd05ee0cfc0c08b7b0a3a103c4bb8b1513de4e946838a4f0a0e2f2407f8a4085ef0bdc99782bd003e4e3c3fc873b0d0e25f41688b40857b0af40d9842105410af6054801f003a0af42418b7b162a0604093864f09be4c6c2278b808907061c15ec0a9003e007430986590d0e4cbc9c787f90e761fb43c9851d09060af45a04483967e120c4bd4687803e02a458a4659962625e459e83470cb2320a309c183265e007c0548b15274a27ba241c3471905117e22784df27490e2e2918bfc83670e2c0c0932f071602a400f82f7271e1fbc3ae818308be06ca1c5c38b0152007400f8b7b15de061c20789770a3a25bc196931b0931103e37d89d8871702a400f801d265e2dec9c787ef0eba0e2c9d2840e815302a40c086128443159424140a9803e27bc00f868905420074343861302a60cfc7a58b7b0d1a33840e381d1044202a416393528d1b1a3482487a10fda4e3c98c8c3106961a72120c36504821c2a346d3771566223a344c01f003a1a1c5bd864f26364c644b78aee8c9f4e3c3f690490c9d1a1e0c386128cb3147c5b944838c4e120a309c01f12fa196400e801f0542184c5bd851d1682320c1a484fd157d19663098eae8c9f27bc9bb8b408c27060c00e801f05422dec30982d906724cbc4f787152556050455f4613a65e007400f82a116f64e3c3f7875d0fda41241c5814118e225042e7c0c702171c54315810a86a714841a9867d0b9e137c43945638a16213a150c01f05422e0a227c3510cf22822150c01f089e137c1508563030227ba2e7cbe1024e1ac22b1c01d003e2dec09286a306b2412450487a10cea19f45c08b1504c62bbc9708187168114261968848889f007c00e844f0a122df49c787ed20924ddc4f881810541) (ReplayFast.packedGroup 6 0x2c6c45e87ed0fde0cdc97186ed06b21d741008d95253221cc37581010f3604840658671020a002a0b1c18700a209f405786d1140a1dfc0b18a070c561c5466581af2736150c337873d0fe2171c180416380a226ac48e83370efe09f405786d1140a0d7419c85212492150c4e987ef04de0b643ae86eb02c6090607f809924023d748f186630006074400381d301ad07b60288eae81bf142c920815e815b037c60b40978416036c20680ad012d07564c68cbd12b506be28e8908827f4e9453741158162001a060c4f509d202d4146409b84de2bdc00182a480a3007c13e80af01820142029c4d724e5014600f827d015e1454028866906ce055402982dd05d2038408a845701364d4c0bf840909e613dc0ea813f091a2f04145916b0b564afc36186c70492190209fc6db0d921b74321932d04c1026e0aa83670cd20ba416e80e1022a115c144926d064a4c7c84d842d03aa03c40be809b01a2109424240d18a2a4e9c2768551085d026e36d86dd01a2109c321405384fa02bc028866900a60ab412080e1035e000404d93530392090a04dc0e1038e19a4035813f08ce043c0aa82a903da03c40be92ea80a709f4057851500a22aec334836701c2045404d82790bd605fc279850117824e9c23c83a11aee41ec12a9121087209cc95f805327623e042cb843680a7014c31b901680a7014c99384368a0309f4057805101c20d9c334809b04f217ac9a9840903aa05fc27981151576135c83d86c50c1248641308613055235dc973850108fe448452c858b086d1b1627a8c5526f642b22f5c27d015e01441b3866901c2026c13c926d061e4d5403584088b2f1144521455188ca098224ed2b10fdd0a5e1d083fe851314541448297038220c42cb849088af14541d6811714164a4c24844378bd628a21abc52108ad09e6070880703a2090e24e8020813714541d6811703760d5c121849108ca026a08ac4cb022a145a120c66906ce055429b84cb10ce090400080e30aa23892121c3ad022e499421b41b1906603c20d7c2e90bce06bc6748085015a06c436281c924c200842028243231618f4360827908711b361ec8ffe8d8b179433386610f2610e4366863d268a10122f5ca1906a628c22c5c58b18da2c9a2c5cfa318ee372a28bc0e106ce46bc099812d070e12760588210835f01fc0d74357863a0c3c95042ffa68235ca121c5eb010a317c674405180a2007a06ac36702aa0814654833d06ae0062028c27d015e014428b824301aa0bfc24e82c91f91127678a8495206212748c8900285ff201c07081310162084417f868e81ab09f40578051038e145c12184950a7a136c3c9932d100e03841b38f5502fe13d486281d10161014628b827d015e038481a8243092a05bc0aa82390a7a1a94996879309b6000483d901720623a94362900306ee05f450585b100b203543a987bd00a2162c1dd80ef227e017c81493b501f6021c2ee842907d11e4e11182611082266a3c2c03d1ee9102620492628e87083412a45178486125429e827d015e145c0c1871e8dd70cdc285816080a33a94700805120060ddc9db85b107751b1624a853d09b63c54801849d206115a683d8ff28487060c12142db88c6055428a878508160b6a24bc4c92516045424b4551881a0e1a24bc10f00410afe19c8c088487007c13e80af01c214f40c080c1092e226c28b871f057e147c4c690f10a861fbc3ae816102c603fc04c80f10aa23a9480b837700c6090a2a8c4db07f2088c71491450cc6098228bc0e10a7213f44569035073a1d3c18e830f0fce170c03586eb05561d0c153449781c20d9c8d78363026604b4058821101e20e1c03f803d00760bcc2a8926284870afc12190728843081419e916686ef3a94801843d202d0afe5a28981009e2e1a146c0f1007e10c2121c43f087a40bc2de90028423082c756411588c64a6a05fc5690aca1aaa057c2bf04860d6c0d980af017e045428b87f2822b050428580af084208444ad8353132d02fe12181b306b60afc05780bf0e3623ca05fc24303660d6c15f80bf0229084638d82e7067228dc8fa411593a60d4c50340bf884202be00f8495017e050428581150e9602bc4cb827f132902be65a80ae822b02fc1aa81250282137c504866f003e125429e813d022a08443fa8b9e8423117c24b411586720d7c38a8c8b1e2a19fc38384db0c4e13d467890c504c2023c69140bf803e02fc65a86c5051902fe1bb801f092a1d2c14680af8e960b64137833902a6338408a80bf1b3202bc7ae800315063dbc04782110ada453c44488e70c791b1630687150cf602ec9dd84350c862ee431385ec851b1dfc14643778d8a1dfc9c787ed0f26274c502812706ed0a36503828d14091b7e46b818e8c2f0cfc512451781fe0d5428e81250fd510d605d8616857f0d6c0d98243086a1b7c4ff82bf11361d2c1aa85230a864a643f680cf0a2d1b7e0c38242886b0d6c1218819030e10d415fc2bf0a1626141c68996857f0d5429192990a864e9406787ed16360afc5c64435803a0ce4377835f0e2a14d45d891a10dbe22fc30486430b2a31f421a48538c7e19042ec82609033090c1ad81b31032061c3bf8a07174e27da40cc35f0e2a2954891867b867219ea40bce7909791b7e19e91e501762ee436f47fd862e0c2c8f2477f8a162472318c6310b66190a3b0c76f034d)) (q (ReplayFast.packedGroup 6 0x2e3c4ff8bfd10d6255a00ec0831052042c38a813f06be26fc79c801d2245042e09f835b0e2a042c79c801d0ad5042e1aa8a5b15e5020e09f810b13fe1c5400f80831e72007417884ed1355042e38a801f010604fc1af852307160ab479c8535003a1c1c2cb866f10d6042a156c945113629a44c042798eba287a139c86b160d007690d801d117e099e2f186be84af195c143424597d61412121c0ed0059088660f87fd0f12230c0d688d2840702d43e54083867611048f280bb0c1a230c3da82091ec2190c1c180830c61071617585e7231619042df91c111b2071400681de83ab0bf440541719272253c0cc89268297189c32041418bca02e437b83a109ae431414b8063179a45e209fc14b011e04fc005801f138605044a7818715c638b4527832b06050506092800b0a16175c9d2814102e22b8c56b85cf06b5052e047800b0296061c571808f027e002c28e89c3160204949bb884f187a1d9c82484df0fbe1fb4250854708762bd20a5c08f027e002c4e1894f0ac62c0209fc08f003e06cc0c081b101c2002c09f8539030613f43a7839d18fe046c3378ae324aa2b5a09fc08f001606040c18ae30e222c02089c00b15c5042e49e892904ae2482047c27d003e09e404780b9030e0604085870d08be1a240898ab713c22d1c53b8355028205447b384e30eca088424841138a3a0cb44b789b513560d2424c84e309ca120c11089d28217125413c808f030e007c05c853d0216044c4b782430d2a0e7427a90c509b60c02089c01f04f2042c315809706d212540478181017209f409f83a11c52431427d84f5244e1c2c25391450f061724089413f8a7a136c230410b811e061c00f81810a3214740858ab713c20d540a08125111e4c1426f87690ece412407f87810fbe1fb41f38b470942151c53b80cf0876080c122410b84f2023c00f818101721474196896f140a26d41a48811273e4e4426f87a10fb6128c4e983650d2a27dc22889e71c52431427a8c9c811f125413c827d003e023c44f891d02a204944b789690e2a042c22f834f0d12252409e895b03aa24e41aa8c8d086d042e24a8279011e227c48e896f12d2261438a801f027e052c4a48773021603ac34a414b8e2a0d7c092801f0a3a0d540a0877d09be1d9c50487590fbe19bc0a584a10cfe1c1c03883b3076a13d49ac83a1080618cc678408f830609e444f8969011e14e427e839d055a256a047c279113e30b44b4801f130a0dac0aa86ef04fa25241a48811273e4e4427184e508a21e8c9ac8681068624e4184826704e60ca4862808f19e109e61c4818703021af400f838904f20604462818704fa14741a98445160e278453b81c7024a0d6445b86a30b2e288c61e84df0ece06643ef8167094210ec5a3444586a6007c1c4827903022314222827d065a25bc42489d31356071c2cb88c7092e097432442798712061c36386bd0d8e0e240c386d1156e09e44f046d18d8e1474196896f250a26d4364c61b13ed1b1e0c08389913e111400f86c712d21c6c4cb835312b6060c1c4891d061a049488c8c3d0cde184495f88528d8f227c2228495003e0cb44cb92e110921ea43cf8547130a11449ac85e509ae464414b4445913e11140c38995132e09fc362c1831239111622281810d161af65aa896f140d1a2e34589e104fe2d4a345c96f11662812222c89f12d22654459899684431c347a884450d1608843118f610d523b9c13046898c1a462c3c4464f838e193a324ca871e4e139e36d8f328937272445641b181c2006405d88c30c9e071c31481b086032cdc5a3907b06022d32230c9e713ee41ec18089fe888331ac3c440cd8a460d2c98740cb8e52110406680cb09ce1cc424d864908c118c6306863127751a0621a932e86e30cb41b8464f8c1a230c2cb80bb1d090a2e33e828a8c270964327421f8a2a087a2f5c5150d11173629291da88f311e43f045b580724a5a2cbc78925ed10860598420844315b411040af84fa02ba2bac157177915462ba81668a070c3c97145018a0238e410d8e2a8a033dc43df8f9e893b148c24e854289db125c43e44c183ca078c6f8449f869226d224bc9c30332267a248c30904d22c1a22fc70d0c561dcc340885288af1d6c3ae842726e510de13492ee885f10e4216c25503a616aa213d049106a127a180c4510b990ace27184e509050ab633782b2853f066439a429197b6202a146cbe10e722202145ca2717c10a265aa9153160d09e61c68b4684e7140c2604243969a2d4c22f8b0682532d340948b06848317f40048428846f1c3491342018a1624e20f6c46f0851058e29189f481bf14e41ce4051853e08da021c361040a054c5d6400b8a7a09f405780510016007c36f833d040a0d7402180bb27160a42005c01f148a07b40c381630a4609f405783390da2002c315871513e6332c33d91a10e964e6c27984e909ea345c39e85b523461af41d090c50922026407f80df027f26544ad845f1319002e0b1827d015e0d7419c86d1001609bc16c8097027e142c4ca899704fe071c804889b26aa1fb42a3898508a24d641d084c9040104fe16c826f0a460d7419c85430fda1fbc95d875d132e2a6437582412705002e0b1827d015e1b44121850b027e09f405786d10486142c1ae800a848726544cb826512b5080624b86fb175d002e2918151274a150c596895b165e) (q (ReplayFast.packedGroup 6 0x7c02780b70106142c0a7808f047200744e18b0114ca148c19b8af508ae05849c18105020202e466d40bd84c206842ef863c809f017400f80bd0362020c285808f003a2c040278c3b15c644549de8ad6809f04fc0278adc8107023c041894e816f02ec52b40af8c061522047c08f0a422ff405b80830d8a02bc05b808f0106017406583530192030c1b380e1235e046c08188df1829040e0478083185a21244b440c981062632047c0af003a023c285846d0eba1e8c3f785430a3e2c74440810b0306058a05bc0af003e020c29180b70192256c1a993b910c2263407f904925161fb44c288cf12e5032e041895a8193148c0a8805d0472142c19a849d0a86042408187ed0fde02e413c40b781060e2c06440af815e14845fe80b6817320d482486ed06b22f7494e921d0df2064c06540b7817202dc0c180c38106247205bc0af027e01740e3801f010626344c2864f0b2e030c463820102e2059c21384510f1a02dc4b940c3803e017405781c7010626142cb864f13d605c40b340b9815e020c02e810d018630ec3bf80b8821b04fc0578083113614244b140c3810642ba05ec0831d5d02e62848910815f023c19a850b00ba007423681070eba12743f785430a3e02bc61d89f8815f00741ab408f8192020e0c080830016270c0c3800b010602bc88a810d01864a5456b805d003a0a8409f810d0106002c57c8af5011e284c57587ed119d02be00e82a10172017404b851900160f9c13880bd015e08bc0e491ea821b020c005801d1601030e0c381130107060400e82a10106030c97087a90f3e04fc08689f713fe023c46789e68187030c086c083065a0074150805d0a460d2c93b930f0f42031c94680b901e20434030822f144a0c2c281410d803a0a84041832d24ee1ea43cf810d011e00742a38b8d08a22dc2086c01d010625bc5cb4083830e020a066c3811e6502de945927501fe095a057c34120b1020e00e82a1015e050459b8b4708a2151c3f690490302020c4f08861160d02be0c08b53015e007415089e10d1623745a68b07168e020c04787ed119e2cda041c8352092017400e82a1118a29dc057800b017206044f08bdd243a071c5a3843f0106288a057c01d030e2d52041c1e1053d017606680b700ba06cc057810d01064b843d1875d08da2522041c10d0a4202bc05b8082821b02bc05b805d036600744a58ac70a1611b428f9240816f01740c180b70a4201740d980af021a0cb497092850f46186c3ae846d1309054e3bc863c821b04342908c150a8504363f687ef0ff220d43ae873b17d211b49708960819b060c02e40b780ba060c00e805d036602bc05b83050f461d742368996816f007402e81b312d611245fe40af8302017605b89b5016e02bc4e1810d019a02dc48e89f700ba11b2086c0af016e270c0668521016e04340c389e0821b0cb43649284819b02dc061c01d140d02de061835b0a462ff4061894901860d6c00f801d027e2b2404780cd016e1e843d490490f3e2b141568546819b061c55b40c3815e030c28580cd071a2bd419a81070939033606180af003a2c0423689b30eb5030e06180cd071a2612066c0c3019300744cb40c386aa148c0a880af003e00740c380b9019a1bb41c6813f168e2e1457a88f508c6023c19680b7252a1e844219285261e2c6c41a811b0242047430c8615019208f437c879b0cde09ac0618a8f0336184c2fe8f6120f61312061c01f0172183406180bd0f1204345f18194819b061c1aa8523015e00745aa8b01065a278c987408f8172023a041c35b17fa24fa00ec00b01060074066853903660e74315866f02a6007c09f84fd01c200643a7911502363d540d682030a2d06b692a8ad4819b020c4e1813f035a007c0a98523010600740668af9118a1e9c88a895515ad06b6041835b1386054c09f801f0106033457c853515ea215c532860d11861e2411080c319924ecc0d68607040e11fc036822e82a7020c00e8ae2819b270c2eb894e811f431420682728107020c0c081af011e020c00f80cd017214d41ce86990d261e1a066c1c527221e84824832d273e007c05c853502a61bbc2318e25081a09cc15689f70a4603344aa8843018e2c6c08d8c511e7209ec313908300c603c2156c451157a3d9c4f34273a51613241d087c30df62ebc11741c58696127a0d7c0830302023c0418273035e0ab40e242b387ce17243e442ad803e02e4196896f019a25540638b230c56126a139c08f056609cc15642b3959225bc4da427386924e443d0904904e50ab64fb896f170909ce7b381c5827e27fa047c01d0106023c0e2818113c1071629a801d0a46071455b87a704e619bc1ce41c58106007c29a8153003a1bbc7128b47081a3d9c82487ed0a8e114459b928b09920e841178c4b175d023e00e808f1699020e00f813f055a020c0aa85350dde38940e2840d05b6226400f41c5810605540e2813f055a14d400e8c2d003e1bbc28a8463026a389420582b301be038428b88050e9e004400684af24b217aa159c2c5127226144a4895b0a3e0d241598498858b142c27f8bfd0a3e2aaa156c98d058a2ff20e2c01d12d22ff4085c51f168d020e757801d830e0074005871506be007c1a7845f0d120714891401d8016060c38a801d1852020c09f8af881071c5431592270a361dcc3378c29003e04fc31f86090c06) (ReplayFast.packedGroup 6 0x24c4499834b032a04949bb87670ed61f7c41e91f11276134c49685cd0cde19e45ec8928819702cc26a8194816702cc495834b032a4c8c716837312661e842988463183621bc49d40b3831a0652055c32100060a8a02ec269020e0a0a023c537008e0e746c2404786d614dc06e817f025a04cc0c084af06063c9410f88c117be02ac1828047177206e42d080ca808f087c5ef88c106063c941b5853701ba05fc257869302660f943778155100a01741048387016617ec023866d26cd0c1684c85a300b9087e1b5853701ba05fc099812d060a1a64349827b0162098410f43058306060413c81ad0a1a02840fb8cb704690c0e3158d84860316542cd864281bb0dac29b80e101ba4212059c33d06521b4c36a80b3061a458217ed0491ece0522175c8570291002e1ef800b17550b6e0058b2a858b002c96a42ad801611ca150c00b20d10a7e0058acc8533002c22a428980162e6213dc00b16fd09e6005899084e7002c22e42718016116a135c00b12b1095e0058b0a846b002c594422f80162d8a110c00b1311083e0058b90840f002c4f2420380162702100c00b13bd07de0058b50838b002c59a41b380162b7a0d8c00b15f906be0058afe835b002c54a419b801629320cac00b126905de005896482e3002c4c94163801625c20b0c00b1299057e0058924829f002c22c414980162e220a3c00b130505060058a02827f002c5b5412980162e72086c00b152d042e0058b6c8213002c5b4410580162ba206dc52f0696048c94a90bf05f24a02065d10f091d03267638ed307a63b2a036c00b16a201b406484c7169903260058b510192032c144800b01962c1c1a88495025214a403680db166e2d44389888f0ece1f7c9d781048197036c59b93af00162d44294806d01961c643878b55024a2d6408240cb968e002c092852900da2d440658b550e2621b40828ab70fc61db43be40cb96a62d64065410580162d44252866f09aa2d4c33a867916aa2f64583406d801604144f08b5102122d044348b5506b201b45a68b470a4a036c59b83b5031225a444781250ece1f7c25088ff094a137c5a9866f0cfa4e8c38c8b070a8a2b8a084c06d169a036c59b8b47076a11342b4406d801604245a8818912d2036c59b850f08c615dc245865701fe17fc036809901de013c2e386cb16a6042c5a0850d02be45343af410b80162d4408485ff01b62cdc03680ef009e18dc04c850f08c6122c07f818912d206144f0853101762d1c878852d02ba1d6c8248c1b217e2d546288b0680db002c5a881090a1e118c245818513c214c406d8b37021610c42198b47081a102c92c806d021a12fc3a291c520fa013c01d8be68217002c5a885ff0212143c231848b031225a40c289e10a62036c59b8b410a1a1c4c5aa8c1b071e1d6c31c8c1118c6013c53b8ae3189600ec043810f03ae414a084c00b08c62d44287818912d206144f0853101b6042404c80eb008a000408583ab084a187c5a38bf71a9a30cc058843f019e01b46b78625156d042e0058b510bfe118c2988b41076214342cf904d01fe057c3ad8c1b0e262d52084c00b08c62d440c289e10a62036c000810b00922d1c08483b1027e01b408684bf0e8a03dc84185eb19c610a2086c00b16a206144f0866f100a1a0c5aa8b53071a09946348ab7160e031c1b0869f0d2e044a036c00b16a214c4086806c827f15cc2b6860307d10436402868317a22d545a98265160d04260058b510a1e49642d181088217002c5a8904d031225a4085810715c619a45a9859f0cae036c2ff8001030a27842988b37168e04346a68e5508ea04fc5a082cb076202840078a770822326c19e85f3046904fe00580db166e2d440c289e10bfe413432b818912d2042c0838ae30cd22d4c0868d4d0002118c298842900162d44287871316aa0e341328ab7160e071c7428479021104360058b510e262d541c6842704ca2adc4138b07038e1ad42e58a228217002c5a8904d0b3e036c2ff800108c6143c0c289e10a62316c7688e19021610a45a384cf0e262d4c5aa838d04ca2adc583864f02123b0414c8c228217002c5a8850f166e2d041d8841924ba3b6c6d4863907c63b62084c501046229da081c6990c5d036e0058b510192036c5a6810302162d5206dc00b02122d4426780da8207002c1ac8b470a5a2d4406d84d90bca062444789690eca1da43b3876b0eba1cdc3ac883d02062adc067861b238605dc3378b0703ee2b8c631810709c20524225410389a61c642f288f9044623a206dc00b16a2134c0858b5502122d1c5a9810312d204345a685310bfe118c60d838d04ca1d5c3ad878d156e2c1c0a08147018e03ac07680db18d219bc63d8be70752101c244848b0bd218e432b80ff008e045c09f414786c210bc0058b510a621a5c63d932d02362b8c19a810702ba2fe40a3414180162d4426981090bc20e9c92c84070912122c040808501de195c3358f4f01fe04fe5118ae304620a1c53b4113887216ac12a410d96a6042c13f8b548217002c5cd8b508213002c2878b50820b002c0c28b508207002c0c48b508197049447f40c9830a2782061c6f10de6068205cc72f0432086c71140b78e621f52047c00b124a2a1c49a4083a2b24a7202ec6ff041e2012027c72b009e403c1ef8fe6809f0f8c9a7401f8d0a233200ecb1f0017002c027818300ba))))) (q (q (q (ReplayFast.packedGroup 6 0x7dc0b1866f030205242958537046a07dc13c8331250a186c23184cb053e12ec070835720ca22740d84163829214ac904883f0e76058a067c0a703060502053c251019e08d405381b1030e09e40a481071475029e11a812306a205bc0cd81b7014e04a40a4852d217e1da43b387810f2e1904308862b053e0c1c14e40a782460d4429790e30ed620f4101866f0cee19f4144820f05ce029c12742038dfa184432041b7836e0b9c144823502de066c09182030252052429690bf0ece1d649a8813f0bc208dc33786790cfe22fc10742378246052429682b4836f08d40b7819b0672048c8d0812921c61d9c3cb82b70cee0a242f2824e82df08d41a882e5057e19ec14f81290a5e438c3b5883d02de0a2433b91c3029105be2f3866921561902067c25102de01b411a8123050a0a9415c80cf05d206dc14f82bb055d06de3158bb3046e1dcc0a48723041e04f4259813f076a3be2067c3470336033c107888f0ece41243cb87a1047e096c12e829f036e06b211fc123068e08fc1b7829f05f20a72067c19b18520a7c067814885730a9411a806d057204a2167c6e1095e1ba215dc579031d093e127813e8573438c82487a102460d1c1b99153187a0cbc1078611035a41ac61242a5846a0a24152826502510a9611a8123054a489c3b9851b0cde0ad669390be854b01b414f82fd0f42203c15281ad0662235c13c40cf84b6033a152c06d053e08d41a382a6850b01b40d8823504d2048c1a382a527220a143d09301053d0a9603681b1065a08d494a812884a309440368235054a0a243868129252a454c198832d041e09e48ef81b0854b08d4128806d0d5a1c7c142829f054a0abe17581ac854b01b411a86ad0e3e0a1414f8347054a0a9e5308148854b0cc4196827911ae06c2142c285065a0cbc0d882af03590a164aa852d0291094638a871b0252080e11a8265051106be993833706823792056cdaf043236b2055c03f1cf5026e0928127139501460c68051038e066a028c18704f201440d8809b020e02ac00181d105920e4c05681ad0676081416740ad83c2084c9088fcf206644440de81af1c26086c75a40ab80a206c40c382790306050404d82d503a60b2405581ad03323b94092820f0d2e02b407782b51c460984050827a815b3cec6df84c900ee04fa055c09b0592074419d8205045a273c16780ef0ce6330a04dc18d01360b8416f805103620d740c1818707020dec0a082790ee6041c19a812906b24c1410780ab040606b416388af057602b41288611049249ac0ae8c11013209ec003828511ee0982142c00705721962128c1b104aa083431f819b035a0cd408386410b2217b430784c924ea31ec32b8285141d02b61ae80ad04a2091c8aa863f0c8223dc2c881a0849f01dc428420383a60d84102833b139e23dc47282c083d303bc2da8a328157026c1708051242d026e0c6818704f2026c38a818d0252060c0c6809b0e36071c0558141066a4aec3ad810718c60574286809904f6295c95d87570eb61e340d6819b0512304413f810704f6083c1438657150a49d409f40ab831a01440d8409b831a026c0e380510f9a18ec0d881ad255e066a04dc05101361f340c681c704a2066c0d680ab255e06c206bc0b91c6502ae0f481bc813707441bf818d030e014404d801101ae06c431a81c704a2066c31b81e9108a00ec05541e9a22200f407841af9f0a3f2c0f281e91e7e00f46ea40d783b618d482c409b830e014404d82750232071c06b81db1881035e0c681bd036218d406b80ab815606b206bc63701ad02ae07782b502be041c05c8858813708ac0c681830c220d840c3805105ae071c12882490236443c19488f70dde000c48580ab0ba6175404d80ef01af21140cd40ab840630f40d7409b8b0a0a92028c3610f8a0ce413782d911e6063405581c703a20144124809b049e18dc0cd884501de001c8aa88f70cd606fa028c05103a6035c444405185aa0bec0e381d10156063447982d906721f141b082490136093c325863703361614422843901de00ec6038051054b0ae40d6409b838e074413782a51742026a055c0ab0b860ce416c81d1054d02ae19c82d91eba02ac44481d103a60e4c541824901af09bc16c81d106720d8406b81d103060d843579103022e2f9a17dc2d903a20ce41b086af03a60a9c9a98cba854f09bc1b080d781563d7415391e30726198c06b42b581de02e49d542b38c763df4743843f02cd08fe9138c290ee613a4107866f0d360be4198832f056a09e40d682b30469033e1a5829f019e3d9c3b490490f021e8496282fb047d0d6e308862b025224040a4435786ce1ac48d74273882e20dc896827280931c5c2bb804920990426084810b0cee095a06ec33101b90d4e2ff8b94869f3c5c70381451dbd0d061eb8dfa866f0f8c366432b867a103a190c2ab04de0bca0f3c53b06423cdc0f38fb686430f6477543098722449a181c3030d761dc45db43059f5e3f0420b8e3e86071aec18183df07a2379a181cddf07b23f62151cc4920de2a2a141c32307090676198819c843f0cc471642098cea06e61a69070815302a426e81c2832b1e8423184c71835058e16880dd830209e2065c18102c502ce059890d030a0652059c1950166063449540b3819624dc06e893b04fe24cc0ca84c7016503760ca8713032a02cc06584c7126e) (ReplayFast.packedGroup 6 0x61407082390e3e040a06dc109025604c40c284fd02fa060c070836702aa1a3c37d83a901e2490c05884d701b61c7c11190730196178408980c308e20b54773401d8306061406f82f30039042e214882e8213061402e401d8e3e007494f41039f8a3f4c7488fbb0b621202051c0a31a76032a06fc0e101be3d543a740f9860a38ec20a8e3c8197100c18180c98192032c59b40e5820e4c12065c18d027d0326064813f03121fec0c280e50e2617fc4f3869b16c9032606480f9157a04fc07287130a661bbc5b7825904b629fc51780cb161a0414081864101c6190c3138b5b0bfa182c2618b5f0012042440287010ca22d940c289e710fe2bac287833d0506348a084c13f031225cc389853310161c1c4f383171ece1d943ae88a108020264829810715d5040e09f8713020a032c586818912e614cc081880b0e0e1c0c5af89e706160c5c3198f6723ca08cc3b28b5b0132113a082c6050c4618fa081c66f0bc6177409f81a1100a1f643258b65030a279c65e8bed0ece2bac3ac833d0352444c6bf40cb8e2614cc2ac40c9819204fc38c80cb110a04fa07cc13f10da03960648b70819717fc06540e38c1a190a064c0e3019204fc0c4813f0a6225cc0ca88fa81930324071c13f030a279a064cb65027e032471640cb96ce032c4b980e31672042c10f89e881c7063408540cb8312042a064c1890ff5031627593a8812314c444a406b819201ac76683d11d9101ae1eb83dd1d89011e20d84191d8d00662938208802703947a28013080e03e400c83a7018500661638f4501ca004c2028103003212c425a840700d603e40ee81eb03be011c065911f20fa04e400d8189031a038c177809101e2093412388930da5024630f80c5012232c2071c01b03d6038c078861f018a024446880db0a1e2fda048c09108ea4132071ce090ea9032e0c28047858e3d140728013080a040c00c84b1096a101c03580f903be011c1d283a30c3e10a4065812d0636038c10840cb858e040c25c84b500d607740ef907f20fa04e4065851917ee05b4205837b067e0684177865519d21b3c704863e8197032c674410382aa447c62e40db882217dc3a1404780323d140728013080a12d420380f9058e01ac0ef8047030241fc09c80db01e205a45fb8f69012218f206dce09049a091c194816b17ee15d42f9863c808f3d140728013080a03e4163806b03be011c07880e118b2032e12380ca808f00647a280e50026101425c840701f20b1c03581df008e046c04c857b01b644140c180e10636492c31283a7037e4cb40d881f7058a237c53e826a81b70b1c035907f0272006c06282050197063c1bd933d0651004e0728f450266004a041d3c30761004e83d82c700ba061400982c700d6011c00c811b01b619bc25b81050196271c0418b0e81970adc3cc87970ed61e940658351253a05cc2968b608197143c2aa838105a2275a009c2c700d603e40ee81eb008e006408d80cb223e04e406d801b0cde12dc0828013122625d408189528027062c28985550d860bbc9678012820b081c0858257020714bc15a40cb830a032a07cc0e5008e00647a282c700d64a442e285c3035e036c29b8eb281b7046c09c80fb0976146c29882070216095c16d90bf0ece1e5c15b82b1021209a408282e701b60712072c0191e8a0b1c03581f10452425c3dc80f9143a13a427b853722e6447c83e9127051e040c0728bbb05e503961ae80e5074248c2081c2f1091a1b3c11140f988c60062023c019058e01ac29a80f90206205402340f98a6a01ac6c2881701f604e2023c019058e011c07c4133a0f606ba023c185008d03e607c82c700d600641b481330dde447c83e81390036055c07d815d048e1b4c35c8295209a063a0aec6ef06d203940ab801b0a6a05740c786170d7203c410681690ae9057629a86ef01e20624062861f0a22122a099c535058e0d7c1728d0f02061ee207cc019026614d4163835f1a1e1bbc035838106f648943838e09049218b407c92fd100a0ca488f8c0682670b1c09982ee8033464400c82c702ba21b402e415d80320b1c6c2813c82673d14163806b0e1a190439f855a80333d1400c840502660b1c08d815d058e46620aec22f04ae0a2c08540199e8a0b1c03581f1227e445c114813d212e292c0ab80fb00320ffc5c9863d064a269c0be842882673d1416383cf035e07c452541178b7215942b78e911f8a190c3208fcd0f620ab47dd40dd80d23a0a067c0cf03660cc40b040cf865a0cd40bb40a788a610e4612405d819e07dc053814101ba01741078181022e04a4099827910020a2411a867d0a4e049c3088723027e08d40a483b520c60ada099c23524f620ec3cb90d2822f40d46c2405d814e05040c080a70282037406781f7046a09e41988047025205bc08d817b026605e40968163036e01740cd840924c6045c10281ac80bb08e408d81e102ba01740d841b783ee0a2433b925482bb072c2f3906b05d2044c33382ce80bb0cc41a3810704d20ac43ca87970eba1e3c3d2815d114a01741bc836e822f0d1c12e8c03042a09ec0d881170f2105be29b816301c213ba0b1c149025214ac0fb833110be0a7a06ec0cf014e05040b18129008e033c053814102c604a43868289046a07dc10780dd024e19e492a4163846a07dc0b1820f0a4e19f496382f90371058e37a871f046a)) (q (ReplayFast.packedGroup 6 0x3ca40138f210b02077c0668f310956037479685a902f903360f38f29004e3c842c0806f2312077a03cc06f004e3c840ef80551e460fcc6de802b03ce3ca42c081671ce22f2c03c406f83be015479183f31b7a009c0f3857d1922078405e882120ca3c7c3dc8ee300de03c4028801d031e05940f5406fa0ca2084037847b1116190436d837d0e3e1e9c8394055804e079c1d980cb0486009c0f383b30196077c042802703ce0ecc06584951e42059c79480551ce2016463a80ef1c4101560ef849503ce3ca42d680e91c4220dc3d790d102da11ec21d8f2c804f3c7c27381df07f236f41f58f2302ce079c794847f08fa3aac7978027028a15fc7718055019a07c202acdbd00aa3ca42d681e10e8e32141638e711c123cb20f8c2c705e5077e0f38f29040a36f40af8f2303e2079c79482051b7a03240ef42059e3e079c794816702c232e479041f1a79a3b8a0f3c1f11b7a0ff40f38f23040a3c8409c8166840b07c43928dbc83e307c40b34203a1c205ea0f8c1e71e4605741fb8f21001607c479585af109507c60ae800b1e5618cc796843b02ee438411341e79056059c7b18ee307e2079a0f5c1451d55079e6de816303bf0514790847f1d5503961aa80e483bb380c80c815d2009074e07f8bba838309bc19e938b040a10847428361038208b20e2c33114f506fe37486e7036619020ddc71b11f213642c190bb0be206cc42341b7815611f406541b38c9616ea0d7c03f010506765c6886d15890656287825e83170cf4119417d879e17420bdc3cf053105de1e7827082e30f3c1cd416f879e0eea0b6c3cf21a905ae1e783b881930f840644169889a03220b1c3df019105861ee80c880eb01d4064415f87b603220aec3d90191054e1eb80c8828f0f54064413f87a6032209cc3d1019104ce1f180c88263172c064412d864a0a0a095c3dd04e5002e015800a822f0d641e641138e262a2a023ced5008e385a087d0c12732013a086c5950e09005e00b86b2821344cc2318c4281af084c34380d6820704bc9a940e190121a5c326923b081a2f9a06fc5c500de28f206dc82f0195035603f807b004100460088017010d033e0ed8c668183241c77e40bd8b8a16e4065404f809e101c06440a788323dea051c3b50191023e2498152811318dc74180aa80d7373477c81451d7901063e880411c4e08647284041842e086c7ad402f88d2098200fc2cb0195007600e80e1030a0d8c02e401d83060614070806b0e9e007c38f801d005e0bd408b8fc51d2201047e682ad23223eea020c71f1d223e1c7e2804101e2375c961819b03c63d02020c0ef22c639947208fb1077a3eea017c185014d00760c280a7030a0384035874f0306007c38f802f01de066c00e8643185e162a00ec18503060604070806b0e9e007c017801d01aa0d9c0bf804109e6466c38f84e903a2074c04480a30226178436b4041830a060c0c080e100d61d3c00f802f003a035438f836702fe13dc0aa804103a2074c9a9808900421a84105916b237d022628d932d0cde0b2405e8f86805f061400f818301c201ac3a7801d01aa1c7c1b3817f09ea13cc11c80f1148e02247328c39048600bc2ab810f0df500be0c8919b0df6136c78a8e611d4a0ddc76e80f5005e1ca2044c0e106ce01ac0bf84f5148e0614078801f03061d3c00e80d50e3e13dc27982390c82190c78c82430112023c8cd86fb019241ec26d900320520f5c80b408f86ce0554124916a811339047c3853f1f99007e1b380e100d605fc279801f207a03841b3806b02fe13d40478a470112007c06a84f3018218a431280f100c200843c2803b00fe033c89086a9263d033e16e86010551007e0c2801f014f071c02e401f830a01741b380e1030a01ac0bf8089011e03c427981b10336007c053881d117606b2047c08906ce0384035817f0a3613cc3a781810306061404c80db0206023c0d8805d0252071c1a6819b033a097406f81ac811f033c0a3817104420584047828d0c2209ac0e390770566057c0cc80b28207060c03640df814e007e32f801e80ef01dc06440db81de02241b380e100d605fc279818501aa0304312805d05ba3d348c883c90bbe0c0406540c184aa1904391831d061e179c2ec85df0226198432d91a305fd02ae20280da811f05dc94281708113061402e836701c201ac0e99191011e022434286b70d82044c0e3836701c205fc27484f3015502f60cd81f704ba4c8c0dc810c8147025c0608020811301ac672836701c2074c047919103a2071c0bf84f709d213cc0c0818302aa028c1a18089012e03040108275257e455432c80bc8147023c83b86250c6a1aa400f811301460b5c36d80ab89120e9c05580db835e0322051c30d04ea076c82c408f8bbe1b6413b8112811306140c1806b19ca0604067836701c205fc27484f303ee02241ad863c8113157431a860f04aa496418e86db05ad01ae0c08183030a03841b3810902620b3404480c91f4a028c347878501b6071c0e982c705aa4afc08985df03760ebc33283030b4a45dc261806b03ee06c4083808e81b704240448fa501461a3c064818509fa060c26d871f1819028e064812b026206140708367001e1abc0e39127058e03c40ed819b014601dc6eb863703cd0226084813109fa0d9c1e780db01121abc31286291d060b1c16a80df0bca135c63940df8306) (q (ReplayFast.packedGroup 6 0x2ac7f980e7040218e480140e781563e442fe80eb1c9a009402880e501ce18dc112819b1ec20b2c0f28f57057a01dc11c87ba81cf3e440758e4d0bfa009469980510b2a039431f81b100ea019c2dc822101ce23b42f68239043207843dd40f79bde37f46ff8de50bde16bc21d814f0f9e204c310823915cd02a62c782170219014683d805100ea02a2047c06123010146028827b01de41ec0a34051809e061c03180f7011e124c028864081ef061c027806301de187408791cf09f613d420684bf030a41d492e80f70041082e78381391e25079618083b0834701c476b8133069d0656123908a82ff28440bf416d9f163e340a98f88829b3e3c09f8f8a82233fec80d813f1fc5014683d863900a1043620b88a880a302240c38bff00a101d604480d90222051c05582cb104a043431c8023008a14041188a89029a01d403b816d1caa059c76890110346082c3b7416d8402057420c8e4c822302240778111032a061c165803f105e14041188a8902da054c7268419200106560778089186a18e44fd820c822303b407780891f2e3fcc72a8e9f00b2022c0888c350c6e3f7411d90130886034c3a8880d103618e410f41119f2e061c80782cb007e059c1d881e50b3e40541bc82390476439c7de4015802a04443bc40158f1600042318233044a077c282801507621c14006819484f7061421984310c7213d40cd427981ca0c220a3c14704f2377409c8de484f3051c0ae81631fad0836118820c84ef056c7814195844a06540ef800f150105660c2815920ad060e2cc8182830f061c7ee8fd702a63f9a0c3c1871fe604fc8074187827205847ff4027830e009a13ac905004d0886110802682ff05fc01342198432009a0d7c1af004d01be037802682cb059401341bb8376009a139c7d3004d06560ca802684e3235401341438286009a0cec19d004d037e06f802684d7169c01341138226009a062c0c5004d020e04180268093012401340918122009a131c353004d097e151802684bb15c401342598bea009a12bc583004d0956254802684a31f1c013424f9456009a126d1cb004d092e47c8026849321a401342478bfe009a11fc763004d08de8268026846b2f5401342338a62009a117c4c7004d08b626a80268457134c0134229899a009a112c50f004d083e3898026837b14cc01341b18e32009a0d6c71d004d066e2aa8026831b153c01341898a9a009a0c2c511004d06062a5802682eb00040f640b5804e02d428880b1045643fa0a4c18d004d05063fb80268253054c0af8df681cb061401340d98312009a044c553004d01767818f09027e3c3a028c0270aa602aa013c05d0302009c044805101b1009e04480270302295407240d9828204a414f838d02910226036802786da009c0c081410696017404481ad065e036415387a7053d02261b6805d011206040a0834b02ea235c14f81b1044a0a9a0a5c5dd029506661809332822f1ffc088c00d1049010e705902102ba402a013c05d00da04a40a4822f04f2009c08b820f030205041c6829f0086071c08881ad03361c7c197825d1f3a240421f92bc822f06040a0827f22a60a241318234804f01740a481290302050411481b1044a08bc13c8129030205040368027088e045a013c1b100da08940a48181028208b40cd8175035a09740cc8205004e083c8fd881d1f9e06f490880cb009e0034268808e845b0b8c116422f83020eda116c38d022e0a7a114c38d053d089e3bd83e88303060402e4203827236d20b7c20302dd0836280838f151107de7e381531f69077e1068bc2837f07540ef41878a220fec1fe855501de13d48364183943606fa0c0c183030e060404441878306060400e812903ee09e419881491202186c14f40e5841e050402e81f70e9601440c381b1053e039413c4225865a07da110c511232d087e8088fe90272400210ec42b0d39077e0ef8fe4828f3f746f781471fe5071604c80ff038908667af85531ead063e3828485002b15940c780152105085602786390865084619082f4841b35340998d6881933f946fc80c92039082e0c8821d016602740808720841336ac0a98da4840f0bbc3464205865a1a6a100cdfd02ba40020f8c1471e1107560ea813902ba37820eacded02c63f6a07cc5890b1e3f82053c305014e03e20c7c567075610420bfc3eb08fe020c1e5416d9cba409c20c900e829b37bc3728dfc8153405c7f5816302c204e470090291056400a044c0a9011104d6675937481b30504716820e815300740c7408986ca09e406c818f0a72092c0fb829f03620d240448f391e4a202c0ea8149041e05b433780a9023605fc07680eb0d2a0c0413d80cb0bc207c2044c2d3020e092c9c881c5083a1e9404c82a10eb204d434a8ce705220534714807109b6022206cc27901b201b40c782d3035a0a7c12c834920aa0dd413d41f182d2028c26d8ff281b307c411280d9040107c614f827906620d2406c82a7028107ae7df81e79f5204fc7d941df9bf2051c7fe417d887610f474741778b0200c45fa416d8c46232a02ac5af087601520b5c30126d5050e82681430b4d0596243862311c5033683780ca804f009c793405580aa05ba03cc059087a080c0b5406f818a1f4a02ad0e102ed009e7408079004e3c840f38f2902ce01544019067106e03ac710405580f201bc02a8f2303ce) (ReplayFast.packedGroup 6 0x1848bb88b50b32190487281b30b0a0d8448182d70cc60bd2026c259008f3f6c0a98fec808b0bcc03181ea807b08ac008801f086608b4047403b8046022401a4023803e0224117822b0f820304078401f845e08ac00f8089273241bc320401f81de022411581bf0162004611580890022007c0778199008e04e4725822b045a0224008801f045e09e407680ef008a06640418023007600f41218191008e013409c80571de639ac10b843d00b9015e11580890022007c117827901da03bc02281990106008c01d803d04860644023804d0272003474b822b032208b421e805700ce085c02ec5b90bda315c5474057887a03d4394823924cd013609c81530c8201a47828e471d2a03d421e872904724392023c22f003e020c01e8243032200ec011822b0112066402280ef01da09e4008804700d201340b0858f1d36393c78584170116015c07a8c4f073d01360c8816d1fb23c047498e4300ae03d46c4808b11c1011e117801f010600f412181910076008c11580890332011407780ed04f200440a4822d008e01347c48f011d26390c7628057011603d439087271f4e1d243b7875105ea029413e8169033e034c12d806c809b08ac1168089003e03bc1178045010600f40a4804704860174026864504fa0bd2023c21300821644023405d845a052411780110456007c0778089008a013417a81990106302c0068415082e01745fd85910b72363c023404d803e020c01e822b01120664117804501de08b40268c570b2201040538a888107007c1158e7a80ef182c63c406385e6028202ece4902723942023c04721f21b8c32140478c8216dc31f401f811205240c0822d0456089400f847d08de11fc165808302d60c0417a82f3042203c41958311062614145f5863f0be6183a00fc011011208ac0ea822b011208bc9cc805c80230224008801f045608bc02e93990112004400f8035845606fa00fc01101120394117822b08fe01dc0f24011811208ac0cc822b045e022402280ef01da09e400880d900c2021c8bb8023007a090c0c8801f0b0e154407c8a890166011c08381a70ede396c01a80631d32016c7364063813a09dc20d809d02b63c4200fc22d0292007c115822f04f203b4077806122ee021c011803d0486018c047c5910099018e0c88f991e1e3a8472b8fdf1f7e3b4c04582170b1e0bd40ad827d0ec10116031808e803f02240a4822d0456171c3218641017a2ffc00f82f50ac2079a00fc5c70112190c115822f017a2ffc00f8045010e018c12c80cd827e3ff2022c27d0b8e1904321800d004600f40478243008a069484781e710064674088932d000a161481140bd8112171c32180e5045e08ac02e847f105e01de1c88ed680bb0334320401f8b8e08bc115807700ba37242608167184e007a02ec5c7017a08ac09880890c861904072822d17fe0174502812504c50176115856100b902f611580890c86039411782790722036c0f280bc81b708bc115827926e20e4406d40c180c60652041c22b08fe0224072822f03ca00341c8803f09e2030408b8082816302c40c08089075611bc116822b044a17b42d9863f0bfa108c004879c818311fc116822f04560394044830103ca0e4401f806b02a605740268dd2816308ac04481810c8617f400481748143028409c81611f6d02867d681531f4d025e18882aa811f3994041d0b30c81012604486428087020c024815d202241ec0214083a0f63fdc10080438112010a024d07b1be608040448e0a806b064408080a1013a1cb43bb81a6801f1e2c119818f0106003c0069083006a159423a8048811b022431f407580c600fc0bf406980d2054c0b08ec480d33b3409c8ec880cf3adc09c8eb880a308246d3404b825237ac0998ffa808b05347cc402982be054c6d3401da00e04cc6f64015802a014401f8029002a0074860802103ee3ef2012c3311085008600a8051007e023a00ec46300a2005401f8061010e00940e3801d004241f40e58ca104e500860288015007e01840438025038e072c00e8233035e061404b8021000211ac5fb840b1942050413987e50285009600a8051007e0184043823308c6205c25e81cf1941005600a8045004a4e640d8804a804b014401280f1002a45740334045802a014401280f122ba0114033c0ab20de18f2022c01527320114025d0171c020574801404580a200940788045104a16540c4800100ce02c402581c90099012e028802501e2011441281890002019c0588595009616e40e685ec8097014401280f1008a20940c480010c6e0054112915d0b7207640f982490d4a039409e804b01fe0302025c0f100ce109402587e908ee3b02033c15708ce187a025c59501e2011406c85b903421194996861f0232316a00ac051004a03c4112915d008a08cc2318247000200542ca8825021218dc30f84250632055c19187e9043a02345e88816802b000405581df0c3e0052012c04b00ce01d40128e0080cf012c055802501d6039403380ab00d218e470040698826088407b40678c6e18cc7b08234809701a4845806922be0094028801504662f145e180510ef218f42318428804b41ec02880ab01ce05747cb80251a9a078c0b3806711d90096073815d01d602ac086802503e63ef2012c051004a012c9c6402582ba3e5c72a9011004a059c3dd82392719043631c901681cf)))) (q (q (ReplayFast.packedGroup 6 0x414c0d481c52649026e04a820f00e218cc0734095841e18fc006864280d327fc00c81bd041e0194038801104ce059409e825f0042028c786812713a5006605f8a05140e0cc400c89fe80cb052403680d9013602941a6801519a600641b989ff0f42118c41a822500ca02b44e180950cde19dc99689d3004224045f48611136a071c1b0907700d211e492c8c20815b005404d80a519a600644ff834d123a01941b987a30f1e107453e810713de026421a927519d226ac32b8287133d029600a8071140d026e05f8a0480cb036407282330452014c502891d11f61e84231883500ca12fc3378095912e0082032c22902f20364669834d06e61e8c3ae80ed01d608cc0328c17123a0894123809b086a27bc20e88a1138603fc19e924d075202944e9812f17ce033c04a8c44814b4754010409b935630444f783a10429025e0c280df2322419462e80e080ef08ac14b40458bb60112034c3610859015e1fd8040808b061402280af034101162c9859104e901060088014806f055c08a403581860e8c000402397ea00dc0158dc480430524066802101ca008c1238034804701a403881bd0042039406d82470022095413381650046230c07181fb0089008e06686ad004206f403480db0022099c0b2802305de091c072813d00e209543778a8f0136015c6378ef108de308c30f84290171008e010824700d203940de80db0022099c0b2813d029601c412a80cd0d5a1bbc9a981b5014a01dc547809b004611fc020847d264a1a9c1264041804611fc232932d0c96194c02080970f550106011847f05560c4421480430aa201040ae80ac814b00440de86ef01de03543c3846502b101de01081bd00d2036c008826702ca01c4123825501ca011609e80db0136008c00f807708fe07e4022409b81363d0a03bc01f03f236c2034c0d9130a034c5c68b4701a6036c0108069033a2ddc1a4882326fe13fc547809915ea0894008807720a6052c08280a50341034e010824701ca034a073c64120de00740cc803a81a71bd406940db8042091c072801500e2034e01a80cd971602fe1168053002900860d88b8b041e00840728035970a2e3413f89f6804300d40448021002900d60d68b46804301c45c681890112118c06c898511f61e8460d80e513ed0036010822b273216cc01080110bc6030c0c0822b0c6e08940fa8035104a05ac237800d000e091407840218c6e052411280bf0b660084062819b0bd2178427b84f9019a034c179826f01b645b4161932d034217e4194916b052a09aa06dc0cd017e18dc0a480210bd2034c1798225033613e427b85e1018a16cc06d885b05360a4c164865b034217e416040db844a0fec73f848a81a718dc7e440cd8c6e052405f80210bd20bd47e440bf845a179401040bd84564572058c43f1d1502ae21d84431d19029e5488b8513fe215c56440a5837a0c5c09686510499024610781bd02ca35844d390f90d4e044a047c3ed111a27f2038c20f037a093a029c1b100a606f412e405380a6023c1718070811f06c485d85e5045a060c12b40718362091c029808f00da02ac0528091036242ec2cc805305ba092c0728331014e03945cb8a070a520d2c03840ab814a014c125861101ca023c03680ab13fe14bc65640ab80a6039412582dd036242ec0488599011e02940368331014e0d34116852700e2267c05589b504b60dc45d187a30a1a1d7412e8a0f13dd02ae2f281b11436088c3544071820e17940d8822d024a4e8c8ec850700e2066c06f80aa814f2be44e18a170d361eb412d8439154502960d890bb0122166402982dd04960364072808f0f5a10e4036891d129e249c4c6894904b60812048c0530362179450d822d047e1a441e483010b81023e0d882e12176095c2cc81ba80a706c4123805280cf281c2968b8c80a708b40d880c50bca024405f80e501b2092c50d81b300a6019c0474091812202860a4806c812308fc2f281b106da092c50d822d0dce19a40d582ed0b7a328a033c22d036203142f281490496038c3088067014201b40528b971706281c4cb812526ee14340e1876501222c02052c0b1014a029c07e850d16f502c64c680fd1239029e11680a50246438c07e81c30eca2dec57c80918eba024445040a5845a27bc4ff927b21e620e413482250eba270c0e988a080cf06c42f280e3049618440a480671629024607f8090814306c41234067845a031403689d312b62cbc60e850d00ce1d6c4508c6301fe2b5c048c2251775019e2979049106a1a8c0b987dd00ce2c8a047c1b12176092c4d38d6121f21aac2cc823e810f0cc44ca408383ba020c0af81531be9020e6f481331ff101ae296813480d314345bb4067823619bc048403d9ffa401c0b08fda803f007c01e406382c6058470340619bc204cc7f6405d9e26058478b40579df63be409c8ef6807b00f46da401f803e3c2c0998f088047008c78181f11b6d008e011815d02c63c02028c20b1e190136119822903350116278815d00d500f66dc81531b6d00a602880291d9a0574769402980a200a40998eca8077022401d8089009a04e40b0900680770964066901c8047080c6d9401f82ba057c787401d8046007400f815d1c0d008e80e8ffd02be37e200fc1530039004600880b1045608b40a48023007a011401d80ed045e09e4008801f0c3a102c27d84330112) (ReplayFast.packedGroup 6 0xdc282400d8b2a0054008800d001e07bc118400f81764daa006c015011205240078015045e0064000863f0086003407580dd1f2a086c729400d8c7e0054008822f001a06042ca85dd01860004078846f0c3e0054117801900923522007c0150112165400a822f030203940078165027a0012007c015045e18fc00683ad03020364000859500221774061800f0686004c21c801b01260c5412992e4803703c421281c90169004e00a822f0c7e00342ca800f0302036405980e5000200442ee80c3003211bc23f801301e2187c0248c531856041c1cc400f802a08bc31f800d08fa0604000859500221774061846f08fe003c00980f10c3e0c7c18882ab03f24492009c0eb044d003e2ca8015002208bc1168439265a071c352400b81120012003c021000e3ecc0558fc2800f05f40588fb88003000400a800707f6031407280570002007c0009016800f000480b800101da014400380131f99001e000801501ca03b40288027000e031402083ef04e1001e00080ed1d490006005806b00020ff4005901d07f23f946b38d65000e08a4040807d010a0394077818d030204ec72d801b01f600ec20d8505082648b4810400b81de001c007800107f208a41fe807d01ca03b409d802d01e6016421e82ad1fda398c01884170116008c019817a800f03b4007800b00020fe41fe808100fa02140778007007240747f28ea31cb600ec20d9021007a1edc0bb403da03a3e743998d8902ce167402a403b811600c42c08f9d02e21ecc3db874d0e6642543eb8d890426408490c81668073016c016843d055a3fb47318031082e022c03c802302f6047c019c55f016d00b67538e0f02563a5a007c00107e60fe41fe8ffd1fb6401c095802c80030014019806f0096000409c8395001e00f2019c00500de00041ca804b027200f401c805d1ca5003e002839500be38bc00740018096001403780010066011c02f8887007d00ce002806f0066091c01d4033800a01bc025803301da3f6c74b8059087a053c3e790d100d2125425783bf0b623fc2019c00500de104c61a80331fb5012e036804b1fc901b6002806d00df017c0ca404b809600cc7fe406d9ffa001409f901d1e8a3f12035c0ed1d4501761ca805d07fa00147a2800e80bb03b480183bd1d49015e1388027848e3ac200fc00500ae0fec7f5801f00de002c07780ed01ca009c7308377082e440202bc0ed00a3007c0288ea7200e10f4010405180a23a9202ac8db0b7e1902028c01f00830ab4801402d81de394a00fc00507ea0fbc07790171fd640a40958e60801f3eec09c8fb0800b0014060800e800b01440078247003e010407681e103f603bc01680051fb63ff47ca8e9d0152394a028c247001e012c01dc0050075012e1238326807700046a4803b007f005401f846f0302042c321403b80ae07f47dd400f801e00ec2e3801d048e0f1201dc00f0b8e171400e400f801e00ec0198dec8077003c0248e06801f0054007901d007611fc76b4033848e0012007c00f006600ee02481be80670574005801508fe16545908145078e3b3a007c16300c2005423f81a280173c4c005822b1e29002e019800b1e0e003c78b813302a636ec78680751e29003e019800b1e0e322c6478c35001e36ec0ae8f0c8067002c78380330076012c786815d1b76015c0fe8efe809700ec0198049848e4e6201dc0331e2e04cc0a98dbb1e1a1584320402380b2008a019c00b07423c1a015c22b018a41d2011c43d02dd002e0058023002a03bc70f802b07ea04ac78b402b801603bc70f80ed1cde0ef4786402380160e54011805d10560142011c3f307fa3c3478b82ad1cde04ac0748e1e801736ec0b1802b00163c6c011822900920fc401d8f0d00e601540194049872a4644065403b87e23c345e980338c663c72011cef51b7600ac0b18395009e216c7e4901f1dde2f942c781e31c3e03ac73785410e82419c0114029846608a411a401f8076061a002c01500d20ecc03580cb0302007c00283330052054c5df804902cd00a61998bc70092370a002c01f076601ac0348015019611fc01481b7010600440f081970b1a0a0401981ff0eea207c002815300960b2470286470cb9012e0658015011e19043218e09017a03c2002c3b300d601a405f8015019611fc014801103c206dc0418033211e200c0cb81ff003e37c4002804b1bf20b2410786a4803f0ecc0358069002a032c23f8029002206040ae815f1aa6354402481ff028a007c07291948093005416581ed009101ae03480190766023c0df4019802a004400c8225030211bc2f185dd018617f40048505048201a405e8037989a03c200cc015003200340464019802a00442f185dd0186060400c87ab017600dc01080a3002205240e48155014e01b200cc0d900d203c40a480e5018e0084051806d131a01ac00c4069802a00440c0807f00f601a4237847d08fe221c04885e30bba30d40fe81fb01864bac461810b0042028c54882a901ad024600a801100f601a4443846f00fe0604048800102150246024801480d3023c0768068811f022400a4069802a0ecc01d801501de00440fe808f00d20082047c63308660032034c0ab1fa1006600c820f00ca00440a580bf037a0cc41b680690136190408988e30e12171c2f1866f0d4e0d140488207105a023a048c345062e025405f80910cc6)) (q (ReplayFast.packedGroup 4 0x141431a84c3189a0f04003400b801e002c0028071001203644cb826512b60084081838d1292071c0e081d103b5003e06c800f131a004600580a1000a01c400480d91c5a09fc602400f814200241988e2d04fa00340028071172d003605083310002002c004834b02a21bb429788fb04fe0994656884d026a00943d08671024204740c98b7b1646229c7f7809f013a2b24396823d04d9002e002805301b2265405083310016002400280531c5a2e52005c00504560024050834b00a601c406c823308c6021c1b987a118362e7a004c0e5000a08ac03240018002002c002822b0742013c17b80450c720344331800c800300240058005000218e48c880768013003c0028029045208cc00586390011003e00283a1000a08a4042800b005218e404083ff247a025c1304009801617f40048005009e4a4401a802e801b00141d0822b030a0364000804d0056005c921400b81b200141158e29001609d41d08a3f009e0114331864b072e005c12892428017001403e808503d1001600a800d002a0224002800b2732003a005c00b0192018c0304005802a022400784ad0009003e00a80890002002c0df400d81120002005c00b001a005404480010039002e00a91b5001500362ca801500221774061846f0302089400685fd017a18e412080090002) (q (ReplayFast.packedGroup 3 0x1c050800100120d2c06c898d18022dea001c0a1000200241a580030022002c297800f109a0094337811b04a2003420e8b7a801f004400580050456028400480d9131a253c1198463083d002e00480a106960014038800101b2265c580841d1705001e00380111521001e06c80a1264600141158071001208cc23192770f42306c54c400381420004002822b044a00241a58071001e08cc231800b06624dd43d087a318361d745c188a71142026407f924d046e0ea40038b2f0206000c1e1813723d1001e050800500e20024072806712a9000e331938b08c6091c119833d0002089400280cf03ae000c0d48a0d0316) (ReplayFast.packedGroup 1 0x3000e028406c800100120d2c00280710016265c6008b828017002405080d900064c8c93b87a1209214bc0dc929d0cde046c12880110006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34486 : (runProg 6 (evenMask 217) (s34486,get4 s34486 0) p34486).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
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
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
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
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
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
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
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
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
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
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h28 h44 h62 h64 h72 h76 h80 h83 h88 h103 h104 h106 h120 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u19 := (R u83 Z936 83)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s34486 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3793,(R Z7777 u44 44),(R u1 Z3 1)⟩,⟨Z1042,Z5302,Z1042,Z1042⟩,⟨(R Z1866 u104 104),(R Z6074 u44 44),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2757 u56 56),(R (R Z6868 u44 44) u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u72 Z180 72),(R (R Z4308 u62 62) u126 126),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1327,Z5472,Z1327,Z1327⟩,⟨(R u106 Z2178 106),Z6272,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3026,Z7091,Z3026,Z3026⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4703 u62 62) u126 126),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u29 Z1473 29),(R (R Z5652 u62 62) u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2325 109),(R Z6524 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3255,Z7353,Z3255,Z3255⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z5166 u103 103),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u80 Z1651 80),(R (R Z5814 u62 62) u126 126),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2525 49),Z6668,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3540,(R (R (R Z7636 u28 28) u44 44) u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3848,(R (R Z7811 u64 64) u104 104),(R (R u65 Z34 65) u81 81)⟩,⟨Z1127,(R (R Z5361 u62 62) u126 126),Z1127,Z1127⟩,⟨Z1948,(R Z6124 u88 88),Z1948,Z1948⟩,⟨(R Z2810 u56 56),(R Z6947 u88 88),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z267,Z4424,Z267,Z267⟩,⟨Z1353,Z5515,Z1353,Z1353⟩,⟨(R Z2211 u44 44),(R Z6370 u104 104),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3046,(R Z7146 u104 104),Z3046,Z3046⟩⟩,⟨⟨(R u12 Z517 12),Z5076,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u93 Z1495 93),Z5695,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2385 45),Z6556,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3317,(R Z7502 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z905,Z5207,Z905,Z905⟩,⟨(R u106 Z1749 106),Z5954,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2557 113),(R Z6724 u44 44),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3614,(R (R Z7669 u44 44) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4123,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1170 u19 19),(R Z5394 u103 103),(R Z1170 u19 19),(R Z1170 u19 19)⟩,⟨Z1993,Z6160,Z1993,Z1993⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),(R (R Z6991 u28 28) u64 64),(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨Z292,(R (R Z4508 u62 62) u126 126),Z292,Z292⟩,⟨(R u83 Z1391 83),Z5558,(R u83 Z1391 83),(R u83 Z1391 83)⟩,⟨Z2239,(R (R Z6450 u28 28) u88 88),Z2239,Z2239⟩,⟨Z3084,(R (R Z7241 u28 28) u44 44),Z3084,Z3084⟩⟩,⟨⟨(R Z563 u76 76),Z5106,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1534 93),(R (R Z5723 u62 62) u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6588,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3352,(R (R Z7521 u28 28) u64 64),Z3352,Z3352⟩⟩,⟨⟨(R Z932 u81 81),Z5242,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1799,(R Z6000 u104 104),Z1799,Z1799⟩,⟨(R u113 Z2615 113),(R Z6798 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3651,(R (R Z7707 u28 28) u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z4212,(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5434,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2107 u42 42),Z6216,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2976,(R (R Z7021 u44 44) u64 64),Z2976,Z2976⟩⟩,⟨⟨(R u72 Z334 72),(R (R Z4583 u62 62) u126 126),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1446,Z5605,Z1446,Z1446⟩,⟨(R u45 Z2299 45),(R Z6486 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3100,Z7285,Z3100,Z3100⟩⟩,⟨⟨(R Z694 u16 16),(R Z5140 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1590 93),(R Z5767 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2501 49),(R Z6622 u104 104),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3456,(R (R Z7539 u44 44) u104 104),Z3456,Z3456⟩⟩,⟨⟨Z989,(R (R Z5266 u62 62) u126 126),Z989,Z989⟩,⟨Z1834,Z6034,Z1834,Z1834⟩,⟨(R u120 Z2666 120),(R Z6847 u64 64),(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3722,(R Z7743 u104 104),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3800,Z7789,(R u1 Z11 1)⟩,⟨(R u93 Z1077 93),Z5313,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z1873 45),Z6084,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2772 120),Z6876,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z194,Z4336,Z194,Z194⟩,⟨Z1335,(R (R Z5479 u62 62) u126 126),Z1335,Z1335⟩,⟨(R u106 Z2183 106),Z6288,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3031,(R Z7109 u88 88),Z3031,Z3031⟩⟩,⟨⟨Z476,(R (R Z4731 u62 62) u126 126),Z476,Z476⟩,⟨(R u29 Z1483 29),Z5666,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2331 45),(R (R Z6532 u28 28) u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3261,(R Z7362 u104 104),Z3261,Z3261⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5178,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5830 u62 62) u103 103) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2529 49),Z6678,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3559,(R Z7643 u88 88),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,(R (R Z7822 u44 44) u64 64),(R u1 Z38 1)⟩,⟨Z1139,Z5376,Z1139,Z1139⟩,⟨Z1967,Z6132,Z1967,Z1967⟩,⟨(R u120 Z2820 120),(R Z6951 u104 104),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u72 Z275 72),Z4460,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1357,Z5523,Z1357,Z1357⟩,⟨Z2222,Z6378,Z2222,Z2222⟩,⟨Z3050,Z7165,Z3050,Z3050⟩⟩,⟨⟨Z531,Z5090,Z531,Z531⟩,⟨(R u93 Z1499 93),(R (R Z5700 u62 62) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2395 45),Z6564,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3321,(R Z7506 u88 88),Z3321,Z3321⟩⟩,⟨⟨Z920,Z5216,Z920,Z920⟩,⟨(R u106 Z1753 106),Z5962,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2576 49),(R Z6757 u44 44),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3618,(R (R Z7689 u28 28) u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4144,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u83 Z1187 83),(R (R Z5406 u62 62) u126 126),(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨Z2001,Z6178,Z2001,Z2001⟩,⟨(R u49 Z2907 49),Z6996,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z314,Z4532,Z314,Z314⟩,⟨(R u83 Z1395 83),(R (R Z5575 u62 62) u126 126),(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R u106 Z2270 106),(R Z6458 u88 88),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3088,Z7251,Z3088,Z3088⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R Z5113 u62 62) u126 126),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1555 29),(R Z5731 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z6598 u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3372,Z7525,Z3372,Z3372⟩⟩,⟨⟨(R u83 Z968 83),Z5249,(R u83 Z968 83),(R u83 Z968 83)⟩,⟨(R Z1814 u103 103),Z6008,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2643,(R (R Z6821 u88 88) u104 104),Z2643,Z2643⟩,⟨Z3672,(R (R (R Z7717 u28 28) u44 44) u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4224 u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1255 29),Z5443,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2121 109),Z6238,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u106 Z2988 106),Z7054,(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R u72 Z380 72),Z4600,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1454,Z5612,Z1454,Z1454⟩,⟨(R u109 Z2313 109),(R Z6496 u28 28),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3104,Z7311,Z3104,Z3104⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z5146 u62 62) u126 126),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1594 93),Z5780,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2508 113),(R Z6630 u44 44),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3464,(R Z7543 u104 104),Z3464,Z3464⟩⟩,⟨⟨Z1008,Z5276,Z1008,Z1008⟩,⟨Z1841,Z6046,Z1841,Z1841⟩,⟨(R u120 Z2673 120),Z6853,(R u120 Z2673 120),(R u120 Z2673 120)⟩,⟨Z3739,(R Z7749 u44 44),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3816,(R (R Z7798 u44 44) u104 104),(R u65 Z21 65)⟩,⟨(R Z1091 u81 81),(R Z5319 u103 103),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1920 u103 103),Z6094,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2787,(R Z6905 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4363 u62 62) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1344,(R (R Z5497 u62 62) u126 126),Z1344,Z1344⟩,⟨(R u106 Z2187 106),(R Z6354 u88 88),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3035,(R (R Z7127 u28 28) u64 64),Z3035,Z3035⟩⟩,⟨⟨Z502,Z5062,Z502,Z502⟩,⟨(R u93 Z1487 93),(R Z5672 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2357 109),(R Z6540 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3297,(R Z7372 u104 104),Z3297,Z3297⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5185 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5855 u62 62) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2549 113),(R Z6686 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3566,(R (R Z7653 u44 44) u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,(R (R Z7832 u44 44) u64 64),(R u1 Z42 1)⟩,⟨(R Z1144 u88 88),Z5381,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1972 u104 104),(R Z6140 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2839 u103 103),Z6957,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u72 Z284 72),Z4472,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R (R Z1381 u19 19) u28 28),Z5531,(R (R Z1381 u19 19) u28 28),(R (R Z1381 u19 19) u28 28)⟩,⟨Z2230,Z6386,Z2230,Z2230⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),Z7206,(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z555,(R Z5094 u103 103),Z555,Z555⟩,⟨(R u29 Z1503 29),Z5708,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2409 109),(R Z6572 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3327,(R Z7510 u88 88),Z3327,Z3327⟩⟩,⟨⟨Z924,Z5229,Z924,Z924⟩,⟨Z1761,(R Z5982 u88 88),Z1761,Z1761⟩,⟨(R u49 Z2589 49),(R Z6768 u28 28),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3633,(R (R Z7696 u28 28) u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4160 u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u83 Z1193 83),(R (R Z5415 u62 62) u126 126),(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨Z2035,Z6196,Z2035,Z2035⟩,⟨(R u113 Z2933 113),Z7004,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z321 u8 8),Z4553,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1402,Z5587,Z1402,Z1402⟩,⟨Z2276,(R (R Z6466 u44 44) u88 88),Z2276,Z2276⟩,⟨Z3092,(R (R Z7265 u44 44) u104 104),Z3092,Z3092⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5127,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1565 29),(R (R Z5745 u62 62) u126 126),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u80 Z2477 80),(R Z6606 u104 104),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3384,Z7529,Z3384,Z3384⟩⟩,⟨⟨(R u83 Z979 83),Z5255,(R u83 Z979 83),(R u83 Z979 83)⟩,⟨Z1819,Z6016,Z1819,Z1819⟩,⟨(R Z2651 u56 56),(R (R Z6832 u28 28) u44 44),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3690,(R (R Z7729 u28 28) u64 64),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z141,Z4268,Z141,Z141⟩,⟨(R u93 Z1286 93),Z5453,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2165 106),Z6254,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z3000,(R Z7083 u88 88),Z3000,Z3000⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R Z4628 u103 103),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R Z1463 u76 76),Z5624,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u109 Z2317 109),(R (R Z6506 u28 28) u44 44),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7332 u28 28) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z746 u16 16),Z5152,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5788 u62 62) u126 126),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2513 113),(R (R Z6652 u44 44) u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3489,(R Z7547 u44 44),Z3489,Z3489⟩⟩,⟨⟨(R u83 Z1023 83),Z5284,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z1852,(R Z6058 u28 28),Z1852,Z1852⟩,⟨(R u113 Z2708 113),(R Z6857 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3760,(R Z7768 u64 64),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3824,(R Z7805 u104 104),(R u65 Z27 65)⟩,⟨Z1108,Z5353,Z1108,Z1108⟩,⟨Z1940,Z6108,Z1940,Z1940⟩,⟨Z2805,(R Z6910 u44 44),Z2805,Z2805⟩⟩,⟨⟨Z247,Z4388,Z247,Z247⟩,⟨Z1348,(R (R Z5508 u62 62) u126 126),Z1348,Z1348⟩,⟨Z2204,Z6362,Z2204,Z2204⟩,⟨Z3042,(R Z7137 u104 104),Z3042,Z3042⟩⟩,⟨⟨(R Z506 u76 76),Z5067,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1491 93),(R Z5681 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2364 109),Z6548,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u120 Z3307 120),Z7390,(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨Z894,Z5198,Z894,Z894⟩,⟨(R Z1734 u42 42),(R (R Z5866 u62 62) u126 126),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2553 113),Z6694,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3578,(R (R Z7661 u88 88) u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3882,(R Z7848 u64 64),(R u65 Z62 65)⟩,⟨Z1148,(R (R Z5388 u62 62) u126 126),Z1148,Z1148⟩,⟨(R Z1976 u104 104),Z6150,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u120 Z2877 120),(R (R Z6975 u44 44) u88 88),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u72 Z288 72),Z4491,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R (R Z1385 u19 19) u28 28),Z5541,(R (R Z1385 u19 19) u28 28),(R (R Z1385 u19 19) u28 28)⟩,⟨Z2235,Z6394,Z2235,Z2235⟩,⟨Z3080,(R Z7229 u88 88),Z3080,Z3080⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z5100 u62 62) u126 126),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1527 93),Z5716,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2424 109),Z6580,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3337,(R (R Z7514 u28 28) u104 104),Z3337,Z3337⟩⟩,⟨⟨Z928,Z5236,Z928,Z928⟩,⟨Z1787,Z5992,Z1787,Z1787⟩,⟨(R u113 (R u83 Z2605 83) 113),Z6773,(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩,⟨Z3642,(R Z7701 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4184 u62 62) u126 126),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1203,Z5422,Z1203,Z1203⟩,⟨(R (R Z2054 u8 8) u56 56),(R Z6204 u104 104),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨Z2961,(R Z7011 u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u72 Z328 72),(R Z4560 u103 103),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1440,Z5597,Z1440,Z1440⟩,⟨Z2285,(R Z6474 u88 88),Z2285,Z2285⟩,⟨Z3096,(R Z7272 u44 44),Z3096,Z3096⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5133,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1569 29),Z5758,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2491 49),(R Z6614 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3434,Z7533,Z3434,Z3434⟩⟩,⟨⟨(R u83 (R Z984 u81 81) 83),Z5259,(R u83 (R Z984 u81 81) 83),(R u83 (R Z984 u81 81) 83)⟩,⟨Z1825,(R Z6026 u64 64),Z1825,Z1825⟩,⟨(R u120 Z2659 120),Z6839,(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3706,Z7735,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4281 u103 103),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u93 Z1299 93),Z5463,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u106 Z2174 106),(R Z6262 u104 104),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3009,(R Z7087 u104 104),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4644 u62 62) u103 103) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1469 29),(R (R Z5641 u62 62) u126 126),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2321 109),(R Z6514 u28 28),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3234 u64 64),(R Z7344 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 Z755 80),Z5159,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5795 u103 103),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u113 (R Z2521 u81 81) 113),Z6660,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨Z3496,(R Z7556 u64 64),Z3496,Z3496⟩⟩,⟨⟨Z1030,(R Z5291 u103 103),Z1030,Z1030⟩,⟨Z1859,Z6066,Z1859,Z1859⟩,⟨(R u113 Z2720 113),(R (R Z6862 u64 64) u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3764,(R Z7773 u104 104),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3794,(R (R Z7781 u44 44) u64 64),(R u1 Z4 1)⟩,⟨(R u29 Z1044 29),(R (R Z5305 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1867 u104 104),Z6078,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u120 Z2763 120),Z6871,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z183,Z4320,Z183,Z183⟩,⟨(R Z1328 u28 28),(R Z5473 u103 103),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u106 Z2179 106),Z6274,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3028,Z7092,Z3028,Z3028⟩⟩,⟨⟨Z465,(R (R Z4704 u62 62) u126 126),Z465,Z465⟩,⟨(R u29 Z1475 29),Z5654,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2326 109),(R Z6526 u28 28),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3258,(R Z7354 u104 104),Z3258,Z3258⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z5167 u103 103),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R Z1654 u88 88),(R (R Z5816 u62 62) u126 126),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2526 49),(R Z6672 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3546,(R (R Z7637 u28 28) u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z35,Z3850,(R (R Z7816 u64 64) u104 104),Z35⟩,⟨Z1128,(R (R Z5371 u62 62) u126 126),Z1128,Z1128⟩,⟨Z1956,(R Z6126 u28 28),Z1956,Z1956⟩,⟨(R u120 Z2815 120),(R Z6948 u28 28),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z268 u8 8),Z4432,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1354,(R (R Z5519 u62 62) u126 126),Z1354,Z1354⟩,⟨(R Z2212 u44 44),(R Z6372 u104 104),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3047,(R (R Z7151 u64 64) u104 104),Z3047,Z3047⟩⟩,⟨⟨(R u12 Z518 12),Z5079,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1496 93),(R (R Z5696 u62 62) u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2386 45),Z6558,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3318,(R Z7503 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z906,Z5209,Z906,Z906⟩,⟨Z1750,Z5956,Z1750,Z1750⟩,⟨(R u113 Z2558 113),Z6739,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3615,(R (R Z7677 u64 64) u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4128,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1172,(R (R (R Z5395 u62 62) u103 103) u126 126),Z1172,Z1172⟩,⟨Z1996,Z6162,Z1996,Z1996⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),Z6992,(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨Z293,Z4516,Z293,Z293⟩,⟨Z1392,(R Z5560 u103 103),Z1392,Z1392⟩,⟨Z2240,(R (R Z6452 u28 28) u88 88),Z2240,Z2240⟩,⟨Z3085,(R (R Z7247 u28 28) u64 64),Z3085,Z3085⟩⟩,⟨⟨Z564,(R Z5107 u103 103),Z564,Z564⟩,⟨(R Z1552 u126 126),Z5724,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6590,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3353,Z7522,Z3353,Z3353⟩⟩,⟨⟨(R Z933 u81 81),(R (R Z5245 u62 62) u126 126),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1800,(R Z6002 u44 44),Z1800,Z1800⟩,⟨(R u113 (R u83 Z2616 83) 113),Z6800,(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩,⟨Z3652,(R (R Z7708 u28 28) u104 104),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4216,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5435 u103 103),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6218,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u106 Z2982 106),(R Z7026 u64 64),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z340,(R (R Z4584 u62 62) u126 126),Z340,Z340⟩,⟨Z1448,(R (R Z5606 u62 62) u126 126),Z1448,Z1448⟩,⟨(R u45 Z2300 45),(R (R Z6490 u64 64) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3101,(R Z7308 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R Z695 u16 16),Z5142,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1591 93),Z5774,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2505 49),(R Z6624 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3460,(R Z7540 u104 104),Z3460,Z3460⟩⟩,⟨⟨Z1001,Z5267,Z1001,Z1001⟩,⟨Z1837,Z6036,Z1837,Z1837⟩,⟨(R u120 Z2667 120),(R Z6848 u104 104),(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3724,(R Z7746 u104 104),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3810,(R Z7790 u64 64),(R u1 Z18 1)⟩,⟨(R u93 Z1082 93),Z5314,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1905 109),Z6086,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2773 120),(R Z6877 u64 64),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4340 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1336,Z5480,Z1336,Z1336⟩,⟨(R u106 Z2184 106),(R Z6290 u64 64),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3032,(R Z7119 u28 28),Z3032,Z3032⟩⟩,⟨⟨Z491,(R (R Z4732 u62 62) u126 126),Z491,Z491⟩,⟨(R u93 Z1484 93),Z5667,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2333 45),Z6534,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3263,Z7364,Z3263,Z3263⟩⟩,⟨⟨(R u80 Z819 80),Z5180,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5835 u62 62) u103 103) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2530 49),Z6680,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3560,(R (R Z7644 u88 88) u104 104),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R Z7823 u44 44),(R u1 Z39 1)⟩,⟨Z1140,Z5377,Z1140,Z1140⟩,⟨Z1968,Z6134,Z1968,Z1968⟩,⟨(R u120 Z2822 120),(R Z6952 u44 44),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4463 u62 62) u126 126),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1358,(R Z5524 u103 103),Z1358,Z1358⟩,⟨Z2223,Z6380,Z2223,Z2223⟩,⟨Z3051,(R Z7203 u88 88),Z3051,Z3051⟩⟩,⟨⟨Z550,Z5091,Z550,Z550⟩,⟨Z1500,Z5701,Z1500,Z1500⟩,⟨(R u45 Z2396 45),(R Z6566 u64 64),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3323,(R Z7507 u88 88),Z3323,Z3323⟩⟩,⟨⟨Z921,(R (R Z5220 u62 62) u126 126),Z921,Z921⟩,⟨(R u106 Z1755 106),Z5966,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2577 49),Z6758,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3619,(R (R Z7690 u28 28) u44 44),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4148,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1190,Z5409,Z1190,Z1190⟩,⟨Z2003,(R Z6186 u88 88),Z2003,Z2003⟩,⟨(R u113 Z2921 113),(R Z7000 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z315,(R (R Z4547 u62 62) u126 126),Z315,Z315⟩,⟨Z1396,Z5576,Z1396,Z1396⟩,⟨(R u106 Z2271 106),(R Z6460 u88 88),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3089,(R Z7257 u104 104),Z3089,Z3089⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z5114,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1556 29),Z5740,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u80 Z2468 80),(R Z6600 u64 64),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3373,Z7526,Z3373,Z3373⟩⟩,⟨⟨(R u83 Z969 83),(R Z5250 u103 103),(R u83 Z969 83),(R u83 Z969 83)⟩,⟨Z1815,Z6010,Z1815,Z1815⟩,⟨Z2648,(R (R Z6828 u64 64) u88 88),Z2648,Z2648⟩,⟨Z3680,(R Z7718 u28 28),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),(R (R Z4247 u62 62) u126 126),(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,⟨(R u29 Z1261 29),(R Z5446 u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2122 109),(R Z6246 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u106 Z2992 106),Z7058,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z4615 u62 62) u126 126),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1457,(R (R Z5615 u62 62) u126 126),Z1457,Z1457⟩,⟨(R u109 Z2314 109),(R Z6498 u28 28),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3105,(R Z7312 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u80 Z713 80),Z5147,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u93 Z1595 93),(R (R Z5781 u62 62) u126 126),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2509 113),(R Z6632 u44 44),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3465,(R Z7544 u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u83 Z1017 83),(R Z5277 u103 103),(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1846,Z6048,Z1846,Z1846⟩,⟨Z2674,Z6854,Z2674,Z2674⟩,⟨Z3756,(R (R Z7753 u44 44) u64 64),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3818,(R (R Z7799 u44 44) u104 104),(R u65 Z23 65)⟩,⟨Z1095,Z5330,Z1095,Z1095⟩,⟨Z1924,Z6096,Z1924,Z1924⟩,⟨Z2801,(R Z6906 u28 28),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4364 u62 62) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1345,Z5498,Z1345,Z1345⟩,⟨(R u106 Z2188 106),(R Z6356 u88 88),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3037,Z7128,Z3037,Z3037⟩⟩,⟨⟨(R u106 Z503 106),Z5063,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u93 Z1488 93),Z5674,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2359 109),(R Z6542 u44 44),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u120 Z3298 120),(R (R Z7376 u64 64) u104 104),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5186,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5856,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2550 113),(R Z6688 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3572,(R Z7655 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,Z7835,(R u1 Z43 1)⟩,⟨(R Z1145 u88 88),Z5384,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1973 u104 104),(R Z6142 u44 44),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u120 Z2867 120),(R (R Z6971 u28 28) u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u72 Z285 72),Z4476,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R (R Z1382 u19 19) u28 28),Z5533,(R (R Z1382 u19 19) u28 28),(R (R Z1382 u19 19) u28 28)⟩,⟨Z2232,Z6388,Z2232,Z2232⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),(R Z7207 u104 104),(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z556,Z5096,Z556,Z556⟩,⟨(R u29 Z1505 29),(R Z5709 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2411 109),(R Z6574 u44 44),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3328,(R (R Z7511 u64 64) u88 88),Z3328,Z3328⟩⟩,⟨⟨Z925,Z5232,Z925,Z925⟩,⟨Z1765,(R Z5986 u28 28),Z1765,Z1765⟩,⟨(R u113 Z2602 113),Z6769,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3635,(R (R Z7697 u28 28) u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4168,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1194,(R (R Z5417 u62 62) u126 126),Z1194,Z1194⟩,⟨Z2041,Z6198,Z2041,Z2041⟩,⟨(R u113 Z2934 113),(R Z7008 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z323 u8 8),Z4556,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u83 Z1404 83),Z5589,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R u106 Z2279 106),(R (R Z6468 u44 44) u88 88),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3093,(R Z7266 u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5128,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1566 29),(R (R Z5750 u62 62) u126 126),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u80 Z2480 80),(R Z6608 u104 104),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3385,(R Z7530 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u83 Z980 83),(R (R Z5256 u62 62) u126 126),(R u83 Z980 83),(R u83 Z980 83)⟩,⟨Z1821,Z6020,Z1821,Z1821⟩,⟨Z2652,(R Z6833 u28 28),Z2652,Z2652⟩,⟨Z3691,(R (R Z7732 u28 28) u64 64),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4273,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R u93 Z1287 93),Z5458,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2166 106),Z6256,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3004,(R Z7084 u28 28),Z3004,Z3004⟩⟩,⟨⟨Z406,(R Z4640 u103 103),Z406,Z406⟩,⟨(R Z1464 u76 76),(R Z5626 u103 103),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u109 Z2318 109),(R (R Z6508 u28 28) u44 44),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7333 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z5155 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5790 u103 103),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2515 113),Z6654,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3491,(R Z7548 u44 44),Z3491,Z3491⟩⟩,⟨⟨(R u83 Z1024 83),(R Z5286 u103 103),(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨Z1853,(R Z6060 u28 28),Z1853,Z1853⟩,⟨(R u113 Z2713 113),(R Z6858 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3761,(R (R Z7769 u44 44) u104 104),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3825,(R Z7806 u104 104),(R u65 Z28 65)⟩,⟨Z1111,Z5354,Z1111,Z1111⟩,⟨Z1943,Z6114,Z1943,Z1943⟩,⟨Z2807,Z6918,Z2807,Z2807⟩⟩,⟨⟨Z255,Z4399,Z255,Z255⟩,⟨Z1349,Z5509,Z1349,Z1349⟩,⟨Z2205,Z6364,Z2205,Z2205⟩,⟨Z3043,Z7139,Z3043,Z3043⟩⟩,⟨⟨Z512,Z5070,Z512,Z512⟩,⟨(R u93 Z1492 93),(R (R (R Z5685 u62 62) u103 103) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2382,Z6550,Z2382,Z2382⟩,⟨(R u120 Z3308 120),(R Z7391 u64 64),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨Z900,Z5199,Z900,Z900⟩,⟨Z1735,Z5867,Z1735,Z1735⟩,⟨(R u113 Z2554 113),Z6696,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3589,(R (R Z7662 u88 88) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3883,(R Z7851 u64 64),(R u65 Z63 65)⟩,⟨Z1158,Z5389,Z1158,Z1158⟩,⟨Z1983,Z6152,Z1983,Z1983⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z6982 u28 28),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u72 Z289 72),Z4504,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u83 Z1388 83),(R Z5543 u103 103),(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨Z2236,Z6396,Z2236,Z2236⟩,⟨Z3081,(R Z7233 u88 88),Z3081,Z3081⟩⟩,⟨⟨(R Z560 u76 76),Z5101,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1528 93),(R Z5717 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2433 u103 103),Z6582,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3339,(R (R Z7515 u28 28) u44 44),Z3339,Z3339⟩⟩,⟨⟨Z929,Z5238,Z929,Z929⟩,⟨Z1788,Z5994,Z1788,Z1788⟩,⟨(R u113 Z2612 113),(R Z6778 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3644,(R (R Z7704 u28 28) u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4188,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1206,(R (R Z5429 u62 62) u126 126),Z1206,Z1206⟩,⟨(R (R Z2055 u8 8) u56 56),(R Z6206 u44 44),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R Z2970 u42 42),(R (R Z7015 u64 64) u104 104),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u72 Z329 72),Z4565,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1441,Z5599,Z1441,Z1441⟩,⟨(R Z2293 u76 76),(R Z6476 u88 88),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3097,(R Z7273 u44 44),Z3097,Z3097⟩⟩,⟨⟨Z671,(R (R Z5136 u62 62) u126 126),Z671,Z671⟩,⟨(R u93 Z1580 93),(R (R Z5759 u62 62) u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2494 49),(R Z6616 u104 104),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3451,Z7534,Z3451,Z3451⟩⟩,⟨⟨(R u83 (R Z985 u81 81) 83),(R Z5260 u103 103),(R u83 (R Z985 u81 81) 83),(R u83 (R Z985 u81 81) 83)⟩,⟨Z1828,(R Z6028 u64 64),Z1828,Z1828⟩,⟨(R u120 Z2660 120),(R Z6840 u104 104),(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3716,(R Z7740 u64 64),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4284 u103 103),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1304 u81 81),Z5464,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u106 Z2175 106),(R Z6264 u104 104),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3011,(R Z7088 u44 44),Z3011,Z3011⟩⟩,⟨⟨(R u65 Z447 65),(R Z4648 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1470 29),Z5642,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2322 109),(R Z6516 u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3235 u64 64),(R (R Z7345 u28 28) u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u80 Z756 80),Z5162,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u80 Z1644 80),(R (R Z5805 u62 62) u126 126),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2522,Z6662,Z2522,Z2522⟩,⟨Z3528,Z7559,Z3528,Z3528⟩⟩,⟨⟨Z1031,Z5298,Z1031,Z1031⟩,⟨Z1860,Z6068,Z1860,Z1860⟩,⟨Z2731,(R Z6863 u44 44),Z2731,Z2731⟩,⟨Z3765,(R Z7774 u104 104),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3795,Z7784,(R u1 Z6 1)⟩,⟨(R u93 Z1070 93),(R (R Z5310 u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1869 u104 104),Z6080,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u120 Z2764 120),Z6872,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u72 Z186 72),Z4328,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1330 u28 28),Z5475,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u106 Z2180 106),Z6278,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3029,Z7093,Z3029,Z3029⟩⟩,⟨⟨(R u12 Z470 12),(R (R Z4723 u62 62) u126 126),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u29 Z1476 29),Z5657,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2328 109),(R Z6528 u28 28),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3259,Z7356,Z3259,Z3259⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R (R Z5170 u62 62) u103 103) u126 126),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5826 u62 62) u103 103) u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2527 49),Z6674,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3547,(R (R Z7638 u28 28) u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R (R Z7817 u64 64) u104 104),(R u1 Z36 1)⟩,⟨Z1131,Z5373,Z1131,Z1131⟩,⟨Z1957,(R Z6128 u28 28),Z1957,Z1957⟩,⟨(R u120 Z2817 120),Z6949,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z270 u8 8),Z4436,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1355,Z5520,Z1355,Z1355⟩,⟨(R Z2214 u44 44),(R Z6374 u44 44),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3048,(R (R Z7157 u44 44) u64 64),Z3048,Z3048⟩⟩,⟨⟨(R u12 Z519 12),Z5083,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1497 93),Z5697,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2393 45),Z6560,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3319,(R (R Z7504 u88 88) u104 104),Z3319,Z3319⟩⟩,⟨⟨Z907,Z5211,Z907,Z907⟩,⟨Z1751,Z5958,Z1751,Z1751⟩,⟨Z2574,Z6755,Z2574,Z2574⟩,⟨Z3616,(R Z7680 u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4132,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1174 u19 19),(R Z5396 u103 103),(R Z1174 u19 19),(R Z1174 u19 19)⟩,⟨Z1998,Z6164,Z1998,Z1998⟩,⟨Z2893,(R Z6994 u44 44),Z2893,Z2893⟩⟩,⟨⟨Z298,Z4520,Z298,Z298⟩,⟨Z1393,(R (R (R Z5564 u62 62) u103 103) u126 126),Z1393,Z1393⟩,⟨Z2241,(R Z6454 u88 88),Z2241,Z2241⟩,⟨Z3086,Z7248,Z3086,Z3086⟩⟩,⟨⟨(R u12 Z567 12),Z5109,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1553,(R Z5726 u103 103),Z1553,Z1553⟩,⟨(R (R Z2459 u16 16) u64 64),Z6592,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3357,(R Z7523 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R Z934 u81 81),Z5246,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1812 u103 103),(R Z6004 u44 44),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 (R u83 Z2617 83) 113),(R Z6805 u64 64),(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩,⟨Z3656,(R (R (R Z7711 u28 28) u64 64) u104 104),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4220,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z5441 u62 62) u126 126),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6220,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u106 Z2986 106),Z7029,(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨Z343,Z4588,Z343,Z343⟩,⟨Z1450,Z5607,Z1450,Z1450⟩,⟨(R u45 Z2301 45),(R (R Z6492 u64 64) u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3102,(R Z7309 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R u80 Z708 80),Z5143,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1592 93),(R (R Z5777 u62 62) u126 126),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2506 113),(R (R Z6626 u64 64) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3462,(R Z7541 u104 104),Z3462,Z3462⟩⟩,⟨⟨Z1002,Z5272,Z1002,Z1002⟩,⟨(R Z1839 u44 44),Z6038,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u120 Z2671 120),(R Z6849 u44 44),(R u120 Z2671 120),(R u120 Z2671 120)⟩,⟨Z3733,(R (R Z7747 u64 64) u104 104),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3811,(R Z7796 u64 64),(R u65 Z19 65)⟩,⟨(R u93 Z1083 93),Z5317,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1906 109),Z6088,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2776 120),Z6887,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4347,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1341,(R Z5482 u103 103),Z1341,Z1341⟩,⟨(R u106 Z2185 106),(R Z6291 u64 64),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3033,(R (R Z7120 u28 28) u104 104),Z3033,Z3033⟩⟩,⟨⟨(R u106 Z492 106),Z5058,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u93 Z1485 93),(R (R Z5670 u62 62) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2338 45),Z6536,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u120 Z3295 120),(R Z7369 u64 64),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z5181 u62 62) u126 126),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5837 u62 62) u103 103) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2531 49),Z6682,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3563,(R Z7646 u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3864,(R Z7825 u44 44),(R u1 Z40 1)⟩,⟨(R Z1142 u88 88),Z5379,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1969,Z6136,Z1969,Z1969⟩,⟨Z2828,Z6953,Z2828,Z2828⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4464 u62 62) u126 126),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1359,Z5526,Z1359,Z1359⟩,⟨Z2224,Z6382,Z2224,Z2224⟩,⟨Z3052,(R Z7204 u28 28),Z3052,Z3052⟩⟩,⟨⟨Z551,Z5092,Z551,Z551⟩,⟨(R u29 Z1501 29),(R (R Z5705 u62 62) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2397 45),(R Z6568 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3325,(R Z7508 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z922,Z5221,Z922,Z922⟩,⟨(R u106 Z1756 106),Z5974,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2578 49),Z6765,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3620,(R Z7691 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z87,Z4152,Z87,Z87⟩,⟨(R u83 Z1191 83),(R (R Z5410 u62 62) u126 126),(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z2031,(R Z6192 u28 28),Z2031,Z2031⟩,⟨(R u113 Z2927 113),(R Z7002 u44 44),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z318,(R (R Z4548 u62 62) u126 126),Z318,Z318⟩,⟨(R u83 Z1400 83),(R (R Z5579 u62 62) u126 126),(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨Z2273,(R (R Z6462 u88 88) u104 104),Z2273,Z2273⟩,⟨Z3090,Z7259,Z3090,Z3090⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z5122,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1557 29),(R (R Z5741 u62 62) u126 126),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u80 Z2471 80),(R (R Z6602 u44 44) u104 104),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3375,Z7527,Z3375,Z3375⟩⟩,⟨⟨(R u83 Z970 83),Z5252,(R u83 Z970 83),(R u83 Z970 83)⟩,⟨(R Z1817 u103 103),Z6012,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2649 u56 56),(R Z6830 u28 28),(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3684,(R (R Z7722 u28 28) u64 64),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4248 u62 62) u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1278,Z5448,Z1278,Z1278⟩,⟨(R u109 Z2128 109),(R Z6248 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2994 u126 126),(R Z7060 u104 104),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z4616 u62 62) u126 126),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R Z1460 u76 76),(R Z5617 u103 103),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2315 109),(R Z6500 u28 28),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7314,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z722,Z5148,Z722,Z722⟩,⟨Z1606,Z5782,Z1606,Z1606⟩,⟨(R u113 Z2511 113),(R Z6634 u44 44),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3467,(R (R Z7545 u64 64) u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u83 Z1018 83),Z5282,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨Z1847,(R Z6054 u88 88),Z1847,Z1847⟩,⟨Z2678,(R Z6855 u64 64),Z2678,Z2678⟩,⟨Z3758,(R Z7758 u64 64),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3821,(R (R Z7800 u44 44) u104 104),(R u65 Z24 65)⟩,⟨Z1101,Z5342,Z1101,Z1101⟩,⟨Z1936,(R Z6100 u64 64),Z1936,Z1936⟩,⟨Z2802,Z6907,Z2802,Z2802⟩⟩,⟨⟨(R u65 Z233 65),Z4372,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1346,(R (R Z5501 u62 62) u126 126),Z1346,Z1346⟩,⟨Z2189,(R Z6358 u28 28),Z2189,Z2189⟩,⟨Z3038,Z7131,Z3038,Z3038⟩⟩,⟨⟨(R u106 Z504 106),Z5064,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u93 Z1489 93),(R (R Z5678 u62 62) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6544 u44 44),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R u120 Z3299 120),(R (R Z7382 u44 44) u64 64),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5190 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1712,(R (R Z5860 u62 62) u126 126),Z1712,Z1712⟩,⟨(R u113 Z2551 113),Z6690,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3574,(R (R Z7659 u64 64) u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3880,Z7844,(R u1 Z44 1)⟩,⟨Z1146,Z5385,Z1146,Z1146⟩,⟨(R Z1974 u104 104),Z6146,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u120 Z2868 120),(R Z6973 u88 88),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u72 Z286 72),Z4480,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R Z1383 u28 28),Z5536,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2233,Z6390,Z2233,Z2233⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R Z7227 u28 28) u88 88),(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z557,Z5097,Z557,Z557⟩,⟨(R u29 Z1506 29),Z5712,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2420 109),(R Z6576 u44 44),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3333,(R Z7512 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z926,(R (R Z5233 u62 62) u126 126),Z926,Z926⟩,⟨Z1770,(R Z5988 u28 28),Z1770,Z1770⟩,⟨(R u113 Z2603 113),Z6770,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3639,(R (R Z7698 u28 28) u44 44),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4181 u62 62) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1198 u88 88),Z5418,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2052 u8 8),Z6200,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2942,(R (R Z7009 u44 44) u104 104),Z2942,Z2942⟩⟩,⟨⟨(R Z324 u8 8),(R Z4557 u103 103),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u83 Z1406 83),Z5592,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨(R u106 Z2280 106),(R Z6470 u88 88),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3094,(R Z7267 u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5129,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1567 29),(R (R Z5752 u62 62) u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2482 u104 104),(R Z6610 u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3390,(R Z7531 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u83 Z981 83),Z5257,(R u83 Z981 83),(R u83 Z981 83)⟩,⟨Z1822,Z6022,Z1822,Z1822⟩,⟨(R Z2653 u56 56),(R Z6834 u28 28),(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3696,(R Z7733 u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4276,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u93 Z1292 93),Z5461,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 Z2170 106),Z6258,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3005,Z7085,Z3005,Z3005⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4641 u62 62) u103 103) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1465 u76 76),(R (R (R Z5630 u62 62) u103 103) u126 126),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u109 Z2319 109),(R Z6510 u28 28),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3211,(R (R Z7342 u64 64) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R Z748 u16 16),Z5156,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5793 u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2516 113),Z6656,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3493,Z7553,Z3493,Z3493⟩⟩,⟨⟨(R u83 Z1025 83),(R Z5289 u103 103),(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨Z1854,Z6062,Z1854,Z1854⟩,⟨(R u113 Z2714 113),(R Z6860 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3762,(R Z7770 u104 104),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3830,(R (R Z7807 u64 64) u104 104),(R u65 Z30 65)⟩,⟨Z1114,(R Z5355 u103 103),Z1114,Z1114⟩,⟨Z1945,Z6116,Z1945,Z1945⟩,⟨(R Z2808 u56 56),(R Z6920 u88 88),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨Z256,(R (R Z4415 u62 62) u126 126),Z256,Z256⟩,⟨Z1350,Z5512,Z1350,Z1350⟩,⟨Z2209,Z6366,Z2209,Z2209⟩,⟨Z3044,(R Z7144 u64 64),Z3044,Z3044⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z5071 u62 62) u126 126),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1493 93),(R Z5686 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),Z6552,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u120 Z3310 120),(R Z7394 u64 64),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z901,(R Z5200 u103 103),Z901,Z901⟩,⟨(R Z1736 u42 42),(R (R Z5868 u62 62) u126 126),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2555 113),(R Z6700 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3591,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3885,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1164,(R Z5391 u103 103),Z1164,Z1164⟩,⟨Z1984,Z6154,Z1984,Z1984⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R (R Z6984 u28 28) u104 104),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨Z290,(R (R Z4505 u62 62) u126 126),Z290,Z290⟩,⟨Z1389,(R (R Z5549 u62 62) u126 126),Z1389,Z1389⟩,⟨Z2237,(R Z6398 u64 64),Z2237,Z2237⟩,⟨Z3082,(R Z7239 u28 28),Z3082,Z3082⟩⟩,⟨⟨(R Z561 u76 76),Z5103,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1531 93),Z5719,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2435,Z6584,Z2435,Z2435⟩,⟨Z3341,(R Z7516 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R Z930 u81 81),(R Z5239 u103 103),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1789,Z5996,Z1789,Z1789⟩,⟨(R u113 Z2613 113),(R Z6794 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3645,(R (R (R Z7705 u28 28) u44 44) u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4195,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1212,Z5431,Z1212,Z1212⟩,⟨(R (R Z2056 u8 8) u56 56),Z6210,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R (R Z2971 u42 42) u62 62),(R Z7016 u44 44),(R (R Z2971 u42 42) u62 62),(R (R Z2971 u42 42) u62 62)⟩⟩,⟨⟨(R u72 Z331 72),Z4568,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1443,Z5602,Z1443,Z1443⟩,⟨(R u45 Z2297 45),(R Z6480 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3098,(R (R Z7277 u44 44) u64 64),Z3098,Z3098⟩⟩,⟨⟨(R Z692 u16 16),Z5137,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1581 93),Z5760,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2495 49),(R Z6618 u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3452,Z7535,Z3452,Z3452⟩⟩,⟨⟨(R u83 (R Z986 u81 81) 83),Z5262,(R u83 (R Z986 u81 81) 83),(R u83 (R Z986 u81 81) 83)⟩,⟨Z1830,Z6030,Z1830,Z1830⟩,⟨(R u120 Z2661 120),(R Z6841 u44 44),(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3718,(R (R Z7741 u44 44) u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4291,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1307,(R Z5465 u103 103),Z1307,Z1307⟩,⟨(R u106 Z2176 106),(R Z6268 u44 44),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3018,Z7089,Z3018,Z3018⟩⟩,⟨⟨Z455,(R (R Z4687 u62 62) u126 126),Z455,Z455⟩,⟨(R u29 Z1471 29),(R (R Z5645 u62 62) u126 126),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2323 109),(R Z6518 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3237,(R (R Z7346 u28 28) u44 44),Z3237,Z3237⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z5163 u62 62) u126 126),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1645,Z5806,Z1645,Z1645⟩,⟨(R u49 Z2523 49),Z6664,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3531,(R Z7563 u64 64),Z3531,Z3531⟩⟩,⟨⟨Z1035,Z5300,Z1035,Z1035⟩,⟨Z1864,(R Z6070 u104 104),Z1864,Z1864⟩,⟨Z2734,(R Z6864 u44 44),Z2734,Z2734⟩,⟨Z3767,(R (R Z7775 u64 64) u104 104),Z3767,Z3767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3799,(R Z7786 u64 64),(R u1 Z8 1)⟩,⟨(R u93 Z1076 93),(R (R Z5312 u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1870 u104 104),Z6082,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2770,(R Z6873 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R Z191 u76 76),Z4333,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1333 u28 28),Z5478,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u106 Z2182 106),Z6280,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3030,(R Z7094 u64 64),Z3030,Z3030⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4724 u62 62) u126 126),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1477 29),(R (R Z5661 u62 62) u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2329,(R (R Z6530 u28 28) u64 64),Z2329,Z2329⟩,⟨Z3260,(R Z7361 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z5171 u103 103),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5827 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2528 49),Z6676,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3550,(R (R (R Z7642 u28 28) u64 64) u88 88),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3858,(R Z7818 u44 44),(R u1 Z37 1)⟩,⟨Z1138,(R Z5374 u103 103),Z1138,Z1138⟩,⟨Z1960,Z6130,Z1960,Z1960⟩,⟨(R u120 Z2818 120),Z6950,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z273 u8 8),(R Z4440 u103 103),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1356,Z5521,Z1356,Z1356⟩,⟨Z2219,(R Z6376 u44 44),Z2219,Z2219⟩,⟨Z3049,(R Z7162 u64 64),Z3049,Z3049⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z5086 u62 62) u126 126),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1498 93),Z5699,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2394 45),Z6562,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3320,(R (R Z7505 u44 44) u88 88),Z3320,Z3320⟩⟩,⟨⟨Z908,Z5213,Z908,Z908⟩,⟨(R u106 Z1752 106),Z5960,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2575,(R Z6756 u104 104),Z2575,Z2575⟩,⟨Z3617,(R Z7688 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4136,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u83 Z1186 83),Z5403,(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨Z1999,(R Z6168 u64 64),Z1999,Z1999⟩,⟨(R u49 Z2895 49),Z6995,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z300,(R Z4524 u103 103),Z300,Z300⟩,⟨(R u83 Z1394 83),(R Z5565 u103 103),(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨(R u106 Z2269 106),(R Z6456 u88 88),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3087,(R Z7249 u104 104),Z3087,Z3087⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z5112,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1554 29),(R (R (R Z5730 u62 62) u103 103) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6596,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3359,(R Z7524 u44 44),Z3359,Z3359⟩⟩,⟨⟨(R u83 Z967 83),Z5248,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R Z1813 u103 103),Z6006,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2628,(R (R Z6818 u28 28) u88 88),Z2628,Z2628⟩,⟨Z3671,(R (R Z7712 u28 28) u44 44),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),(R Z4223 u103 103),(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨Z1254,Z5442,Z1254,Z1254⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z6232 u64 64),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2987,(R Z7030 u64 64),Z2987,Z2987⟩⟩,⟨⟨(R Z352 u103 103),(R Z4592 u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1452,Z5608,Z1452,Z1452⟩,⟨(R u45 Z2312 45),(R Z6494 u28 28),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3103,Z7310,Z3103,Z3103⟩⟩,⟨⟨(R u80 Z711 80),Z5145,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1593 93),Z5778,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2507 113),(R (R Z6628 u64 64) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3463,(R Z7542 u104 104),Z3463,Z3463⟩⟩,⟨⟨Z1005,(R (R Z5275 u62 62) u126 126),Z1005,Z1005⟩,⟨(R Z1840 u44 44),Z6040,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u120 Z2672 120),Z6850,(R u120 Z2672 120),(R u120 Z2672 120)⟩,⟨Z3735,(R Z7748 u44 44),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3813,(R (R Z7797 u44 44) u104 104),(R u65 Z20 65)⟩,⟨(R u93 Z1088 93),Z5318,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z1917 109),Z6092,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2785 u126 126),(R Z6900 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u65 Z226 65),Z4348,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1343,(R (R (R Z5486 u62 62) u103 103) u126 126),Z1343,Z1343⟩,⟨(R u106 Z2186 106),(R Z6292 u64 64),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3034,(R Z7124 u28 28),Z3034,Z3034⟩⟩,⟨⟨(R u106 Z495 106),Z5059,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1486 93),Z5671,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z6538 u104 104),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3296,(R Z7371 u104 104),Z3296,Z3296⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5182,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5854,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2532 49),Z6684,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3564,(R (R Z7652 u88 88) u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,(R (R Z7829 u44 44) u64 64),(R u1 Z41 1)⟩,⟨(R Z1143 u88 88),(R (R Z5380 u62 62) u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1971 u104 104),(R Z6138 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2831,Z6955,Z2831,Z2831⟩⟩,⟨⟨Z282,Z4468,Z282,Z282⟩,⟨Z1360,(R (R Z5530 u62 62) u126 126),Z1360,Z1360⟩,⟨Z2225,Z6384,Z2225,Z2225⟩,⟨Z3054,Z7205,Z3054,Z3054⟩⟩,⟨⟨Z554,Z5093,Z554,Z554⟩,⟨(R u29 Z1502 29),(R (R Z5707 u62 62) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2398 45),(R Z6570 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3326,(R Z7509 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z923,Z5223,Z923,Z923⟩,⟨(R u106 Z1758 106),Z5976,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2587 49),(R Z6767 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3632,(R Z7692 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z88,Z4156,Z88,Z88⟩,⟨(R u83 Z1192 83),Z5411,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨Z2032,Z6194,Z2032,Z2032⟩,⟨(R u113 Z2928 113),Z7003,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z320,Z4552,Z320,Z320⟩,⟨(R u83 Z1401 83),(R (R Z5586 u62 62) u126 126),(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨Z2274,(R (R Z6464 u88 88) u104 104),Z2274,Z2274⟩,⟨Z3091,(R Z7264 u64 64),Z3091,Z3091⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5125 u62 62) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1564 29),Z5742,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u80 Z2474 80),(R (R Z6604 u44 44) u104 104),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3382,Z7528,Z3382,Z3382⟩⟩,⟨⟨(R u83 Z971 83),Z5253,(R u83 Z971 83),(R u83 Z971 83)⟩,⟨Z1818,Z6014,Z1818,Z1818⟩,⟨(R Z2650 u56 56),(R (R Z6831 u28 28) u104 104),(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3689,(R Z7725 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z4252,(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨(R u93 Z1281 93),(R (R Z5452 u62 62) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 Z2164 106),(R Z6250 u28 28),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2999,(R Z7067 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4620,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R Z1462 u76 76),(R (R Z5623 u62 62) u126 126),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2316 109),(R (R Z6504 u28 28) u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7319 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z724,(R Z5149 u103 103),Z724,Z724⟩,⟨(R (R Z1627 u16 16) u28 28),(R (R Z5786 u62 62) u126 126),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2512 113),(R Z6638 u44 44),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3488,(R Z7546 u44 44),Z3488,Z3488⟩⟩,⟨⟨(R u83 Z1019 83),(R (R Z5283 u62 62) u126 126),(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨Z1848,(R Z6056 u88 88),Z1848,Z1848⟩,⟨(R u49 Z2682 49),(R (R Z6856 u44 44) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3759,Z7761,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R (R (R Z7802 u44 44) u64 64) u104 104),(R u65 Z25 65)⟩,⟨Z1107,(R (R Z5350 u62 62) u126 126),Z1107,Z1107⟩,⟨Z1937,Z6106,Z1937,Z1937⟩,⟨Z2804,(R Z6909 u104 104),Z2804,Z2804⟩⟩,⟨⟨Z244,Z4380,Z244,Z244⟩,⟨Z1347,Z5502,Z1347,Z1347⟩,⟨Z2203,(R Z6360 u28 28),Z2203,Z2203⟩,⟨Z3041,(R Z7136 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R u106 Z505 106),(R Z5065 u103 103),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1490 93),Z5679,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6546,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3300,(R Z7387 u64 64),Z3300,Z3300⟩⟩,⟨⟨Z883,(R (R Z5192 u62 62) u126 126),Z883,Z883⟩,⟨(R Z1733 u42 42),(R (R Z5862 u62 62) u126 126),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2552 113),Z6692,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3575,(R (R (R Z7660 u44 44) u88 88) u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,Z7846,(R u1 Z45 1)⟩,⟨(R Z1147 u88 88),Z5387,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1975,Z6148,Z1975,Z1975⟩,⟨(R u120 Z2871 120),(R (R Z6974 u88 88) u104 104),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u72 Z287 72),(R Z4484 u103 103),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R (R Z1384 u19 19) u28 28),(R (R Z5540 u62 62) u126 126),(R (R Z1384 u19 19) u28 28),(R (R Z1384 u19 19) u28 28)⟩,⟨Z2234,Z6392,Z2234,Z2234⟩,⟨Z3079,(R Z7228 u88 88),Z3079,Z3079⟩⟩,⟨⟨Z558,Z5099,Z558,Z558⟩,⟨(R u29 Z1508 29),(R (R Z5715 u62 62) u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2421 109),Z6578,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3335,(R Z7513 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z927,Z5234,Z927,Z927⟩,⟨Z1786,Z5990,Z1786,Z1786⟩,⟨(R u113 Z2604 113),(R Z6771 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3641,(R Z7699 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4183 u62 62) u126 126),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1202,Z5421,Z1202,Z1202⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z6202 u104 104),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z2946,(R Z7010 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R Z325 u8 8),(R Z4559 u103 103),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1409,(R (R Z5596 u62 62) u126 126),Z1409,Z1409⟩,⟨(R u106 Z2282 106),(R Z6472 u88 88),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3095,(R (R Z7271 u64 64) u104 104),Z3095,Z3095⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5132,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1568 29),(R Z5753 u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2490 49),(R Z6612 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3432,(R Z7532 u44 44),Z3432,Z3432⟩⟩,⟨⟨(R u83 (R Z983 u81 81) 83),Z5258,(R u83 (R Z983 u81 81) 83),(R u83 (R Z983 u81 81) 83)⟩,⟨Z1824,Z6024,Z1824,Z1824⟩,⟨(R Z2654 u56 56),(R (R Z6838 u28 28) u64 64),(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3704,(R Z7734 u44 44),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4280,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u93 Z1293 93),(R (R Z5462 u62 62) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2171 106),Z6260,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3006,Z7086,Z3006,Z3006⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4643 u62 62) u103 103) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1468 29),(R Z5631 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2320 109),(R Z6512 u28 28),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3232 u64 64),(R Z7343 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z750,(R Z5157 u103 103),Z750,Z750⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z5794 u62 62) u103 103) u126 126),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2518 113),Z6658,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3495,Z7555,Z3495,Z3495⟩⟩,⟨⟨Z1029,(R (R (R Z5290 u62 62) u103 103) u126 126),Z1029,Z1029⟩,⟨Z1858,Z6064,Z1858,Z1858⟩,⟨(R u113 Z2719 113),(R Z6861 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3763,(R Z7771 u104 104),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3847,(R Z7810 u104 104),(R u65 Z32 65)⟩,⟨Z1117,Z5358,Z1117,Z1117⟩,⟨Z1946,(R Z6122 u88 88),Z1946,Z1946⟩,⟨(R Z2809 u56 56),(R Z6931 u64 64),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z265,(R (R Z4416 u62 62) u126 126),Z265,Z265⟩,⟨Z1352,(R Z5513 u103 103),Z1352,Z1352⟩,⟨(R Z2210 u44 44),Z6368,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3045,(R (R Z7145 u44 44) u104 104),Z3045,Z3045⟩⟩,⟨⟨(R u12 Z516 12),Z5072,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1494 93),Z5693,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2384 45),Z6554,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3313 u126 126),(R (R Z7501 u28 28) u88 88),(R Z3313 u126 126),(R Z3313 u126 126)⟩⟩,⟨⟨Z904,(R (R Z5206 u62 62) u126 126),Z904,Z904⟩,⟨(R Z1737 u42 42),(R (R Z5872 u62 62) u126 126),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2556 113),(R Z6712 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3613,(R (R Z7668 u44 44) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1169 u19 19),(R Z5392 u103 103),(R Z1169 u19 19),(R Z1169 u19 19)⟩,⟨Z1987,Z6156,Z1987,Z1987⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),(R Z6987 u28 28),(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨Z291,(R (R Z4507 u62 62) u126 126),Z291,Z291⟩,⟨Z1390,(R (R Z5557 u62 62) u126 126),Z1390,Z1390⟩,⟨Z2238,(R Z6400 u64 64),Z2238,Z2238⟩,⟨Z3083,(R (R Z7240 u28 28) u104 104),Z3083,Z3083⟩⟩,⟨⟨(R Z562 u76 76),Z5104,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1532 93),Z5722,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6586,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3351,(R Z7517 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R Z931 u81 81),Z5241,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1791,(R Z5998 u104 104),Z1791,Z1791⟩,⟨(R u113 (R u83 Z2614 83) 113),(R Z6795 u28 28),(R u113 (R u83 Z2614 83) 113),(R u113 (R u83 Z2614 83) 113)⟩,⟨Z3649,(R (R Z7706 u28 28) u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4204,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5432,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2083,Z6214,Z2083,Z2083⟩,⟨(R u106 Z2975 106),(R Z7017 u44 44),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R u72 Z332 72),Z4580,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1444,Z5603,Z1444,Z1444⟩,⟨(R u45 Z2298 45),(R Z6482 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3099,(R Z7282 u64 64),Z3099,Z3099⟩⟩,⟨⟨(R Z693 u16 16),Z5139,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1583 93),(R (R (R Z5766 u62 62) u103 103) u126 126),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2498 49),(R Z6620 u104 104),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3454,(R Z7538 u64 64),Z3454,Z3454⟩⟩,⟨⟨(R u83 (R Z988 u81 81) 83),Z5263,(R u83 (R Z988 u81 81) 83),(R u83 (R Z988 u81 81) 83)⟩,⟨Z1831,Z6032,Z1831,Z1831⟩,⟨(R u120 Z2665 120),Z6842,(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3719,(R Z7742 u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4304,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1316,(R (R Z5471 u62 62) u126 126),Z1316,Z1316⟩,⟨(R u106 Z2177 106),Z6270,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3023,Z7090,Z3023,Z3023⟩⟩,⟨⟨Z459,(R (R Z4688 u62 62) u126 126),Z459,Z459⟩,⟨(R u29 Z1472 29),Z5646,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2324 109),(R Z6520 u28 28),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3242,(R (R Z7352 u28 28) u64 64),Z3242,Z3242⟩⟩,⟨⟨Z776,Z5164,Z776,Z776⟩,⟨(R u80 Z1648 80),(R (R Z5809 u62 62) u126 126),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2524 49),Z6666,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3536,(R (R (R Z7635 u28 28) u88 88) u104 104),Z3536,Z3536⟩⟩,⟨⟨(R Z1041 u88 88),(R (R Z5301 u62 62) u126 126),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1865 u104 104),(R Z6072 u104 104),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R (R Z2755 u56 56) u62 62),(R Z6865 u44 44),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩,⟨Z3773,(R Z7776 u44 44),Z3773,Z3773⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34486 ok34486)
