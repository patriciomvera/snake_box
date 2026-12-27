import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s29494 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918823944650850332) (lf 57349) (lf 57349)) (node (lf 57727649128487) (lf 9371909846634584522782) (lf 57727649128487) (lf 57727649128487)) (node (lf 630859) (lf 9076734915458884042774) (lf 630859) (lf 630859)) (lf 130307497500845)) (node (node (lf 109961364447364) (lf 900819985864613942) (lf 109961364447364) (lf 109961364447364)) (node (lf 35737416605737) (lf 7084369478396991160372) (lf 35737416605737) (lf 35737416605737)) (node (lf 123159329734856) (lf 129753378816036) (lf 123159329734856) (lf 123159329734856)) (lf 8658002029)) (node (node (lf 29139004497941) (lf 6641539518842936737816) (lf 29139004497941) (lf 29139004497941)) (node (lf 1405152774043533336) (lf 9371954913417183887446) (lf 1405152774043533336) (lf 1405152774043533336)) (lf 6241820749) (lf 3178789)) (node (node (lf 84122774184073) (lf 8264952078723155656732) (lf 84122774184073) (lf 84122774184073)) (node (lf 1630403) (lf 1146892) (lf 1630403) (lf 1630403)) (lf 1876069) (lf 3514795))) (node (node (node (lf 1597587) (lf 864777994370547742) (lf 1597587) (lf 1597587)) (node (lf 1400971) (lf 918839882200645672) (lf 1400971) (lf 1400971)) (node (lf 100344827885064449117683724) (lf 114360350015526) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16443662547)) (node (node (lf 5167751181) (lf 1008913531800387648) (lf 5167751181) (lf 5167751181)) (node (lf 8929043885775664726162) (lf 8265105214304626065460) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12544200348022960848916) (lf 108863462883376) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 1153061708850118878)) (node (node (lf 117110136316053) (lf 7084360455804573614104) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362575901) (lf 82472499068936) (lf 4362575901) (lf 4362575901)) (lf 8523620447) (lf 3211577)) (node (node (lf 120956816359564) (lf 7896125283639350624284) (lf 120956816359564) (lf 120956816359564)) (node (lf 125907571875973) (lf 8707754992490189996044) (lf 125907571875973) (lf 125907571875973)) (lf 16443547845) (lf 3195253))) (node (node (node (lf 13221601413) (lf 112163272884264) (lf 13221601413) (lf 13221601413)) (node (lf 97318390243469) (lf 7379508371979579588652) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132620) (lf 129755526299716) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16443547829)) (node (node (lf 122891) (lf 1008918473160097859) (lf 122891) (lf 122891)) (node (lf 1098981675319574692) (lf 117659958689846) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 65426781003799) (lf 127557308317776) (lf 65426781003799) (lf 65426781003799)) (lf 3227907)) (node (node (lf 47832447000599) (lf 8265105198911463276568) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362592311) (lf 7674593206973476683784) (lf 4362592311) (lf 4362592311)) (lf 12987084341976450695248) (lf 3375433)) (node (node (lf 319523) (lf 10603528222) (lf 319523) (lf 319523)) (node (lf 1035937878814244998) (lf 130851414065166) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 15638257831) (lf 3539325))) (node (node (node (lf 13355901063) (lf 11544059948) (lf 13355901063) (lf 13355901063)) (node (lf 16040468647) (lf 7527172396562072010796) (lf 16040468647) (lf 16040468647)) (node (lf 1712209) (lf 2015350) (lf 1712209) (lf 1712209)) (lf 17114783927)) (node (node (lf 5436219401) (lf 14362001475) (lf 5436219401) (lf 5436219401)) (node (lf 855784546461073558) (lf 116561655005256) (lf 855784546461073558) (lf 855784546461073558)) (lf 778323) (lf 3522833)) (node (node (lf 100615985488007) (lf 864776894657396764) (lf 100615985488007) (lf 100615985488007)) (node (lf 1581121) (lf 134149546344456) (lf 1581121) (lf 1581121)) (lf 106994141370981130044981282) (lf 3408215)) (node (node (lf 1026919682631049378) (lf 9371765731446508404766) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 114912455614661) (lf 129752305074196) (lf 114912455614661) (lf 114912455614661)) (lf 1925227) (lf 819738699561877528)))) (node (node (node (node (lf 1138821) (lf 1008913529384468508) (lf 1138821) (lf 1138821)) (node (lf 3288670245) (lf 918828887084204072) (lf 3288670245) (lf 3288670245)) (node (lf 13758980235) (lf 91270471270436) (lf 13758980235) (lf 13758980235)) (lf 130307833036972)) (node (node (lf 11476770955) (lf 1008913531129298998) (lf 11476770955) (lf 11476770955)) (node (lf 1369129474381414440) (lf 9371765743541136310324) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 7718232147) (lf 7674638259462424887334) (lf 7718232147) (lf 7718232147)) (lf 1711438234393477180)) (node (node (lf 83418980840614172431630340) (lf 86871619387416) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 417835) (lf 5460866824533992112136) (lf 417835) (lf 417835)) (lf 6241755165) (lf 3309861)) (node (node (lf 84122707067016) (lf 7527091322972686172188) (lf 84122707067016) (lf 84122707067016)) (node (lf 46734412161093) (lf 6493992581253686394892) (lf 46734412161093) (lf 46734412161093)) (lf 7047258149) (lf 3228003))) (node (node (node (lf 1409392645) (lf 954849988058832926) (lf 1409392645) (lf 1409392645)) (node (lf 59926672416811) (lf 1144019866924613672) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912724082829) (lf 140748629475366) (lf 114912724082829) (lf 114912724082829)) (lf 16309182643)) (node (node (lf 112711552835723) (lf 13087801408) (lf 112711552835723) (lf 112711552835723)) (node (lf 64324987412501) (lf 139650057355316) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704470319253) (lf 135251742343216) (lf 134704470319253) (lf 134704470319253)) (lf 1148553160883421374)) (node (node (lf 117110136283269) (lf 7084369463003828371480) (lf 117110136283269) (lf 117110136283269)) (node (lf 499765) (lf 107761266884616) (lf 499765) (lf 499765)) (lf 6376054815) (lf 3473723)) (node (node (lf 1302559) (lf 116558702215196) (lf 1302559) (lf 1302559)) (node (lf 7822338331541218279556) (lf 8707908114877520871436) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1892455) (lf 3252619))) (node (node (node (lf 2617319431) (lf 1335336) (lf 2617319431) (lf 2617319431)) (node (lf 130304007577741) (lf 98967589650476) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449747527) (lf 129755660517446) (lf 7449747527) (lf 7449747527)) (lf 2023543)) (node (node (lf 10671480971) (lf 1144026463994478659) (lf 10671480971) (lf 10671480971)) (node (lf 1499191) (lf 109964048269376) (lf 1499191) (lf 1499191)) (node (lf 12618104422856248672278) (lf 140751448047696) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3326211)) (node (node (lf 87421443301523) (lf 711654505716105244) (lf 87421443301523) (lf 87421443301523)) (node (lf 8523341879) (lf 9445480638052814864392) (lf 8523341879) (lf 8523341879)) (lf 1585337444088922192) (lf 3391821)) (node (node (lf 1368227) (lf 8264916051025648255006) (lf 1368227) (lf 1368227)) (node (lf 44535120453701) (lf 7674638246268285353998) (lf 44535120453701) (lf 44535120453701)) (lf 16577781959) (lf 3441023))) (node (node (node (lf 2751668233) (lf 864790088998453300) (lf 2751668233) (lf 2751668233)) (node (lf 11476983951) (lf 7896125292435443646508) (lf 11476983951) (lf 11476983951)) (node (lf 6510223433) (lf 134156257230956) (lf 6510223433) (lf 6510223433)) (lf 140204310421687)) (node (node (lf 1225023082331226120) (lf 15033720928) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 1107989974220062870) (lf 116561923440716) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1827037) (lf 3375389)) (node (node (lf 6715326495144419672198) (lf 1144000075715117084) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 141300197728433) (lf 6493893502061884063756) (lf 141300197728433) (lf 141300197728433)) (lf 1876163) (lf 3359067)) (node (node (lf 10847144912192706764834) (lf 8265006123018195828766) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 114912455614601) (lf 108861583835156) (lf 114912455614601) (lf 114912455614601)) (lf 7449960491) (lf 10200834072)))) (node (node (node (node (lf 1138823) (lf 1144000075715338268) (lf 1138823) (lf 1138823)) (node (lf 57727112224777) (lf 864790088797028392) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551710789) (lf 114360215797796) (lf 59928551710789) (lf 59928551710789)) (lf 8523735147)) (node (node (lf 1155085) (lf 1144014369366499382) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 9371810779537410097204) (lf 3691421747) (lf 3691421747)) (node (lf 16309215443) (lf 8560226090190170095654) (lf 16309215443) (lf 16309215443)) (lf 14093889002893308969054)) (node (node (lf 99516339626131) (lf 864774695634141208) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548459) (lf 76974940848136) (lf 1548459) (lf 1548459)) (lf 15101304989) (lf 3326247)) (node (node (lf 1279055281468375052) (lf 7527136358968959959068) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 97926681079912863791333380) (lf 9076536751577721241612) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 6778560549) (lf 3178857))) (node (node (node (lf 4630683653) (lf 10940039198) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416805) (lf 14227767336) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306960662733) (lf 127555160834096) (lf 130306960662733) (lf 130306960662733)) (lf 7852679221)) (node (node (lf 112711552966797) (lf 13422362691) (lf 112711552966797) (lf 112711552966797)) (node (lf 64324987297813) (lf 105565330604086) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653364932) (lf 127556503011396) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 70927023611969)) (node (node (lf 7822230218758660702340) (lf 7527136356769936703512) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953559221) (lf 127552476479496) (lf 12953559221) (lf 12953559221)) (lf 15101321431) (lf 3408193)) (node (node (lf 1288081174635470862) (lf 9371909845535072895004) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1630279) (lf 9076473702282449567758) (lf 1630279) (lf 1630279)) (lf 7986864231) (lf 3187075))) (node (node (node (lf 9597689991) (lf 810742501865848876) (lf 9597689991) (lf 9597689991)) (node (lf 8707655931444491223180) (lf 100067101294636) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5033746447) (lf 127557308317776) (lf 5033746447) (lf 5033746447)) (lf 69826975031351)) (node (node (lf 3288457229) (lf 1008922877850550356) (lf 3288457229) (lf 3288457229)) (node (lf 3691307031) (lf 9371864829330008408128) (lf 3691307031) (lf 3691307031)) (node (lf 1108007568553951430) (lf 140753863966836) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3482023)) (node (node (lf 100615985504407) (lf 7526983236581629083676) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953575583) (lf 107761266884616) (lf 12953575583) (lf 12953575583)) (lf 1153045214564942032) (lf 3359055)) (node (node (lf 29140078370853) (lf 98966650126366) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120453641) (lf 114358739402766) (lf 44535120453641) (lf 44535120453641)) (lf 1621353597059760168) (lf 734172511369134104))) (node (node (node (lf 79791760605869319544422404) (lf 954862087988478004) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16040583311) (lf 8265096202707324796972) (lf 16040583311) (lf 16040583311)) (node (lf 5436448841) (lf 6494001601647080685604) (lf 5436448841) (lf 5436448841)) (lf 16577896681)) (node (node (lf 12013707411) (lf 1144037459110920259) (lf 12013707411) (lf 12013707411)) (node (lf 3691421721) (lf 123158993305676) (lf 3691421721) (lf 3691421721)) (lf 1827019) (lf 3490077)) (node (node (lf 7896026205551489900678) (lf 7379472334386467536924) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1153027620231151792) (lf 8559955859918876213260) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 1892547) (lf 3490139)) (node (node (lf 15503646887) (lf 9371846796239801221150) (lf 15503646887) (lf 15503646887)) (node (lf 128106595131529) (lf 107762206408726) (lf 128106595131529) (lf 128106595131529)) (lf 1071986469458493610) (lf 1144003925751349272)))) (node (node (node (node (lf 1204363) (lf 810734798842003486) (lf 1204363) (lf 1204363)) (node (lf 10994736873683535806474) (lf 918834384642424872) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 59928820162573) (lf 130852890460196) (lf 59928820162573) (lf 59928820162573)) (lf 17114718439)) (node (node (lf 3020005381) (lf 954868679756480547) (lf 3020005381) (lf 3020005381)) (node (lf 16308936883) (lf 9371864822732938641460) (lf 16308936883) (lf 16308936883)) (node (lf 46734814781461) (lf 140748629475366) (lf 46734814781461) (lf 46734814781461)) (lf 141304358953199)) (node (node (lf 99516339658901) (lf 7822194189957278826520) (lf 99516339658901) (lf 99516339658901)) (node (lf 104466222563498) (lf 7674485120582419595272) (lf 104466222563498) (lf 104466222563498)) (lf 1008927826794610844) (lf 3457325)) (node (node (lf 10478164998020038557708) (lf 105563585773596) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 125907840344261) (lf 96766418878476) (lf 125907840344261) (lf 125907840344261)) (lf 15638241445) (lf 3244397))) (node (node (node (lf 11074084997) (lf 1144001175226966046) (lf 11074084997) (lf 11074084997)) (node (lf 90673421184014633310388236) (lf 1144037459110920232) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130305886822541) (lf 108864805060676) (lf 130305886822541) (lf 130305886822541)) (lf 13724904574675183108148)) (node (node (lf 918828892453707914) (lf 954875276826345539) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 103915996881045) (lf 112162400469046) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002017000365523092) (lf 114362497499206) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 141304358772929)) (node (node (lf 17044108140563) (lf 109961363914776) (lf 17044108140563) (lf 17044108140563)) (node (lf 12685058205) (lf 6493992579054663139336) (lf 12685058205) (lf 12685058205)) (lf 14967038111) (lf 3547567)) (node (node (lf 122058542669974) (lf 774706000279437342) (lf 122058542669974) (lf 122058542669974)) (node (lf 127008023060679) (lf 108861181181966) (lf 127008023060679) (lf 127008023060679)) (lf 6912794663) (lf 3416479))) (node (node (node (lf 10134610055) (lf 954857689941966892) (lf 10134610055) (lf 10134610055)) (node (lf 11879669927) (lf 7896071249239915102252) (lf 11879669927) (lf 11879669927)) (node (lf 12322848423588385046542) (lf 1900648) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 16577880279)) (node (node (lf 5436219407) (lf 1144030862041055299) (lf 5436219407) (lf 5436219407)) (node (lf 100617327796375) (lf 117660629778496) (lf 100617327796375) (lf 100617327796375)) (lf 1108007568553853078) (lf 3391755)) (node (node (lf 118209782161559) (lf 9371657643955939688476) (lf 118209782161559) (lf 118209782161559)) (node (lf 17114325175) (lf 8707800026287440527368) (lf 17114325175) (lf 17114325175)) (lf 140752589668560) (lf 3391829)) (node (node (lf 99517413499013) (lf 7822239229252087496734) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259970569) (lf 96766955749396) (lf 57729259970569) (lf 57729259970569)) (lf 1621353596925313064) (lf 774708756306296856))) (node (node (node (lf 900803497552822404) (lf 1008913530995081268) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1071961176731369614) (lf 117659287601196) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 123159329734856) (lf 8560081973902582349860) (lf 123159329734856) (lf 123159329734856)) (lf 17181884660)) (node (node (lf 14161436819) (lf 17047249022) (lf 14161436819) (lf 14161436819)) (node (lf 4362510377) (lf 123159530176596) (lf 4362510377) (lf 4362510377)) (lf 6510321749) (lf 3440927)) (node (node (lf 1677910037) (lf 94568469331996) (lf 1677910037) (lf 1677910037)) (node (lf 581699) (lf 96766418878476) (lf 581699) (lf 581699)) (lf 1925283) (lf 3408225)) (node (node (lf 22542605918217) (lf 116558836432926) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044945627757707400) (lf 96767089967126) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 7315693613) (lf 107212853018652))))) (node (node (node (node (node (lf 286739) (lf 918820090991370268) (lf 286739) (lf 286739)) (node (lf 2751782921) (lf 123155906297886) (lf 2751782921) (lf 2751782921)) (node (lf 876619) (lf 9445669796933746163734) (lf 876619) (lf 876619)) (lf 130307833233612)) (node (node (lf 1006739467) (lf 954863182198366262) (lf 1006739467) (lf 1006739467)) (node (lf 3288703017) (lf 7822239241346715402292) (lf 3288703017) (lf 3288703017)) (node (lf 1728595) (lf 134151425392676) (lf 1728595) (lf 1728595)) (lf 8657936445)) (node (node (lf 46731190542357) (lf 7526983234382605828120) (lf 46731190542357) (lf 46731190542357)) (node (lf 516157) (lf 139652339056726) (lf 516157) (lf 516157)) (lf 761941) (lf 3195173)) (node (node (lf 84122707067016) (lf 98966515908636) (lf 84122707067016) (lf 84122707067016)) (node (lf 1663171) (lf 127552744914956) (lf 1663171) (lf 1663171)) (lf 7315726437) (lf 3539297))) (node (node (node (lf 7158066364012550996100) (lf 900806791725080606) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1925291) (lf 954868679756480552) (lf 1925291) (lf 1925291)) (node (lf 100344827939109294114947084) (lf 1359910) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16443662515)) (node (node (lf 42334217805837) (lf 12885426211) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482805) (lf 117659824472116) (lf 1482805) (lf 1482805)) (node (lf 12544308438262509879316) (lf 114361021104176) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 1153061708850118846)) (node (node (lf 99516339626117) (lf 7896017195049270280216) (lf 99516339626117) (lf 99516339626117)) (node (lf 532541) (lf 90169080578056) (lf 532541) (lf 532541)) (lf 6510338079) (lf 3277113)) (node (node (lf 120958896808084) (lf 112160655638556) (lf 120958896808084) (lf 120958896808084)) (node (lf 125908377247941) (lf 114358605185036) (lf 125908377247941) (lf 125908377247941)) (lf 16443547813) (lf 3277173))) (node (node (node (lf 11074183301) (lf 116561319460904) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577765) (lf 7822230229749414133804) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854107422429315212) (lf 114362497499206) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16443416757)) (node (node (lf 2080497671) (lf 13691543628) (lf 2080497671) (lf 2080497671)) (node (lf 1098981675319574676) (lf 9371909859828724056118) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 65426780905495) (lf 129756331606096) (lf 65426780905495) (lf 65426780905495)) (lf 3260675)) (node (node (lf 30238650327059) (lf 117657945423896) (lf 30238650327059) (lf 30238650327059)) (node (lf 4362592287) (lf 91268592222216) (lf 4362592287) (lf 4362592287)) (lf 1585320401457348688) (lf 3424585)) (node (node (lf 352291) (lf 7084324430306089467934) (lf 352291) (lf 352291)) (node (lf 8486466154191170060422) (lf 140747018862606) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16577847527) (lf 3359103))) (node (node (node (lf 13356032135) (lf 11543273516) (lf 13356032135) (lf 13356032135)) (node (lf 12819243151) (lf 109962706092076) (lf 12819243151) (lf 12819243151)) (node (lf 5436448841) (lf 2097280) (lf 5436448841) (lf 5436448841)) (lf 16577781975)) (node (node (lf 1225005487863463944) (lf 14362894422) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 1107989974220161190) (lf 117661166649416) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 778315) (lf 3277077)) (node (node (lf 118208171532423) (lf 918820090991149084) (lf 118208171532423) (lf 118208171532423)) (node (lf 8657575985) (lf 140746616209416) (lf 8657575985) (lf 8657575985)) (lf 1892581) (lf 3424599)) (node (node (lf 1026915284114751620) (lf 7527136360068471586846) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595147973) (lf 134150351650836) (lf 128106595147973) (lf 128106595147973)) (lf 7449976939) (lf 918823944382414872)))) (node (node (node (node (lf 1204357) (lf 10940022812) (lf 1204357) (lf 1204357)) (node (lf 57727649128485) (lf 963864884028997672) (lf 57727649128485) (lf 57727649128485)) (node (lf 15772246155) (lf 96768029491236) (lf 15772246155) (lf 15772246155)) (lf 1067481769849749676)) (node (node (lf 13624254603) (lf 12215148598) (lf 13624254603) (lf 13624254603)) (node (lf 12953460909) (lf 7527136372163099492404) (lf 12953460909) (lf 12953460909)) (node (lf 5839151123) (lf 8560081975002093977638) (lf 5839151123) (lf 5839151123)) (lf 1711431637323710524)) (node (node (lf 86321931657363) (lf 9371657641756916432920) (lf 86321931657363) (lf 86321931657363)) (node (lf 1414164371881738282) (lf 76974940848136) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 761885) (lf 3326245)) (node (node (lf 10268885128) (lf 8264961085922410414108) (lf 10268885128) (lf 10268885128)) (node (lf 46734143692805) (lf 8560027917512914272268) (lf 46734143692805) (lf 46734143692805)) (lf 7852630117) (lf 3260771))) (node (node (node (lf 2483134469) (lf 1008895937332641822) (lf 2483134469) (lf 2483134469)) (node (lf 59926403964965) (lf 13422362664) (lf 59926403964965) (lf 59926403964965)) (node (lf 112713566560397) (lf 107763951239216) (lf 112713566560397) (lf 112713566560397)) (lf 1108019665060905138)) (node (node (lf 95118293049477) (lf 1144019866924638272) (lf 95118293049477) (lf 95118293049477)) (node (lf 3557072917) (lf 7527136373262611120182) (lf 3557072917) (lf 3557072917)) (node (lf 134705007206597) (lf 140749300564016) (lf 134705007206597) (lf 134705007206597)) (lf 2105473)) (node (node (lf 6641530511650192507012) (lf 8264961083723387158552) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4094009373) (lf 108860778528776) (lf 4094009373) (lf 4094009373)) (lf 1040479) (lf 3506491)) (node (node (lf 1288063580368977934) (lf 9371900838335818137628) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 8412634141899923931268) (lf 82472901722126) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7986815079) (lf 3277175))) (node (node (node (lf 1543626759) (lf 548904) (lf 1543626759) (lf 1543626759)) (node (lf 130303739076749) (lf 9371756731943835041836) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436399631) (lf 130855172161606) (lf 5436399631) (lf 5436399631)) (lf 69826975260759)) (node (node (lf 10671480967) (lf 1144026468625399884) (lf 10671480967) (lf 10671480967)) (node (lf 3691405335) (lf 7822338327135587500096) (lf 3691405335) (lf 3691405335)) (node (lf 103367511432038389123694614) (lf 9445840965605423759440) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3350935)) (node (node (lf 100615582834835) (lf 6346391615862070296604) (lf 100615582834835) (lf 100615582834835)) (node (lf 8523341855) (lf 7674638242969750470664) (lf 8523341855) (lf 8523341855)) (lf 1585337444088905808) (lf 3440973)) (node (node (lf 1400995) (lf 94568603549726) (lf 1400995) (lf 1400995)) (node (lf 57729259987013) (lf 96766553096206) (lf 57729259987013) (lf 57729259987013)) (lf 16577781927) (lf 3473791))) (node (node (node (lf 4899151881) (lf 900818886352986164) (lf 4899151881) (lf 4899151881)) (node (lf 16040419471) (lf 112161729380396) (lf 16040419471) (lf 16040419471)) (node (lf 663625) (lf 140753327095916) (lf 663625) (lf 663625)) (lf 140204310192311)) (node (node (lf 1225023082331209736) (lf 15033172035) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 9076653868811560468630) (lf 9371900864724097204300) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1810643) (lf 3391773)) (node (node (lf 7895918115861830975622) (lf 6641602571436743295004) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115624304816) (lf 7674485122781442850828) (lf 106115624304816) (lf 106115624304816)) (lf 1876131) (lf 3391835)) (node (node (lf 10847144904496058220550) (lf 105563719991326) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128106595147913) (lf 134150351650836) (lf 128106595147913) (lf 128106595147913)) (lf 16040960235) (lf 10939990040)))) (node (node (node (node (lf 1204359) (lf 1144021518205829148) (lf 1204359) (lf 1204359)) (node (lf 3288670217) (lf 918833285130780712) (lf 3288670217) (lf 3288670217)) (node (lf 59928551710733) (lf 1343524) (lf 59928551710733) (lf 59928551710733)) (lf 8523735143)) (node (node (lf 1946263563) (lf 1144021519950659638) (lf 1946263563) (lf 1946263563)) (node (lf 3691405331) (lf 109963242962996) (lf 3691405331) (lf 3691405331)) (node (lf 14430134419) (lf 127554489745446) (lf 14430134419) (lf 14430134419)) (lf 14093889002893308837950)) (node (node (lf 117108525670547) (lf 10200875032) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564851) (lf 8707493781512778776584) (lf 1564851) (lf 1564851)) (lf 14832804045) (lf 3244331)) (node (node (lf 1279072873654419468) (lf 7822284264148849655836) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 97926681115941660810297348) (lf 7674593209172499939340) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15906709733) (lf 3211625))) (node (node (node (lf 4630814725) (lf 10603749406) (lf 4630814725) (lf 4630814725)) (node (lf 59926672416781) (lf 1144030862041055272) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306155323533) (lf 129754184122416) (lf 130306155323533) (lf 130306155323533)) (lf 7852564565)) (node (node (lf 774704907278172292) (lf 13423370312) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93091568025196665124454420) (lf 9371810780636921724982) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 990909030104334484) (lf 129755526299716) (lf 990909030104334484) (lf 990909030104334484)) (lf 8657838145)) (node (node (lf 7822230220957683957892) (lf 7822284261949826400280) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953559213) (lf 129751499767816) (lf 12953559213) (lf 12953559213)) (lf 17114603743) (lf 3473729)) (node (node (lf 10551960982613777367054) (lf 123155772080156) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 5839069255) (lf 90169483231246) (lf 5839069255) (lf 5839069255)) (lf 7449927751) (lf 3219847))) (node (node (node (lf 10134560903) (lf 864785697394393132) (lf 10134560903) (lf 10134560903)) (node (lf 8707709976289488486540) (lf 9371765739143089799212) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449698319) (lf 129756331606096) (lf 7449698319) (lf 7449698319)) (lf 13798732086116386390102)) (node (node (lf 5435940877) (lf 14228414548) (lf 5435940877) (lf 5435940877)) (node (lf 7986405415) (lf 116561118134336) (lf 7986405415) (lf 7986405415)) (lf 999917328870719638) (lf 3514795)) (node (node (lf 118208171548823) (lf 7895918118056491204636) (lf 118208171548823) (lf 118208171548823)) (node (lf 17114341567) (lf 108860778528776) (lf 17114341567) (lf 17114341567)) (lf 123709958095056) (lf 3408207)) (node (node (lf 88255274378863047984037892) (lf 9371756724247253647390) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259986953) (lf 127552879132686) (lf 57729259986953) (lf 57729259986953)) (lf 13282128667113555558440) (lf 702645109250031640))) (node (node (node (lf 110511187370119) (lf 963869282075697204) (lf 110511187370119) (lf 110511187370119)) (node (lf 855780697633505422) (lf 116559775957036) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 6510223437) (lf 91270471270436) (lf 6510223437) (lf 6510223437)) (lf 17249001705)) (node (node (lf 14161191059) (lf 17046683683) (lf 14161191059) (lf 14161191059)) (node (lf 4362526761) (lf 139651667968076) (lf 4362526761) (lf 4362526761)) (lf 1728715) (lf 3522845)) (node (node (lf 7896026205551422750854) (lf 7527046286976412385308) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 140750441922736) (lf 82472767504396) (lf 140750441922736) (lf 140750441922736)) (lf 1892515) (lf 3539291)) (node (node (lf 1035927981061849222) (lf 7822338308443889827870) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107132035209) (lf 114359276273686) (lf 128107132035209) (lf 128107132035209)) (lf 1941613) (lf 1143997876692082712)))) (node (node (node (node (lf 1335435) (lf 819744752982736926) (lf 1335435) (lf 1335435)) (node (lf 1417387) (lf 1008906378532012072) (lf 1417387) (lf 1417387)) (node (lf 59928551661581) (lf 134151425392676) (lf 59928551661581) (lf 59928551661581)) (lf 139654017663206)) (node (node (lf 5167489029) (lf 954868679756505152) (lf 5167489029) (lf 5167489029)) (node (lf 12282388627) (lf 7896161325630509187124) (lf 12282388627) (lf 12282388627)) (node (lf 64327135158293) (lf 8707908129171172032550) (lf 64327135158293) (lf 64327135158293)) (lf 141304358887647)) (node (node (lf 117108525703317) (lf 94568200896536) (lf 117108525703317) (lf 117108525703317)) (node (lf 1548349) (lf 78074452492296) (lf 1548349) (lf 1548349)) (lf 1826911) (lf 3506477)) (node (node (lf 103914386137229) (lf 9371810766343270563868) (lf 103914386137229) (lf 103914386137229)) (node (lf 112713432342661) (lf 107761535320076) (lf 112713432342661) (lf 112713432342661)) (lf 16443613413) (lf 3244399))) (node (node (node (lf 13221568645) (lf 94568939094056) (lf 13221568645) (lf 13221568645)) (node (lf 90673421238059478307651596) (lf 17046683688) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898132676) (lf 114362363281476) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16443662549)) (node (node (lf 918828892453707908) (lf 954875284275494988) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 134702859460757) (lf 9371864823832450269238) (lf 134702859460757) (lf 134702859460757)) (node (lf 1098999269653250196) (lf 127556637229126) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 17248821441)) (node (node (lf 17044108140551) (lf 112160387203096) (lf 17044108140551) (lf 17044108140551)) (node (lf 12684992669) (lf 90169080578056) (lf 12684992669) (lf 12684992669)) (lf 17114587295) (lf 3178821)) (node (node (lf 122058542669966) (lf 810734797835272222) (lf 122058542669966) (lf 122058542669966)) (node (lf 118210990497927) (lf 114358739402766) (lf 118210990497927) (lf 118210990497927)) (lf 16040927463) (lf 3441021))) (node (node (node (lf 11208351879) (lf 963864884029186092) (lf 11208351879) (lf 11208351879)) (node (lf 11879669903) (lf 8265006130714777223212) (lf 11879669903) (lf 11879669903)) (node (lf 12322920488879407054862) (lf 1933420) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 16577880247)) (node (node (lf 3288440841) (lf 1008923970718318627) (lf 3288440841) (lf 3288440841)) (node (lf 135801968418967) (lf 123158187999296) (lf 135801968418967) (lf 135801968418967)) (lf 778333) (lf 3375377)) (node (node (lf 100615985488019) (lf 774704900767809564) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564831) (lf 127552476479496) (lf 1564831) (lf 1564831)) (lf 140752589652176) (lf 3424597)) (node (node (lf 125906229502117) (lf 7896026205547059920926) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874249) (lf 107762072190996) (lf 57729796874249) (lf 57729796874249)) (lf 15638257865) (lf 810731499300347928))) (node (node (node (lf 109960357789828) (lf 12080021539) (lf 109960357789828) (lf 109960357789828)) (node (lf 1071961176731336846) (lf 9371909854331165917228) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 14027423944) (lf 8707655926492527198244) (lf 14027423944) (lf 14027423944)) (lf 16510779624)) (node (node (lf 945853788350218387) (lf 6346382606463792283672) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 4362510361) (lf 9371954912317672259668) (lf 4362510361) (lf 4362510361)) (lf 6510321741) (lf 3473695)) (node (node (lf 1677910025) (lf 9371720694350722990108) (lf 1677910025) (lf 1677910025)) (node (lf 614467) (lf 107761535320076) (lf 614467) (lf 614467)) (lf 1990851) (lf 3440993)) (node (node (lf 57727112241189) (lf 9371900839435329765406) (lf 57727112241189) (lf 57727112241189)) (node (lf 1044949476249747592) (lf 107762206408726) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 7315497005) (lf 810737553593761820))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 954852741669879836) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 139648580960286) (lf 7046766631) (lf 7046766631)) (node (lf 614411) (lf 127553416003606) (lf 614411) (lf 614411)) (lf 130307833233580)) (node (node (lf 9814001136676590682123) (lf 954870335600754742) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 4362477613) (lf 8264961099116549947444) (lf 4362477613) (lf 4362477613)) (node (lf 5839167571) (lf 140748495257636) (lf 5839167571) (lf 5839167571)) (lf 1711438234930479164)) (node (node (lf 46732801155093) (lf 7822131139562495524888) (lf 46732801155093) (lf 46732801155093)) (node (lf 499755) (lf 139653010145376) (lf 499755) (lf 499755)) (lf 6241820701) (lf 3227941)) (node (node (lf 84122707067016) (lf 9371756723147742019612) (lf 84122707067016) (lf 84122707067016)) (node (lf 1728707) (lf 129751768203276) (lf 1728707) (lf 1728707)) (lf 7852597349) (lf 3162467))) (node (node (node (lf 1089541) (lf 918821190502998046) (lf 1089541) (lf 1089541)) (node (lf 15771984011) (lf 1008911876090232872) (lf 15771984011) (lf 15771984011)) (node (lf 100344827939109294114897932) (lf 127554489745446) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16577880275)) (node (node (lf 95118293049483) (lf 12886237248) (lf 95118293049483) (lf 95118293049483)) (node (lf 3557187621) (lf 123157382692916) (lf 3557187621) (lf 3557187621)) (node (lf 134704470319301) (lf 8560226095687728234544) (lf 134704470319301) (lf 134704470319301)) (lf 1153061708849987774)) (node (node (lf 117108525670533) (lf 98966247473176) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094074925) (lf 91268592222216) (lf 4094074925) (lf 4094074925)) (lf 778327) (lf 3359035)) (node (node (lf 120958896808076) (lf 9371864809538799108124) (lf 120958896808076) (lf 120958896808076)) (node (lf 117111747289221) (lf 129751768203276) (lf 117111747289221) (lf 117111747289221)) (lf 15369543845) (lf 3309941))) (node (node (node (lf 13221666949) (lf 117660831105064) (lf 13221666949) (lf 13221666949)) (node (lf 103915728511117) (lf 7896017206044386557996) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898083468) (lf 1622086) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 134705544077493)) (node (node (lf 122887) (lf 13690830915) (lf 122887) (lf 122887)) (node (lf 1098977826827436180) (lf 123157516910646) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12618104422856248672326) (lf 134154378182736) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3293443)) (node (node (lf 47832447049751) (lf 123155503644696) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523358271) (lf 8560036922513145774088) (lf 8523358271) (lf 8523358271)) (lf 1585337444088922204) (lf 3457353)) (node (node (lf 417827) (lf 7527046288075924013086) (lf 417827) (lf 417827)) (node (lf 1035945575395639430) (lf 7674593210272011567118) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16040911047) (lf 3383707))) (node (node (node (lf 1122313) (lf 13087637548) (lf 1122313) (lf 1122313)) (node (lf 16040583345) (lf 9371846803936382615596) (lf 16040583345) (lf 16040583345)) (node (lf 6510223437) (lf 129757942218856) (lf 6510223437) (lf 6510223437)) (lf 16577781943)) (node (node (lf 1225023080049508360) (lf 1144031961552699459) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1107989974220161174) (lf 123158724870216) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 680011) (lf 3326231)) (node (node (lf 118209782210711) (lf 963856087935942684) (lf 118209782210711) (lf 118209782210711)) (node (lf 11806492703664705601584) (lf 9445777875628221857800) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 1925349) (lf 3473751)) (node (node (lf 1026919682161262724) (lf 7822284265248361283614) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 110514274869385) (lf 140747421515796) (lf 110514274869385) (lf 110514274869385)) (lf 7315742795) (lf 918817891968114712)))) (node (node (node (node (lf 1335429) (lf 10469531676) (lf 1335429) (lf 1335429)) (node (lf 2751766537) (lf 11543085096) (lf 2751766537) (lf 2751766537)) (node (lf 1053954476615417994) (lf 107763145932836) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 130307430383788)) (node (node (lf 13624270987) (lf 12214362166) (lf 13624270987) (lf 13624270987)) (node (lf 12886352044) (lf 8265006135112823734324) (lf 12886352044) (lf 12886352044)) (node (lf 14430150867) (lf 107763280150566) (lf 14430150867) (lf 14430150867)) (lf 2089087)) (node (node (lf 99516071190675) (lf 810731499300388888) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564861) (lf 6493884492663606050824) (lf 1564861) (lf 1564861)) (lf 15101305045) (lf 3162407)) (node (node (lf 10268868744) (lf 100066027552796) (lf 10268868744) (lf 10268868744)) (node (lf 55531042086981) (lf 8707601870102859120652) (lf 55531042086981) (lf 55531042086981)) (lf 7852564549) (lf 3309923))) (node (node (node (lf 4630618117) (lf 1008893184392585246) (lf 4630618117) (lf 4630618117)) (node (lf 59926403964941) (lf 13690830888) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306155323589) (lf 114361021104176) (lf 130306155323589) (lf 130306155323589)) (lf 2007157)) (node (node (lf 112710479093893) (lf 13422362659) (lf 112710479093893) (lf 112710479093893)) (node (lf 7852171301) (lf 7822284278442500816950) (lf 7852171301) (lf 7852171301)) (node (lf 121510330671253) (lf 108864805060676) (lf 121510330671253) (lf 121510330671253)) (lf 8658083937)) (node (node (lf 7822122132367603810436) (lf 100065759117336) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 499757) (lf 114358336749576) (lf 499757) (lf 499757)) (lf 778271) (lf 3350935)) (node (node (lf 1288081172555022350) (lf 8265105201110486532124) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 8412670170696942895236) (lf 6124994650483552600078) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7047274567) (lf 3342711))) (node (node (node (lf 2617434119) (lf 1597480) (lf 2617434119) (lf 2617434119)) (node (lf 6936768500368374268044) (lf 7527091331768779194412) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449747471) (lf 140750776959046) (lf 7449747471) (lf 7449747471)) (lf 69826975260727)) (node (node (lf 86871016292486) (lf 963886874261880899) (lf 86871016292486) (lf 86871016292486)) (node (lf 4228309031) (lf 8265060184905422045248) (lf 4228309031) (lf 4228309031)) (node (lf 135804116164759) (lf 134156257230956) (lf 135804116164759) (lf 135804116164759)) (lf 3416479)) (node (node (lf 118207768879251) (lf 6641539521041959993372) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953575607) (lf 96766150443016) (lf 12953575607) (lf 12953575607)) (lf 141302345490641) (lf 3457357)) (node (node (lf 1466531) (lf 7084360459103108497438) (lf 1466531) (lf 1466531)) (node (lf 40136939708425) (lf 107761669537806) (lf 40136939708425) (lf 40136939708425)) (lf 15503777959) (lf 3506559))) (node (node (node (lf 4899282953) (lf 918833290969448500) (lf 4899282953) (lf 4899282953)) (node (lf 16040583335) (lf 9371864818334892130348) (lf 16040583335) (lf 16040583335)) (node (lf 794705) (lf 140753461313646) (lf 794705) (lf 794705)) (lf 9372058511608756486326)) (node (node (lf 1543675923) (lf 15033983072) (lf 1543675923) (lf 1543675923)) (node (lf 4362526773) (lf 8265105227498765598796) (lf 4362526773) (lf 4362526773)) (lf 1810635) (lf 3440925)) (node (node (lf 7896026205551489900690) (lf 6715389547731715719196) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1153027620231151792) (lf 81373255860236) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 1925351) (lf 3440987)) (node (node (lf 88859811120682653817520134) (lf 9371810767442782191646) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107132035269) (lf 140747421515796) (lf 128107132035269) (lf 128107132035269)) (lf 15906726091) (lf 10201096216)))) (node (node (node (node (lf 1335431) (lf 107212987236382) (lf 1335431) (lf 1335431)) (node (lf 7046832169) (lf 12080021544) (lf 7046832169) (lf 7046832169)) (node (lf 59928820162629) (lf 127554355527716) (lf 59928820162629) (lf 59928820162629)) (lf 1648386740300103782)) (node (node (lf 5167489035) (lf 918839888039215168) (lf 5167489035) (lf 5167489035)) (node (lf 12282405043) (lf 7822338320538517733428) (lf 12282405043) (lf 12282405043)) (node (lf 8929188018558074372242) (lf 129753513033766) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 14093889002892771967038)) (node (node (lf 117110136283283) (lf 6641602569237720039448) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564843) (lf 78074452492296) (lf 1564843) (lf 1564843)) (lf 14832803997) (lf 3309867)) (node (node (lf 1279072875734867988) (lf 7896071240443822080028) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 97926681115943859833552900) (lf 8707610877302113878028) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16443580645) (lf 3342697))) (node (node (node (lf 9463472261) (lf 13087522846) (lf 9463472261) (lf 9463472261)) (node (lf 59926403915789) (lf 14362001448) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629957) (lf 134152230699056) (lf 130306960629957) (lf 130306960629957)) (lf 7852564533)) (node (node (lf 918820095354028164) (lf 1144024264971190339) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 99517816152213) (lf 109963377180726) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269653364884) (lf 134153572876356) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 17249067233)) (node (node (lf 7822230220957885309060) (lf 8265006119719660945432) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953559197) (lf 140746616209416) (lf 12953559197) (lf 12953559197)) (lf 15101321375) (lf 3506497)) (node (node (lf 104464276177038) (lf 9371954881531346681884) (lf 104464276177038) (lf 104464276177038)) (node (lf 6912925767) (lf 91268994875406) (lf 6912925767) (lf 6912925767)) (lf 7986798663) (lf 3375485))) (node (node (node (lf 11208302727) (lf 900814488306475052) (lf 11208302727) (lf 11208302727)) (node (lf 8707709974640019669132) (lf 7527136367765052981292) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449665551) (lf 134154378182736) (lf 7449665551) (lf 7449665551)) (lf 13798700558169410289718)) (node (node (lf 3288457225) (lf 14227767363) (lf 3288457225) (lf 3288457225)) (node (lf 7986405399) (lf 9371900858127027437632) (lf 7986405399) (lf 7986405399)) (lf 1108007568553951382) (lf 3547567)) (node (node (lf 100615582834823) (lf 8264852999531353325596) (lf 100615582834823) (lf 100615582834823)) (node (lf 1564855) (lf 114358336749576) (lf 1564855) (lf 1564855)) (lf 140752589668572) (lf 3457359)) (node (node (lf 88255274414891845003001860) (lf 7084369466302363254814) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729796874309) (lf 135249460641806) (lf 57729796874309) (lf 57729796874309)) (lf 13282128667113555558440) (lf 711652308504789016))) (node (node (node (lf 110511187370117) (lf 1008905283517022260) (lf 110511187370117) (lf 110511187370117)) (node (lf 1071961176731369638) (lf 9371900847131911159852) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 6510223433) (lf 8707610890496253411364) (lf 6510223433) (lf 6510223433)) (lf 17248985321)) (node (node (lf 12013723795) (lf 17046986878) (lf 12013723795) (lf 12013723795)) (node (lf 4362526745) (lf 8265105231896812109908) (lf 4362526745) (lf 4362526745)) (lf 122060556353738) (lf 3359007)) (node (node (lf 1253401) (lf 7822194192156302082076) (lf 1253401) (lf 1253401)) (node (lf 140750441906352) (lf 90169349013516) (lf 140750441906352) (lf 140750441906352)) (lf 1990891) (lf 3318163)) (node (node (lf 26940786663461) (lf 8265060166213724373022) (lf 26940786663461) (lf 26940786663461)) (node (lf 1044949476249747652) (lf 1228822) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 7315742797) (lf 711654507528044572)))) (node (node (node (node (lf 1597579) (lf 819741998096760862) (lf 1597579) (lf 1597579)) (node (lf 11611234443) (lf 12214255656) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947140) (lf 140748495257636) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7986913395)) (node (node (lf 3020136461) (lf 1008911880586788928) (lf 3020136461) (lf 3020136461)) (node (lf 16308953267) (lf 116560312827956) (lf 16308953267) (lf 16308953267)) (node (lf 64327135043605) (lf 9445777892120896274470) (lf 64327135043605) (lf 64327135043605)) (lf 140204310388959)) (node (node (lf 99516071190661) (lf 9371720692151699734552) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362575925) (lf 81372987424776) (lf 4362575925) (lf 4362575925)) (lf 6510338135) (lf 3211569)) (node (node (lf 121506572181645) (lf 7527172387765978988572) (lf 121506572181645) (lf 121506572181645)) (node (lf 125908377215173) (lf 8707745985290935238668) (lf 125908377215173) (lf 125908377215173)) (lf 15906676933) (lf 3285391))) (node (node (node (lf 10000375941) (lf 107214463729704) (lf 10000375941) (lf 10000375941)) (node (lf 90673421238059478307602444) (lf 6715425585324827770924) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8117504253868195217548) (lf 1605700) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16443662517)) (node (node (lf 1171471) (lf 963882476215304259) (lf 1171471) (lf 1171471)) (node (lf 134702322458773) (lf 116560447045686) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 134153707094086) (lf 1761367) (lf 1761367)) (lf 141304291655872)) (node (node (lf 30238650343447) (lf 116558433779736) (lf 30238650343447) (lf 30238650343447)) (node (lf 864795044384964764) (lf 8707601867903835865096) (lf 864795044384964764) (lf 864795044384964764)) (lf 1144037465621446814) (lf 3293509)) (node (node (lf 999903581552427150) (lf 819741997224230942) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1035945575462789314) (lf 1163278) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16577798375) (lf 3473789))) (node (node (node (lf 13355835527) (lf 1008900880973979692) (lf 13355835527) (lf 13355835527)) (node (lf 12819243175) (lf 105564659515436) (lf 12819243175) (lf 12819243175)) (node (lf 12322920488879407022094) (lf 1949806) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 17114783975)) (node (node (lf 5435924489) (lf 14362001443) (lf 5435924489) (lf 5435924489)) (node (lf 105015642742935) (lf 139650862661696) (lf 105015642742935) (lf 105015642742935)) (lf 761939) (lf 3408145)) (node (node (lf 118208171532435) (lf 810733698323644444) (lf 118208171532435) (lf 118208171532435)) (node (lf 2089151) (lf 129751499767816) (lf 2089151) (lf 2089151)) (lf 843877) (lf 3539285)) (node (node (lf 125906229436549) (lf 8264961087021922041886) (lf 125906229436549) (lf 125906229436549)) (node (lf 12101424440460528091144) (lf 114359142055956) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 15638241481) (lf 810737553325326360))) (node (node (node (lf 900803497552822404) (lf 12080930868) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1071961176328683662) (lf 123156845821996) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 15034097868) (lf 9002803831672416895012) (lf 15034097868) (lf 15034097868)) (lf 17181884648)) (node (node (lf 1220629) (lf 85772107743256) (lf 1220629) (lf 1220629)) (node (lf 3557105689) (lf 139652204838996) (lf 3557105689) (lf 3557105689)) (lf 794717) (lf 3490079)) (node (node (lf 1677893641) (lf 6715425576528734748700) (lf 1677893641) (lf 1677893641)) (node (lf 680003) (lf 108861046964236) (lf 680003) (lf 680003)) (lf 1990819) (lf 3473761)) (node (node (lf 3288670247) (lf 8265105202209998159902) (lf 3288670247) (lf 3288670247)) (node (lf 1044949476249731208) (lf 108861718052886) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 13429720636300764741676) (lf 878301993364799516))))) (node (node (node (node (node (lf 1106053) (lf 954848888547205148) (lf 1106053) (lf 1106053)) (node (lf 57727112241161) (lf 900814488306286632) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772262603) (lf 140747555733526) (lf 15772262603) (lf 15772262603)) (lf 1067481769849749676)) (node (node (lf 9597722763) (lf 1008906378532118582) (lf 9597722763) (lf 9597722763)) (node (lf 4362477609) (lf 100067638165556) (lf 4362477609) (lf 4362477609)) (node (lf 7718215763) (lf 8707908128071660404772) (lf 7718215763) (lf 7718215763)) (lf 1711438234930348092)) (node (node (lf 46732801187861) (lf 8264852997332330070040) (lf 46732801187861) (lf 46732801187861)) (node (lf 516139) (lf 5239505895649074839560) (lf 516139) (lf 516139)) (lf 761933) (lf 3260709)) (node (node (lf 10268885140) (lf 7084369465202851627036) (lf 10268885140) (lf 10268885140)) (node (lf 1613893) (lf 140746884644876) (lf 1613893) (lf 1613893)) (lf 7047258181) (lf 3195235))) (node (node (node (lf 2483101701) (lf 918841536971112478) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 12885426216) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 129753513033766) (lf 114912724082885) (lf 114912724082885)) (lf 16577880243)) (node (node (lf 112710479093899) (lf 12885450816) (lf 112710479093899) (lf 112710479093899)) (node (lf 3557187605) (lf 9371954894725486215220) (lf 3557187605) (lf 3557187605)) (node (lf 117112149942421) (lf 127555160834096) (lf 117112149942421) (lf 117112149942421)) (lf 1153061708313116862)) (node (node (lf 117110136348821) (lf 9371756720948718764056) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094074909) (lf 96766150443016) (lf 4094074909) (lf 4094074909)) (lf 8523604055) (lf 3391803)) (node (node (lf 990895282651824268) (lf 8265096193911231774748) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 8412670172896167502018) (lf 140746884644876) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 9003074085041038983332) (lf 3211639))) (node (node (node (lf 13221798021) (lf 123158389325864) (lf 13221798021) (lf 13221798021)) (node (lf 130304812916909) (lf 8264952087519248678956) (lf 130304812916909) (lf 130304812916909)) (node (lf 5436432455) (lf 127556637229126) (lf 5436432455) (lf 5436432455)) (lf 1103514964915290292)) (node (node (lf 253967) (lf 13691805772) (lf 253967) (lf 253967)) (node (lf 1098981675319459988) (lf 139650191573046) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 12617996332616565440534) (lf 135253889826896) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3318163)) (node (node (lf 84023517546404981246148614) (lf 139648178307096) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4228309023) (lf 8707610875103090622472) (lf 4228309023) (lf 4228309023)) (lf 12987084341976450695248) (lf 3375437)) (node (node (lf 1351843) (lf 7895981169550786134046) (lf 1351843) (lf 1351843)) (node (lf 1646665) (lf 9076545759876487626766) (lf 1646665) (lf 1646665)) (lf 16040911015) (lf 3408255))) (node (node (node (lf 1677795333) (lf 878301994975412276) (lf 1677795333) (lf 1677795333)) (node (lf 16040468623) (lf 7822338316140471222316) (lf 16040468623) (lf 16040468623)) (node (lf 663629) (lf 140753058660456) (lf 663629) (lf 663629)) (lf 16577650871)) (node (node (lf 1225023082331226124) (lf 15033172003) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 1107986125593821334) (lf 139651399532616) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1558297154291384394) (lf 3424537)) (node (node (lf 118209782145159) (lf 10469310492) (lf 118209782145159) (lf 118209782145159)) (node (lf 141300197744817) (lf 78074720927756) (lf 141300197744817) (lf 141300197744817)) (lf 1990885) (lf 3490135)) (node (node (lf 8412526040113556504708) (lf 7896071241543333707806) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128107132035271) (lf 96766955749396) (lf 128107132035271) (lf 128107132035271)) (lf 7315742763) (lf 954852741401444376)))) (node (node (node (node (lf 1597573) (lf 13087506460) (lf 1597573) (lf 1597573)) (node (lf 7046766629) (lf 819754091852234792) (lf 7046766629) (lf 7046766629)) (node (lf 1679437) (lf 108862657576996) (lf 1679437) (lf 1679437)) (lf 1957999)) (node (node (lf 909820592747806859) (lf 13087719478) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1466419) (lf 105565196386356) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 108862791794726) (lf 14295916691) (lf 14295916691)) (lf 70927023792239)) (node (node (lf 117108257235091) (lf 819738698689347608) (lf 117108257235091) (lf 117108257235091)) (node (lf 1548467) (lf 7674476113383164837896) (lf 1548467) (lf 1548467)) (lf 15101305037) (lf 3309863)) (node (node (lf 1286173) (lf 9371765730346996776988) (lf 1286173) (lf 1286173)) (node (lf 46734412128261) (lf 8781388846397831544844) (lf 46734412128261) (lf 46734412128261)) (lf 7852564517) (lf 3342691))) (node (node (node (lf 2483200005) (lf 10603487262) (lf 2483200005) (lf 2483200005)) (node (lf 26941055082509) (lf 1008922871206674472) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 1441840) (lf 114912724033677) (lf 114912724033677)) (lf 7852679253)) (node (node (lf 112711552835717) (lf 13423108168) (lf 112711552835717) (lf 112711552835717)) (node (lf 7852171285) (lf 8265006136212335362102) (lf 7852171285) (lf 7852171285)) (node (lf 134704470204565) (lf 114362363281476) (lf 134704470204565) (lf 134704470204565)) (lf 8658083905)) (node (node (lf 7822230220957885309074) (lf 9371765728147973521432) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 499741) (lf 1114120) (lf 499741) (lf 499741)) (lf 8523603999) (lf 3375425)) (node (node (lf 1288081174635470870) (lf 117658213859356) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 8412670172895966150788) (lf 82472901722126) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7047274535) (lf 3449251))) (node (node (node (lf 4765048839) (lf 139651063988264) (lf 4765048839) (lf 4765048839)) (node (lf 8707709976289488486564) (lf 7822239236948668891180) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449698375) (lf 1704016) (lf 7449698375) (lf 7449698375)) (lf 69826975162455)) (node (node (lf 1006739465) (lf 1008922871206674499) (lf 1006739465) (lf 1006739465)) (node (lf 4228309015) (lf 112163071557696) (lf 4228309015) (lf 4228309015)) (node (lf 135804116066455) (lf 140753327095916) (lf 135804116066455) (lf 135804116066455)) (lf 3449251)) (node (node (lf 87421443301511) (lf 7084261378811794538524) (lf 87421443301511) (lf 87421443301511)) (node (lf 1581247) (lf 8560081958509419560968) (lf 1581247) (lf 1581247)) (lf 141302345474257) (lf 3490125)) (node (node (lf 1351717) (lf 8264952079822667284510) (lf 1351717) (lf 1351717)) (node (lf 57729796874311) (lf 108861181181966) (lf 57729796874311) (lf 57729796874311)) (lf 9076870068535266164902) (lf 3539327))) (node (node (node (lf 40134926082057) (lf 954862082686615587) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040386703) (lf 7896161321232462676012) (lf 16040386703) (lf 16040386703)) (node (lf 53331750395977) (lf 140753998184566) (lf 53331750395977) (lf 53331750395977)) (lf 17249001717)) (node (node (lf 10134659219) (lf 1144037461594194016) (lf 10134659219) (lf 10134659219)) (node (lf 3691421737) (lf 117661435084876) (lf 3691421737) (lf 3691421737)) (lf 1827027) (lf 3473693)) (node (node (lf 7896026202252887867526) (lf 7084324429206577840156) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 140750441922748) (lf 7231790286609372577804) (lf 140750441922748) (lf 140750441922748)) (lf 1990887) (lf 3473755)) (node (node (lf 12282290311) (lf 109961766567966) (lf 12282290311) (lf 12282290311)) (node (lf 114912455598217) (lf 96767089967126) (lf 114912455598217) (lf 114912455598217)) (lf 16040943819) (lf 13087473688)))) (node (node (node (node (lf 1597575) (lf 774706001822973982) (lf 1597575) (lf 1597575)) (node (lf 7046766601) (lf 864791188308672552) (lf 7046766601) (lf 7046766601)) (node (lf 44535388872717) (lf 129753378816036) (lf 44535388872717) (lf 44535388872717)) (lf 17114718443)) (node (node (lf 1946263557) (lf 918839882200670272) (lf 1946263557) (lf 1946263557)) (node (lf 12148170899) (lf 112162266251316) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 134151559610406) (lf 1744981) (lf 1744981)) (lf 14093884494345342271550)) (node (node (lf 86321931657349) (lf 7379472332187444281368) (lf 86321931657349) (lf 86321931657349)) (node (lf 1466539) (lf 6493893499862860808200) (lf 1466539) (lf 1466539)) (lf 14832738461) (lf 3326251)) (node (node (lf 1279072875734867980) (lf 8265006121918684200988) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 117111747322053) (lf 7674638245168773726220) (lf 117111747322053) (lf 117111747322053)) (lf 15638241477) (lf 3178861))) (node (node (node (lf 10000343173) (lf 1144003926154002462) (lf 10000343173) (lf 10000343173)) (node (lf 90671650296583557193433100) (lf 15033172008) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 121509793800333) (lf 140749300564016) (lf 121509793800333) (lf 121509793800333)) (lf 7852433461)) (node (node (lf 918828891447050372) (lf 954875282128011340) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702322573461) (lf 7822338321638029361206) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098995421161226388) (lf 140750642741316) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 17249067201)) (node (node (lf 1237015) (lf 105563317338136) (lf 1237015) (lf 1237015)) (node (lf 12685058221) (lf 6125057697579801018376) (lf 12685058221) (lf 12685058221)) (lf 17114587351) (lf 3522881)) (node (node (lf 122056462221454) (lf 139648446742556) (lf 122056462221454) (lf 122056462221454)) (node (lf 5839052807) (lf 96766553096206) (lf 5839052807) (lf 5839052807)) (lf 7986798631) (lf 3391869))) (node (node (node (lf 13355786375) (lf 918828892922937388) (lf 13355786375) (lf 13355786375)) (node (lf 8707709976289488437388) (lf 7822284272944942678060) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12322920488879407054918) (lf 140751448047696) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 17114783987)) (node (node (lf 5435940873) (lf 14228676692) (lf 5435940873) (lf 5435940873)) (node (lf 65424633258007) (lf 8265105220901695832128) (lf 65424633258007) (lf 65424633258007)) (lf 1108003719927611542) (lf 3326217)) (node (node (lf 118207768879239) (lf 86871887822876) (lf 118207768879239) (lf 118207768879239)) (node (lf 12819292319) (lf 8560226073697495678984) (lf 12819292319) (lf 12819292319)) (lf 1153045214564942032) (lf 3375445)) (node (node (lf 88255274414894044026257412) (lf 7527091324072197799966) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 44535120437257) (lf 82473304375316) (lf 44535120437257) (lf 44535120437257)) (lf 1621353597059530792) (lf 107212584583192))) (node (node (node (lf 83572078723204) (lf 1008905279020490804) (lf 83572078723204) (lf 83572078723204)) (node (lf 1071953479747289230) (lf 8265105209906579554348) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 123709085556937) (lf 96768029491236) (lf 123709085556937) (lf 123709085556937)) (lf 140753999134952)) (node (node (lf 14161207443) (lf 17046683715) (lf 14161207443) (lf 14161207443)) (node (lf 3691323417) (lf 117661971955796) (lf 3691323417) (lf 3691323417)) (lf 1810525) (lf 3408159)) (node (node (lf 13745439023113) (lf 7895981168451274506268) (lf 13745439023113) (lf 13745439023113)) (node (lf 565315) (lf 91268860657676) (lf 565315) (lf 565315)) (lf 1925315) (lf 3375457)) (node (node (lf 2751782949) (lf 112160789856286) (lf 2751782949) (lf 2751782949)) (node (lf 936859236700815496) (lf 140747555733526) (lf 936859236700815496) (lf 936859236700815496)) (lf 7315693645) (lf 878288799225069596)))) (node (node (node (node (lf 1335443) (lf 878301993499017246) (lf 1335443) (lf 1335443)) (node (lf 15772000427) (lf 1144014369366392872) (lf 15772000427) (lf 15772000427)) (node (lf 100344237589254090412032012) (lf 96768163708966) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16577896691)) (node (node (lf 5167620109) (lf 1008911876090257472) (lf 5167620109) (lf 5167620109)) (node (lf 16308920467) (lf 9371900851529957670964) (lf 16308920467) (lf 16308920467)) (node (lf 12544308438262509879364) (lf 107763951239216) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 140204310388927)) (node (node (lf 117108257235077) (lf 6715425574329711493144) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362575917) (lf 82472499068936) (lf 4362575917) (lf 4362575917)) (lf 794719) (lf 3424565)) (node (node (lf 103364630315148) (lf 109961632350236) (lf 103364630315148) (lf 103364630315148)) (node (lf 117111478853765) (lf 108861046964236) (lf 117111478853765) (lf 117111478853765)) (lf 15906676901) (lf 3482023))) (node (node (node (lf 11074117765) (lf 107214597963816) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577771) (lf 7084360466799689891884) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707800064226900869260) (lf 127556503011396) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16443547861)) (node (node (lf 2080497675) (lf 963882483530252364) (lf 2080497675) (lf 2080497675)) (node (lf 846776247694688404) (lf 8265105215404137693238) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 47834326425623) (lf 140750776959046) (lf 47834326425623) (lf 47834326425623)) (lf 3187075)) (node (node (lf 47830836387863) (lf 9371900836136794882072) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564735) (lf 6494001586253917896712) (lf 1564735) (lf 1564735)) (lf 1843297) (lf 3342661)) (node (node (lf 303139) (lf 864777994169024542) (lf 303139) (lf 303139)) (node (lf 963880284776317062) (lf 129751902421006) (lf 963880284776317062) (lf 963880284776317062)) (lf 15638257863) (lf 3506557))) (node (node (node (lf 11208417415) (lf 1008913530458210348) (lf 11208417415) (lf 11208417415)) (node (lf 11879637135) (lf 9371810775139363586092) (lf 11879637135) (lf 11879637135)) (node (lf 12322920488879004368910) (lf 1998964) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 17114783959)) (node (node (lf 5436219405) (lf 14362632278) (lf 5436219405) (lf 5436219405)) (node (lf 135801968320663) (lf 112163608428616) (lf 135801968320663) (lf 135801968320663)) (lf 761931) (lf 3457297)) (node (node (lf 118209782145171) (lf 819740897712603164) (lf 118209782145171) (lf 118209782145171)) (node (lf 17114325151) (lf 130851011411976) (lf 17114325151) (lf 17114325151)) (lf 942147) (lf 3359063)) (node (node (lf 810742502000967812) (lf 100066161770526) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12101532526851584983048) (lf 1212436) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 128108541542600) (lf 810731500307120152))) (node (node (node (lf 109961364447366) (lf 13087703092) (lf 109961364447366) (lf 109961364447366)) (node (lf 1450033) (lf 139649520484396) (lf 1450033) (lf 1450033)) (node (lf 15034097864) (lf 127554355527716) (lf 15034097864) (lf 15034097864)) (lf 17181868264)) (node (node (lf 46732801122323) (lf 9371648634557661675544) (lf 46732801122323) (lf 46732801122323)) (node (lf 4362412057) (lf 123159664394326) (lf 4362412057) (lf 4362412057)) (lf 6510321693) (lf 3522847)) (node (node (lf 1261021641035644936) (lf 7084360458003596869660) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1614019) (lf 114358605185036) (lf 1614019) (lf 1614019)) (lf 8929278100447367282850) (lf 3490145)) (node (node (lf 26940786663433) (lf 117658348077086) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663051) (lf 114359276273686) (lf 1663051) (lf 1663051)) (lf 130307900154029) (lf 900805692213452828))))))
set_option maxRecDepth 524288 in
private def p29494 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf02001c5b10bc619543d387ad0f661cb43c386e50ac2000c0a34e3b8b76177a71cc58d093a18e23cdc7a90f351c963e28725061538de1c085bf07d60f026a8c1c91aa138d633382e6897700dc03b44b7896e13ac25d4e338cce135a1d6c37f075938c628a81a09c5f13cc27884d09c5b0c5c1394e2b862209ca714c2d103d9388e1bf80411c45389e12d83188b6f07042db4e258bc617f2711c439075510de21b842b09e938860ac818a9c3f195c2bf4dc787c6177a39ec7b30f0e15820f9c1c903e51b1e363873c8b6f16dc6e34e1d8dd61bda70dc22306311b660cd8132810b1b640424e1986be14ec0dc42e985d21c4226cc4f10875135e26b84ef09b135ae0318d6a8f63123426a479586fe1ec2174c72d0f2a1742173c2e706260ba270bc0351bb12eee0df8bba9c2b002c00381689c27001c0b543bd87020ef2163c05d07810b16163830f05893846290834b1c1f1a4c706cceb035d382e2868e098a62154a6a8c0631aa1381e0a9853909a9381608d85150969380e23b8df28ca7158432987870f661e9a700c323065a28fa6ffc4e91bfb0d64352417182fa2f7a0b6c171002605b2255c661095537ee6fd8217041a30526fdcb31041e2c8a6fcc1c7007e077a494c2fd05de0be44944df797be05e45fa4df581de04aa6f9c50d0aa5183600c80a71a01182630685650c1137c623b850f088908ee28380a11b5217ec11d87bd0e331e7c38c4def834203bc6804ded88ce24ea2d6c5ad0ba937ae2d281e6894f129c27a4de9810e02ca6f3c535037537961aa82e09bc703bc0b54de18e5a1e526efc46715e1377607781309bb7049c1614dd9810e02da6ebcd270632189c1504d159a2a13d26e9c1131ba5375635d8558884b0d3c212455b86fe143428783ae8ab3156c27485589ba714540d14dd18a6a154a6e7c08701691e863c987b30f41373604380cc9b971a6430d4dc9839608740114dc785a607b26e2c34f06d51e8e3ce87a29b870a5418c4dc18392171c2bf4dbf8e1a1e426dec013003203323dbc49f0f761d6e3d7875a8d9b1edc3668b6f8ef21512105c37707210806015803316dd07d66de8201184a07d460a4201841608046044dbd981630c40fd8c1e83a706fc0e94dbb80a601e26dcc3290d09188631084f497770aac2c4802f03a92d9e5b380df01a22eea5b3cb6701b22dfa6dbc0ef025936d61ad81b8817714ec1af86a6817302e400480ba99f70d5c67d4da39b4615126d9c513072e10f26d8c5370cd61a926d7c347027a06ba6d6c3530cae36ae35b86a49b530cb42fd86889b4f0c8c27e851d1b4b151c6d1c3650efe1e0439a44df8a66368a212c21b051609e2210c42109be10926d1c6b906a61a9a6d0c4c906eb1b3c37c437395b604d63578b04825f04bc005813481030dd4186837280ff0204003807e9b3f01141d4440d8bde10326cec08b085202da1e2c0610789366e32b86a509de18aa6ccc5471b2f1a546cac7c30eed34be1458d2e8dcf1ebc37343c58702133c2e483c49b270d743544d918b2e0e9a6c7c5990bbd12ae1ac86a2894b129425584f49b1b0a7418c4d8b8a2611026c4c6430cf5361e14a82e28e431c0c39047238f3a1c8a6c2c53f08f91e9624684f4886b167421a83ae8d8f1b1c3d24d838b4a011c1d547038f661c0a486c2ed12191c2e2df8d7c81e303c418c46cb8d961c2a12ec25d04b20c626c0c09f014225e26bfc08d01990efe1c083be9afb0e041e04d778b8a173413a4d6b870235da36ac6ff0a8e1b543c146f59ad61bd26bdc60f04f11f2e22c86d10df51d563e587549af317ac30d4d778b9a0f026bac5cb03e535ce07a81689ae311dc2a94d6f8a221bc26b6c33b19ad1d463a88d6b8f8a1dda6b4c1250226008a6b3c10f023e008a6b2c21b04f1335e28a8cd69ac7144c2594d618b92357e1c083c49abb0e042e683c49ab7143c23b843c9ab30ccc1b74d57891a12e26aac7c50ea11b8e3ce86e28f331ea43cc4d538a1e10f26a8c5cd03e5353e3bb875f8f8a1d7a6a6c6eb0ef11b4636887548ecf1e043b346cf8d9e1d8a6a5c5171a930cd40d247098e7a1dd43844d4786663492670c51719c1351669d8d438bd618126a0c5c30c3534fe10d82749a7b15bc2ba861a9a77158c2b2861a9a731b4c3df4d37812217cc6924d3580d22c9a699c129074a12ea698c7c30f6934be199836a9a5b0bac695c31704f934a605681a49a4f072c0e683189a4b086c1294d23862209f2690c40909e9347e028807b0012033268ec0590199346e36886df01cd346639886eb8f721baa68bc0cb0375345607b81b89a270e0c1c284f49a2312142644d0f815e076412a4d0d81fa18b425a4d0b852a342610d83370631341e28581949a0b33cc3984d03867204640d14d01834a068419c813099ff142c3434cfd8242063267dc15103711ec62d083ac8e031c04386c7b10e191cde36a87368f0b14ac34a46bf8d7e1e142b047cb8f3e1f2a67cc155031533de077802299eb123425a4cf38f721eda678c051019933be3978ced8f8a1bd2675c7cd0dfb1e0437e47c38f8a1f0a674c09104a5339e198836a99cb0cdc1274ce38f861f143974ce181621bc619d81a48da71b4c3784cdf813a065c66ec0e719b71bac3dc86dc99b3147c2a34cd78236068a66ac4ff06420652669c523068606ba2a5c407087515262a584db0a91) (ReplayFast.packedGroup 6 0xf4052810b00453db62d083aa9ed714440d14f698a66154a7b3c48f01f53d960fc8c8a8ebb1bcc3ae4f6386a60dba6acc3530d6e35627b0c32f0a163d7e2f986889ebb04641614f2986660a2c7944f5b891a134a7acc62d05853d5e200845a9eab175c2204f5380b6008a7a8c6bb1e9f11ec2ac4f4d8f7e1d3c2a04f4b86a63d2635b83709833170c60c4f47869a0daa7a2c53519f53d0e1a586931e8333ac0d84f3f8b920ef279ec5f304a53cee296814507661f2c0d94f398202065279bc60f017a109279ac48d09613cce09381a29e631d6c24f4f2f8a560ecc3288f2d890a1312795c6510d253ca61a783709e4f1aec78d4f258a1a3c6c27784b09e471aac0404f218a62155278fcf17083d3c7619285010146041c0cc4f1b8a1a155278ccd3b1c753c5e3a686ee8ecf1d9c3e64f158b92051a789c6490d253c4639687be9e1f168c0f04f0d8f7a1d342114f0b869a339a0efc04303bd2e3609b864905c92c4e589820d17193c2636884589e0f16640f04f058a223522781c51103493c0603083be9dff0d341b74efd8dbe1bea77dc1811bc53be62cc8ef78072078a72cc3eb1cb1371e2cb8dc68e433b3c156872099ef067427a45b980b233da0f5c5b903d53bd629986a49cdf12747374ef38da21da2778c5af0ba93bbe01f81e29ddb0d9c18c4edb8b4a3b6a775c5390375188e31182a08db300f436c4ee98b4a011c7564ee78086168c15e81e49dcb11944a24ee38ec21312770c04107513b7e2d28047075d3b76045840c9db7011c1d64ed98b2e0fb43bf4e5d808a39723bfc0410efd3b5e2118ed58e9a1da2767c2ad1d9d3b4e030870a9da316441054ecf8b1e0752766c4070be13b2e14a82e48e431c841804eaf878e3aba764c5bf0bbd3b1e01882ab03a93b163ad876a9d8700e4760c5a303c93a7e74f87929d7f0a541aa82e49d7b13a426a4ebb8ac635f275cc3371a493ade0a680fa9d6b16640f14eb389de154a758c643096d3abe2c881d30e120e4a756c1f303ca342c0f14eab8b4a0792754c03b07de01ea753c5a503c53a9612081e29d4700e40ef4ea180aa01da74fc70303a93a7602b83eb00f538de02b8e369d3700ec1f8807a9d330464222c3390a2e068a21fc43f09da111274bc5b9009e3a5638681ea9d270d341b647178e321c5a748c5451d1f1c9c3bc4e8d852a0afa745c2230afd3a2619882c09d0f190c32083ae9d0b12bc1d74e838ada180a740c6730ab139fe32184b08f671ecc5d94c199a7a19b23dcc6eb19a91ece3dc8c191765013602687b29833015c608844d1abe171460c4e7d806a01da73dc5c51abd39e628684b29cef0d7c73ac53b037539ce287843a9ce3045407d4e6f8b1a0e4a736c335034539ae1a881b49cd30a5c07d4e6780aa01ea732c1c90b8e07cc0118e63853603ea730c5170341397e28985d9896613cc21e45d789e2154a2aec5d90aba175a3dcc7b91821397625787949cb7015c1df4e5980ae1e32728c5c10bbd369e29d81bc9a6710240474d2d86aa34b2387c6c50e1d34a62c985de99bf2ecc0698b748f8b022c215840c8c3f19fc30f867c8f73112c60747af8b76177c35a8d3a8f571aec04047a98b7635e23cfc6b50ab11e7628881a08dc7143c2ab40058dc600123c7c5cd07851e362df83c28f1713fc2a240f79a2603da3c4c6b31b4d1e061958cde87230ddc1c8423b865a08ea3bfc37f1ca11dd62898d3283af145c69441bf837e075a0eac1bf03a90e561bb839483d307040f4473986b6345a37fc7390dfd1bce39c86f28dc31ce437047298f021ca23a7c7810efd1cb63c0874e8d871cb436146c98e5a1b22362c7750d891d363cf874c8e8b1e7c3a246df8f3e1b7a3a1c7af0e851c7e3d7871e8e4f1ee439347158f721c52042c7b901091d263dc87488e571f1439547738f3a1eaa389c7a90e2515863c785608ee31e342b0476f8f1615823b6c7890ac1139e3b984e68ed71db427347698ede139a395c76909cd1ca63b884e68e4f1dac273430b8e560c2a38bc72906151c56393830a84331c5410c47138e260862361c7170431001636180048d831b0400246c58d8a0012364c6c90009395e2ba86049cab17141de4deb8a223742163c381058d08060e38dea805f00bc100440d870610325ddc20f1775367e1bf8d9e9a5f0d3c697443586fe10d26c8c37f1b21394e2e08d8e83cf071c0f341e5838e07920f0c1c703c1078e0e381e287530dfc1d443af86fe0eba1e1c38107850a860e682a0892b0e1424a41df838e077a67fc32f19fd0eae1bf83aa874f0dfc1d34d7580be35d2372c5c90dc936c61ac8db09b070dfc6c14e51885e0eaa727c317062a0b8a726c48d09a1392e0a4802284af187c336425184a20c4412b4e4981fa061a723c0571abd391600c80b29c87015c720c5c51af9388e2ce8e229c7f34241464d0b86aa342a3d9c2050f6538f627584d09c5310242204391805a02841c84de18a6e364a6ccc5211b3136fe6df85d49aeb072416f8d748c1b145c3064dcb8ef21d663dc875881ef188427a80f709293576124828c895b018c6ae44a7895a129a1c9c377072507b60e081ec8f6707042d78e2883d707040f5476389ce1d8c3d7876c8f5b01746af46d78bd6372a2e9c6d71bc2174a388c7110ac21cb43c7478780ba3732372c38100c2133c1e143c18a2612d20a3c38100ae)) (q (ReplayFast.packedGroup 6 0xa5c1ce86a50c82197c162849519ed435e30b861906ba435c301859b0b2619fa841c03d06ba14ec8418dcf0375420e01e80a52105435e10d8337049e071c0ed8d09053223b42bf50d58a260e5c84484b0a1a70cb428590811a721a22868c517034d433e37590809e67145c19c8f3303ae068c39c860d219b044401150cb9c8e001c01d8d5f07f5432613a90bd04f1431e110827ca18b314460881fb184142ee0d190bb03493a2e6938e8b0631430e1a1834113b9430601f8eb4a17f01741fc50bd80b607ca85dc03d016d42e60d281a3007a376285bc28504752d9e5b38b79185a034c5db50b581ba2de26b2c35d1ac9191614c8318835705140d5439d873a19142d350b38632349c10f857ea16300640b750af80a2369a723c3fd1c8e0fd2856c28d186d42ae063852d036142a61428a7ca14f14ec1af86a8a14b18642bf50a3850e28da832c51520c942860508f8b88ce3e2a84fc0a101cd427610f8ecca13719fc33c85dd1c3d426667f80fd0c5a12da84bc5290361425630b8ecca127146c848c0c7036108ee1918f8d04761f04183873706c9423e1ab83189d4b00fc752508d86723cca845c1450a5206ba844c4f30875049e19b81270162069a843c121096d4216093907ca1071ce401150818a163f72672c21b19c941fe1cc85a6a0fb0e5c25b507b8afe1cb40f882e2a0f30ad412a507784360952396c65b0cca15fa38dc72d0e3541d619c81a2a0e702848004f3b868e3cea7f3c51f1fcd1836004860c9bb7190c6ed50598a2a4162838c51d1a2141862468fcaa02714a48094f438a5e3d0a7aec3391eb93ce61938f388433070c10c46c383861b0a389c1c30e25403e195900ea09714bc8304f2b86923caa768c32f209539be0198ed083d7013c0f547678a061d9a018c0311cdd3bee0298efa9f230cb47c84f338a2a3cca837c3511bcd41b619a8cd69d0b16847424ea7808e3a9a3c7c0630f1d08060238200a0d30d2c67687c320d141ae1a88ff2a0d314bc83081af0c9204dc26a500f8a12403a833c5350aa9388e6c18e23049941960d181a5010e35a2831c125034d376e14a8ddaa0c30d2c3494f59865e142c3758cf3032a3d6467f505f8a06040c19781949e57149c7954dfd8a6637f282ec5051fb9416e2978ced0f8606bc16a8692a09314248245059824e190c25a4f6f86763dba77ec357052a05446d0c66105c91e2e28e878a810736840d7402983623bf40744005810600a400250578a5204fc0d750558a8a36566ca8692a0a714ec1af86a4a0a3100428084e6a09f13a42778f718c863dc2826c15106ae0b827a9c27504f2021c7a9504b8a16065a824c09f032d387e32e8e1e9b4f0d7c6d346158bc61852823c52d0f9606b27fbc525090a3fdc2634e85808a3a12822c05301de06040b74ee980aa172c77450438b8a186a6bec0071af9410629f86bca07f0154028827284171644105503d82e6061a105c0330415074e019859103a540ee02d8dcc8417082c38481d29d8f16447635033807e40ca81cc56d0c0938e60238fa48d8f1b1c71c503782b2061a81ac18100ed40ce2cf824b03c540c61fa807aa05f00e47d2502d87d61342815c4b30c8d40a62c98ec89f4b090c7d2502787620fe26e3c5bf1b8d1c0638081d2a04b00d403d50238a5e06c2084c50b065e1a22002c0050211408632f84d094c3167401d83ef14c1407e01b8186a03b164c6a1501b8b26181236bc5c30dad40660228df49b8317ac6e04a61885a0eaa4b8c971013e29822d6c3cb0b5915763c983c70ab9405e31e82c2860b148c1825015839209d2809c13f035940462e680631dd1403e0518196a01b14e4333816509a9402e27f8f389d6304a4758500982ba058c01150078a4213fc3935005891a12ca801c37f070610ea800c28300d203aa7ffc3570a7205940dc4ffd89fe3f727fdc35702a206d27fcc53902a606da7fbc4591feb1b443b24ff38a72054c0dc4ff189fe3f747f7cd4d0a893fb6236851f1fd713fc7ee8fe99a9a151a7f3c0c708da06c437a85489fcb15247f1c0e70dc31b843c14fe1815a069a7efc4f309e21352182c1b1047b1bd42a24239847a0c1411c4fdd865602740cb4fdb890a128a7ecc11905893f5e2cd86050aeb15d43234fd586120aca7e9c35d04f7197c29b86a484ef09ec18a82769fa3046c7184fa786723e9a6d4c4fb1e9a36a27e7c6ab0ab13f36242872a9f97046c2594fc982ae062a7e3c5330d6a3f161ae86a69f8714446814ce399c61a4a7e0c3530d723e827dfc5a303c53ef608c818c9f773e3c2ac850f08f53ee61a783351f6f1aec1b74fb584fe1eaa7d9c3350d560dba7d8c4eb09a93ebe2888fad8d723ea27c3cf870f753eae1a5852f0d293ea629985549f4f04640cf4fa58b3e078a7acc0fd1eb13c761958f1d0c6e1bcc3e08f909f4703cc312c62509293e86198836e9af702f46bd4f9f869e0dba0f0c59f03c13e7633086a49f370cd477f4f9986623bfa7cbc50d1e413e5619a836e9f270d243494f918bf6141c3454f8f8a661ad42aa4f8d8a0e36a27c5c40108453e2629885569f0f1d6c2514f8583de37927c1c6c50ee13e061a286929eff11942a04767865218dc34344c98ece13227bec29505853dee27884409ef3110421e859d07593dde09b82e69eeb34143444f7389e611027b8c12109693dbe2888d6f0346) (ReplayFast.packedGroup 6 0x9cc2e38bcb80aa07ca5cccb99169a033c5e545d5878e175289cc037058944de6758faaa26b19848294d35928a34d451b513386b63422898c0ab049944be09b8d10a25b0ecc650512b8a5e36ba894c46b01d1446e07e911aa24f031c2968028a24b09841715123852e03bc15f512186461a1a88fc66b0d514476324904aa23702440c851198a561a4a88bc153030d445632181210589444e2e1866ca2233464824510f9c3a4122886c09d16f1442e70e90aaa1cb172c8534efd813e33726cdc31504a92b96190904892ab183c32490a6876f014402c81848477255419c8119076e0a547ae82bf0b4608ec1aa82950d560dcc04a88ed09561864745423b92aa0edc87982950476145c6cd4955a1e642a41918ae5052a3bf4872834512aa0d9277ecae521e60dcc8718efd0dd2280c884cced1e25439657290f3215239d45018efd160939d6191834322012b9687990a906462b94357834521c92b9687990a9054600b4884837321c629f44d98ac515ca0d74374850b068233b423590ab0f0239d45015109a1e642a41918ac5068243968728364a20f354426b510582ae0eec26b5103850a44061b290ff8e5e43f667690aa9e270d0c855495586aa1cbc3988ced0f861bac78989550a5e2e368258b8d035d3c4e39787c31e2543ee27584f3088543e6375828521ef1cc41b250f5839a437a874c34521d135ee7d58d7b20453c4e1aa815105ca14ac78950f39a160ede1db8a36a1e334e476850ef99e61bac2858ed10d1202442f98eb89ef713a47bd50ed89ee340a10fc21f063143ae19b81db0c820b02874d05b0f69392e0a78e4aa1cf014403d50e58e621bac871ca7d210226ca868c0b121a143862358ae4a02f0a6480b50d986be39d605e8e74a197076c32082c49a37346c37d50c98a5a0514861d09b076613942654955939242044aa50a182923d9a84dc46b07661162677ccef035d42560c6818700a601ea702c48d1c09362e0488d8aa1270a5c684507f8a160cbc83f81948bd3032c2f4509183b2047416250839f1a3c444c54fe182463f8283fcd3919fd41e638c86eea08f07646e740318c3a00c27e2c53b19f53efe08881230045346668c83649f0733bc1b24d9b86723d7408c81a7057e02b47df49dd858a3a9c25b49a799de06c24c5c5070bf64282495c48520a1241e00e80cc91cf40240dc44db82de06e2016cb05154a00b426d46c7862e0c44745469d819a09f2315c941028a241a2f6c31706220b022f4c0c9004516362b58569062e0c4411082c30582010c086802289b742a426d456592562afc09f89dc89b70a34617448b853218aa244c5dd0a3100c6363803088630b04161804303c50ede1798ac4876b251417a8ac4856f23b4474857e847742a4578823b14f9025614c863d1b3500b615b802d066e02541da83b70c0217fc35583230d3a19748518d930a36342c84843b78c0217fc6f0835d0a76429c69386730cba387c1bf8d130862391a1dad07f064602541da821b212a0d7486c90a30d561a742ed865d1a16430c1b2873119e619ec31686430d0e33fc28189a6876b086c84a833706ba429c69390e0812b0cdc1ae86a31a4e23b404a85ff0c02387a04ac8ed066e0d7469386a3043642542b28e1e805b0adc4c5802d0ac616742c98de108fa391a016c2b71316180c2f0856d0bda02541da85f31bc21aac1918d0b218600b426d86890f821cdc8518364805b430c191802c876b378410d835d0a76429c685866f0ce611f472390e5094e0b1412190c8812b17cc1ae83231f8a02ec28d85371a163424861828f15e2280c0168401018e119c0d886f70df61c5436885e908b500b647588e715e22b145018aff0802031c2838467028a06c482386f7076a0edc3a48cf30e4e3e2c20e868b0916122401680950b1a3e0a4c5c2b704360cdc19190a320f215a42b581db04aa02442b286ab0c820b041628295052e03f484190c306ca1cbc3988ced0dd606445018de115fe14a482b81af128a051408c898a9bc3197c6f045658aca15ac2b48641213541e615b90e721c61aac1ae90a304360cdc1918d0b1a12349c476829721d2430c1b2872f19da280c83c8e1f2126364a83cc21b066e15b42f884f309da13c42058d9308fa19cc32f866f1c8e432c1d780b520f212d2874c35d214e19cc32e865f1c3e17c4205847d2196008c0658e74a1cf0d74851821b066e0c8c6858d2721c61aac47690e71b26429c28d9091a1860d943978ced2122280a873c6730cba197c70f85f109e64164872c47d1c8e432c1d750e3866e0d74693821b1f8a1a8c27885f121c323b470f50df852e008a86ec88905e6211a15bc2b721ba180483fc1db0bba190483f50dd8c2e186434e50d984360cdc28b80b11a12095415a81a68d3b0d744768cf6856f185c30c835d056e1a6434e50d78b36164c33d469d91da1a742ee8cf68d3b33dc28cc6410cf50ade23e861721ae098415b86030486164c5788a3708ce431215bc8ed056e17741cec6170c320d7467b42b791da185c30c821b066e0d7415b8d0919ee0a6414b81db04aa0e7476e851921b21a7486dc6410ced43661ae86a509ea197c24a4cf7866e342469382990afd0ade47686170c32086c19b835d1a12349c14c857f03b6095476e8cf709d21a740d182b70ced33de19b821b0c320d7469386171a120a642bf81db04aa))) (q (q (ReplayFast.packedGroup 6 0xc241528236a3f70d2c85551f98b320792727c2591c9d47de84086ef0e321ba4676809d065e47da8fac0c723ea29f28fbc237060e42ac50151f5a1021ba467683b5160947ce70e83b4a3e333b43e18b8d062e35ea8f7c21b1a6e1f1c37b8d7aa3db18b433c51eb8dd633cc68382af19fd47a631f863b214947961588cfea3bf18fc33f51d9864e141408381949a6f0cbc28586eb19e634da6bdc34b1af5475e01b812aa1170d1c8454d379da234dc3445187813a461c8404aaf808e3aaa542d1d7150a0be455751d785de0bcc54651a98016004c03b5193805a2a928c5c63f0afd459e285832f22ce3b428c4c01b001a02d28bfc4f1087944361c2837f096143ce06b8b26a14b185c85250e1800e04b2863cdb7238d40ee16180430581408e13c903b04e93c460088007016d3c2e00e800f0165389e297834b035d383e01a8e66876b0d2c811423b86b6383a0c8c513088613cc25c402d847643cc1518191076a42a4785868d1cee389c016847f1e2243846164f1186b6097c8a24f0ba1e606447854e7587663112713c19115b50ed60c8917f0769265e19c8f10832308ec1ad833106d6265c14a81911c4e39da0c8d0f3066208ec1ad836b132e0a5470d91cb06de064412e916905c6056c3378665086246a430d85690ad617a48634191866208ec1ad836b132e0a548f2836f23161aac4a28a3700d243cc4748e1b1ffe09fc47690e313664704377809d03221b7c8ef4997866208ec1ad836f0d6e265a707d1630196014c0da4997a3b20cc411d835b06de1aac8798ff3132e04646818e991f4e13a469ac1bb17b3385c0c64997a1e62b145828aff1e561f0c8c44935a38e00e415f423ba326383c11d910d21e642a41aa8295051a19848a282e503de2f644cb89351405265e19c91631a6924d673a8a5b126a265c5124bd98d5625146d8816b1bc6002c5ec807702fa2c9a8c9ce0f22fd443670790f31e170a348c9499780d242a459382ff162e44344cb4e0f84760d54198836f0d6e0cc411d835506de1aac785829504ba2c147078a029e2304647778fa6847708ec1da823b22fd10862108f111f1908ee8cb823a876b0ed4557893505ee289211dcac50476475a7b2c6751bf508ee8798f651d3247a411d8a5b159a17ec35e83730c1231aa8f4cf651f4e046419c834f1f420dac355827f160a280c0c38137069614bc0d786fb0dfa1b7c3e68fab0122063403291de9ecb43cc7b25193a152464a8f3c5710b86431e8638022a3cb09748264b49840a2d228f1c261095547862fd8af0a3bf03ac22680e2a3bb08840538d32a3b71b7c80051d9958a475e4a282f7146d3d965018f65158947562cc859505893d9653e8f65136542a685491c9a392296a8e9c141027a27f28e8c60f017a09da8e7c48d239b0e5c6b151cb82c23e128e4c2831449077609181dd058940560e590149e833eac1a5852f1e81471e15f91ab03c547160288dcca387194434b51c1852a190431e907a832302747ac8191160a2bfc3e383070a4e1a528dfc48d237b144c1cb84b09ecb3d9484051bb82c2056c01151b9a362017c13951b7868e42aa16bc3490a5e412c16b81ae807f00f401f82c4a36b28dc8d9c28314f946c613c82730b8e07ca3d2c5130f492e5e0048076962f39f401a801101652c365868b17019e035c5cb429385261c927f0c51706723f828d7c49309e946b618f8364a19b423419c85171d32075c30690cd20e93bbe8d58eef057d2e36297834b19da1f0c5c64f9d86b23e728d5c2bf0b460b0a8d4c33902460b1401f819ea34f01840b7508f852a423a84fc467213d020e2948082a34b0b042cf8430a34702446a54239814217ec11c51a19eba0c4c7d0519f806e04b28cec34506c9466e05c8b84a0f30d143578364839f01640b4419186560b0416181cf01fa41e40c8519980a201da8acc35322b1465e1a991958d6e3e82682cd0506c9464e35e8373186d46461a881baa31f144c21d518d8a7205940de518ba1e629f28c4c6e921c541e683c8236a2cf1bcc8b35155813a4552165c2cb0e49461e37787190471460636f80eaa2bf14ec68950a38b76457a7b2c347221531e6282918098e3428c56d4b39967231e47b28b4e96732ce4103821118e146161a38028a30714141909181820606528bfc23b15b545f60aa8f8496732ce40fd8b3ea2630cdc0ec9130a2f70cdc0ec913ea2f30d441b74e0f8a5e0d2c14a82e322d2192409b8e0ea2ef027c0c9517589e202940475173865e41228b8c32f1a0d2eb616a8bac8917124432c863d0915020e2428082a2df170433e4e0d869614bc7068faaa2db0b4c61450f3a1e634bc56d516b818e455289bc34b226d43be19790eea2d30a5417050af80a642ba8a3c091228d459e3e0868aa2cb0cdc09180ab033d458e03b8e7d006e067a5e4c7b50f863caa5b4c4ef03712c5e58b8b6901ba2f22586cb17161a034c5a5516180a605a28afc5bd0d5145763758ed0824f1454093515b80a601da8acc6b706dd455e0328188a2ab3b4466d80e2a2a71bf43e6904aa2a314a41a58f2b028a38328a7d14f041a080c604514f964a07dc591514da29a08141018b30a29b309410b8b24a2970ad418c5149841e30228a3c6d31da1451614a91438cc20b8a8a0c05302dd44fe01a824ca26f086c1398d3f017a183c89b9022a27b0d441b5513b84f2) (ReplayFast.packedGroup 6 0x3e1a93dc327032906ce1a581b2a2ef14248bb4fcb8a2a3f2a842c643210906ae1a381aaa143043c8504ddb8672376a80ac50d20cd402e193900a9ea740547a952798cce13426cbc5211b2e1512514ca29142e45444df527796a20f545ad5275865a1a1a939c32b032d49c60ac8e3293db275479589ec9b3f04346cf40418b2e0102937c5210a4614745004b2583fa2c92936c5a1075d49ae2918b6e9a7334e47c652698686415a933c05f1bc533a67ac8ed1062e33a2587cb0d01aa034406c8b0e960f038406f8b06878701841e152658022001c05952639926151a925c5230dd21bac6768c918ef206c406c854698ff35d42684b1b98fe492c58d4211842207e46484225844a17c28fbd1f71637498c0708b1a8b4f19040ed85a6a4c747dc5e852618a4236926cacd950a8d497e189830d0581497600c800b016d411e19b824f208e094a92dc3451b3137161988dc4a0f3002c14b8115238d39c62478e70969f0f646574b45968a2d3a020c041075926e614389b898ef2d341068c769d6f0c8c83c403f807e37626cfc4931d6d32266c183a71b3e16841624b4b9696080c64452598b2a166416052578b2e0eb285ac3451a0941562909054991742d46454b45842a084c0fe8b44a4ab0ce487a82c30582071c7df443b8a2e10ea929c3411b451b5629186d5035939c614b8e70a4a3045425c4eb7852e3ada11ec523047a06b2927c34306c9493675384b8a49747dc63f5249858a0b0c19b81e2a1670cdc859524798b208146115245997233041e98b54a48716741d3466986b219a490d50f380ae00e403d4c938dea06ba63fcbb721e630b2639c523047a06ba5a1c03921cd2cee28e8544840f31fc10381fb04222d0a103cb3b040e31ca63fcc7f16b607e464950b596162dfc06d8b2c9617037c0708b0a991730b485a8b26969f2d3c6458217167d2d3e1018205169d26e614289b8a48307dc60550df9a4e437c18c51f781aa03645aa4d058646341489051d38a460d0c8c9c5470dea06c25f3cb4d02fa2f9a8c5c06b08ea0f72858c51d0989418600890b0a057004c00381329ec718ec8c54f4b9ace0632761cd310d11377e0168dde8b37166c2bac5750c05377e09a8a3715b60be45524dd782aa07bc17346779bf2077c0cf462b8b26166c33b45658c561592638c51520c127a602c816a84030cd47a541e78402079c2cf843a826b27a409a83351ec518ae8e9862a973302ac08b819e972f0d7c89a827b02dd27a651b91f7205649044f48dd6950b01445cb80cc93d331c40168135150a19842558ddf1d8627a4605859903ca002400380af007203345cc49e998e207dc60f826f176e27a417c91929d8719dc6188217041e2c9c7618c0aa48304d48fb8a37226a00b4542523f8012001c066523ba352450291cc03900ed40ae09a8a3723ee0d7401692390d46098430b8619150a04d435284e909de414c13d802d05c60b9c0e6829d205648ea91ec1f7184148ee8a7914d0b3215fc00781e4a057014c77d867d0cf23a6c2ca902aa47304d451b91f7005a198454251f7826a375c8d9c3331ec542a61fc847e9baf29f48d990a91bae26cc51b802d23ee07445524dd7826a02ec82991b3247200b41af853b1cee33ec0dc826b02920cf46eb46278c4e0a828fad18d010146ce51b91b3005a04d44d98aa514fa47d4040918d23ed45ae04e806922d548e651b802d128a0bf455251dba3b61bba512c1d1144948ce28b8117246548d60ab80510315239e29c88e6854f00d40c142a5854a0a9c0cc50d18676434209ac02d026a2a928f7c333069e0a2c8f74135946e04d417c8adaa40b481415050638a2a0cec0559062a38737348d84d7380be35ca5abc1fb16ad46d61a491c285670ccc77f413581020a2c15991b5026a0d8485651f186aa47c28fad1f5146d31ae78781e11bf208040ef8190826b04d4159d193056648d46358adaa3eb074453e4c6b946e29f401681d123ea02446a58c6aa46b0acc91a5237841a03aa91aca37005a26cc53e809d03a247d65c38df91839461e333816a85670acc56d90e3869e3e52184d04d04be3fea159ca37005a2a9415982ef15890ace51b802d154a29f40e889b3013a0c9c8da90e3230e1bbc37686810e321c7c11b830905fa0acc4a280fd030e05448fa8a02a46702b40d04711863a0c7c52341e983821c440f4465986461a22248c659092213427edc1051fb548c63108646a45f0cd48bc4c6b8c1231ac8f0d1e114f9377e23e8ddf1859443e88790aaa45b0f042799226a3cb02349134d07a3ca341a913c5130886489c220522b8a4a482a914c65f0f611aa633086a8a44f0e5c23f52258cd61ec2911c62909260a82910cced23f5487e3558f28a43b0d2c87f521b853a0b8a90cc3551a7d095e33e82570cfd485e23f8c56a42b15cc2bc861aa427006400580b4a423006405a4d7b99da1f0c6bd51c38a4e470a888c321222147f66838cff01fa47f2907d1d91a721d9a906d1eb0f8d482e200846708b5482601a80b4a40f0a6c17241eb86f207aa902cd3d04f9480e23e8b7e93d3031c4f45201818e404a8c6c0bb04ce39da88fc5091f1539161ac911e8e2f0c3c172470f86ae4632153c2ab054e1c5c11b46d9807a391436c42a5864a0a920f5c04f0e1e07aa8ffc3590cc236aa8fec62d19e947ae19791ea854b1ba437787250e32)) (q (ReplayFast.packedGroup 6 0x320e0819171180f35343c54b5d86a636aa3b1c53506a206e2384c06f0b7a177a2c0c407088111be12090c0872b1d8c265436387e6177a165c65f0c3504d601981be80fb0d142938ce31d6d01be09a85990bba19c4324846f058a03f40378a2b15920bfc1798939156a3f643338661133e2b8c57386af068a149c34987050f8d01be33986710b26165c65a807d00de11bc33986710bba16642c981350b7a0d8c1ca8581026a19cc2de86710bba16642c9846f00de01f41b1839515620bdc49b8fd913320e2456782c50ace0b2c384865f15ba1ab41408ada8e1303f43248ad90cda1c241c58ada8e13121485887610e0b1bac8b842cb88de19c42cc82c5026a19cc2de85dd0b2601bc03e8363072a2ac417b893707122b3c1e68b5d03020b2c56d86ad15ba197c1d98ad8872b497c333829515b243ac1608a5d0e1238fc141912c86c7497c1ca86670cc20a5416087090e0a1abc1b18b031c7e44b2382d25f190a0824641439585e6125c66283950b03333c6428cc903ee2f2c64b43958d661abc5628ac70717143c7c7407d80de0e2c1c486710b3211bc16280fd0ce617742c981350c92289c516807d16ba0f3438281751fb2259c1ca8a1d0b021abc51d91710cbe1ba451a875f0a4a3cb22c0ccbf0dca354460382d119310e561648661199a28ec39086af190901f609a8a270ce21664237925f058a177401b8395190201f45f64395826a289c338859908de0b143398181059628dc3598c62859719c42cc925f0bba159c2de86730a1e3e3c79082cb22d219b2140c50f1e4101be33986710bba16642c98597026a11bc0378323058a03f432482811fb244544d48a310a160bcc55e86670cc20a5457b8afd21d61abc2938a73247a333c7c082350f8e1bac0cc42818ce619c42ee85990b26165c09a846f00de497c2c08c8117da198414a90eb072a0bfc4a3891b0d5e0a04641ce3f19550e5651d8a0d0d5e333c2fd839499030bcc17a891297db287417f892c80df497c5138ad3222a3ac449b806f05ee2ac45ae807d80fa014c02a916897d7143c2aa448180ae01f2237c6730ce2165c09a8beb151e285423784b701fa192417f82f3124a2a1c08d86670cc2260c5518aa90d5e149c7c087c70dd633547928aa488df2fac50a8135151e19cc33885dd0b32164c2cb8c81153a0bcc543866109021abc65a8c8508de333c24e81f716ba2fb47078c9699032fac50a8135151e19cc33882f3150e19846418aa897d719cc33885990b26165c09a8beb23664a2c6689287055a3202943c6810ce64a1a668c2ef1562198456e8cd10d5a3c9456d528b85f246ce09a8a272366438409a8a270ce6198451d86af250f0ab491ec599190946ce09a8a270b2e19c425b864905da0bec50e89130cce198408d8a351476259c29386af19fe34c47c04beb8ce619c409a8beb144e28c431b8ccd21c30bb450e4ccd8cc228ec641c6af19a12fae33986710bba16642c9813505f22b4c31b8c83199a07dc1558cc9192e2fac707c0371ccd331655e838915711c26186830f0dca1e3c17046838a1a12c2165cd750d06062a09ac6730ce216642ee8593059604d4664807f198a07dc3848c96992b13cc27684b096b329cc2fd8ae8968f48f460841358ce60204145813489032aa431b8afc88f314c47ad42cf89de154209ac1350ce21664339928a826b19c42cc859305960b3c09a8c9521c104d62cb86710ce63c942cb86710596164c2cc85dd0ce62d1c09a847909022d6464ac1d119012d665358a6308e601b45ac4b478b2e19c425b82cb0b2616642ee80371cce2d1c60b42cf8ce619c42ee85990b26165c1658a9300da159c2de8c95059e01fc5ae42cf859e3d4264ac6730ce217742cc859305962a4c0368081154a11d46408cc316ba07dc240807f1c1e3252870ca730c6e3332767d26520492d1e0fb8c94967b3b3c59e81f7168d3b3e106820318e936562908d949d8f144c2584cc999923312707c5bd0b2e164c2cc85dd0ace19c43398e0f051610fc167847e999308345ae4cc599061a046424c9799321a0464b47098bba35d4341d01f1ccd11be1068c848597165c2c985990bba159c33885bd0ce611bc1658683059e1c225b0c01321c11c2603f870516b90b3e2878f2525163c842aa834f059e13c47ca844324ca1b64812818c8d0711bc287833323661a0c1b7470596c228aa341c34d250d0b3e7c78eff0cd90b2e33986710bba16642c9859708de28dc23c8a310596334431b928b14290b2e33986710b26165c2ee846f145632d41c5840f0c921ab451d83530cc2197c50e8a35059618dc7d08a148597121428e84fd0b2616642c08ccd19061a0c38487050f320b3c25187570e560b2c2f2822b0bf90b3e07e82ab23aa2852165c75f20e20b3c1654709890a3b1c0ea81d309460a4411587570ebe1c94167907088f3144c25884f308fe463a1cacc8519a200cc7678709072911be7a78a2b145a28dc23784790902332223cca2b146e11bc23c86810902331223cc479198532d665a8cb70d0232ca5b0c06b12252d765ae8b630d022d82945d25f1f413cd62868f34a513064c6a68542a50f3c843364dcb9b96150a473c35111cd4a1609e834718e54a0e2868cf4a503002400380751e9549fe8b88e1d035d49f61ad853b1cee06e40a485e88d470d7435143bd8b7e0ef27c3c7670c6e) (ReplayFast.packedGroup 6 0x30d62a18d4d18f123461af827a914313fc3c048938a2e344a447c513097115c62b88569002e003c14a8d871d5a0b02444c35702a23b2a3aec643210d128e8ec875d0945221622784c490f3031c5df486786623df242fc35f1fe5211e14a83591b4121161e68b30903f1aac6ef4813852a20261a682e08af7147c22ac4651b510e166a68548856f2cd40fc8c28833b0adc454819d054611342b4800f0af60dfc1c281e508aa211c40986ab0d0620247e588d10c8e18dc60d820903a230d4145885e902711346ef445588aa0d4c35b836f06662194426819d08aa1adc1a98f9506de0ccc4098569001e0a8c0f281d1013a3c2c5ba48138d6e0d4c7ca880e8b0f482c6aa86e888ab207c2c386ad08a9161e22688130b0e1a0a40fc569001e067415181e50af60dfc1c28fcb0c8e16b23fcc46d0a8d16b662f82ad1825067643385ad0d0615dc2b4838306fe067423090c1101e42c421d419d8b5a1a0c3fc880f0b5a315c0ce8d0310fd1fe62d68683089a203c23e8e9910fd16b615b844d0d561fe435688a910fe16b447c47f98d56228443c85870b5b0d4c7d042b7889a15dc2b885690af616b415b881e8b5b21fc22685770ae215a42bd87f9056e16b23fcc44d0aee15c42b4857b0ff20ade35982b68ff31a0c17c87f890871de4420ccf30ecd16b640f884109fa16b41bf83851f960be442288430a3a213e36687669083113443c82f9108d207e42086830ff20bcc40f48418b5a008400b8119110a213c3168f5d052a061c0b98885109e18b47ae8fbd00ca003c7ec856903c60464868831309fa0ce47d381a3012213a40dd80bd1c761df436f881f05e6210423980e4910b0a8c433c44d21e1213e2d684fd22421efc3a7881f05e62cec422481f8d06223c4078295001e0ce408c8d0b238d1ff61ac91448b5b0c8c3418381082249c42d68893068a20fc3fe8815850e0d923fec38124e20e141bf87fd1f96221422688890e5e1cc440f8cf30ece219a2d6c38124e2104440a85ad05e6213a40ac44d21b916b62d682ed05e620f23fbc6bd0cf116b627e86830b5a4484316834105e614842b4800f0ff204647ec911703c62054868905b10821ddc7bf45ad88221ed440f82f3109e0d043e18381070a148482d85ad0c92134470384e91a061fda40fc7c319da0e0493884110ffa224c08c85210b5a445c324881f09ae04dc6694d478a4216b2463c103251122ce33990a6889b1134801850f118e22cc407800f003a02d404f8b8091671444801444d91661132483c28b1a8d22ce47c8907116615dc2b486ab0d5e156445484770c06241c459855908ee231c007801d1e523bac43280b701422e12858cce10c09408629884d09e5b191c33f4eeb918e17ec4324bab818e2eaa5fccbf9194134e629884d299530d447754c6d8a6a31362888554989719bc05d4bc186b63fca5dcc4e903452e9e35e8c62920f0e0462283c70ae215a42ef837f18b20f2c61e48bf8a6e13d22c3c5770ae215a42bd858689331ab447c44118a6e22fa0f5c523068e498a0cec4f709d211342bb85710ad20e042bd837f070a115428a85170c060adc46388d7187a316c20a841b082215245c08777033a2f7c24c849d0e56317c28e866f03d51156341880e889b1a0c2268511101d113622a9003189e15dc2b88dd10c362e9c2bb85710c360e04625844d120e2ee25d3c44b08922f04483c017120d2dee33a910c88ab1a0c40785110aee15c4801861b0702005c1c18385003a459c27a8c4d18da14d422a80cd17851a0e1bf8c3d0d062dec5d383cb18b12e9e1c08c4496f70f1c2b885690bbd232e0818bde917734e480748279e3e45ca38ac1c3038a1c52341c8bb225a2dec3418c4f0a9e318a341c00f031e00744598ca9016a3cb45bd868321621bdc5d3809f1a26400c29a88cb23f6209a341c68311ad2e9e1c1838509ea2e8c2a68ba68d071a0c8105099852a3d62810c8bb225922fe1c08385204122ee5bd850b19b222fc45d8f2d06fe1de43758cf3216245c47688cff021203f4048862d0be6064446b48bf9e5a22fc3bc86eb19e63b4420d8108917f2dec2858cd891772dec28588bb0a8e146c45f48bb9e5a0dfc3bc90b1213222ea45fc381070a151c28e8521117e40844654f1f813e3c7a8b3c54d0a9e344a654c47719513ac63bc8e3a86e30cc41b84e3b8a3e1512654c50f1d612dee230846d16f63ac428790f1241e32a44684b7b831e15dc2b4800f003a180c05a88c71c762dea896c5770ae215a42bd82b6a1e300b443c4b7b86fe2dec20c8c4096f70dfc5bd50c188ca231a84cc6eb19e642648b84e3b882e105471d50b18dd633cc8b8849d19fd1a0e1bf83850a1a1a0c25990358c5a03f483f468386fe0e1434150038a66344a796c37f18793ac61c1837f200610f42f98e95812238ee878810899530e0c1bf83850a2612c48c7843d0c5a17cc048916697f332a42618bf881ab30bc59780d51779383e19a9064986308241078c30994b083c1048ca49b572ef42258c4e99c70fc42cb8e3a99a30f9472d4ccf80a640d2666d1a902613326227872a8b0f23e435682b683d7134447141c1838207aa027c587009e16bc74a879080fb1abc03e45d18b0a1742662cedb08ee3b7a65acfa1026516b63588f808b0f161c2d64cab866a067a64cc3430a46369264bc0c708da474a642c35f2329)))) (q (q (q (ReplayFast.packedGroup 6 0x112600c80131cc9111e22384490e4e1f1c3484bdb8ec63d2c837484f86463dd41b248418642027487c92728faf148427c86ad109d082e358820a83271d4c29981ed0aaa2634286850f157a2ae43eb8ab109be0d4c0c989df22e61bcc42085291255064e3078e77032602f47f9922b15811f5e29985550a1e2ae42ac84610ea61bdc3eb89df06be39dc05d80bd0c1e100422d8525108309ec56047d78fae3f4c56047d783da26341a185330aaa143c55c850d157a0cbc27b852924d212140d7892d026e41443798e4903291c161d984c68e0314cc35c83530d491a6e3758cf323f917ae07e8704896b12d480c84b0894714442aa86ab0946420c52844a39f862a1c4458d6d12022af435a8ac7082e277c3558491a3f6210437b44178a6a1ce214fc2851d6d003e29a8de7001e06e20c9c92d1bce02f42808497081e063c04f81930dde1bac36f874d0ef2119c7c580e701ca17cc13f829f15620a14528821b208e04bc0b8429f853e3e847948a871e3a2942165c3b51e6e3eaa14fc5010d561adc35d8ac7003a2b12123c531189908fe3758cf322e23434343420b868a41520f6c5111f51020e28281070945012609f8082804f009c0fc80490e0207b20dfca270d5e28ea017cce30b76164c1b18f530b7617ac30d85bb0b2617ac3018ce320360924123823f04ca19d476583eb078e40bc13086b70d360c64693857f082e099c1ce829f0c52124416581bf09da144c047802e837f0f1c25884f5081200be7b1923b044e103c73b8ce1025e00bc3eb85911cde082c39f86cb125206fa3ebcbdb17e20aac3eb4f6380ea01cc0114f538bd616ec30d835d0b26180c30282470492349c5bd86a509d245fa165c5bb0b260d8c3d982cb1d960fac2dd85930bd6186c1ae853716ba12441468d15048e349a165c5eb0b760b2a7a5c087007a003a799ca370d66289a78ac56d052a15bc2b188f89de30b1475381909bfb19846fe4ecb8b7634a2310c05d077d17162f585c50afd129631084a50c8d038e0718cdb032d3b0e330867c9d5713e42a24005a2e200147684e4d890a14742634c938a6239322dcc5231926150a007c00f0b71383e0078e0e9d3f003c93e48e7801e239a745c00f2501399600792549c97003c8594e1f801e43d2709c00f1e9537ee00790de9b93003c7df4dc1801e3d8a6dfc00f237535a60078e4a9acf003c8e04d15801e429267bc00f23d1332600790cc9987003c79945e9801e17a21cec00f073932ce0078cf69893003c74546c7801e1b1a5cdc00f20c92df60078f5296f7003c70f4923801e3702480c00f1edd23e6007907a8e5b003c39648ed801e4022454c00f1acd224e0078d688ba7003c73245d1801e37222bfc00f0afd008e007802280e316bc0248589041a009c2e881ed0ba601c41788e9f1de1174e2c485d28ba316bc2c4820d1b7d16ae2d585d08d9b13f429086cc90cb140c7c3484d80760ea241fcf1509a520f687387b2906b29242fd8a96901f17045e547d782f2247c480814512451ee60f8861a81e703cc68a830d03451a861a1832109fe065c375924b21ed064e08181928d070c5c18882be8cd3011c7538eb91d5515de03785de887b18242ce843c8833002c7094417801e19a4852419d833a105c5d184151735105e20c841b195d06766618ba5082e32ca007c19d001d114e2298e908ae30a148d64569852a2e32226c527090a13e42a087770f861d7c3488cc909890e062a392210eed003e0078381089a20d447643819d86003c45483810ad22194142853c8ad314f414387d705ea20fc17d8d0b107914f61a2852109fa421a24cc7b90ef1104629986a087070d643534381882223e21bfc51f0a85003e697800e80430d34765401d8a423dfa00bc6ad1f19003e22688ed001e1264341400f901e0d3c5bd844d033a0e0447684111126145c19a85690042005c00781a302620dbc0f18077003a21346fd86750ce615c429e401d802e06745bd800f0702008419a8517034604c46e2856903c609fc1a7836f07060dfc2bb860508860244449844d11da126400e84610a722df40b78e6b017a3f925bed08f1c9e19bc2f64b7b889a11f400e4499882212621c0d0e30a2a2dec00b819d001e01dc00e844d07020dfc85442b7856e307229ec3810042005c0b484d70a791c5e12f871691c70fcc03d460796fa303c11a8c48803b181c8608607001e0074059838306fe238c21d50c186fe238c21f47178e2e3d1a366c6cd0d113bae19a8f468c0f15dc2b4860721823bac62950c1889a43044764ec3889a23b2756c6b124b536861988e929b330d246cc4b89850607445c44bd79d863eaa471c5770ad2181246bc0c7114121fe1958233032d1fbe68d81b089b70cd41b544118042005c0ce87ef0a760d7c20886b71d5905f60be8bd68823104445487ef22be13dc29d88e30a3a136c89a86ab0a8a0c8c6d087791126145467988d70d121d9c7758d0b10fd136e3f7835f0a760674010801709b5421e1918da2906b1acc45447efa10e1fbc35b88a88fdf007400b80cd210e20d40ce80210fde22a41a980c704f605ac47190b1827e2eba843c83520b713f4801c6b3192d3f6627f832119313ef627e8323193122ce45980ba9b43203c6d088a89ebb0d4c7ae478986821e227aec6b71f293c2e74785429d5b2e5c0dc4da18d661a0a689c6b32241) (ReplayFast.packedGroup 6 0x1fec4388805020221620b4c8e303f208d45d9800d0036238c5f083350166007c0fc812b002a071c0b48df70fba1f645ba82ab16d92f8647181cb039a0d3c18c4bb391c62c8e35d8f28916f15e42b581cb038e4624301825490b32f845f18637116e17ec42c48e383f21fac43e82fb11491fee3fd8bde83f70d7435241f983f607e44248bb303f21aac2ac856b001a00542be850d1646191c0c688e30cfd2ece35585591f1e419c4058bb3065e20c460e834b08ee443c4614bb3802a006c06681c9038e20dc0638bb303ee2ed20fdc1f90d5614442aa84ef0ab221242b580150afa30740fd8ea907e63f2c79641fb909207240e3914e83f307ec42481f90d76229417c887c983b15cc2b581c9001a00540e3807b0bbe081a0fdc5590d6a37540fd8849114a202c6f58287064623bc1b2872f19da20c447790aa83f707ec35a88f5109207ec35d88a506420a1c1a283650e621bac6798ae51da2042460e80910be6230c620c50f1ea930760fd86bb114a1bac5728cf322e233fc07e818d0c5a003400a807b1d5211dc25b88b683f721242ac81f98ae615ac0e481c7183a30a40fd81f918ce0d8c59a4c27850a2182606c6b51f752c8e006801f0a1a144409948098a1a3e3a2f3c8611f1a230a10cc5e7043108d60e48015003e07341a6823510112c3e3d98188901307240e6880891df0d0c1a28836915f1abc47a48958a1a15423fdc103020a1fea436c52d1001214e23b855090a3311463084c317e920ee0ac8e349003100476b47e38a6e48a239dc4770ab1181e0e481cd0cce0b8a1c8c83719a623ba04cc0990e7620ec1c8800d003602cc05b883b039200540e3914f0c0e39f44298e9905f2214239dc8490132003400d8283072202cc58c828d0c0f0d3419a8d26872307240e38b7503ee2dda170c0cf166908d68c382e28133218458781c9039a02641aa82e305c231a40e3800d002a0e4403c8c5b046a2c8c3f5806b115d0e460e581cd07220c62117c5f9182e08bc61945f9846a08cc6054391878e027405080910392071c3f1880b10020e5c1e2860710da08d46048c0d1d2e17e439d839090db07240e38c17184e310474b873b1cdd2006006801f0a2e34023f1c8010fc60ce419a886d05f62252634c5790ad6181204cc09d10162c3c63480911fa23e9c0e481cd209a05d404c80a1002a071c00d82c90e4222dc8288b23019e03345d948b790da18dc45b50518392073428b8e61034a060466fc30d05c131a60488fa70ad615f47e886470af2071c60d82350c0a31a2587c1c9001a00540e681c7229e01dc826800d002a071c0e4914f00f6024400d8b0f001a00540e381c9229e01ec00d81f7041e30941f98c2101a603345da4b198392071c9208c1e961f30241028c1507e630440668cde8fb31f4404e87d8961b17a473b4b07961a2c3c5838b1901b62daa823c0a1013e25ea772c53f1dca24ea813c279124609ca80cc0b5236140266bd8776816b004400380b49fcb14341cb8d5b09e612ca7f1cf270c8d3efe281872683272ac435981931589338e1ad8de68b0f161c8244bf18a4a11ac1d9845c83271ad40bf898d1f1e064c28786eb22e62ae237ec34306421f1c3e687cf0dd61bf439b8197076a03441b244a389fa325a0bfc17f09462b147df8bed89fa38ea0bfcfbf17e21de4679817f1f4e2a1c7e88ce282ff05fc5f68ab09eeb11d42a44d0d827e31ca5f8c17f15623f94528831f1a1a128c5628f7513be147c7df809108da2fc4563834509fa36925f8c46d0a3e39dc05e8fe317e13f96686809109462b140bf8ab119c22ae423e846d09f630b43598e3b04821df450e8c110dbe48da686c17f1a1a2ac27bacf7514a205fc5588285063e0d0c8808fbf89462b140bf8f8b8d662ac27c3c65d0c321a8a7bacce11572128c56284fb02fe400c55844a382fe2ac42518bec801f0d6c0074f378802119c36f874d0da2039420f845900ca0e1c81344a382fe2ac41658ac70d5e05fc55884a313be0b2c56383451e6e0cec5288f53a1fe0a7a79bccd7157a0b2c563817f15623f0c54383450a0618dc6828d0d850e2872251c35b0a6a222c6f381b9029217a491984a31571338e3b38abc8ef71abc56342cb8d6a07b20bfd0e302fe1adc563417f82fe3ee4562417f859641b455e877b02fe277c27c8bdba3f61bd471d42cb8ef605fc4ef82cb0a22145c28a8ac515722af42918eab0ef233cc7c68d2f14a10b2e7dc8ac508da05fc4ef892d1f722b142918d4901221dec5f887770efa33b43e186df21c61dec0bf89df0d6e2b1c50e82cb200229425cdc6e101d11dee35590e28dcf0cd42888f0317b6068a0bfcd0d066a222c0bf86e7158a14443b18f031e96068a373c17f017a0d44671846d173624b43be86df143a01a4074827f09b505fe1a8833520de06ec7358ac509d204dc6718b9b034624b43bd80fd0dce05fc0348a1c97370d4419a888b1ea62af45cd851b09fa3dd479b8540973706ec68b8b9a9eeb3d4c55e83350a2a068c0928d491116029c4738ac109fa2cea7a9cce3066a222c24b8f531572075c30688e715823dbe28e8eaa9ea7147c27c8f7e99c70cd466b906b1a1a2af45608ce30a3a1de47554f3788ca2ae2686c3511f65338e679833519ae2af41a8888b0ece2a1c6818e991f4e13a455c81bb03723e340438a5122ca35a25f8c4fd0a8d)) (q (ReplayFast.packedGroup 6 0x2a9a00ec5070d5a00723a7c37b06fa1c9a2ecc51320fe33fc07e87bf228e1762270c76710ca1efc270874f1d55237e16a8bf491a7497c8b448c3807a484409648bb8a6a1cb40dc48b7885a490a116c5210a4627ea114c307045a08a468c819681e703cc27a4385870a417a454c31f0e69229602191f89127086c13e488b862634aa158c5bd00de0d8a018c2b1006100360068f4a90fb00347b145c5801a1712007c00d001d21860068b0c9093003478a46e7801a1b9a418c00d1c1d20ae0068e9e9017003447347f1801a3a2a3f5c00d1c251f760068dc88f4300346e0472d801a36fa305c00d1ad1181e00689a68bd3003446945e7801a34522d5c00d19ed15fe0068cc88afb003447c4579801a17a22b9c00d16f515ae00688de872300343964367801a23b2196c00d11510b3600688928523003448041f9801a15fa011c00d0045072e2c286390f4216aa006c849001a20aa0e4c4e90371071e0fe8209166d05a618e87348133197c853401f8a22382200dc6b31f79005627e8f4d0ecd00360068323065a22941458860801b09fc0e388e902d2229400f809919c2230c28388a5001a005400d88e31f861fac17a888b16f223d4732862d115d02660e388e902d2229400f80991116238c7e182f50fd505a60e388e903920cc40b441c9838e23a41a78fb6838f07241c888a503f2071c19a8ce10bce026447a888b0d5a15f4693836706a245b441882d11c21071e1c888a5038e0a2c405800d003602cc430809d0396349c47a83670d5a2e1a0e3c80b072222942bc856b039200340e3801b06620ccc43e86050166026443087f1111602743748291170a2dd45bb822b059a1c920fcc5790ad6180c46185730d5a23d42f3880b2312027c5c281cb03f20ccc43045e7866a072a2b9c60709fa15cc19a81cb11ea14842a3877919e60a2c2f345739186202c45d8861066622da1c8c4fd04fe1acc3ee83610a7e15e42b9856b067e0d041a28343111623d44188099231a32cc3058390994b0ccc7db47e788ee3752305c33b0d7a1f9c3058d268d4f0d743534c9189fa1acc4274bc382f62cba170cbc305c22e1a63fcd5118fd31ee0ec8e1e85bb0b7416c831898df071c110802297732ee40dc4c6987e64092633c0511d350a7632d829d05c910a627884ef1b66446c8e6442180de477a206c5fb0841022e0458429081930ae005800702dd301e603900a8ba7052c2e94c27994a304236cc537184d066e0cd86d898530cc48bc4c2782b2489260ec50d1f11302601b8cce8893002c2244be1869a361a09ac591026906ce29781b28d8f0c54363498d82fe26325bcc6b51bf92c662ff909c86570fa472142a586560a92587c32f23f9269e2e591e691f33a6466148ef8a4a430a46fc35511f1234e1aa8d66915f1abc85a489d8a4a426a43ac11b21a1215e1a18570906f0c7c881427b86a61adc13d41cda22a3a9c3ae41cb839607341a983188b1f0d7418c40278b1e009a415c1c9038e2c6410481fd181120163758eb08ff70d0428f8da481a70c841a185231fb20d9406989a68fe3202c7fe88608e6b0d1439a4781864e412239ac6b124c11a9e29986a68d4b3bf457242eb86aa0baa305c27f06ce1aac30588a5106211b47de460b867e09fc415889d005a21d418e91008c0f11cc46145eb864214240ca457d8392072c0e68eed1851106e31a86310ac10e4643e82fb083621f440581c9072217ac41d857d0fe117ae1ac8606872307240e683910cc22f821c8c41b0d66202c27f887d003e0c84477926f0bd61fc441b839106ca47ac37b8c90872320dc93788ef0d6613fc19081c70e5e1cc439a8ced0dd633cc3a78391036233546838547026e02f407e8461161d17ae43e880b083615f6359920d1a8e19240e491eb05ce1bdc09b8cd31061106e359887d1016106c1ab857d0bd6192417d87f1241a351a2f5c1c9039a0b8a2bec357039207348a1441b8392073482642bf8cc219e215dc62d0ff507ee7d88550803f007c405836111c614c40fd82bf061a319c15d42bf915e307215dc1c70bd623d20fdc6b50cbe07ea00fcc270a66202c35a8f9d08360afc3528649003e3c6c40287eb1062237c02488d2803f309c35a85331016106c15f801f002a3e740b98d2706c2238c2b9856b0ab2062c0c382bb06c619fa15fc36111c61ad42998f9d061a071c0e682bf01fa45c43748ced111620c484588de8837309c1af857d06c2238c2b58573039a392c405850b0af2003400d86050166182c35a80bb0ad6003473b80bd1f1e1564287855b08c2099c3c08c2b18662de420d8856810712140414c678392072c13f921504e917ae357850b216a3adc31687310bd60b12613c8f510161abc1b088e3038e307419b8c270c5a0b1407e91710dd61cc43058eb6984f0d8447186af183a0cdc285860b216930760e681c7058240d415f4be38a1e374203cc07916a91f763ee8364846345b4637422f845e08c45c245f989fa1f72118c5f916ea08c45bc4be186b20b8a5d9c5231b5d21c627e8d1290b30ed48e88faa903704dc263480586860d0440d47fb81fa4a0a3f3c35f1a4d1f7639a87d98e9e38ea3e8c2ad18f5182e61388a4846b04f45fb41f98bf6230a0b4c01f03f200344718be1066a04ac5d986bb0af215ac2be81690a6a3f8c79385550a1e182c11a87dd0fa21f9c0838858846b) (ReplayFast.packedGroup 6 0x117e35e8dde8397072c22f850301ba0ddc1be802d0bd621dc3ab81050941117e0e584f90a4e0df41bd86ad1d2107261a881c91cd9072e58688f7039620ca1f0c75108b1072e0e580bb0c1e414c324837d06f20dec29284c50eca1b4486c845e8397140c35583dd0a3a072c75543dd81ba23aa0e5c37d06f63a3a0c1c1371c3103763e681cb030614043b5855f01ba0dec1ee88b51022330c19a80c71e763bfc44843dd8ed60f742af41cb830614042af81cb07c21a04472853306a615547e08fb70a1e21cc19988bd1e3a216a340c55f03061a0439485290e820514448834d026e072c28285011dfe0c3c3b082e48e83072c28284808e5314a40e585050abe1d84380468183061dac2af87290ed6157c0e5837906f641bc34087628e5320e41eec4df0eaa1c020c1c55f03960ddc1be87cd0a4e1e1c28285eb0eae060c39487430942127c09b865101fa041c3168763103a219c40c41838f9a149c0e587870a0a1d3c37b85eb0dd214042af80dd0306422c8ec88811f3221aa0c1c78706961f3429381cb0a0a1d3c37b90570bd61d5c3a0818f0ed60ddc1be837907ba1ca43a184a100ca04dc0a2864901fa060c3b447878f9a149c3b587d30f0e240406e87ff0abe0dec3fa87df20de1d9405e86d111391e1e3ea850f0fa61e1c3e647d58fa61f343ea88030a221e1a3efc55f06fa0de43fa881b0ec51f563e987cd0ed6157c1bb837b0bd61d1c20f80911e0a20323e9c50303951f361f088e08f0f157c0e5837706fa39b407e84a10bd61d5a3b5c4611baa157a3b4c55f03961f4c3f0810700421f7a3b0c6490e851d5630786490ea91a0609b80bd1fed17ae1be837b0a4e1caa0e5c681039617ac455880911351a062f5868111aa1d844088dd508c214341be837906f61aec79390670a3620e428587868ec314cc793475586fa0de41bd852508ae3fd4262474386fa0de464e46818bd61a043a18faf11b11d0e35d906d0a22063c06e81ed0aaa156466187f3116a146c23088f50eca1d144da46818bd60f847d788e48bd7157c2f586bb0d0214d43738f1b100d1a062f586bb0d0220a43fa908d066a41b440c8eff0faa0bc440e46818d0237522f5c5eb0abe375441986818696118434045eb8abe14d41f086bb1baa3c9c8338461119a143c29385eb11711ca629384808bd714243aa43e183960f8445344e78d7631321f0c7430a621aac62688ed04f6139c20780dd06ee0dec2f5906b134e209c1bb83790ffe0f843e945eb881e269c2f5852b0eaa1ca43fa475586ee0df41bd809f16c917ae408837706f6209a273c5310e861aac2aa850f09ce09ec46444e78a621d0c35585550a1e14444018f97117213dc1be837b0a561d3c27386f70de647ec82f85ea8e871aec631472986961a022f5c82520d61f922afc1cb114d14060e586bb114d12061be83790ec10aee67986eb22e20aec67f44638a621ec220ec32d00460e94259440d828a422c1ba84c68397072c06e88b1118a143c2068f8f11ee11ac1a2841d0d0220ca20ec0dd11620dec29a8cfb20ce2234355835b19c63fcc05e88e1113a1d54795440d8fda037428088b08397072c16581cb0d6a10342868fa90395103606e880d0a12072c207837706fa0dec46a86b50ab2118420688e10a4a2dec3b4872b0e9a1d5c20e440d83960f7e35a8fd28397120424b80dd196e072c65b848111ee0f7c7e88d6d012203741bb86af0abe208c40b84630819157e28380dd06ee0df41bd852f0e521da43df874d1f1a107c231885487bf203429588330a120dec1be84e70de60d142f58b368397157c1bb837d06f20dec45888f710661fb41a2852f0a0e0c8c3578b370e521dac3e687bf0e860bfc0bd82fb20961a1c0e583de996f14d4240840f01ba11ec6f9400f867635bc05281a30156003a5bdc37706f232dc65f83a9074e001c75d47b786ee0df43b386370f6d14061bb837907c301ac5978c3d07c23112240c501081e03742408b7b101a332623d8dea858f381c2698663058d140647b88d506f60df441985010a5e1c9c37b872b0e8e1cbc06e8377116211c41da841f01a23ada5bbc6f723f517ae09b8e490bd51a060638b76883b1074340849e993b1d3c7714b7b88e22dea4dac37706f201ac1ee48639d8a1282240c0dd11610f8601d848081bb26d41f0846108ee03744628c9d11ee2dec40685350d5e420c431835b19c62f8c0dc4c9d87c226d42308477118a2dec165880c97c7144419d8d6f001a068a425c39f20090f8664e8cc907c2212c5f18832909726d43578345118a4444143884a9993156435a88f6993b0f844068deb106517661cb85d90c5a435464a85f31d2a36ca3b0c74f0ec2131a4dacc9d1369330e41c86e7102132ce29a85110aad32761f0846108ee229c462837706f620cc64e8509104d3276373880c96f70ddc1bd8ae50a123c7a5bbc37906f614b43e581b096cb3b5420f4b0d8a520df41bd8fbf16192cde1be837b09ce1bfc0d74b0d8ec223d2429c50f10a52bee2878d70954f0c8488749b59baa229a4d3c50b0a0e200a480c37d06f61da4368837906f6031c22c4787818e3c243b443e1835203761bb8379188a30f41f083e5189e2cbc06e80d717021e1c5de48f99e621daa47ac37d06f204fc26348ed88c21562474c3311b85239e2a486e12001238e5b282031939219657d89b5241e))) (q (q (ReplayFast.packedGroup 6 0x4242d885e30b16187432a87a70e7a070c0e2830a90d714d435d8c291e3604bc5f2810102062a6a434ccdb01c9218e081927e90bb143c23b8f68901b33747684235901a2b6400b834f1f6627fc35d823490b7346c1da45c987ea1724723484b86721f4a406c0170dce2b62403c50b1e71005e57f894308da2034359832309fa201c00b885b050a42dc577851f17da36943bc834119e605fc438862d05f6212c551485b901a201c53c82f502fe20ce17d883290ab0bec551480d901a2b62425cfe106720a547be91cb08921f7441cc57923b920b614288a8900f201c4a14819a3d61de2403c80d1022005c403853b06be386468b89af105a20a440c8d4d17d920b67f68a789053424c685816e90231acc56c4807900e2b64416882910221de4375900b05ea2b04419cd0b154520b627e899513620c8c2368735050e2592414c32f09fa296453d846d0e6a20961438a0a901b2bfc00b880d12861fcc35b8f290a762d746d686b70176179c03786b708da13f44d78a790a3e02744638af70b5619fa406c943002e203419a823b0ff213f45818521146a01a42368829104a151c13f8d4b0efa02448c0482588fa20945964829802e209e1a884da904b01a451a480d901a0a2c19989af0ff234dc3bc88109047352c0eb8dd3014e1cb43ab4821a10245cc534481d8122489a40dc47315dd2066551900b135d201e3fc880690231fe45f6480d8ff229e4403c8070a422c0a3fcc6ad1605005e00b87f912822b5c01682fb15411fe627e89ff2006005c56c46a18682276a100c4fd0701034e142846d1151034635080d301a2037c8e9401795fe27fc00b8943040220343fc86b704691fe635587f884030804406cd591286203413f8a79135e45ac51a480d8a463c8c4064017928627fc1a7801704360a2c79486ab160640245f6401793fe2044581852314f228d423686ad09fa151c3bc877d19e61b7c00b900123462bba11aca3500d20cd459a8eff22c6014c11a8ac09023204479486ab102f2c0c8f789ae90232c0c29186ad101b29e4403cff1135d200e69b87788fff02c448347f984fe148c51a806908da031c8c280e915821b6c255866119da09847bb81ac8feb0a5418447f38d6e48ba3f6d1dd00451f9632480218042499c5f047e18f8644723efc35b19c606e43eac1490af11f4e2888f03034600f41ab88bb010e379a3e6c2d90ed703d402f816e85af0d2c67687c305ae1c921bec331052a3d641be47538a161ba43da887f02111d3e27d8f7e89430a2c6e243dd861a2e321bec6f70f8e412c7138649026e00821bdc6bb1dfd0de61d28190830717241bc40dd87ba037427f837d06f6060c2504729826e1f8a21ec6670041103632191be872b190c433418387ba1ab40c188f686f3357c1e2805d1b4d060e21e87cd07ba229c13d88e10a3a103432483791066060c1ca437987ba14741be83790ed510361ee87cd114e09ec470851d087a1aac829840d106510f63e686ab01ba0f7427f837d06f60cbc44686611f3a12ac6ff84f10a36183c395874f0dd21d4c0cb8091114e1ca42328461118a3ca47bd843d1a851f3635983dc872b0374285837d06f20dec1ca437786a214e41bb8ca88f6f05543a547878a720d9c0de476b828a422c265c37509951d563248b5c8e97029c05680228e8f14540b18367059a212a3a1c07503191d0643e8fc900451a063bb87f887c311a42a340dd81ba0f7435684fd0a421a021bbc00d0371037606e88f707c20f741bb88e08943147c74843778cbe0ddc853860f08da12843bb8d550e510dde1bb88328e530de41bd851f08ad12863598548892704640c34481892605740888e6887c3238413d88a686ef148c3a141cb8a3e116206ec80d0396120406e83dd09420ddc394889686ef14743a040dd87c2128406e837706f632ac048875511821d1c20fc467083d1d1e06e906d119e0ddc1be87470e961f0c3ad849f0c5a18dc7ae887711e2468443386ab1e56221a3aac4a108da14741be837b1e150f8608d80fd01ba1d5446088b90a3a0f823aac119023603743b588cf10ee207c3aa476b89421ca61be837b0a3a11cc78544a181ba13f428388c08903072c394851d09020dec1be84fd0e4e1de4836855f114d0ede08d8cd724660eda240c7290a3a120428b84a1105248cc3a1889b1cda35243b4c10b0bd7029c305875689431ca428e85171d321d0c27e85eb06ee0df44348e6d01fa12842368dca8e830df41bd874089031204394440d86fa0de42064761a1fa1dda240c51d0a2e13f424081451d320dec1be84fd0e4e1de42af85450d561d8419a8eff1cda220c07e83e08ec3226c2f588688e5303742928761105a1ca446785eb1d3221da394c0dd0e5241b443a889f10ba1d96142834321fe46b23b0c0dd0e523a6491988770eaa233c08d8cd7076f3f4418780a72142182c011830d076e06d23abc35b0af206d23aac5030f6d1ca606e881e8bd70ddc1be837b0a0618dc47c43e186ee0df41bd84f910c5072e3f6880d07ba14742f581cb027e0f84394874386fa0dec27e87418d663a42394c1371042386445586ad09fa1a061be837b1d210f8609b813f0d0214741f08e6b10650f861bc837b017a11b41f085488d030de44198351036a3864340883100ba3112340c6ad11b117ae1ee851d09fa12022afc4fd0d661512280c2cd1c61) (ReplayFast.packedGroup 6 0x1fba44bc477072e0fda448c76b04e5223627f8c96910f02ac01148698cae179a40fc34321fd1f5683787d50ec51dbe2e5866c8307142c35786fd2095005e00b8183146a0a0c53c4421884215ca0c1cd2f030500768b98d4d003919561ad821b0676227420d87570af2182c8ba81ba883705240858bb88307005c4348ad881bb0c9c0cb40178caa060c20d80dd0ede207c00b48838ace395a440c50f0a9a13d231fc05302e5005e287834f031e005c6ea87ab0d763edc2aa84771f420c3c18884ef09e220cc787888124ca10cc767818b031a03bc0cd81730c7e18ec2b5856d1d9a177c130820714692206316832f0a16005c44088830966110c07e85f30d161efc369917091070e94257909491033f5c22187951cba21de01d818c906719e4384867e903f060c1a78ca501b91dce05a8dcc8edf060c20d818f01ba1aec79480b91066182443b8b848cab060c06e865508351a862f990fa8cab14d435d83a118523c9c794850f15de2a8c57b8f1d14f1106e06e8183069e1aec7ca89ae87431aec8334183802e03740c18ad908360e8419186a10ede143c191853506b63d140dd8dd10caa02f423083650e621ccc37586df22e203a407e888c8d430e8419186a10ee6207c1b2872f19da220a40fc3a119c21dcc58189ff1ea629e2350c53506b606ec0dc80c90c1648cc4d743a18836220444889af001e221a0c1cb790596060c56c86a1135e0e2c19189ff221e2bba0c1c35d0d6a3bd435386170ae601bc4158183181a0e8403a83f88ff3106c56c40dd8ff203722f5c11f030d037656c889701ba27f41a18323103e440206ec89715b2005c44f8b01068a1abc46d8323005a3adc550872f0e6214ac3e186eb19e61a543b386130c222bd42f589ad0a162104768917119fe024c15480dd0d861c922f5cd6d19ae3f4453b830f216e428457692330bd5227e0168aa10a7633ec1768abe912f225c44f8ad8914f1d5c277810b1cc5225e44b8ad909fa0c8c23687351605225e00b8ad90a7633ec44b83411581227e4ff801b88da006a44ec33b1731226e3cc8e24912f1acc19185f98bf20d92443ca7921062bba40dc74b1a95205e69887668ff32bfc00b8817110e206c3fc89ff14f226bc04e846d018e20323b8c6c50ee11fe640b834f20da3d7428b8d4b1f2a3a649378e6d014e37e451a89ff02161fe423a8a7915ee2a8c571863703a221f47b28c1a8ff31fe41008b029037221c00b88171036225c4ff8a7911ae26ba44bc81b102e41b47ae87f924de13f42a387790efa33cc36f8897113636a4577489b94de1d9c522489782323e9c04880eb111b01940c64887802e205c23688870ed2223435591f50ff1223627e8e3b0ef21bac4d78ffd14f11da628b8d4b24661da473648878c1211f4629887795de17ec53c4817869e0ccc1458f29227a136c35586b7102e27fa439c6eb19d11db68ae86f68e271c4c3b6486b842e2d2242dc5f3244d215633a82c4906720cc050809f12ed20ce534809d1341209623380c710b5005e00b89428c9b0d0c191921d06c9161e04f880c802f00a400b864d1066161c412841b14f227fc42e8285068642ac0638ae30df61b7c3d3482588360d6c3558ef50cc221ca2c3c64d0052005c42a886b0b0e0a143b9888d2359161e53d88250e5e33b42c3486b94f20c8c142886b0e5e33b45bc86a1110d21ae1b28b790d41215600b88330c9a00a44358a7910aa21dc39886eb210226ba43bc2851d6e2c0a42ac5350afa2152435ca79050a21aa419c029002e20cc43b841a906719344198028904b3adc14288248b0f161c4e3483395de42dc53c464d8052005c43b841b005220cc326489186461dbe3b9876f06c91e8e19b90988edf2244397464d805221a400b802910ee193432ac34506822b0a326c0170caa00a443b8ce106460d943988cf30dd61cbc3e188dd16062b044d7852b1f021a5430982fb230633fc084864d0c2218e62c586390f461dba448cced0ee6221a441d0ab12a51956014801710ee106c0148883002e21dc43486550ee70d141a18a008cab2bbc19183650e5e1f0c283884f1a0a237458189ff0bea17dc7d5904b05ea16c430e86550ee61dba350c3430d4122363978ced110f42ac4ff4883802e003c0148877083621a44d7888196060d148888aee801f1444007487796f221ce17a8ac090d71ad48c68c3690d30a1c51a48218bfa1e663cc876c8f4f01ac894441b8d5e2c0a06ec0dd0835001606e800483d303740f446c181ba1b02364c0dd0d91000e06e80028edb03743b6477181ba1dc239ec0dd0e79158606e85608edf03743b746bf81ba1afa362c0dd0d89194e06e8652846b1abc85b4029928608d40148ad88b0f47ec53d430b81be4572014c017061626bc287832f0d76161c014847710ba15444ff8b0323f61bdc375905f08522bda014c5870d760d3c28587a713fe2c0c571834b0a5e47ec063806b08d600a437b827f0dd60dc479c8aa28f4f1aec4ff834f0a6647fc5718ac10a5a031c035846b05e24614551827f06e1161e35d850f0a6a41bc05e8f1b1e52155c230847715ee2b8c53c905f00d60274434430b861626bc57786ab013e3ca430480b914f217ec5d2430b935e005c43589ff06162c0c26f860f15de0cbc29680c70b0d0c2e06e832f23de0d2c41086e90de61b4c67687c30f8244ac8258fab19fe)) (q (ReplayFast.packedGroup 6 0x378430780c70d89019e2398067140a034427d85211602151a033c46d010a034427d852300ce151a042c52309f60e02033c4730a461df436f87790e921ddc6aa8ced09f623cc53f84012156031c90582a901420c1c0d680e50b66108c042813b0272019c30a879b0d8121663e18ced1c4e216409b910696bb0d546e14b4b814225b25a4c6ad13352cde7c6896c966b3aac54e4aed99da1bac6d78aec965746bc01144e3814213ec2714b2984f62c360688a7e96031de46798aff9f1a272a57bc7771aaa1b124f2c32f13c92bd67c6891a95db26348078a508933147c3a7417982f21262362c4650d8929de19d8a7695c70ae48a548e9869a23a245dc35711750dce493837285b30b646b9432786860c9a56bc0d1002d2b560288e7c90930d5442444a58b421292223c52b088d1a6e197869a8d9b1ab4366453d8d6614f2390c20f0e412b0e27f854290e7040493f47718d5a2b521c7d0ef0ef10e361c7838d0ee1138e6d48f8d0bf6138c786419f84fe21ca091c3390246067a39ac4fd0e69102e245864103f10896205822482c7058c7204abf8652380245fc94d117d034669780d090e733cc4394a9f953e2d12341c039006e1a0c8bd4aad80760eba439cf6110e522c68a68d8f229d189e31388b09543360c711824e8d8b147c7ab40bf818602fc3624a9fa47207d2463c4ff118d2a6e0bd8bfe89b313a426c4a8b89d613a42694a7ba1f63b1a53bcdd3110d1b862a486e101c929be01d8037096529a602980571eb5167e5a582130b3d29665aa8ba301b6328a51ac6ad15f9282e3568a3a8aef198c2bb49fd93fa08148a449fd982a07dc61249f39da61342018cc3b17ba30440188c5493cb0ca44c149e182e22cba1c2c3851461080e59782031845276e27484f1088527662b18e8293af19ec4e6c567138f15bc2ef49b5843640fc03d8039227d269e76484d6932b2f7c62f849d1879264e30f8f2c8b3f07f45a0443d826e10f2129c2530b3e09324a7c1ef02ce38d24a6d22306311bc610e86f0926313fc61a49278d66249a068c93101a2249c06889338d563f4a498c6b301a1249e3568adc920f123473f40d181a2318a318c53f0c6124164cc8ad320be24da068d04101a212262458de10cbe179c24489b092073aac6a6905e91331b7c3be8e3a8fef0fd401d83fa8f030cdc687472989d64222389ce151b6d1b6624684d100c21ec2329d1bf0c6311b490b445d850e2702193c34506822782154c51f0802119422c40d1936223dc068865305520c9c22e84ff1c761ddc3bc8ced0dd61e0493d900b01fa473c4f1893117b646dc56886d9155511764a780c70a3e2fb43bb8ced23f606b4394899a864f26c4154848d0ca6034447b846d0a3e240c27f8e3b0eee1de43e18d550dd61e0493d900b01fa473c4988e070c92403422e8aab1f262652154c65301a223dc154851f08da0c9c27f8e3b0eee1de46768d550dd647644e389b5018e46dc56a86d5155a14dc09b8402864f147c2368993129e13e40638bdb1c76241c36a899b0eee0d1c09b85371aaa100c4c342a991ee0344329851f08da089c29f890309fe0c9c71d87770ef235543758cf324f647648058197113224cc049845d134e1a1c31686310c6a0aa43898aad0cce1fda389c3491b321c9430886130e25240e47b80d11331194e0688a8e880719ac4e68e4481a311b44d888f70806194c49384ff01a238ec3bc86eb15ca33548ec900b05da03f448291cf120640dc4eb4905920a40dc4ec4949a37e40d48e7492789fa325c17c89488ca7100c329886f89fe1f6e40c8e3a8ca7100c1768fff1319100e47b84030ca613fc06889d08ca7128c4a6440393ca13fc71d87771aaa147c4d8840308ba13fc71d87830e6e194c554445d9cee02f44ed440389fe38ec3bc86eb19aa03f43c1873719e61ddc6aa83210a3e448432c862d0b16194c20184b7073e0572201c7db08061172329ceb7050e285222eca9f18f2249a201c4bd0d1a197c73b90a718c202f4307861d08b6117420185b50ca51f6e4378c790fb5279647b898293b7054c32f90a7139b135c30783b108b9271e4f289cd23b2253a4d8c46d136126d65ed89e4936314fc23f8c4e935b135426881571c81269e56a8a9123b2266a4d0d02b03110b1e0a98539058d26565688a910f02266a4bbd1eb0ded21164bb8995079621124cacc4707b22caa4bbcc39187e0f4c59448cf919e02a40114965977a033c5c0458f8436163a4a9c33b0046221c08b81a692830fdc1fd85dd075d24be19d81a2920f148c8c949018bfe43ea47bc8f711f311b462748f799c2361247ac473159d23c62ed867a91db0a842b781f291d749c46b5883a91cb14fc5d348e191c231c2471c4eb1d7923867b68e048bff18042ff81f8919f233c01148dda3f22abc1fc486b90d6238a46dcb9b0a91236633782c286cf02941b348d591aa24bc176892691af176c2ee81f891ab0bd417d8a8889c3041427048cf8ba234ca1b3c0ab06cd23363b38ad29193056475f414d82ae0532443c0a5110d23160ab84d300ae06123b0c5230ec2151a460cacb0ece2a2a39ac3230e69057629c835b037606e40ae8578917b13e427d89f2829b053401148b98d5a281245ac14d0216061a458c5d1063122ae35689468de3029404784ed0de122a600980070261227e01b8ccc85d707c417547ef818e) (ReplayFast.packedGroup 6 0x13047484d4397fe130c65c4d419c3e431a698c3312279224618b88909a57179c8534d2784de439485e478788121e1a68dc2211a652bd64db8fed14fd12061ad84811fc215e48ee87868acf159c2b1866c92772bd449d46ad8d5a2b1a68cd24d058905f60be8b209a2314743bb875f1a2227e23fdc3310ff534564ef84dd1409344e3858899133213f419781950b7203f4482864320fa11a62348ac89a1f1acc49b4d0799da33de845892c99d700340c54ce98a261a6c758470b8d6627aa206c5370cbe103424686d909a21c2c6c44cdf828a16e23fdc8470ffa1fec16e419f86460cdc27e819f0abd012e0d88005809600140ca46f58dea4802229c4c108a5336e84c87788deb1bd41bf4ccf9e5619443e486cf088d18a66a68ffc846701ac3d382330dc10a8631482a0999b0ecc8c54cc38d5a2aa2641c99915b2320c56946a19da2042404886a0997f2d140fa90af247132de3288ab0898b3cac558444789fe12142268447098932963288a1c993b04dc07e915699370d440908643209e33f483e87751a2e01ea5ecc4e917b2464230ac61506ef145c7368377034930565698c1515b1321e67986eb065e3b448b88689012203f42f98ef098f3162c4104c7588ea3faa637c15b1ce1315656382f3147530de28f8902843b08746994c358c86309624781150781306e01a8de8911309fc79e421f866e0d5c14a888921d6087c1c8419f8ef2067c6d1475186fe1d445f8403f9d3200fc7d3437f88da0dfa44dc5e311353056289869a961b14dc6f0865f0b562c321b9c6ab226a0dca20ec51308392f961ac86611773052c9034ba78be6362a315c62b1a8503ee18780fa9747002c003817297372e6c10781f719352e6e643820518e92e6693b8b54875701141d54b7b80c205aa5b2cc2b1be92d2602f818a965b0c3c66f4b298536043c7b34b238bda09f225ac48d0969088e1118d40961b46fc4d6437586ea06aa163c2c71ff12c0618983170532409a42cc401123d1f863f088588d530d643544af794da06324cbc295132d2bb60ef8ea3031929b6086811d0045071625586610b5619e20e1c1c3038a1c9252ac53109cd29367958ceb035507660ec8022923f14947e6490f8a6a3c9a34bc3490a56115c8da86970762005c32484d0921b243c179890c921f243c17c891e938b04dc14e423f865e08fa4c8c6af050e193247dc311044242ea43cd08b128503b64a2893b01da2c8c304891b0bf602844c8890911f6144419a90b910f123ee05c8b850142027c47d49918dce466a076c9911289001607680049323264449b8c8116f224b24c8c9471322293449d8937128a42dc48d89c5001e24224e2c937138a1932526c947132224ec49b88fd068a44444e2c2871225269609b84629323251c4b9c6af126d25be3598ace8cb313f432c47fb8cc2393c3fd4951a4ba3c440b544dd8a420d2432882d709ba4152024c34b00910b5e795814105ad18e62f186389267027452648f98442008a479c6ad136d0126328804891d318dc7ed48d18c8619fa44cc53f08fa23e243fc303209120b629184548ff71adc749479b84422d723a9c31f063a292a362c5d1211d1b0681d8c6f15c50b0e18b831105851ac617f8a148993192419191ed0d0d04c6078813085af194426440678696343200ec067003a24ea114c3450bf20c8c87482d7045204222fcc72f0ea646b2033c0670f360e043cd8067003a057c17d8a9682bf199c1aa833910920a542458ebf129e386c0fc815f0bd246ac0ee8023058208845714067803a1fec03385f90d561ac47e989a48bf31fec00e806701a225cc14286c10eca25447ff8989068217e2033c01d0ff6019c35586b11fa62bca033c01d01a21fec29f8179105a0d6c29c81bb0d8a019c6f0846d08fa099c616828514d51b1600e87fb02f220b47ff84ff01a21b0436284ff1c7520b60688fed13891fee30a853f01a202e400e899114aa027447a920282f313fc29183430a8a05e4639479b803a185456746c5868a1de43c186eb0e6e0d9417a8a4d10fe1b32360c31f064225ca30ac01d1276007413d86150d5a2bca30ac615003a14fc360833508da11f411d8a2d00d22cb2360c0d114d63fb44d146158d821ab430a46c184f600745794615803a27dc2d9c521027711b410040679fda29b200ec46d0a7e019c00e813b09c71aac4688372827709ec29f847d01a2007430481390bf6314a00ec01d2106034448d401d803a019c6f0860f1cee02f428f8af70e9d0076232801d00ce13ec09d84e3161a0c7c14287fb158d138e27d870f017a2c3414280a11132039a09dc01d09f620b409d801d09f614842a387790dd60344572897907030bd40bf401d88da0072134c8e904d2204a00ec4e3003a034452e80d100ce14fc19a847d04762cb40348a0c803b138c068838112de007452f43819652034400e897882773ffc033c13b00ce242209dc381126604ea1c0c13b00ce22aa09dc47300ce034429184fb0a8e1de46798af480cf019c3558fd3027622e4033413b80ce1aac7e9813a860f29fc3588a5c85531acc5a4413b88e6019c068813902760aa48398a0a8553148c36d8aed0db904ee0688067027211cc3558667141641cc36e8cf30cf218b47c841398d5a29fa033c0d10a7e019c239847d0c12314c042c5fb1395019e03384fb0a4611cc2a387771aaa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22e43fd81e880430a6409d802109fa325c49b42a9880e235a14cc1790a7e01c409d8445022200847f08339031e0a6427e9285131a0d5414a8e1b16ba088401181ef1f0a1ff46c381371df61af4324839100de21ac7088a3a827700840bc82a90276005c27e8307127a376c842892d1272051423a81ea860f3dbc2d98777128e33b43fd8cf682770aa4010852304f604ec4a342a9804205e40388299002e04fc27e80671a1a2cec94283030eee1de40bf875f19e6376c3fd868715fa18b483887e510cd0a660bc8021031e057c27e9285131900860bc833900e200848468445121227ac14c851f13fe157c17a817f06aa0a545ae82210fba07bc7c28d87026e1924688429980e224240af823b85ea277a010c1791fc201c448484fd047627fc59d87770ebe00840f4c1e913bd08ee038815f13be24240f4c2f71381008628e834f06720a546ed8e1b13f217a44338b5d0892008411080230c9244bc7c2417980e205e435581e90a4608a44938fd31a1e13f435988110476190c14c82a915610a6603881e90d5608a468789271fa6204409f834717663874689423b827e241456986e9090a33b43af891f098e1144809422986623e7a0f4c70b232e22e20bcc07103d205e427e8909123623f449b83430bf233b466981370452251c423892d10f2197c16a8c6084530d0c2fc8229053224b20bcc1e904760c1c27e8179135e26641a18d0c82f313f40bc8c8315b2190c3c58c870ef10c1e038851f12ae3fc44e5423b83d208ec183837193320bfc4b3430789fa148c25e8179120630545b7423b80e2255c11d840d186e27e2154c7fd108e017c612816a85330d542b441e980e2465c0f484fd128e2f6c48441e980e2465c19881e9053213f415489b716061e2c942877921322b1a154c4fd00ce005a14cc95713fe1e2c66d8d1483d301c48cb823b0a460a644db84fd120607a457e429980e2465c11d8523069613f4154890306fa0a645398a510a261a6c37b8bb285534a14639843d13190a6627e8071232e08ec291837d03d2148c48184fd157a2ecc37b86eb1fb908ee27e8957140a148448189f903d3144c34d8b6e83b735445e585cb09ad05be2a5861a822b36f44f4409584be07bc3f64071812a01c444c835b0942249c849821b066e19141018d0b01a205bc08a886082df0d6c10d83370c8a128435589270a7602ec1ce9053212618040ed806f092a169c21b8254812b025444c40b38c522b0a04ac0710d5602548c68071016622ac846813911e6282c7fe809d08da476a04ac0b30a2601c4355864306b614fc1b8892706e602ec04a85e7022a0e8c73b8579091e4942059c8990166032c2bf80710d5602cc05e816f047646340f4423b91560c1c28f846d05520cbc4508931050a1dc20f4c53f00e21aac065835b124e02ec30b861920a6025413781f900de2a7c799416f80e21aac059835b06620db413380bb0a3e05ba059c071016601c43558c2882df01c44798a35115604e404e846d118d02ce73b892680e322640598d0b00e2190c1ad811502de07a461a857883d3190c1ad853f1cee06ec0f484ef237a18c20b7c0b300e20d6c3218d0b022a0cdc10d835b02de03240658dfa82df086c24041158a260e940948d57097230ac5b440b3913201c48468115051a01c41989079105215e473b80710a7e20a43c38643066241e42bc86c106b646443ab84f120c205bc059805f244e469418b876a822b34c4038864306b614fc4148115052a31bc8e587570af2218401186bd044209cc6ba8678822b01c441485130c8608ec18884810af2123c08a8d18847701c429f88290f0e190c1ad90790eae15e4430889105321af4218823b21b51e1e321835b0a7230942bc87870f4920a632187748d830cc41ad82952396219c36082c084071904101476f9e5624b2101c2030bce02ea39ccd770f5901c603888988d530f4465d45ed8c7a31222f0c4eb1ee501c60388c628afb3384146448186b646e40da4385850a283214cc56708620c5c14c911304f109a63b7867c8477496421840718a7e01c414a91cb0afe08ec35e853b1cee1ff413786a884770a541ad83311c3617a4433903b1b6e09a40da407180e2080c29d857d1c3214ec39c823b1cee465c1ad8d27051a0e1465f88b32146185c2408d4d00ed12068a788b11d6a235c2458c2a84770d6c06888288407190431e866f1a5501c629f8d6700e207a614586bc80e3359c146833100e219d40f4823b23523be48cf82c483d301c43398c610cea0d6c6b3828d066212040f481b50196097c2bf820283d30d6c61590611d6a35042f680cb00be018413e8d47229e407430d85e118b6311462f8c230b6a162c30e82d303d1120614684811952097c101c203070901c61ad8d67051a0cc4038823b235235140da875704be00e401b89fd1bee244a6a2c28d2476014c654923904be27f41c2407186b6359c03881b50196097c2bf8d688ed7351413e40719ace0a3419880711ae230ac83089b11a82032c030876a9a8315fc6a0476b8ed60e641fc476b86b60cc4218831705321dac13e91130cf501c614683310c8235c461581e32246469c0b78c4518b22cbc609805f07a601c46114d71851a1204654825f1ad345341c2c3851225359e29f8dc50d79353691c91389a8f176c78c85c104f90e16236838512cd23e647c91b08983) (ReplayFast.packedGroup 6 0x10146298bdd184230b441a80ff050e070200ac46d002a034c07d8bc1002e000c27e82a7060a0ca41358cd90eee1de43e18cf31e561a2455b85fb149d0c16521908315290a9e53a908315d5005600a80d31782005c29084f904d611b4182854084d733ec0a8826b09d2045c15381a081f748cc07d81491072182a07dc35b0eae06e4085841b09de03ea00acbc10816005c28e846d002a000c525857b153111265e080168817034c001851f08161da42288a908817147c919826b09f21144001875314962a24142925284d733ec0a888a681a7102c13580d30912112452b44898d6e47d2224c26b088f3fb44d4440b84d6034c7e289a914e613fc4208341157909ae069840b20d639dc001833d06be3f146f0865f04d62534703440b81a60d7c29d84470892005c28e8f6f0eee1de43af86eb23b2102c2c64449888e266427c80d306be14ec0dc8017026e1122223c0170a3a3dbc3bc86eb088e47647f8844d80062922223c0171ede1de46798767002e3dbc3c1873701a6000c4b5857106823f144be440b837204dc20540d3888e034c7f68a72888f26a4069c4f901a61224223880523b1111e226852106b617a42c685a702a23fec2458649002e14847b78d4f088d17a6001906b1fda28fa2d3c0030b4e3fb452245a78a42000c7f88ccf147916360018ff1147d122606984f90912113627c8003100a1132244c52109123fbc8ec4489868a13e40018841149111368ec905d1495034e5e0801709f2147c1ad85450ef233cc3bb87c3000612247fd815101a61d9c4c2897f08da1134324848b8e2e0b9a069c9790006034c28f85450f061cdc24583450ae1122e17c896881a7034c4b5448980061d9c4c28f2b12f9034e069898488cb119420085410eee35543af845b12aa41c2224c46d0a3a1122228c46d002911262a087770ebe102e3aa907087bb3cac4c640939d323e9c788925d0232030c049903c823b04743a143058eee0a3e3e18f2b02fd08f63bb87c30edd086614a917d1c3617a4218858d16b907ae1ee909882bf13144cd4143929641b44e140058f6a1efc67686d3035e33b40d881c3000904ee00b877719da02fe845817e800700840e68002812f1e0c39b85710682277a038c77919e62bfc4fb400380e2025c01080031d32272c3048c5b0bf627da04bc0030042025c06180bf002e063c27e834318e605144c640c382320ce414a8355018502fe04b80bf09fa0c7c2368285193102fe04b83610042000c08c809302be148c27e828d14fe1f8434040978042000c8768119017e024c00b813b031e025a09dc35d02320ce414a80c390923df48d585ec817f0084001807121da063c05f801701860a3409d877719da422c56e91f1131904ee7b78ad2818704646558e991e2249744cb8173092502fe05f80210006057c08c83390a7e340c6558e99069e124c27584e91dde063409b8c7f062e385c01a827d0c1e383469d846d08fa078c0f58b47143d02fe5ed8adc812f148c2a2877719da422c4c640938916197c6f086190c2e179c20591d50cf5000e2d384490a4613f42a2877719da000c4ba809312f60d2c82a8e270c9204dc75f88df12d9024e29185450eee1d7c6768489002e422c242898d0e56211c09b84c708a208f2001c5a70892148c27e85450ef21ddc44686290006005c0498295012e0d545c68a5e812f0cc484c40938a4615143bb8ced211604ec52940038c52112444685a709fa008425e845314ba0cc429185450ef233cc375877719da00840ba8cff02120cbc7688f590b16025c049828f017e294c527834b20aa365c1da8e270c5e030c00140bf8a4615143bc8777068e31cc18287150e4a050c05f82188c53112444685a709fa2974291854506ba1de4375802106623d2413f846d1fce031c181823d11b632740ca45a78b4e0d74224852309fa15143c1873710ae3fc43bb8ced0912005c4cc908b06621adc7a4898d0c37478c3fe45f997b629fa2d3c4491fda13f42b4cbdb136d112622480710abf3fb44ab44b9864e0d92229c6671191112603889ca888b11b43b0440d9aa207cc2e083fa86fb0a548be879b14d90b0e7d38e9924ba3c440b9407180e20d6c010837d1f8a080c73b80c9019629b416282c3081a3be433d867f0cba1a645e5828d04e91036010837d081a39da21ec28d2361080e31e8202881b03240658af686fb318c038904086e7088418c429995a23cac555407186b6008467387f5190a00840388d031d323e9c08c8bd880e3008483580170a3a14fc03884fd08da11f405c854716fe1de4679829705320c1c59b8988860f027c4994297a08e2bca038c02120d613f457a8299131a008464d906b002e01c43bc8f6f157901c667986eb004201c4198853f02123d648b88ed119fe17cc14b80fd012218b41628ea7087e11fc0c6887d019234ca14cc017047719441a4905480e30d6c6738331062e088412d81b5029e29b449a818c804301c40bc8021243e343a038c0211a16008456b851d02f201c411d8ee509fa24242a38d070eed08ee01084a102f201c46708909126e223447e41798042342c038802109422b5c068816d02f208ec4ea82f7137d05e609f8bf4827715143bb8ced0696365c82a83b508a6389a010c89900e20084355813b02f2343c4938fd303d313f437a881082f300840bc86ab06723e7a09dc9090e16)) (q (ReplayFast.packedGroup 6 0x6b400b4607992a489a153c4891eba356415345ed99ba03721a9c6f7219e246a04bc3530956198404b42a784f6005c28e83530d5606b415389570bda272a153c60b0c0e0a9c4c6460b94a216ae1778a0c8843185c2d584210cf1181e84086e919da422c23680c711420a0c50e41ad8956071430b8607035a255c2b489f88c0f29cc2b48978835b12ac30784fd0a3a17e423680c70ea2267c2a187771d8633b446b89c5035917e628e85ed88da02ca2f4c05302d511ce23989f68ae719f433f85a30ae5119627e86f4860f0c1c23245b99bf2077c0d045b398260aac5ef45a7868e337a2c6c6b3151d15ee3598ad28ad318dc041455f8d6629722a0c6b3133111a61df8f0100ba06d222bc14b1cc5064e4f5851d0d5611a427e8ac90b72150c1d983470eee064c6aa875f0956131c30784e508ad13e62008637123e29743da8f908947008449244998be215ca247caa905f228ea245d0ef0ded11564c989c70c8d0b5e29382d6888f343c4a243e1866a18521bbc50311d10dce19a8376857f1acc32c42a189fa03b211bc227046d05e60ba817881f303e4150421d81520872116c6af0c9901c62398fe922e5005600a823700e208b483689cb0a460afc3a787790dd645cc4bc42bf846e29ac11682bf07c20dcc15f84ff046e000c3ed8a40864b1184192854687c30e5c27f8e3b0a260c963bc86eb19e60c921b9c22d057e13fc2898373002e147c1f0869b0ef10dce11682bf09fe14fc3c5877919e61bac289832f1da21a2411f811f8122047a15fc23700e208b48368978846f08dc15f85231fe10c96350823e857f08dc038822d0a4641b419289b70d6e11b427e85470ef21114679834724ea263431682be864b16cc11bc071045a41b400a855e846321f467c8022845b08b4539823109f208b403882371eba17e211bc22d089a483c4bc423186e608b61928015046201c411b8f5d045a0cd422a8afd15d2080428b92331a96029c23a81a315c2042c3a0887d0e96005c0c5915102aa2af2192c231002a27e211bc447046308c42918071091626c427c80031eba115411b8017116a123c5ed8af2846f0c7c2d98aa8846301c4245801504621d9c3de87190f761c7c31b8325066a0d3c26d89c104fe074411c89f70a2e352c0d1809101fa3f5411b448fa466352c0538740891701c4247848b04f60c7c00b448b9fda122c27c8568891f000c7f689828917000c00a89d1241e255a232cb4b1311116e0638bf088a301140c6440b99d60632202c05b0819025e0408eff061e4492038c09700e22972201c51d0a46279a04bc09700e2005441689ea86070c7c56942018a46080204bc097159e01c62518070858f0be4506407180e20dca135c2f905da26f2038c071050a006a038c015012e01c4163413b93f20c7c4e8409797da1ddc2028097002a04ec6aa8ced08da147c4f580c7236e06b409b8ab10a6e100a09dc015012e005c28e89eb0ef233cc3bb8ced080a09ac09d80c7215606b418181370816046c27e86870c5a19840c484b70cf6375c74d440b802e025c0018ad3063e2a3a202cbed080a025c3bb8ced23f62b72202c01513d6025e5f68097002a1ddc6768f131395025e3b28096863f210c7b74097802a09ac18f8285080a11b429f851f09fa1cd42a38a0513f21de404b811b19e60cf433086590d0e375c2f9862d0e9648b2202c003002a13e44e887670fb21efa1dbc42f09650dce00a89ca867b052c594426b84d60dcc4cc826b84d6223400a8fed139509ae19e826a86e73fb452e433d8eca25e2196c66101a50c162468b0c858f12644fb426b802a255a118c01500062742069cdd706aa2ee401140158462032c00a80c9065a034c135882b007612dc0e0c1c10b56429a135c0cb002a03243f542319cee034a0e0c5ab1895052687d8d6281a7112400a853f01a6052483686bd08fa07041188a6a83830704118c47318ad0706567828521590526069846d0a7e11f428e800309fa18240a4854718a61de48f588348293034c4d1908312f1034e00a83b701a5047e279885a81a70524069811f1fda294208fc151002a14fc08f810e82930054069853f023e26340a8810e81a714fc00a81c1023e0d4416484bd0006043c0a781490c1615e41108d1b0376024427780d30c7609ac16388f90a7e005408f810f029e0b241b4867d0c62176c0f98230858f181c33640d386a2005406984ff0592147400183c11d8e03f41cb846d058e0c1489e42c790660da416341c1802a0d6c0e081b50196032419681868383000c00a81c1067a14fc164811f04d50c1618d8fe903310b1e18c88ed2409034e06982a785de259a08fc009000e047c1d287f10fd611fc01a8e5e821f1d5c087818684d70d6c0a4860b0c460dca0e0c015059212f407f81c104d61d5c087848f078109ae1ad8149208a15e41e084ef0375070600a80ff03821d5c08781848383005407f835b0592053c0a4860b0af2088421e40ff823e0e9425b40d38006260a012c48d058d0056069801510be03ec0128fc5002e14743f9846d01fe36a453940ff94ce2adc56582850f110096069801510be005c28e882b022e009427c853f01f6386409b8e770fe611f423685410eee1d7c8388649214e09bc1338e19026e13e428e85410eee1d7c8388649214e183c726877919e635543048e77017a000c232845b1182) (ReplayFast.packedGroup 6 0x195400d85470eee1f0c69789ec865b02cc00a8655065a27aa19cc01b039602cc00a86551409072e13d84fd01662f6c0598c97059a02cc00a801b088a11b40638e3b068e1b543bb81cb08022b4455d832d85163baa0e5cd550a3a1cac25f81ca86070c7448a42cd81662b5c00a4219a0d60f820f4c01b15f9076600d8aa88383006c4db41a780362b7208fc01b128d030e00d80b31216274c44c900b09c2301c37589fb14021de44a48f7513e1025e19d88871a49006e059801b00060084061801b0166000c1ae9093004201c404b8ad70a3a04e408f8358827302cc4c689df111a2ac208fc77719da422c4f582f31381030e10181e880e30cdc3cd837d052a3a348be81d88037030c00d80b300e2005408940718036030c19184fd01662b5c28e811f130601c44468a9713a211b42a387790dd633cc7688cd5057e21c404880fd0be618b409c89251c3239dc17a893101922a1c54e83790e5904e600d80c302722a1c0b1c2f3142904e600d80b3023e260c061888d1f8a274208fc01b09fa030c0598c9713a21954089c6b11249030e00d8097151d006e00d82fb003602cc27e8163100a402a00dc0b310de04e4061801b023e044a0c9c46d1032151a08fc0b310dd044e7e280dd85da263200dc0970036058c19484fd0166005456b851d0a7e064c089851317da1de43758cf3047e037408f8688832702cc00a821915ad058e04b801b133104e600d88fc8187058c05984fd02722b5c64b80c28273058c28e84fd063a02cc82d846d0a8e1de43758cf30d0e1a2431685f3032601c493d80dd13ee03f404881388327006c4ab4163812e058c0598ad7002a24da0b1c09713d6025c00d8163065213f40598219034e2fb42228779068e33cc7af832909fa02cc67986870c5a1bac289801b012e14fc00a80ff03820cb40c989868383087404391e4832708fc06e84f31039058e28e811389fa02cc4cc8071159d0266059831f1279006e00d82cd01320bec068c2f91225006e04c88f700360bec061401b8166005404c82fb038a006a05fc4e115a502b667988cc813302fc29d80ad0cbe02640c980d10f4a1f8c2048e2f0e8e058a068c0ad01a2025c19c40ad817e0b3404b80b30a7e005c1818899126e13f41948bed0ef21df467987450d1217cc0568387072e333456440ad8382181c056840302262182201c88f20fa13cc23f843a859b02cc32a8014817f106c05f85370cbe064c24687a50db210241668501086e358a05fc097002e02fc0d3c9eb08ca24da05fc0970806005c20d85150166005408d8875067613f483181a711ea151c052877719da0cb405f89ea8837025c18180d1067302cc00a8ad309c224da181c0970432005a13dc0b319c2005210cc0b3060507761428a72838b0a1448d4193816600740688014812f35640e280970fe6064a0e2c09704f6005c09d80b3000611b42a4877719da48044e841938166000c4c18fed149104ee05980150006249204bc489027609ec00b81930d6e13f437a89c1012e0bdc0bf4193827605d405986b704f6025c00b816d180e2fdc09f89568277356406180b3002a09ec00b86b7063e2fb449e81c509c504e6059853f054648b409d40c38166005448440b38272249c05980c30272064c355858d0e160ce482980bb04060d6c01086570bce106c0ee88608167030c09c81930b1a1c2c2a080210406147c23680b30abe07a6848882a818704e4493846d0432008409c86ab03d23f4c061801709fa127a0f4c2190272148c2a084fd03d2157c56b85430eee33b48458d0b1f1507a63558fd303d2005a10cc1390326163209cc4470d5613e409c8c29117104e622384a1088e13e401086ab02720d3c0e68f95146a23cc82e86e919da086400b84530955086622384f900421aac09c81cd146a0d3c7ca88f320ba1ba467683312116086435644f9a32e111a271c7770ef233b4375908b131a3ff452844478326330c6ac84470326330c13d80171eba17e44c144479492064e0c98447124d041608289a8888f111c0c988ab05fa282a223c6ab21c6064c3558081069e0dbc505830f088e0c2417786ac888f064c22388f2895746dc356444783261aac794813911723ff43748ced23f63ff437786df013a11b406380e7050628ea210d1b71e262aca1bfc0a117110a9e8dc89a083d3147405941ad9b02268c04e8a6a83271acc355853f054e064c22381ad226a0bc455841ad854e064c3558fd30e1614fc0f4844683271aac0c99053017606b415382a30a760d7c89a837f0a822b5c359856908422b4a1bfc33b1a2e227420d862683271acc35582a70e1606b456b846d09fa064c2a0837f093f169c7c5437f8676086c1ae84ab1f3a19845f28d8d1bae13a427885e7110e254c1298267011d064e153832909fa1aac7c3870b035a2b5c28e856915a607147c583472116051488786f7032649fc4b786eb072e03f406e907d239a024431d8900835b0a9c29f81ad09c6005c28e855f09fa11b405985430a821de407d8749131625ba0d6c2a70e16148c35581ad1f163f4c00b908b19da1ddc1acc46d09fa150a0d6c1ad054e1aac6d884ab1f3a19845f2801709d213c431581c51bae15ec27e84850d6618dc1bf84f90ef225bc3ac874b093e0e1c22141ad854e1c2c2af86ab0a823ff43748ced035a3e2c8458fd3002d06b635583591b62))) (q (q (ReplayFast.packedGroup 6 0x48cc57d823109de042c22b419389ca132a0a1c1432106278a09cca5f21062b4204ac003154a025409c834f20da3d747ca86ab03260bbc0bf419380060ca450d8a2f147218dc2818124812b04e419a84bd1a5e3bac77f8677032603440e881a70a2e352c91980a71cda034c0858673012a08c4103847f1079069e00181d123c2067e3048c168327000c6978a7c8323262c38d823882f3000c6ef4169800629f209cc1390035057e00189c9210627d209dd1090f6904e600182f9146d04965e48686823f000c552402d800600b2068c003146d030e3578a04817f1cc4679876713f102ce0018a028133207c14f402982361e7419e87b7030d00860018af8803b000c582401b80062b6a00ac21b066e44cc63d824c800700540598003003600a429e827f003a0e3c5f6401d89fa00a400d801500420b340598003003a087c4c68651041500a600d80b3002a008416684fd047602cc00a80030042128400e821f1561006e00a8021059a147405980030052047c00d8341033d006e00a80b30006008400e821f00362b1a00ec01d016600540018021059a147405f8099068a067a04cc0990166005400184a113d502fe0b480998166005400180210942026400e82cd22a204e204cc0b3002a342c001401d80362814059801d111a00a600a80b3000612840d3401d89fa00540598003094200a400d8959192e266a00ac01d0166005405f85210186034444c8a4918ea026454940d1818605e427e8015003602cc29f86bd017e1484061832f1132151436687790be61bac67991711da233fc07e80910c5a06441cb8630802b030c05f8521003a02cc0688179002a3fc452189031229034606180bf0a4200740598a9d1206128c06184fd016602fc29085450ef21bac768832f0d9a45c46798cff003a2a7424d900708261794317858b046e11b443d8a8f0bfa3ab43098798818700740148982817f00740ec40998a2613fc0598397064a176203cc28712cd007600e813b0a4202cc27f8192803b02fc03c80990166030c08f84ff02f2049400b8ce90039030e03c80990036057c0618ad711aa0342061c0b30185057e014801b11fe0bec4cd409981660b3404c80c390321e2a04cc099059a147405984fd0a8a1ddc3e183dc81330b3428e80b3002a00a400d898f09fa15143bb87c305da34bc0af4079816604ec27f80790a42064a03cc0bf00f2026409d84ff016605e40928017003a1234289900d047e49ac061417981662b5c145833310061e2a09dc09902760bf4014896682d300a44ab4099813201e2087c1510bd6043a09dc02911f9049600d80b30a3a301c7f8891c817f02cc27e80bf0a4215143bc91eb005202fc3eb89a8817f006c09d80bf059a15a457e40bf827602fc28f8124827700a400d80b31356138418f82cd11fd049656b82cd016613fc2a287790dd6402c8ec8ff1123102fe00d80b3180e02fa08fc02903810346014801b0166266c7f68a5e817f15a449f4099816634bc00a4029813202fc47b802901661134142853c8133047c014809902f2034400b8219151d034606880bf023e00a404c8179113202cc26e812519c20a842368d4b147a02444738a0e81a302fc290813b068a02cc06887830e6e15c404c877919e600a40bc8a4911320cec10d80b10a7a222415f413b813205e4014811f06b6226428b81750166049419a8e6d08da352c0eb80911bba06d405e86e100d22852092c09902f200a4547411f89fa00a404c8179016607645ed809902f200a44e840d1805202640bc80b3166902fe014809902f20762014c09905f600a2033c0c923b900a644c80670052148405984fd0a8a1de467983290d9a17cc3ff832909fa02cc343862d01320cd40bc86770b59019e29f801b0d7a0ca401484fd0a42226405985450ef233cc343862d017e019c3298ad880cf00a429080990a7e006c44c817906521b342f980b309fa15143bc8cf30d0e18b405f80d10d7a0bc403389eb08da2ac408f92270c0e0ffc203840907460e9421383910e5a300c2608cca823f026404880b314ba239c51340d18676086c0588255155e181a05fc0b3017e026203cc01b01662392014c0290132006c56382f7147500a60d383290166026427084fd003622640ba853f01a200a456b821903d211b428f85470ef21df467986df0d0e1a2431691bf08fe01e45028ae7018e08ca03cc01b113246fc28b817514ca33d4035894f024a01e2068c0b30132138427e801b113207a415086f5140902660b4809901a2128c176892c81a311b40b484fd023e148449b8099016608042a38909047a086400b4099823e05a401080b301a202641a284a304f607140e5873119e613f439a88af19221d9c23084750c5a17cc49e90d51271026613d813b08da05a408f893701a202cc100890904320a8404c801685430cd4411427b99c203460b4802104f60344492427b82d20a84059811f0a4237b42a3877919e624ec10d8169054202cc08f85211bda151c3bb8355126e0a2c6bd88271211072e8d6830306c9047e08f816983960ce413d832d0166005432a82cd02d213f41a28361016611cc6ca8651027105a60b4832d0166005432a821b06762d7429e8287137505a619680b3002a195423984fd08ba05a2196c27b0166005432a837908e60cb41ac437989f622f483689e286b30b3428e80b3002a) (ReplayFast.packedGroup 6 0x389a06ec32113a2142c0028108817f0e2461e40ad8d5e26da053ce2107d249c204cc0a7014a02644f540a78052112204cc0990052005c05380ad0a622bec47585170aaa1aac16580a5151e2b740bf80c715a61d9c3da8ced0f8606cc16a904a814f046c8e78119014d02b6052801a813300a400b80990a6214442aa86ab012a0294567908314b9026600180a5012a296c56680ad01320642052c029002e2f040148017014a1444704813b027214c457d88eb012a155419186ab059603744dc89d1017e12e209cc48d027103760528029002e14c409d8afb11d602540c7815501ba29220aac0a5059600a400b853102762bec47583270a2215543558836827702540148017014a14c428885550d563824165847b02ae04ec0aa4157812a00a400b8e051fa231c41cf8d9d094905564e590b713ed04ee19183430eca43fc1b281dd14fe124452440a5812a00a400b809310be05e435580a5060a05540018029002e217c50140a5814a055c09d8e0482af057c0aac3430006055209dc0030c5a377c8f086ab02be04ec342415582763c4c676872f0ae2291c3b38a70814f48cc0c28e61014e053208cc515023612347e88a6f11c222d40c381570e95045e2178ee081f72e6407d8cc107ae32c207dc3db169d02b60018a5b144a2a32052c0030e21026600191c8812b34bc01fc029002e338444e8095000600a400b803f0cbe117a04bc817209500fe001845f0052005c04b86550436227419d853706ba37844a689ad09aa44140a6803f0de1025e44e833b0cce056406988e3014a069204ac5111c120a4400880130e8211ea049c00308bd00fe10d833b0052005c1ae8de11b7a37346bf861704ce09bc04b82531076180c28b88be805300a408c803f069e3a6468184a1195613a469a8029007e12844cb84bd0586124a01fc00300523f0c04a8d0309d2024c1ad81bb007e080c22f4093800602540148fc30126117a04ac00300523f0c08c90cb1f4e340c8b284e909da117c10d835d073a424c5be8d9304921262047c6af1e5500a604a8fb9005202540478ce101f60b2c54789d114920264554408f8052023c056883501ef182462d40ad812a003c01489d11ade029444e829105962aa43579151150e0d540f780d3226e192413f807c811f2a3c014c0951f7202541658511005202b48338c4d0ab213bc07b873b0272023c08b41398a22046c1db8fd0822f2b740bf8ad313d62b2479780c706e903de07b8029011d03de05680950a22419c01480f711f6045c66b8fd1061a3c4414691c2822f025405680f70a22419c2ac846115a62b3c4f58a5d090a140c2fd80a110d903de04a80290596063c6b68add01ee06fc177898c815b02541658029015a045c7e88511023604e40da866f02fe19446304139878212dc277842f0aa5045e014808f022e0252056c0950d5600a425e8139015a33240aa81c1011e03da0aac11b1fa23c440aa41c1812a00a416581b5811e2b720aac79d030e49740b940ad812a0b2c01486ab0272144447d8155011e02b20d3c5350fbd050e2bc8ce2815b02b40a1415599ae3f443f8830d1e22376421e414394ba420c14c41398052023c04a8d6d022f1aac01482cb15ba03de466828f0f6902b605687c6811f0bb40bf4029812a144407b8c4d0ab213bc047811b005235b47e884b3031a3c44754408f812a03dc62684f10a22023c67092330e760a340da90e7031a062c00688331cba3f5c221408f812a03dc62684f10ab20d547a282cb0a223d3c0eb88fb0b720a340a1879d1e06045c085830f0462023c05e8139051a16e4304821e82730a3409c81bf159e0dfc52e41398272055432482e5026e08620aac1e90271050e1aa8f111b9a408c1398d3d1a76264c3238c690cf20b7c0c540f7812a1aac0e580f71fa2046c0c38137005214446b688fb06aa3d140c7828d2046183c0a18e0d05f227020a1ce0d028503de04a8f450a2212f40ec8ce12466069c14681b51b7a439c0c6818b02aa00346bf80f71ef106d616581b5041607041888f02834f02540ec923319c2072c29386ab06aa144457d8477034e13c40f380a70f3a3c0c7bd830f1fae0a341008c8b03020b943248f810f8e33cc3b381dd00f908061468ad3144e297431b81d1050631f20ecc0951e8a0b2c28881d908f6080447d828d041648fc6ec90e71915082e1aa81b504e609e469e8d3b1e32191c33d82df030e062c08b807a840307640e58527012a1aac1aa833b04360a440f781551bae062c32489b500a209fc13e860f0d221f1c3e78cf30e6e233418e919c83b3072c29380950d560d547a282cb0a2212f40eb860911f607643ce8f03022e042c187823122fa16e41468201017a35fc1178c8b03020b9432481e91f021f1c679876716b207743e88db883d307a4825820b0f8d08be30486ab06aa153427a862505ca04dc10c821f845e0b1a10cc1e903661bdc105ccf311821d9c7c68a5684030d54047827304f217bc3dc41d9812a14440eb88fb0c12072c29386ab06aa3d1414690230c1e07641a286950f8e33cc3b38b5903ba30ca0ecc1d9065207a45eb850315a507a64f19083138507665ac87670f6a1f0c7d589ea83af0a446b7889d014a004c11841cb812a0b2c0e240f78a9a220407b862513ae12520e2c48f15b90706919874b00f6042c0c641b586aa07bc716917c834f)) (q (ReplayFast.packedGroup 6 0x183c34e416382ea06a44fe825900aa12ec6fb82d9063104e601681a900d2005c09f8175027210646fa915b13c104e60ba8b1f027237da0adc17502ae458c02a805700a627f433982e709ae08e45fa415782ea453c12e8bc305b22c7a07cc0f90631041e145802d1bf23c1c0ef8ea302f20da433b815701a205a409d8005013a056c083802118d608da0adcb71042e2c220abc28b005a3a8c78381e101a22ccc10b8c648283096416e4139a352475a092c02914aa005a091c5632071047e6bc816e82272844511920f12c103de53f85fb15e5021604289f681e704fc0a089de81c71db48db40d781ae32a407980e30192202a079c0d706e61b9c07b80d706a214e40dc83730dce0d9c145847d1915038e01b80351955035e06b801700521b9c0c7898d045e0bdc06840d781ae39ac1a881b909d235240e4803d066a15e4071825b1e8d035e00b8029066a05848b1816101e646442748d4902b6221c40d860902b6058440d86e701e646442748d49110e08dc0b080f302b6206c3738b3308fa2efc06b8c5281e7056c0b0881b0dce03cc655888701ef08dc07b40f3866a0d441b5800d02c220c400b80290dce03cc25d80d102263774021825b05ba453a089c16102b6048c36240f38dce056c0b0881b01e6182411b80bb18a503ce0b0815b10361b9c23e40e386a20cd407181b901ea0c62071c351066a13a40788e6c8177119c105408b87e611ea012c3f100760eb2002c11f011600944e885351e4e2a3c0028112811702ec08f802513a22a740458aa901c62a8c2428005124a1b9c54786af05ae2a1c3e9833b149214d41ab81b902b604dc68b83450a22140c11a82850ae22a5c427872f0c1a1d2c2f9875f117606840ab80451be22a4a05dca9d000a24944c1812f1195022e01289d1023e1ad405d835f000a249429a8e191a2e2e5c077808b1196260a045c5350a2232cc079808b0f39038e08f8139048e125c0028163130627940978125151e047c01289d120de02f409c8005124a3c840b8850f152e020413f80e2824b009409289d082c704e41004125800a24947ff8124827300944e8811f1ffe2a1c0b18218800b00944e88255023e00944e881390d56001454e85031e8a2a1c25e84850d6a2aa429386511e5631843e387c918321c9c367888518b904e60028a9d004a274409c8a8f20d62a8c242811f20de0d4411e89830a0614d42aa85590a1e118454b809f04f602ec55485271f6e0ccc41a880084f702f4307852508023bcc9054139804a274409c825597822a8a09cc11f004a274411e8983000a2a7428190670a1e2a5c57281390dd108f637381ca800b00944e8811f000a4052052c529027e218a012c23d014a0092123cf97153908f608f823d154614c406e8983014a2a3c12386f70dd62b945f58a96847b02945478f13047a2aa40528a8f01ba260c37b8cf30a161abc2648182847b029454780dd1306047c29982470dee1bac5728a970dc603744c186f70dd62b9454b86f90d9e1bec368811f0a6611dc54980c7047a183c20883830c9243245434247814a3c4c547423d8df61b4422d40ed8d5e012a001c00301d908ee00188648473000c2b2423780064782119c003139d08c60018a46845f000c4a2421f80062602105c00315e1080e0018ac4835f0a0c8aa40a580062a940528aa909be183c38086b90406000c06e89830a163f74377874d0dd235546768aa50a66031c8db898b150e2a5c335850f1546155c5f884771525029606e8983069606bc49280a5000a42ac37b86eb2102080e7948a48814b2a7406e8983014a14141a58f291492442c7ee41af80062a9435d834b01ba260c06390ab0dee1bec37c86eb0dbe1b44367917101fa040c54e917321023b4454b8a4901220ccc7f28a930f4e09fc7498a87027a06bc551865111dd06be2868531183a123494184b3084e129206ec00304162a942888f21035e2aa4551820301ba1abc54740dd81ba2494551813f041606a419a8eff02da2fd2101c20b035e2aa48a88a8704063e6c547420b814a2a3c101c0dd022508060018247154906be0018aa51f5e2a3c06e892516f2049617a8a8681bb03740148aa281bb000c552853109ce0802025c34b0a5e0aec3e386f7209606bc32489a4804b000c5528a8f0d6a2aa44c88a14800b000c24b81750d562a9443d802513a2012c00b85290052260c0528a8f06860c8435a80dd1552142c0c180050dfa193c3258cff0c723eaa052c0030d762a92025c003004a2744552850d092e05d4355887b0a6212340528a8f0d7241b4554898313ca142c297834b047e41a437b86e9009606ba052c003091a2a94298802513a2143424b81750d560d841a180a513060c8435a8aa90a1614bc1014025824a082c012412580062a9400b80291306049410cc6bb151d049610580250249082e0018aa50fe2069a092c003002e0c845528f45150e14346e886ab08f61ad4554850b024a18b407f81a68407001483486e9161d080600181cb154907be02890be83d31abc56941e7959207663578ae683af021c90441cb8a22340c04c41c18a622bea0ddc6c704f1038e284809f01c502860dd895b0142258a0ddc09d013e28220dac5dd03671ad40af819186ba3bd20afc8691f8d055e29284850e09055628890748277000c4d9413990b22a7208dcf01077e396c4d04119a2a6) (ReplayFast.packedGroup 6 0x9da08ec0830bf62832010c11d004104161138d81013a2672080c005020204120cdce3d0aa905de3008176831f17bc220417d879e2d6a0bbc3991be105c6608821116ae2d020b7c3db0d51058e20a808282c313ac759415f921a24a4490415b861a366a0abcbc317e9053e5ef8b2f02ee2fd208dc4ed0bad02964718e088107082c0a78acf0236082c05280030106053c56781370ec627dc09f8aef0a6204f455c81570cce19f423188e31fbe19e42ca923082af053c56786bb0415020e0a78acf04161aec0ab8af3010627dc297834b000a053c56780a5000621cc4d18335029e2b3c052800305e23bfc55c4083800a082c0a78acf01ae268c29a80a50006201c376875b1e4e2ba431b837701062bbc7ff8ab882af082c052800302ae00141788b791571055e0a79197159d053e052800305fe28b2052c0a502b6055c00240a58416056c0028fc313462b3c0a78ab91e8a02944fb414f829e2b3a0adc2a302b6082c56782a302be2ae47a2834d13ee1eac7db8b79028609fc1998af3134629ac30480b90696142c04e8b85054a2bb41158b7482bf0bbc516415b800a0be451640a584162de457986af014a215c6858a6a82af046c105414f85e628b2082c1050009050e19a837a82371aec114410b8c864a0a075d20d0d2616c4285832f115e0d9442786350e62178c35f86eb047e1e5c76884830bfa104c3934083a3b20bc437786df092e063c1518083081e027c00187ab1baa09fc23080eb00ca062c0c680ef026600f45c0408385de042c0418a2d23b21ba46768497031e0a8c287873b20ce046c8db89ef1cea27fa041c2f10106250a08ec6ab241d042e0bc853117d628b205fc3431f06425a052c2950e5e07ac39840498092272c05281691e8a246c05f8a5d05fe2832081c2fb000902fe0b486bb01ae30a40858004814b294402489cb02d202944bc80d714ba0bb40028fc305ea246a052c1690092272c29a80a514ba41bc35d85550ab202f4287846114d6027c7da880c814b294402489cb14f205a405286e90f8602fc35586b51e5629fa05fca5102d214d42aa8f1b0a1e29cc53582ed000a0bd448d810314c6322405f4103823a069a052ca51014a03761768004814b45c402489cb22e629ac0528a730c8630943ba814302d1029607e81690092272c29a8a790206246c0c38afb029e0efc73a8a62809329e4294804912f2029452e834301ba246c09f926902ae1bdc00286eb230629cc93f864301fa277206ec04912f2029452e816901ba28340ad8a5116f229fc0af81cd14e61abc14a8355171a1ba43da91711da233fc08480fd012218b424e85f3058a19a461e415f94ba0be4002415b941a02941798a5c81bb0a34052c1690d76029448d87ab01ba29447cc80bb141903760b486bb0b5608a400240a582d21aec0248157000a0cc4052833f06960d1c1b68a7f0c362942052c1690092055c0028a79027e05d44bc86bb0a5206a493f80a501fa29cc1ca864302da0b1433f8ef902f9012653c816902be297435d833502b63bfc48d8a51009229cc178908d01b9057e53c802912360d0c82b86fb0da214a40b4815f14fe3f1c30780c717e2482c531885d14d5057e1a190570df21b3c37b813f0a52057c5398485098e1abc7df844f1c19057e17a82fb02fe376c06e415b805229e2024c1690d760cd47d78eff14fe0124528415792f2040408581691396055c2868f8f14fe0d2c297815b14f204fc93f415b8a1a3e3c53f8f970d56012a0abc97902020a8c0ba812f17bd04e647183e91c11042e4bc8101054605d45ef812f02d2243c17d8a5c820f1aec61440cf97962d240f940bb81760a2c1a786bb1f6e3e546ea8aed020e098412f906f0216033c287873b1e4215540ab815b0272172c8b7415b9106048c694826882af13bc188830f22fa07c409c8fd708660cf4699841c82730c4476687a108aa16842ca89db0cfa066c6ba8186819f097c304827f019e04e460b820f18c9033e05c860904fe022c09c8b13177e033c5994139827203da0a8c68f18b904e64e58a6b1b022092085cdd50d7619e433f8d750562062a083c28b15da0d3c7db830f1baa1aec08390670faa0c24287860908f601d459e883505de2942083c28b15da0d3c7db8311061e375435d8f950176041c287873b1e42155441984ef027209f491f810b21ce048c6948206827334f469d8f190c8e19f41038c1914de45f403d410ba47e37a484a8e5d13b5041e4fe808b229d02ee145834f09be1ae477a826102be01bc57689fc80630a2c0688169005a001401881790d56041c14581d105de04e405d822f040604ec35b810b23d600745bb80b2817708bc05d817e827308dc0cf410b9ff60544184829b0af2407c0c540bb8052145c00b8e6d0216253c40d4031869e041c0bc83690d6e04e4016803105fa08ca018c175020e05e40348157235201fc016836905160d3c06b80bb00623ffc654853904b6097c4a689fd0ce640b205dc757006e37da018c175162e01fc1e3806902f248ec0b08c0900ee00ec0a089fd0ce619d41f98c611c9e00c405d843f203a09f405e82fd005a08c40d7821e82af05d41b4914f02ae097c12e8e6b19521f3209cc0690352055c0bc817500d206a40ad8139005a1aac03f91a902c619cc33a83eb07e2135c09b91611812014c72782dd096e01dc11d80091c1a)))) (q (q (q (ReplayFast.packedGroup 6 0x44e005887d08a20fe2021c00b10fa09fc3d581b50bb61fac0f9818d14da010c8a781bf0226438400242df853e011443b42dd8396006a16cc21116a50b5e569828714610b3e34c90428383070400d42cd95f6006a165c5310f49008601080fa858f3a9c73990331aa50b0e28880291e42005a15fc06b163d02ce1aa80b28147028c2fd8422827304e426b42bb9376284c14d895c856f09dc89d869f18310abe19b9076853f0a7c62c42a5987a0a0462742a18422311214fcc4504aa30f214dc09f018e119c07286db0dba33b4375887f21550a662988161107e0292061c0c313d50a5e1e38392807f0f6401f406d80da00fa148c471007d0a3e1eb803e85030f5401f427b87a600fa134c3d1007d099e1e7803e84b30f3401f4255879600fa123c3c9007d08fe8fd8420803b16bc00e420b8b7e082a012c597004908ee17f823385f60bd4507415f921a057c48842318a221e7401b8d0083a3165c1d54151883237d20a1c7b1091a27ca092c12505a60b445d84125975a2f1a08cc559003503de23b801a817703dc08c8084810303bc35d8081017606040a191d711a2467a05dc0bb024a0fe40b784771d09049635d83c50cf902ee35d867e810330243f38081017637541f681250ce21aec79282291aea302407788a5026600f4794823a8177177433887e70d76050c05d866705b6054420c8c29121e05f20a8c0ef02560cc479484308177050c35d80bb020e05b4389850d183a0fb4483414381ae29540a1816c817704bc5b2850d096902063f38c09036a177435d86791dce0d3c7948f950172054429a8c2920de243c0408fe30c12097c133812f243608c407b8835023a02ec15b81d105de0c1c5c8868f171d08c659e823282a31f9c35d834f1f2a3ca405c8679181206d42ed80ef1baa1eac7db83e7061e066c11f923f17460b8c1308f29069e3e5463082e102a208c20cdc531033508fe35d87ab1dce0d3c6978f951f6e02e43048cb506223c6c3d084f10be2098411dd14f0473182411ac11d046702845c2406b80d600fa0c9c0d70a22000c11982351baa118423b803f121214bc06382390d563c8400b86510766051479d8193035508e606b8909018e08d41198a55149a005a11bc46b007d08d67d789468467050c49642318c1203dc14b8b84845f156c704422b8a1e006a031c01b0b9a018c2988d5e84472f0c0068b1e843f0efc780818b16c108660c689e1000503760c280dc842f2a6c5aa40fb81f60ff401f4211876600fa105c3e71b1d081633482508407159c28c416f87f605bc01f420180c239ea0fdc845007d065e289850b065e1bac679823f032e04242798ba68167424c038403f816600fa0f8c667052a19f45f092591ca107ae287906683cf0a0400d4169813e447a059c1df1066077c79480b30b2a177c2e0867118c2006c38081e71baa077c0f5850f1e423e7c573834f061e0b8c0b4801683d73c3c2ca85df0b82022c8a78a2a83b33d4400d40b383ce077c0ec8f291e1e07ac05980b90c122e0c5c28b75041e04720f5c01b03ce077c79480811baa118413f81d9133e143c1d0800513de298c285809d018e17b20f3c1df045107861a3910e83bf1aec00d41d980363ee401fc03f159105e6617824918b500fe01f8ae7181a006a09dc2cb003503ae1ef801a81cf202400d40679f9e006a01fc06713de1abc3b283610036039c4cf81cb007e245c17f8a0681cf1abc01f83450a1621045314067807e298c00d83450d5e15c439886eb2102267c1b081cb0e661b7c679872f0f860a1485b853501d6005c7958ab506ae212c68b8de7017a00143b38ae11be611840738adf0122019c28040eb9ffe2ad417a8938807f1a341b081e702f2267c67080eb0276006c1b08179133e00fc17a800281d703ac549417982f22ad41798a2a82f303ac002833706460d1484c8731102a28aa075c227068a006c1b081d90396267c0bc920f241a077c4568ae113de143429781831f56012c00b864b14560a1c07541df83b2006c7a282ed1569076617d89388363003c14641998a1608fa0bcc68d03b105a63288ab48277342c55a410f89d60b3a082c53103f503760a7800281a30bdc54040b3820a25c201fcfc3007d007e00f801a8133382400d409382c2006a026c553003500c6298801a805b1e7c00d402180ee01fc02b83f4803b013410282e880370084101801d00360bc4117401d805a001200dc01d02f21adc00d401d803600c400e401b8042080c04c801a803b00740498017005202cc1ad8021040605e43558f2b0f8e33cc375813b1b8a34bc1b5800502d20c6c04e850b0d0e0abc0cc40b382f21aac010820322a202ca049c021040600741a481790d56024c5e080b30a5e034400d8031069e136c09d81b10dee1bac8f7908102d103460108203013300b406e4093817a031c7fc80b2804300b400281df004202cc049801b01a2026409d89771e250346049801b005a001417d822e81270344049813a81a305e401080b303be1adc00e850b006247c48f786e91fba05a2049c335069a00c41b5402180423f1404940218042024e068822e8043024c09d8179005a001408780208127035c04941df8d5605e2068c0d1005a073617e8004835f100420f417d835e000a0b7d24502de05f45a941c99e3604ba0d7c12f13c1025e4e08a3b012e28c20cfc2730446) (ReplayFast.packedGroup 6 0x91c62341138502099c61c40a38a12403c78b80a281ab310c61d825518a1016e06d805b125a035449b82f31225016e0898fff024a14ac06a8937068a250c02d8eb700fa1cbc398864f0c961f0c34a86110261058667f8109210231e2098c94302260d5c00d8003026211dc1088469188904c667986eb0fd2006c001840f1bd623f40cb8cff0212420449e86331041049606a89728227242406d80d5126e25cc19191fb19da1cbc02d924e81ab006c35d80db0036064c47e8113121203541a991fa8227006c0f580028207086c1aa8d0b02610356001850f01aa3c8400b8f29128e25cc484893702060c8c02d80be8207031c48440e1884e129a06dc94701ab006c1c5800281972d3412c8c9e81930c34715409186aa086c81f405d8a6249e200ac283001a342c02e81cd00290176021805a80a31abc907403d80fe2cba00ac043001a016c1418d0b0206289a006c01b0506086c13f8015001a14d40de400d84fe003423082830436005401e809106520bfc06a8065227603941ae86db19da08fa01ec01500b208cc06d800d00360a0c10d827f066e3ae41298b01226635bc18f401581b6003400d828300b211dc001827f00ba038402880cb0192005456a803d1b9d038602e801b0506086c02c827f001e44c46de81cf2332016400680db003611dc0ab800280bb01641194051801a036c092801a807b00f44f0400d8036016413f800d00a201dc73e800900ba48fc14180150465017602c805d0019036607080d901c7350c66340e197aa2ebc2618bce80a30034028805900bb46a402e9141002e0a0c02d821b02260bfc858832880bb09fc06d80590f3e0034141805d01c2014c0b08d3881c3016413f80770d0608ca02ec21b1aa20eec1dc8e7d24720934128830d1af234fa006c05d23ee09fc070821713c20034645405d80b2016e4898287126d0166071801b0396010c06d805902ee21743b940598446038c00d81cb0086036c13f81771b7a05cc043887d00b6016402e830f01c2167a0b9c04302e5049623b8773063d038e11180db23ee01d403981250036072c021827f05060bfc071821b04ee46c415b85c3061a0d746bc824f1a7607946cf88cf03ae0ba40fe8bc4824b0494021831c824b0494021805902e737340bb4145a42605ca092c01b008609fc19482ff046a088c0ff814501c61aac13b81250c1e3d04563422380860ca40bb801b0396036c13f84770ee60ba41928287067e26640418219865e443a0a2c01b046a010c17f8105028a005a0ffc0db03fe005c05e801b0396010c0bb877310ba05120ffc04303fe021c0bb414580860ca400d81cb06120a1c5588add133205140d586510dee0c2c60041ffa20a0332070cb0b00360384230840b23ed038623091f701b610140eb80e104660a0c42e80b103fe016402e80cb164a0c3a0ffc087015e387c89980cc83af0864001846104fe075c8fb840b1915075e10c800301b6006c0e5804303fe118410c80030036072c02180d903ae038c5da81fd05d1086606c827f02ea08cc10c82830d0646645de421981c2118413f91f71916088c10c41bd86b646e40de40db81b60cb449b832d05ee0cb451342f785ee2ac2196c0db050e244c14382f5143908ce0af80d1050e08ca068c15f01a2285c1788a1081a324a4068432988ba27aa089c27f0901038e6a8827f0086006c08980db0396038c1418287043626644f5832904da44ec583816f012206d476882ff23e62b72194c113008627ac00d81cb13320a0c13f8d6502ee0bfc56e80910eda0ed2071c04304fe2d9c04880e313810c9605c821b203105de021801b0226072c06d8325065209fc1418177143a259c4e091b70dee1bac8b880fd1fca0b5c8ec8005091606cc0df4329864a010c00d81130396036c18f828713d62ac48db86f7133233cc3758283003609fc285832f1da245c406f80fd1fca0b5c8ec80051d720cdc2f98d370d161aac316849d14b232bc1f8867e864b006c02181130396036c0ffc31f05fe0ba414389eb1332020c14d8467013e01940ff8b6b080a2e4a18fc27f08ee0a0c174828713d626645588083068e46dc88786f706361d2469285f302d10ba65138083143a259c4e08341154d025e04b800481b70c7c17480da863f010c0898d1f063b0bfc5de4205840a0a0a0f0c961137e285c510832f03c1038e50e80e312cd0c3e184801709ae19240c1ca271476259c0c189c0861306fc18342e985d20c142054307947628748a889c0860b00d487342e98036044c0e5804305d200d4767807b016a0c1417f823717a10c1601a807b00ae015413f842f05fe086c13b913b06ba3c645e68bcf04aa2f4a174c2e90226010c17fc2ff0607031c4f542ff850e0bbe06389c085d3006c08981cb162a038413f828317a20ba45e6803f04b22f4c5e78d510e1209dc11a8f1885d3086c2178aa1016a0c348d842e5806a4252014c029002d0b8e1088c4282672b8c09940db965e036c5c042e184fe43ba11ec09f0105044e7da801a8087006c67180c906b614d47f981a7082e3d1411e827f0f56005c021846905be044c5a1880f006a0b84141c2e3050e0a0c52e42e3870a289a170cd3f1d960942089c70918c2044c11a8ca5147508d635a8190822701b416c404384fe002c57d887d0086044c6af8d510e7227645a2821b017208d20f9c11d1709)) (q (ReplayFast.packedGroup 6 0x11ea01bc117049600dc1558c4f023601641c4816318b50aae08b8c3c8497045c018805300ae01cc1c984eb054a08be125829e806f08bc01b818700ea23ac01c8175188a35442678e3718262f7c1558c5885a7077c33e42ab8556083c5dd87070e46308c1698c60845f01ec1f48c4482bb287c4de8a17001a08b208bc031022e0c945348ea8822f00ec08b85a506c208ba08bc301181e0094180803b02ea32ec1cf8be903020e4c5fe809307de3aa408b879500aa2e7c65e815d191d0e7e18080251976083c01d80fd17764254381855c842f3a9c76f80a9042d0c0601d805707ca01ea11fc52d047d0b462bb8087134d0b3e01884f309da3f7c2f784d3059e0a5a125c67309ad0046004801100f506f61158d2082b3119c041413192ae434c4e541258642493a052c99921a6297202cc099064a04c41cf8093014a03ec0c0812500b205640de89fc82b3007c192813101320e7c05280fb023206040ac8125005a0bfc355822b0106289c4b3800d064e44420aec02b05a21c820acc03702b9016604c8131064a0e7c05280fb0302049402c40a5813208ac08c8609026219cc052818102b2090c1258c8a82b3046433980a502b204c40c080930132381c17f84f70be600b408c86ab012606f4006914f144e0c9c4274131823204c433a83a1026218b41d242d385a60c021d2c02d02320bfc88b90370d56026427b8093037a27f45138327001a34121d0c18d206e016681782ff00b230ba098c131031a061c04c822b064a09340188093118a046416283a1007219ec2679030874300c41d04131831a00c408c809302620e863398e3709a104c61928099045604640c6824d0d5604c40c68187013208ac192824d07ea133c33d90d70ae90e7e0228434810f165403786788037021c00d41298252006a10bc217003506460c8801a828f051c00d439d9d02006a04ac095003506f60de801a826304c400d42c38586006a1cac479003504e609c801a858f0b1c00d43939a72006a1c8ce7900350b2e165801a80bb017400d438f9f5a006a0f5c1eb00350206040801a846308c400d410b8216006a14cc29900350e2e6a9801a871339cc00d438590a6006a0cdc19b0035043e087801a8393072400d4105820a006a052c0a500350e0e44a801a86ff243c00d4107820e006a117c22f0035046e08d801a81db03b400d41b5836a006a0aac155003506ce0d9801a8097012c00d41a7834e006a1bec3a100350dee626801a86f3217400d43778d4e006a1bacc4100350dce833801a86db1c0400d41ed83da006a1b5cc9300350d9e39d801a86cb338c00d4361998a006a1afd06f00350d767e1801a86b33edc00d43579e0a006a1a9cf2100350d1e78d801a86833d1400d433f8f56006a19cc79d00350cb63d7801a864b382c00d431f9c06006a18ec55b00350c3e6f8801a8617374400d43099be6006a17fcdd500350bf626f801a85ef356c00d42e98a1a006a16dc53300350b0629a801a856f1ad400d42a58aaa006a14bc55100350a462a7801a844f153400d42138a22006a0c7c01b0b8e143c491818f03f1047e00d850f0b76047a0fdd021003507be7c7801a834719bc428417990a2005a078c01b0a220cec0d1801b012a05e419d8d2f043603441aa80f1034b221c0e9417999c2006c04a8003001e015402f815682bf3dac00d400f8036003c04a8d2f01a104d60f78dcc81a303440af40b180ae39ea055c01b06763daa007c01b0676144400781a2804f0fe40fd400f803602ac00d80950676040c00d8d6f003604d40078027092e089c28880b11e3615642778ed9096219c41738f4f181205e209ac00f003634bc5bc9247012306fc6314027914a3b9c33f400f803602540488ddd0592089c604813523f219d4339800f1b8e318462f8c2318262cbc62285b5004d003e00d86751812125c0778095001e089c79a8b7b03fa05e68a78c3d182600cc757413580360d5404a833b0436144409a867b095e12a4010854d19c206945f184f51dba09f209ac35505b60c62048c01b0676025417386730206125c670800303a629dc0ab807f2332024413f8241044e05e461e8135182505e61f283ef042605e46118c590b060072109cbfd175e112c5ff41d39ade006a09ac0330b220a5c39f86cb03a60bf409a40ab815635ba0fbc8970035071e0e381f71815071e10981c6841b032c1098b2483ef07dc1068b3e85030b1477d88d284ab2d341348ca084a7002400380350a0109460798b20849f0d3c0ef8f9482f7295400d408d82f62fd2043c08d010e356a126c59d155908fe11b87ee815b02b44cc423b9dfe399c59641298d760cc43218295072a04a433f82c11e523ad204acfc3012906c68758e4a811f023c00b41138f1e044a06bc0d7002a006c61780d70361034611d80d0846b2c9c6198069023908ce636801a8447109c02284a724ad05ae05a921302d5085e2878e28832316ec2ef8f190f5e01bc0c8420396f2006a0a3ce5b028e158c11741ff8522020a0fecb2f187a096462241e5995e2d5412c8cb88197032c65041438e12050a0ebc0611bc627820e7cb6100c2053a0e6c97301b5072e79f8e551e0234b20dec5311aa231fc69c419799de12e20c9cea31df2080c77b4177a4be2c8a0b9c06b165d04c6631854f054a3162092c66711c5044e40986e517c1035606a8113187e) (ReplayFast.packedGroup 6 0x6cc101864105760784176826b005a0a6c4af408b823203e40508e5b030e0ac404540f98142396c0bc40a1806e0d4c1d88a8a81170a7c72e867e809f013c17f406f82b208ac026404f811600a402780f700de0ccc0d680b9170101be0ef8f9e809f11ec115837d08f602840868d1f009e34ec045810d1cb601bc014829f00760e8c76d85a11d520294733902b11163a22050c06f014203e433282d281f30284045810d00de11ec72d829f067e043401d83ad084e048407c810d0076399c0378d1f05a6170c0ef817681f308ac160835f06a207ac27a825b06d203e2050c06f08f608ac086808b009e0df468f81df04ae0a947cc80a109de264c537833d0476014c0c0841d07221dfc69940a1862a0c441ac406f821a022c72c806f037a0d8a027c33f0116043401482fd06da0e3c8cb915904c20cac158822b066611ec05c860907de3a8c02789fd0239013e5cd80a117522e845ce804f172904360ef820b022e022c0864117822e05ec0ef8679031a062c0408e5d03f905ee0c6818b01021c2208bc11707ce0bfa08bc5bf01160f0c0c5408b8116077c08b82fe811707040458225029a00dc1d881df02f60b4c9388663179634bc1148ea3049b27f405c8238844b0c940c5818d05fe020423d408b85fe11ec045820b831a02040c5412182420ba4827875d19fa0fbc026416382c63162090c75d02420292080c10116d901be2ca806f03be19e201fc065004e3c045fd803f180907fe3b98425017107ce0f48afc83bb0b6400b4197832e06c60d881fd1ad6082c8a741b1829a01fa0cbc29f03720ec401b807e8327046c1c4414b8b6e323209ac5a1063a3b0471c8ea508823a1a098c337202d043633e867f1e7e077401340bf804a03ec0c580610f1902960c6803b2129025e1338c4481131364026402d94260bb450c4023865e031c281834b23f63d0488786f70c2618443758cf30e2a1a1c3178160803f007c014401d897a118408c8023005600b404b801d10a100b625e802b04560c2c17f802d02360bdc1c483f5238a1ea46ae880f04ed00ae115830b059a01cc08d83eb07ca018c6af80b105ee0e242b1856d026a1814124827680471184115830b059a01d403984bd0236008c1f583e500c6357c2e482f70712158c2b682e7026a18140a588ce80471184115830b00ea01cc25e802902321aac17f802d0236024c0158181029607fc6b1802305ee0e241fa808901521ea4819901b0cea215455f899513f2029456980c7017d00ae03984bd08c2046417f8851073a17243378399072e317c0d888510cca196c0fc81190cde08ac1ce8187061612f4014810d052a29b401586d706aa01c46f282171c7e0a0c1378c1318620bbc5db402b845621441ce830b02321aac08d8b19044a0b1c1468431050617cc6098c31063604c451382ef017d00761f883ef05fe0464015809718b219bc62f8585030e08ac18580730d5600b401d819718262abc0c982b505723ba408685d1119e0c64131800d17de007460f4197802e083c183402b80520fbc08c866f005a024c01d802b0ace0ebc18e8f71155e065c62f402b8cb619940ba83ef023219bc04983f118b2317c01582e91ee206c6557819798260ab4002402b98be0b241268edf18260ab4390820f0056001414a925f036202e40f9409784560e5c166830b0a3607fc31f80f5030204dc0ef8017056e1aac1f8800d032e31843378d7505c60b144fe809685c70adc5578193066e23620cbc197196e2b720cbc32718aa19444c689df0642065a0ffc18103be07fc0598005155e16ca0ffc28d050630ba0a3c03b03fe08ac04c8017028e08dc17141ff83fe313a071c23701c502de49780b706710e7e080805a857f073407982be872b08447fb439381e62b0409e89fe86e71fe40e6813f01850be60b18b30828700c40a1407b891a0ba40188a6f14d201ea147c1df06cd088e449828c83a3088c0e8427b842608ac05a426798b2099c627419f86aa067a12ac255194509a61748906848f14b410887cb035508be6538b4d04f632820f2c4191b7506e65978c59007e30f20b1cb2f04f6311207fcd91074e21341d485631afa05ba012c1e502c62d441238b5280230a3c23d822b0b8216ec2de856d0ac615bc012819b06e6005c4288011045e07f2008c01119e209a4445856a804b06f414685bd051e11ec01282a1002e0dac0a6800903f9009633a828f044e06f4146847b19f60d6c0d38bc1037203fc8488017004a08440d380ff03fa060417c82f314610be66568be9093a32f2179cad305f20bcc541428f846e313a012d257004a11420dec1bd05fe077c2e085bb011607ac68f817684d3014c5d1807a837b07f40ef81bd045f20cc0eece5d031906f601d90951cba20ca004c21b1db217042dd88b724ae3b6c004800702b61a720bbcf9f069e348a0b1c1e504d20a3c656414d806e0ec4018822b059a054c2468a6f072a05341b5415382a600dc1d8817702c608ba0a9c15302ef045c08c415382c600440a98181006e0ec414f8675132a27e467880c71779029658c8ecd03ba17cc05241638726213411580310132109c8d7803b0f2a0eb40b1814d030e0044011923500aa03ac69d817705ba40aa0bbcedb02ed0536018814d099a06f20b1c03b02c50e4e426832584560aae018824b83be0a920b1c0250f2a19ea08bc3530456))) (q (q (ReplayFast.packedGroup 6 0xfc403f401f808e007c02a8277101e17041aa81ba80ab2b541c584f1059a01fa023c22b0b26136421f8ad51cfa015413b85dd065a0a5a00fc5e7023d006e01b801b007203dc00f83f501c2235a00fc03901ee006c01b85a5008e2abc7538337003e087403880f9011605bc01680731c3e49240498ee90b86236413b813509e20e12049cea7155e0cdc684804f016601d4132825d0b9d022e00d85a51d4e00e403880f70bb603e2038c01b155e3a9c05985a51d4a013c03a401f80720e5c00d8ea7008e169411580f7061600dc6de821b00e205bc04582171a3a007c13885db0125007e00f81330311022e01c80f700363a9c038803702de01ee2ed85fe80e308ac01c80f70616006c7538aaf1b7a01c40278073238a35fc2208e3900eb00346174039803600dc01c8b4300ea013c01385990322394c2ef807b0196044c90c800c80f700440134039803600e403acaaf02423b6a01cc01b006e01d401c80270b32394c2ef801104ed01d601b801b0322009c01cc039005a425200dc0370152053400b82a1015201ec045880f0682015474d85c1005a013c07b8075003602bc14685ff119e1ca422b40af815201ec045880f0682015474d801b00ea03dc2e08355005a30bc089821b0bfe087446782790e52174a045c0a900f608ac0458c2f0226086c05780f707e20c2c00d8277019209cc08f83130b1d006e00d8cf0815f064413b827506b6347a045c0a900f600dc04580f7015e004469440af81ee0644057804f08c20a3410d814d002e00b411580d3017a347c87383050f02110c0a4801d07fe04dc1ca8341009e0bca069c0f70322013c146802d04460b940ad40af809e0a342178a6118ce056c111408b8116013c14681930492046c1c540a9815e02a408c40cd84ee0d5413a83170442347417540a980f600dc05780250b2e19cc066839b03ee0de42ed88d7229e037c36380f50f52063c137826d0152044c07d40a9803e339405480d3054e1032089c04f050503ee03d80cd11ae453c06f8c2e81eb037c01b80250b2e1b1c76684391915037e027828d04c22c62066c07b006e02bc01285970bbe17048a740af80f600dc07b81fd01ee165c2ef85c10022071a03dc03700f602bc0b7842f004d02be03d804f045600d40a6802d003a014c17280f7061647143d98209185e0a3412288cf01ea09744fe407b93fa02bc07b807b185e309c10a820901be2e2a03dc0af006e03dc03d814d04be1ecc1078c58815f00dc03d802d014a0a7a04ac04f060501ee0b780f700da0be202cc205045d00de03d80cd006e0254057830100b21734103405981f6013c03d80af07320c0401b8095019a03dc11581f901f2101c089844100b212b207dc07b015e0e641cb8301006e025406680f701f603e408b82cd00c6044a08bc357059a00c46af81cf00b503ee03d8037012a02bc18085cd019a081a057c07b006e03dc08d82f6812b0f8c15482f6806f01ec04a80cd006e02bc07d4113851a0a0c59c40fb851a0b3403181f4815f0a3c03d409580f603dc17f807b006e0334146809500c60b3204ace37038d00de03d80af006e16fc2ff80fa806f02bc066807b01ee0ec404a80571cfa00dc25681f5049213641664095815e025403d40af8602033403d83e3045602bc054842b022612b4103411380620eec59540f9845607e42ff8580819b01ec07c80cc81f703dc0c940e18456038207cc0f7045616fc1f1859903f20386203854b20660e2a066c07b01ee0ec411580f900ae0f9401c9239006e0c2c25680b11abe158c0f180e104ee006c06640f980f603dc07d901107320e6c5a28ea51f4a0dd2070c24304820c3a06ac22b0495024e0fc8b1903c501ee03d80d5012643cc0dc407b81aa35ac03d8e5b040d01ee06a809300f6065c07d407b80fe01ec0a940d581260ef40d880932052064a049cdc701c2035407c8093045611047208061059e3952049c7c51caa00c4115809309e903e62138e41000e395416583ad01d634ea070c11701f2109c0708361155e0b2c18086211e02005c092804f06be044c02d806904a1049600b8f010c420c046b5822303960d6c092822702420afc6314125884e129c0c2814f00b503e607080f9022e169408ecea506e9045e1808d6b040d0436115809881f30c046b58e39046e05c2070c3011ad62d1206ac59d0b8900961fb802481430cc40f8409581ee03ea045c3f1028d00b60c0801c8057062c00ec0a100ea00b400e8e9d0ce604e40bc401d814200ac0a6801701ee0074627402b8056192402780d50116084c014835d012a199c2dc828d03b607d2045c02d056e061c07e808b0d56020c07091770dd21bac3e1873101f20a1c07140f9809e27ac8258adc81c70c84092919d140903860278999136e26444ab40d58c9200b415b808b01aa00a4027818281ab00b415b808b00ca013c3338159144e0c9c4e0800d224d00ae04580a1005a04e40c382b7009e19ec773801710a200ac1f484ad02b20b9c862815d18c20b545f9402b87d200aa050c0a1076200dc72d40a181aa11ec0a68017005a028406a847b029a005c4288187005a035423d814d0522089c14f842709ea03847d140d5805a038c339814701a9038e14c80e3002d02863398850805b00b4045c2c11b6900b60328119011603dc1f98c5918c6061c33f8ee71826083c161804f037e) (ReplayFast.packedGroup 6 0x19441768f2b00fa001417087c6803f0b0400c801b13d60b6c50283450a1621044e584e909de342c002805113f2066439883291d6d006e00c82c105b6030a00cc031000200a416d801915ba26dc1a183211e26443c37b80830dd600cc00d8a7f013a417411f801f15f900ce16d800115ba00cc0598c5480670b6c0e240218dee47ac2458004803f03dc2144019806200641a58001005213a4277801f133242ac37b802103322b4a010c001006200a40118998803f00c400b80190696000401480c721563d047a186f719da1844309864b0dd633cc39783231d6e1c54143896715ca058200cc0c7069642ac37d86d100321b7c00f82830d5600c4024909f06ce020a00fc0c7069642ac37d86d100320b6c0df800105b600c401480ad21561bdc375832f221e020c07b8009085207cc28291d9032a001407e813080331aac018801705b6146c108823708b2100404181bf0012273430f4001803e000400c803109d213bc0198e5b19a20fa453780208067006402d80310582075c0ab401f8032016c01885bf1c6e357c030815680030064000801f008e0004019801900b600c44f0821f16c2357c6b088f08067006402d8031058205540888b7b02ae007e018806c8003011c00c806300b600c4160800102aa04445bd81571cb638dc66883e900ae17242bf82e702b20e4c5f94001808e006402d80310582000420c8db7003d00060ab82a300c600c41608e5b1c6e33441f485c91c8e31842d48c591bee0af48cf89fd1b7a1ecc2c485d50f261e44381870d03aa0004019814a808f016c038812f1bee011c00c803100c20162038c05b00e22784038815f06220c3427481a10032018c01882c10162471413e4071808e006401888a900b3357c2b785630c8d011e00c8031008e01644548d5f1ac223c41df40598032016c01884e9125e068402c814f00db396c71b8cd107d2172433d4059803200c416081151e02016407b804100d9011e02d8031058204bc6fb801f8082278200cc0190062011c113801e808f00640188017008e068c08c404780e2046401880170032214433980470d56016c6fb83f50fee313c0ac839902de00c400b8c4f02b20b0416d889f00ee3a845b08ce103c60a044fe8a2919022872038c0190062005c08c88510ce6025a023c0190062005c02384ef10a2313c08c866f0ce605648de8096808f089c0188019003f318c16082db06e62fd200cc019003e011c11382c100b600c427484ef00a6054477d86431cfe19fc1f6817280a700c416084ef072227841f781e4808f0b0401881151b56311200fc01900620b0420c8db700b6278401882c10081006601882c10082006402980310582106400f8047128200c4160811519c201b61468b1a808f089c07b804724da19fa00fc01900a60b04018816d083213a41fb80f71bde007c02cc03105822542029c031058210640f281fd24ae058a00cc031058200640f2817300b50066160803109de014c77d91cd0031014e02d89e103ee0564277905900620b0420c9267189e089c02988dd229d014e16d8090803300c416084e908323bec2f48019016d011e1f68d90808b27e415b8afd03be0b5c1164041a35217a201dc1df03d500de05e8364806b03f40854025809e016a00fc2130676040c497400b801600d4118401b94fe0a1456e400f97fa2c8412c8bfa8013007c01b800901ee05bc01285970076176c007801b01f2453c557846f185e342c006401b804a0a3475381c6801f00dc01d8009003e03dc0b7802511ae003c58c826104de2c6a007c28d05063a9c63b40098036016c036801f006e0774004822b013210b40cb4009803e003c3848037001201040124009806e007c0078031007600241468283019607445f34009806e003c38484d70076006c0cb870906d6165c21783610bbe41dc004833702ca0342007c00f0076007c00d803702de009c216842f084e011c022806d05b20b2c00b4047804e0a3402c4045804e05bc1b09077066e04bc036839f1639003e01d801f006e003c0228027085a10bc023836100a60a3415780f080a7003c00f8037008a009c217842d00760162023c00f003e00dc0228027085e10b401d805300b1011606b803b003e006c01b8709032201140a1801700a6011c2e08277019a04540068bf880a70a3409380f0808b00ec2be801f001e00dc02280478bbe165c0fe40458b8208342e08361038d003e06b803b003e00dc012816f001e495c02290d1051a011a007c01f006e05bc01285970bbe170406b803b008e0a34093800e808f007c01b816f004a165c2ef85c103221c2401d8255019a0032020c36b03f601042f0403b851e08ac155801b00b601a401d801f006e1c240c881df06da31845a98b5f16c61a3c1088b028077007c00d803702de03dc192805b002e01a416c402f80d2016a00fc01f00360154115830a803f006c542801b003e01fc02a803b008e00bc029843f00f60a32029c22b1aba0222017c01b008e007c03f805505160d3c08d82f7071200d458b8593005e3a8419a888b0246312201dc037003e006c02a807f07ea1fdc750839913fa40bc08e401f803e00ec01b801b00aa01fc750807723320e6413b80530bce043400b807300e22fe2039c277002e0364038c19f2225007e01b801b003e01541fa801b00fd007e02a8047003d015607b807e808f)) (q (ReplayFast.packedGroup 6 0x30c38782f50ef500160008009002e03ac00580c30686003c0ac90ab0df61b7c0028287037d00160ba80e9005e06fa000c00b0062020c0ac8009002e03ac56e800f02ea000406180c723f61bdc37d86eb0e921b7c8b9898b015a297401d8005001a03a2002c009005e289a000c0090106141c20080eb15ba14ac45181750d5608cc0568029065e0094051802b0dd21bbc2fa85f70f86355439586df0e9a120c0d7900d070e2ac41a482f100020014309826903e6121c39e85610e3a0044072880d005e0a22018c01700161aac0f340258012201c82f9171000a00d40f4400f8012002c0e68009002e03ac00584490186006c05686ab06a60464012822b01060cbc0078327221d00ae8248f1702d1008e075820302d90006000869680430004152401181821b0c14980c1018a0e34364809b035d003e0418509013e27ac0ac8095001e2b741a58218801f100429680eb0406005c55881ab048e1bec0da8f368017003c011801b0022000c06b800900160e044f5400b801e006c0088003004202340158b1f1756006c00591988057008c00d8011000604f40bf40238002008400d80110006084c026847b01ae07bc01d802307d2055a011c6091c66005c428864918b602ec09f80848043006c010800b22b5008600d801100060024010860905060a3411a40218036035c010803b02d90086109801b01ae00440e980ab01de069402f800303de00240b3800d185e09048a7815d05ea289a008c00100360b3402d806b003600f2007c0090042003c56e80310021003e010800f006226dc008c04703dd003e010800f001200540008011059a00c41b280bd0d4a020a008c0310056008c06d8037008e00046178bc1006607bc152804d08f6004416f81a6802300b40088675014a273469482e5132a29ec01c8a32806f00045e08033007e06340b181fd04560744026402380d62cbc0ba807e8043003c0158001001e00840188023059a020c01b85868047008c035805b1782005c01982a0807f0004001847b17820c2407f80be8047008c0188009007e00dc07486db0f86016c1a08bc1098a005a01fc03102ea00dc07486dd0dd645c407e807f13c1008e1a28321233a1cbc39887c303861bac679911900461e12010c00f004200fc1a080431d6e1cbc4c687c31782023a01fc00f004200c41918365017a00ac8ce87330dbe03a4017896680630004230806e8057002400a402180122662007c009001e2664010800f12ae47ec67683230e5e01e48ce400f801e0084015800913d620bc1a2850b108200c437486f30f861f0488c878519fe04242d8858b0c3a010444d403180020cbc8249171010603f4166818d029a396c150801680570d2c8fd80c7065e1bdc7a08f430e2a1bac67980238c26184467f861d006100860048021133226dc4ab852d03de039c0758f13045626a400b86ff1256020a010c00f001200840f782b701d6080c015822b0106027c5c3827b0289008656e8a05068642ac3b28ced14fe1cbc010827f01c5003e004805b0046003c56e89b7140a0d0c855876505f60bd437b8a7f000a1e8c563402380b600241b8868d00b6002401189eb068a142c17d8841000a0bd44e5833713be4264398832901c5008e0008009065e016c1a580450046443c5698083009600fa022c001065e016c1a58c630046443c022808301da00fe18f803f002d003e15b80eb0406005c0b6800e80670004019404798c60a44627404195ca1bac39883210652467201fc06b035204fc59781e517e900ee68580f08067188478081b6806345cc0b0400f897a003a014c23d0159009605388ea8017094c005401f856e3e1a00dc04f05b9003e1c98bf6801300040ef83470002006c0ef867f001e0e14004837b009e00945b088c31d0a3b9c25d80271aa2081c00f40258036077c33f802513c200a42d1800103be3ca400d800f070a00241bd80290ac62f2c126402983be0d3c00d8fa11325006e0078025003627841f982fe8037000400781df070a0094027837b16c212ec461801b00d2007e7948238803700040ef800f070a0dec79481ad1621003e0ec800101a900260ef80090cce0b4c0438679001e02842ef85bf06d61152007c0010012077c33382d3001e021c33c8fff04060dec1c2801f0706043c02e801b1b8e191c2cd8d3d010607fc0ce401f83be002433382d307ce066a00dc3311b4205045f0400f89ae04141f382d0801300041a681df009e009400f801b053a00a4115838500120a5c02a8833029e397400b89c1027e2c8400783bd007d00a6014800103be0dec79480b88053077c1598001003e006c01281df06f6005c30481ad174a021409f8b72803f0004012834d03be0dec027835f00760dfc083836f02fa07241998c1b035a040200dc02500362784027804080370004027841903be0dec0a881291b6d00661a380018062005c0008025009e0064035803c803300640008025009e13a4277824f0036007c6fb808d165e0fbc5378e7f235204aa00fc001004a013c04080528037000400c8227049e03dc0188025009e0b0400d816d010205ac77f8f9901060ccc6c081008037000400c8227049e00940278df7025e3e641608001009e00c40b6802501e62fd200cc2ff00030064018800100520b044ab801b003200c400b82c105b628144f583450a1621044e5801f13be) (q (ReplayFast.packedGroup 3 0x1aac10083c50d45001e0d98003000212f42b187ad1abe015c0028007003602d44b28b2e800f001400084bd0ac6357c02b80070026002c355801903da04b406e400380161aac0018203231a002403a40038276000c007800d036a0044013400f8016001401186ab06ee185c00f81b3001a06d41018065005a033c33f85730c82491c2d982ba8007080c0028bf5002a003c0014015801a06d4008801d004d004600586ab001a06cc2d081b50cfd003e0798000801b001423d80670015001600586ab04560082000c01700161aac0f38009002e03ac000800f00161aac0ac8083001a001411980ad002a1a92006c0bd018e) (ReplayFast.packedGroup 1 0xb0d560084001800500120004005821309ee0ba404180ad03e6001c8b98082800f216437440038006001c00084bd0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29494 : (runProg 6 (evenMask 217) (s29494,get4 s29494 0) p29494).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h44 h56 h62 h72 h80 h84 h87 h92 h103 h108 h120 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R (R (R (R Z6321 u16 16) u44 44) u80 80) u108 108)
  have u77 := (R (R (R (R Z6322 u16 16) u44 44) u80 80) u108 108)
  have u125 := (R (R (R (R Z6324 u16 16) u44 44) u80 80) u108 108)
  have u28 := (R (R (R (R (R Z7437 u16 16) u44 44) u80 80) u92 92) u108 108)
  have good : Claims4 f s29494 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4154,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z996,Z5302,Z996,Z996⟩,⟨(R u45 (R u39 Z1873 39) 45),Z7375,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z2779⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z4475,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1212,Z5587,Z1212,Z1212⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z7547 u44 44) u108 108),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,(R u62 Z3169 62)⟩,⟨⟨Z471,Z4924,Z471,Z471⟩,⟨(R (R u28 Z1437 28) u60 60),Z5856,(R (R u28 Z1437 28) u60 60),(R (R u28 Z1437 28) u60 60)⟩,(R u45 Z2334 45),Z3488⟩,⟨⟨Z593,Z5122,Z593,Z593⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R (R Z6939 u16 16) u44 44) u80 80) u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2522,Z3763⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4211,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 (R u87 Z1082 87) 93),(R Z5364 u84 84),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z1947,(R (R Z7415 u16 16) u80 80),Z1947,Z1947⟩,(R u113 Z2927 113)⟩,⟨⟨(R u8 Z263 8),Z4536,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1304,Z5638,Z1304,Z1304⟩,⟨(R Z2158 u44 44),(R (R Z7653 u44 44) u108 108),(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R Z3258 u125 125)⟩,⟨⟨Z501,Z4980,Z501,Z501⟩,⟨(R u29 Z1503 29),(R (R Z6772 u44 44) u108 108),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u45 Z2385 45),Z3582⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z5159,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨Z1754,Z7004,Z1754,Z1754⟩,(R u113 Z2556 113),Z3843⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4280 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1133,Z5433,Z1133,Z1133⟩,⟨Z1974,(R (R Z7448 u16 16) u80 80),Z1974,Z1974⟩,(R u124 Z2987 124)⟩,⟨⟨(R u39 (R u8 Z304 8) 39),Z4603,(R u39 (R u8 Z304 8) 39),(R u39 (R u8 Z304 8) 39)⟩,⟨(R Z1355 u92 92),(R (R Z5694 u56 56) u120 120),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2205,(R (R Z7797 u44 44) u108 108),Z2205,Z2205⟩,Z3321⟩,⟨⟨Z522,Z5042,Z522,Z522⟩,⟨(R u29 Z1554 29),Z6810,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R Z2456 u44 44),Z3652⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5204 u56 56) u84 84) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1814 u103 103),(R (R Z7078 u16 16) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u113 Z2605 113),Z3879⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4354 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u87 Z1181 87),Z5464,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2030,(R (R (R (R Z7472 u16 16) u44 44) u80 80) u108 108),Z2030,Z2030⟩,(R u124 Z3032 124)⟩,⟨⟨(R u8 Z372 8),(R (R Z4679 u56 56) u120 120),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R Z1407 u92 92),(R (R Z5770 u56 56) u120 120),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u45 Z2302 45),Z3399⟩,⟨⟨Z555,(R Z5077 u84 84),Z555,Z555⟩,⟨Z1606,(R (R Z6866 u44 44) u108 108),Z1606,Z1606⟩,(R u49 Z2505 49),Z3718⟩,⟨⟨(R Z931 u84 84),Z5257,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1845,(R (R Z7197 u16 16) u80 80),Z1845,Z1845⟩,Z2681,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4172,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u28 Z1000 28),(R Z5318 u84 84),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R u109 Z1906 109),(R (R Z7398 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R (R Z2784 u120 120) u126 126)⟩,⟨⟨(R u65 Z226 65),Z4496,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1223 u23 23) u56 56),Z5597,(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u45 Z2095 45),Z7570,(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R u62 (R Z3182 u61 61) 62)⟩,⟨⟨Z483,(R (R Z4933 u56 56) u120 120),Z483,Z483⟩,⟨(R u29 Z1477 29),Z6714,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u45 Z2338 45),Z3495⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z5129,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨Z1723,Z6947,Z1723,Z1723⟩,(R u49 Z2526 49),Z3769⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4227,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1099,(R Z5372 u84 84),Z1099,Z1099⟩,⟨Z1954,(R (R Z7422 u16 16) u80 80),Z1954,Z1954⟩,(R u113 Z2939 113)⟩,⟨⟨Z283,(R (R Z4540 u56 56) u120 120),Z283,Z283⟩,⟨Z1317,(R (R Z5649 u56 56) u120 120),Z1317,Z1317⟩,⟨Z2172,(R (R Z7671 u44 44) u108 108),Z2172,Z2172⟩,(R Z3263 u125 125)⟩,⟨⟨Z505,Z4991,Z505,Z505⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z6783 u16 16) u80 80),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u45 Z2395 45),Z3594⟩,⟨⟨Z724,(R (R Z5174 u56 56) u120 120),Z724,Z724⟩,⟨Z1760,Z7022,Z1760,Z1760⟩,Z2575,Z3854⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4298 u56 56) u84 84) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1137,(R (R Z5439 u56 56) u120 120),Z1137,Z1137⟩,⟨(R u39 Z1983 39),(R (R Z7456 u16 16) u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z2999⟩,⟨⟨(R u87 Z340 87),Z4619,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1360,(R (R Z5713 u56 56) u120 120),Z1360,Z1360⟩,⟨(R Z2212 u44 44),(R (R Z7802 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3327⟩,⟨⟨Z539,(R Z5057 u84 84),Z539,Z539⟩,⟨(R u29 Z1566 29),Z6817,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R (R Z2460 u16 16) u44 44),Z3672⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5217,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1819,Z7110,Z1819,Z1819⟩,(R u113 Z2615 113),Z3883⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4427,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u87 Z1186 87),Z5475,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u39 Z2035 39),(R (R Z7480 u16 16) u80 80),(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z3038⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z4694 u56 56) u120 120),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R Z1411 u92 92),(R (R Z5798 u56 56) u120 120),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u109 Z2313 109),Z3451⟩,⟨⟨Z559,(R Z5087 u84 84),Z559,Z559⟩,⟨Z1647,Z6889,Z1647,Z1647⟩,(R u113 Z2509 113),Z3733⟩,⟨⟨(R Z958 u23 23),Z5263,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1851,(R (R Z7258 u44 44) u108 108),Z1851,Z1851⟩,(R u49 Z2694 49),(R (R Z4105 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4187,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1005,(R Z5341 u84 84),Z1005,Z1005⟩,⟨Z1930,(R (R Z7403 u16 16) u80 80),Z1930,Z1930⟩,(R u39 Z2801 39)⟩,⟨⟨Z247,Z4511,Z247,Z247⟩,⟨(R u29 Z1255 29),Z5607,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2121 109),Z7606,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z3232 u61 61)⟩,⟨⟨Z491,(R Z4941 u84 84),Z491,Z491⟩,⟨(R u93 Z1486 93),(R (R Z6724 u44 44) u108 108),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2359 109),Z3506⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z5139,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨Z1735,Z6957,Z1735,Z1735⟩,(R u49 Z2532 49),Z3793⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4238 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1108,(R (R (R Z5399 u56 56) u84 84) u120 120),Z1108,Z1108⟩,⟨Z1964,(R (R Z7428 u16 16) u80 80),Z1964,Z1964⟩,(R u62 Z2953 62)⟩,⟨⟨Z293,(R (R Z4575 u56 56) u120 120),Z293,Z293⟩,⟨Z1327,(R (R Z5659 u56 56) u120 120),Z1327,Z1327⟩,⟨(R Z2183 u108 108),(R (R Z7748 u44 44) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3274⟩,⟨⟨Z509,Z5003,Z509,Z509⟩,⟨(R u93 Z1527 93),(R (R Z6787 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u109 Z2409 109),Z3615⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5182,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1765,Z7066,Z1765,Z1765⟩,(R u49 Z2586 49),Z3866⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4318,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1144,(R (R Z5450 u56 56) u120 120),Z1144,Z1144⟩,⟨(R u39 Z1990 39),(R (R Z7462 u16 16) u80 80),(R u39 Z1990 39),(R u39 Z1990 39)⟩,Z3018⟩,⟨⟨(R u8 Z356 8),Z4656,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u28 Z1368 28),Z5724,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R Z2236 u108 108),(R (R Z7831 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3335⟩,⟨⟨Z544,Z5064,Z544,Z544⟩,⟨(R u93 Z1582 93),(R (R Z6841 u44 44) u108 108),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R Z2482 u108 108),Z3680⟩,⟨⟨Z894,(R (R Z5243 u56 56) u120 120),Z894,Z894⟩,⟨Z1825,(R (R Z7145 u44 44) u108 108),Z1825,Z1825⟩,(R (R Z2650 u56 56) u60 60),Z4050⟩⟩,⟨⟨⟨Z165,Z4442,Z165,Z165⟩,⟨(R u87 Z1194 87),Z5489,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u8 Z2043 8),Z7489,(R u8 Z2043 8),(R u8 Z2043 8)⟩,(R u124 Z3080 124)⟩,⟨⟨(R u65 Z440 65),Z4707,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u28 Z1416 28),(R (R Z5807 u56 56) u120 120),(R u28 Z1416 28),(R u28 Z1416 28)⟩,(R u109 Z2319 109),Z3456⟩,⟨⟨Z563,Z5092,Z563,Z563⟩,⟨(R Z1656 u80 80),Z6911,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u113 Z2513 113),Z3739⟩,⟨⟨(R u87 Z980 87),Z5276,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1860,(R (R Z7297 u16 16) u80 80),Z1860,Z1860⟩,(R Z2731 u125 125),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4203,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1065 u23 23),(R Z5354 u84 84),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1940,(R (R Z7407 u16 16) u80 80),Z1940,Z1940⟩,(R u87 Z2831 87)⟩,⟨⟨(R u8 Z259 8),Z4525,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨(R u93 Z1287 93),Z5624,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2145,(R (R Z7617 u44 44) u108 108),Z2145,Z2145⟩,Z3242⟩,⟨⟨Z497,Z4959,Z497,Z497⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z6740,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R Z2381 u126 126),Z3531⟩,⟨⟨(R Z696 u13 13),(R (R Z5144 u56 56) u120 120),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨Z1750,(R (R Z6975 u44 44) u108 108),Z1750,Z1750⟩,(R u113 Z2552 113),Z3813⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4251,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1118,(R Z5411 u84 84),Z1118,Z1118⟩,⟨Z1969,(R (R Z7444 u16 16) u80 80),Z1969,Z1969⟩,(R Z2970 u60 60)⟩,⟨⟨(R Z297 u72 72),Z4595,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1350,(R (R Z5676 u56 56) u120 120),Z1350,Z1350⟩,⟨Z2187,(R (R Z7769 u44 44) u108 108),Z2187,Z2187⟩,Z3300⟩,⟨⟨Z513,(R (R Z5017 u56 56) u120 120),Z513,Z513⟩,⟨(R u93 Z1532 93),Z6794,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u109 Z2421 109),Z3620⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z5193 u84 84),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1799,(R (R Z7073 u16 16) u80 80),Z1799,Z1799⟩,(R u49 Z2591 49),Z3875⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4342,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1175 87),Z5458,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u39 Z1999 39),(R (R (R (R Z7468 u16 16) u44 44) u80 80) u108 108),(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R u124 Z3028 124)⟩,⟨⟨(R u8 Z363 8),Z4671,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1400,(R (R Z5739 u56 56) u120 120),Z1400,Z1400⟩,(R Z2240 u108 108),Z3363⟩,⟨⟨Z548,Z5072,Z548,Z548⟩,⟨(R u93 Z1592 93),Z6858,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R (R Z2486 u80 80) u108 108),Z3708⟩,⟨⟨Z926,Z5251,Z926,Z926⟩,⟨Z1834,(R (R Z7190 u16 16) u80 80),Z1834,Z1834⟩,(R (R Z2654 u56 56) u60 60),Z4062⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4452,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u87 Z1198 87),(R (R Z5495 u56 56) u120 120),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R (R Z2077 u103 103) u120 120),Z7506,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩,⟨⟨(R u65 Z452 65),(R (R Z4720 u56 56) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u28 Z1424 28),(R (R Z5843 u56 56) u120 120),(R u28 Z1424 28),(R u28 Z1424 28)⟩,(R u45 Z2330 45),Z3463⟩,⟨⟨(R u28 Z568 28),(R (R Z5098 u56 56) u120 120),(R u28 Z568 28),(R u28 Z568 28)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6934 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2517 113),Z3759⟩,⟨⟨Z992,(R (R Z5294 u56 56) u120 120),Z992,Z992⟩,⟨(R Z1868 u108 108),(R (R Z7336 u44 44) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u62 Z2752 62),(R Z4128 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4155,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u28 Z997 28),(R (R Z5303 u56 56) u120 120),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z7376,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨(R u1 Z195 1),Z4487,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u8 Z1213 8),Z5591,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2083,(R (R Z7549 u44 44) u108 108),Z2083,Z2083⟩,(R u62 Z3173 62)⟩,⟨⟨Z472,Z4928,Z472,Z472⟩,⟨(R u29 Z1468 29),(R (R Z5859 u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u62 (R u45 Z2335 45) 62),Z3489⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z5123 u56 56) u120 120),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6940 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2523 49),Z3764⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4215,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 (R u87 Z1083 87) 93),(R Z5366 u84 84),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z1948,(R (R (R (R Z7416 u16 16) u44 44) u80 80) u108 108),Z1948,Z1948⟩,(R u113 Z2928 113)⟩,⟨⟨Z267,(R (R Z4537 u56 56) u120 120),Z267,Z267⟩,⟨Z1307,(R (R Z5639 u56 56) u120 120),Z1307,Z1307⟩,⟨(R Z2159 u44 44),(R (R Z7660 u44 44) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R Z3259 u125 125)⟩,⟨⟨Z502,Z4985,Z502,Z502⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z6779 u16 16) u80 80),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u45 Z2386 45),Z3585⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R (R Z5161 u56 56) u120 120),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨Z1755,(R (R Z7009 u44 44) u108 108),Z1755,Z1755⟩,(R u113 Z2557 113),Z3847⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4288 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1134,Z5436,Z1134,Z1134⟩,⟨Z1975,(R (R Z7453 u16 16) u80 80),Z1975,Z1975⟩,(R u124 Z2988 124)⟩,⟨⟨(R u8 Z305 8),(R (R Z4606 u56 56) u120 120),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R Z1356 u92 92),Z5697,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2209,(R (R Z7798 u44 44) u108 108),Z2209,Z2209⟩,Z3323⟩,⟨⟨Z524,(R (R Z5043 u56 56) u120 120),Z524,Z524⟩,⟨(R u29 Z1556 29),(R (R Z6811 u44 44) u108 108),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R (R Z2457 u16 16) u44 44),Z3654⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5211,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1815,(R (R Z7081 u16 16) u80 80),Z1815,Z1815⟩,(R u113 Z2612 113),Z3880⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4355 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1182 87),(R (R Z5469 u56 56) u120 120),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u39 Z2031 39),(R (R (R (R Z7473 u16 16) u44 44) u80 80) u108 108),(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R u124 Z3033 124)⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R (R Z4680 u56 56) u120 120),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R Z1408 u92 92),(R (R Z5775 u56 56) u120 120),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u45 Z2303 45),Z3417⟩,⟨⟨Z556,(R Z5079 u84 84),Z556,Z556⟩,⟨(R u28 Z1624 28),(R (R Z6868 u44 44) u108 108),(R u28 Z1624 28),(R u28 Z1624 28)⟩,(R u113 Z2506 113),Z3719⟩,⟨⟨(R Z932 u84 84),Z5259,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1847,(R (R Z7199 u16 16) u80 80),Z1847,Z1847⟩,(R u49 Z2682 49),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4174 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1002,(R Z5321 u84 84),Z1002,Z1002⟩,⟨(R u109 Z1917 109),(R (R Z7399 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R Z2785 u126 126)⟩,⟨⟨(R u65 Z227 65),(R (R Z4498 u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1229 87),Z5599,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u45 Z2096 45),Z7572,(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨Z486,Z4936,Z486,Z486⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z6716 u16 16) u80 80),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u62 (R u45 Z2339 45) 62),Z3496⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z5133,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨Z1727,Z6953,Z1727,Z1727⟩,(R u49 Z2527 49),Z3771⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4234,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1102,(R (R (R Z5378 u56 56) u84 84) u120 120),Z1102,Z1102⟩,⟨Z1957,(R (R Z7424 u16 16) u80 80),Z1957,Z1957⟩,(R Z2942 u125 125)⟩,⟨⟨Z290,Z4551,Z290,Z290⟩,⟨(R u28 Z1321 28),Z5654,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2179,(R (R Z7672 u44 44) u108 108),Z2179,Z2179⟩,Z3264⟩,⟨⟨Z506,Z4997,Z506,Z506⟩,⟨(R u29 Z1508 29),(R (R Z6784 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u45 (R u39 Z2396 39) 45),Z3595⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5177,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1761,(R (R Z7053 u16 16) u80 80),Z1761,Z1761⟩,(R u49 Z2577 49),Z3855⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z4299 u56 56) u84 84) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1140,Z5442,Z1140,Z1140⟩,⟨(R u39 Z1984 39),(R (R Z7457 u16 16) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z3011⟩,⟨⟨(R u87 Z343 87),Z4620,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u28 Z1363 28),Z5718,(R u28 Z1363 28),(R u28 Z1363 28)⟩,⟨Z2215,Z7817,Z2215,Z2215⟩,Z3328⟩,⟨⟨Z541,Z5058,Z541,Z541⟩,⟨(R u29 Z1569 29),Z6821,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R (R Z2461 u16 16) u44 44),Z3674⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5218 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1821,(R (R Z7111 u44 44) u108 108),Z1821,Z1821⟩,(R u113 Z2616 113),Z3884⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4431,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u87 Z1190 87),(R (R Z5477 u56 56) u120 120),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u39 (R u8 Z2037 8) 39),(R (R Z7482 u16 16) u80 80),(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,Z3044⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R (R Z4695 u56 56) u120 120),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1412,Z5801,Z1412,Z1412⟩,(R u109 Z2314 109),Z3452⟩,⟨⟨Z560,Z5089,Z560,Z560⟩,⟨(R (R Z1653 u80 80) u92 92),Z6893,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,(R u113 Z2510 113),Z3735⟩,⟨⟨(R Z959 u23 23),(R (R Z5264 u56 56) u120 120),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1854,(R (R Z7275 u44 44) u108 108),Z1854,Z1854⟩,(R u113 Z2708 113),(R (R Z4106 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4188,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u28 Z1006 28),(R Z5343 u84 84),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1934,(R (R (R (R Z7404 u16 16) u44 44) u80 80) u108 108),Z1934,Z1934⟩,(R u39 Z2804 39)⟩,⟨⟨(R u8 Z249 8),Z4512,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u29 Z1266 29),(R (R Z5613 u56 56) u120 120),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2122 109),(R (R Z7612 u44 44) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3234 u61 61)⟩,⟨⟨Z492,(R (R (R Z4948 u56 56) u84 84) u120 120),Z492,Z492⟩,⟨(R u93 Z1489 93),Z6726,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2360 109),Z3521⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z5141,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨Z1736,Z6963,Z1736,Z1736⟩,(R u113 Z2549 113),Z3794⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4239 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1111,(R Z5402 u84 84),Z1111,Z1111⟩,⟨Z1966,(R (R Z7429 u16 16) u80 80),Z1966,Z1966⟩,(R u62 Z2963 62)⟩,⟨⟨(R Z294 u72 72),(R (R Z4576 u56 56) u120 120),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1332,Z5662,Z1332,Z1332⟩,⟨(R Z2184 u108 108),(R (R Z7749 u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u62 Z3280 62)⟩,⟨⟨Z510,Z5005,Z510,Z510⟩,⟨(R u93 Z1528 93),(R (R Z6788 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u109 Z2411 109),Z3617⟩,⟨⟨(R Z750 u13 13),(R (R Z5183 u56 56) u120 120),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u39 Z1770 39),(R (R Z7068 u16 16) u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u49 Z2587 49),Z3868⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4326,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1145,Z5453,Z1145,Z1145⟩,⟨(R u39 Z1993 39),(R (R Z7463 u16 16) u80 80),(R u39 Z1993 39),(R u39 Z1993 39)⟩,(R Z3020 u60 60)⟩,⟨⟨(R u8 Z357 8),(R (R Z4658 u56 56) u120 120),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u28 Z1369 28),(R (R Z5734 u56 56) u120 120),(R u28 Z1369 28),(R u28 Z1369 28)⟩,(R Z2237 u108 108),Z3337⟩,⟨⟨Z545,Z5067,Z545,Z545⟩,⟨(R u93 Z1583 93),(R (R Z6849 u44 44) u108 108),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R (R Z2483 u80 80) u108 108),Z3682⟩,⟨⟨Z906,Z5246,Z906,Z906⟩,⟨Z1828,(R (R Z7152 u44 44) u108 108),Z1828,Z1828⟩,(R Z2651 u56 56),Z4051⟩⟩,⟨⟨⟨Z176,Z4447,Z176,Z176⟩,⟨(R u87 Z1195 87),(R (R Z5490 u56 56) u120 120),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u8 Z2045 8),(R (R Z7494 u44 44) u108 108),(R u8 Z2045 8),(R u8 Z2045 8)⟩,(R u124 Z3083 124)⟩,⟨⟨(R u65 Z441 65),(R (R Z4717 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u28 Z1418 28),(R (R Z5813 u56 56) u120 120),(R u28 Z1418 28),(R u28 Z1418 28)⟩,(R u109 Z2322 109),Z3458⟩,⟨⟨Z564,Z5093,Z564,Z564⟩,⟨(R (R Z1657 u80 80) u92 92),(R (R Z6925 u44 44) u108 108),(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,(R u113 Z2514 113),Z3741⟩,⟨⟨(R Z986 u84 84),Z5278,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1863,(R (R Z7299 u16 16) u80 80),Z1863,Z1863⟩,Z2734,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4206,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 (R u87 Z1070 87) 93),(R Z5358 u84 84),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z1943,(R (R Z7408 u16 16) u80 80),Z1943,Z1943⟩,(R (R Z2834 u103 103) u120 120)⟩,⟨⟨(R u8 Z260 8),Z4527,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u93 Z1292 93),Z5632,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2146,Z7618,Z2146,Z2146⟩,Z3245⟩,⟨⟨Z498,(R (R Z4962 u56 56) u120 120),Z498,Z498⟩,⟨Z1500,(R (R Z6741 u44 44) u108 108),Z1500,Z1500⟩,Z2382,Z3533⟩,⟨⟨Z714,Z5147,Z714,Z714⟩,⟨Z1751,(R (R Z6994 u44 44) u108 108),Z1751,Z1751⟩,(R u113 Z2553 113),Z3821⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4254 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1119,(R (R (R Z5414 u56 56) u84 84) u120 120),Z1119,Z1119⟩,⟨Z1971,(R (R Z7445 u16 16) u80 80),Z1971,Z1971⟩,(R u124 Z2975 124)⟩,⟨⟨(R Z299 u72 72),Z4596,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1352,Z5679,Z1352,Z1352⟩,⟨(R Z2188 u108 108),(R (R Z7776 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u124 Z3309 124)⟩,⟨⟨Z517,(R (R Z5025 u56 56) u120 120),Z517,Z517⟩,⟨(R u93 Z1534 93),(R (R Z6799 u44 44) u108 108),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u109 Z2424 109),Z3632⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R Z5195 u84 84),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1800,(R (R Z7074 u16 16) u80 80),Z1800,Z1800⟩,(R u113 Z2602 113),Z3876⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4347,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1177 87),Z5459,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u39 Z2001 39),(R (R (R (R Z7469 u16 16) u44 44) u80 80) u108 108),(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u124 Z3029 124)⟩,⟨⟨(R u8 Z365 8),Z4673,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1402,(R (R Z5743 u56 56) u120 120),Z1402,Z1402⟩,(R u45 Z2297 45),Z3392⟩,⟨⟨Z550,(R Z5073 u84 84),Z550,Z550⟩,⟨(R u93 (R u87 Z1593 87) 93),(R (R Z6863 u44 44) u108 108),(R u93 (R u87 Z1593 87) 93),(R u93 (R u87 Z1593 87) 93)⟩,(R (R Z2487 u80 80) u108 108),Z3710⟩,⟨⟨Z927,Z5252,Z927,Z927⟩,⟨Z1837,(R (R Z7192 u16 16) u80 80),Z1837,Z1837⟩,(R u124 Z2662 124),Z4069⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4453 u56 56) u120 120),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u87 Z1199 87),Z5498,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z7507,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩,⟨⟨(R Z455 u77 77),Z4906,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u28 Z1425 28),Z5846,(R u28 Z1425 28),(R u28 Z1425 28)⟩,(R u45 Z2331 45),Z3464⟩,⟨⟨(R u28 Z573 28),Z5101,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6936 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2518 113),Z3760⟩,⟨⟨Z993,Z5297,Z993,Z993⟩,⟨(R Z1869 u108 108),(R (R Z7355 u44 44) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u62 Z2754 62),Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4162,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u28 Z998 28),(R (R Z5309 u56 56) u120 120),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z7377 u44 44) u108 108),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨(R Z218 u13 13),Z4488,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨(R u8 Z1215 8),Z5593,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u45 Z2084 45),(R (R Z7551 u44 44) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u62 (R Z3180 u61 61) 62)⟩,⟨⟨Z475,Z4930,Z475,Z475⟩,⟨(R u29 Z1470 29),(R (R Z5865 u56 56) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u45 Z2336 45),Z3491⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5126,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6941 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2524 49),Z3765⟩⟩,⟨⟨⟨Z35,Z4219,Z35,Z35⟩,⟨(R u93 Z1088 93),(R Z5368 u84 84),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1950,(R (R Z7417 u16 16) u80 80),Z1950,Z1950⟩,(R u113 Z2933 113)⟩,⟨⟨Z281,(R (R Z4538 u56 56) u120 120),Z281,Z281⟩,⟨(R u28 Z1309 28),(R (R Z5643 u56 56) u120 120),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z2170,Z7661,Z2170,Z2170⟩,(R Z3260 u125 125)⟩,⟨⟨Z503,(R (R Z4987 u56 56) u120 120),Z503,Z503⟩,⟨(R u29 Z1505 29),(R (R Z6780 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u45 (R u39 Z2393 39) 45),Z3589⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z5164,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨Z1756,(R (R Z7017 u44 44) u108 108),Z1756,Z1756⟩,(R u113 Z2558 113),Z3848⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4292 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1135,Z5437,Z1135,Z1135⟩,⟨Z1976,(R (R (R (R Z7454 u16 16) u44 44) u80 80) u108 108),Z1976,Z1976⟩,Z2992⟩,⟨⟨(R u39 (R u8 Z307 8) 39),(R (R Z4607 u56 56) u120 120),(R u39 (R u8 Z307 8) 39),(R u39 (R u8 Z307 8) 39)⟩,⟨(R Z1357 u92 92),(R (R Z5698 u56 56) u120 120),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2210 u44 44),(R (R Z7800 u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3325⟩,⟨⟨Z531,(R (R Z5047 u56 56) u120 120),Z531,Z531⟩,⟨(R u29 Z1557 29),Z6812,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R (R Z2458 u16 16) u44 44),Z3656⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5213,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1817 u103 103),Z7099,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2613 113),Z3881⟩⟩,⟨⟨⟨Z141,(R (R Z4356 u56 56) u120 120),Z141,Z141⟩,⟨(R u87 Z1183 87),Z5472,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u39 Z2032 39),(R (R Z7474 u16 16) u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u124 Z3034 124)⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4691,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R Z1409 u92 92),(R (R Z5779 u56 56) u120 120),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u45 Z2306 45),Z3430⟩,⟨⟨Z557,(R Z5082 u84 84),Z557,Z557⟩,⟨(R Z1630 u16 16),Z6873,(R Z1630 u16 16),(R Z1630 u16 16)⟩,(R u113 Z2507 113),Z3721⟩,⟨⟨(R Z933 u84 84),Z5261,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1848,(R (R Z7201 u16 16) u80 80),Z1848,Z1848⟩,(R u49 Z2687 49),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4175 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 Z1003 28),(R (R (R Z5323 u56 56) u84 84) u120 120),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R Z1920 u103 103),(R (R Z7401 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨(R u65 Z233 65),(R (R Z4499 u56 56) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z5603,(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨(R u109 Z2110 109),(R (R Z7590 u44 44) u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3211⟩,⟨⟨Z488,(R Z4939 u84 84),Z488,Z488⟩,⟨(R u93 Z1484 93),Z6719,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 Z2356 109),Z3498⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R (R Z5134 u56 56) u120 120),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨Z1729,Z6954,Z1729,Z1729⟩,(R u49 Z2530 49),Z3773⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4235,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1105,(R (R (R Z5386 u56 56) u84 84) u120 120),Z1105,Z1105⟩,⟨Z1962,(R (R Z7426 u16 16) u80 80),Z1962,Z1962⟩,Z2946⟩,⟨⟨Z291,(R (R Z4573 u56 56) u120 120),Z291,Z291⟩,⟨(R u28 Z1322 28),Z5656,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2180,(R (R Z7734 u44 44) u108 108),Z2180,Z2180⟩,(R u62 Z3267 62)⟩,⟨⟨Z507,(R (R Z4998 u56 56) u120 120),Z507,Z507⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z6785 u16 16) u80 80),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u45 (R u39 Z2397 39) 45),Z3613⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5178,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1762,Z7055,Z1762,Z1762⟩,(R u49 Z2578 49),Z3857⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z4300 u56 56) u84 84) u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1142,Z5445,Z1142,Z1142⟩,⟨(R u39 Z1987 39),(R (R Z7460 u16 16) u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z3012⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4651,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u28 Z1365 28),Z5720,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨Z2231,(R (R Z7824 u44 44) u108 108),Z2231,Z2231⟩,Z3331⟩,⟨⟨Z542,Z5060,Z542,Z542⟩,⟨(R u93 Z1580 93),(R (R Z6822 u44 44) u108 108),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2469,Z3675⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5236,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1822,(R (R Z7130 u44 44) u108 108),Z1822,Z1822⟩,(R u113 Z2617 113),Z3885⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4434,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u87 Z1192 87),Z5480,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u39 (R u8 Z2039 8) 39),(R (R Z7485 u16 16) u80 80),(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,Z3051⟩,⟨⟨(R u1 Z408 1),(R (R Z4696 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u28 Z1414 28),Z5802,(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R u109 Z2315 109),Z3454⟩,⟨⟨Z561,Z5090,Z561,Z561⟩,⟨(R Z1654 u92 92),(R (R Z6902 u16 16) u80 80),(R Z1654 u92 92),(R Z1654 u92 92)⟩,(R u113 Z2511 113),Z3737⟩,⟨⟨Z960,Z5267,Z960,Z960⟩,⟨Z1856,(R (R Z7277 u44 44) u108 108),Z1856,Z1856⟩,(R u113 Z2713 113),(R (R Z4107 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4192 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u28 Z1007 28),(R (R (R Z5348 u56 56) u84 84) u120 120),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1936,(R (R Z7405 u16 16) u80 80),Z1936,Z1936⟩,(R (R Z2809 u23 23) u56 56)⟩,⟨⟨(R u8 Z251 8),Z4518,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u93 Z1281 93),Z5618,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2133,(R (R Z7613 u44 44) u108 108),Z2133,Z2133⟩,(R Z3235 u61 61)⟩,⟨⟨Z495,Z4953,Z495,Z495⟩,⟨(R u93 Z1490 93),(R (R Z6733 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 Z2362 109),Z3524⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z5142,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨Z1737,Z6966,Z1737,Z1737⟩,(R u113 Z2550 113),Z3800⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4240 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1114,(R (R (R Z5404 u56 56) u84 84) u120 120),Z1114,Z1114⟩,⟨Z1967,(R (R Z7431 u16 16) u80 80),Z1967,Z1967⟩,(R u62 Z2964 62)⟩,⟨⟨(R Z295 u72 72),Z4587,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1341,(R (R Z5668 u56 56) u120 120),Z1341,Z1341⟩,⟨(R Z2185 u108 108),(R (R Z7751 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u124 Z3296 124)⟩,⟨⟨Z511,Z5007,Z511,Z511⟩,⟨(R u93 Z1529 93),(R (R Z6792 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u109 Z2412 109),Z3618⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z5186,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u39 Z1782 39),(R (R Z7069 u16 16) u80 80),(R u39 Z1782 39),(R u39 Z1782 39)⟩,(R u49 Z2589 49),Z3873⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4331,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1146,Z5455,Z1146,Z1146⟩,⟨(R u39 Z1996 39),(R (R Z7465 u16 16) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R Z3023 u60 60)⟩,⟨⟨(R u8 Z359 8),(R (R Z4659 u56 56) u120 120),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u28 Z1370 28),Z5737,(R u28 Z1370 28),(R u28 Z1370 28)⟩,(R Z2238 u108 108),Z3339⟩,⟨⟨Z546,Z5068,Z546,Z546⟩,⟨(R u93 (R u87 Z1590 87) 93),(R (R Z6856 u44 44) u108 108),(R u93 (R u87 Z1590 87) 93),(R u93 (R u87 Z1590 87) 93)⟩,(R (R Z2484 u80 80) u108 108),Z3684⟩,⟨⟨Z907,Z5247,Z907,Z907⟩,⟨Z1830,(R (R Z7156 u44 44) u108 108),Z1830,Z1830⟩,(R Z2652 u60 60),Z4055⟩⟩,⟨⟨⟨Z182,Z4450,Z182,Z182⟩,⟨(R u87 Z1196 87),Z5493,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u8 Z2048 8),Z7496,(R u8 Z2048 8),(R u8 Z2048 8)⟩,(R u124 Z3089 124)⟩,⟨⟨(R u65 Z446 65),(R (R Z4718 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u28 Z1419 28),Z5838,(R u28 Z1419 28),(R u28 Z1419 28)⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3460⟩,⟨⟨Z565,Z5095,Z565,Z565⟩,⟨(R (R Z1658 u80 80) u92 92),(R (R Z6932 u16 16) u80 80),(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,(R u113 Z2515 113),Z3756⟩,⟨⟨Z990,Z5280,Z990,Z990⟩,⟨(R Z1865 u108 108),(R (R (R (R Z7300 u16 16) u44 44) u80 80) u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u62 Z2742 62),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4207,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1076 93),(R (R (R Z5359 u56 56) u84 84) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1945,(R (R Z7410 u16 16) u80 80),Z1945,Z1945⟩,(R u49 Z2895 49)⟩,⟨⟨(R u8 Z261 8),Z4534,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u93 Z1293 93),(R (R Z5634 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2156,Z7622,Z2156,Z2156⟩,Z3254⟩,⟨⟨Z499,Z4965,Z499,Z499⟩,⟨(R u29 Z1501 29),(R (R Z6757 u44 44) u108 108),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u45 Z2383 45),Z3546⟩,⟨⟨Z715,Z5148,Z715,Z715⟩,⟨Z1752,Z6996,Z1752,Z1752⟩,(R u113 Z2554 113),Z3823⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4264 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1121,Z5431,Z1121,Z1121⟩,⟨Z1972,(R (R (R (R Z7446 u16 16) u44 44) u80 80) u108 108),Z1972,Z1972⟩,(R u124 Z2976 124)⟩,⟨⟨Z300,Z4599,Z300,Z300⟩,⟨Z1353,(R (R Z5689 u56 56) u120 120),Z1353,Z1353⟩,⟨Z2189,(R (R Z7779 u44 44) u108 108),Z2189,Z2189⟩,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨Z518,(R (R Z5038 u56 56) u120 120),Z518,Z518⟩,⟨(R Z1552 u126 126),Z6801,(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R Z2433 u103 103),Z3639⟩,⟨⟨(R Z776 u77 77),(R Z5196 u84 84),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R Z1812 u103 103),(R (R (R (R Z7075 u16 16) u44 44) u80 80) u108 108),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u113 Z2603 113),Z3877⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4351,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1179 87),(R (R Z5460 u56 56) u120 120),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u39 Z2002 39),(R (R (R (R Z7470 u16 16) u44 44) u80 80) u108 108),(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R u124 Z3030 124)⟩,⟨⟨(R u8 Z366 8),(R (R Z4677 u56 56) u120 120),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1403,(R (R Z5749 u56 56) u120 120),Z1403,Z1403⟩,(R u45 Z2298 45),Z3393⟩,⟨⟨Z551,(R Z5075 u84 84),Z551,Z551⟩,⟨(R u93 (R u87 Z1594 87) 93),(R (R Z6864 u44 44) u108 108),(R u93 (R u87 Z1594 87) 93),(R u93 (R u87 Z1594 87) 93)⟩,(R u49 Z2490 49),Z3715⟩,⟨⟨Z929,Z5253,Z929,Z929⟩,⟨(R Z1840 u44 44),(R (R Z7194 u16 16) u80 80),(R Z1840 u44 44),(R Z1840 u44 44)⟩,(R u124 Z2668 124),Z4070⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z4454 u56 56) u120 120),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u87 Z1200 87),(R (R Z5499 u56 56) u120 120),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z7509,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩,⟨⟨Z459,(R (R Z4917 u56 56) u120 120),Z459,Z459⟩,⟨(R u28 Z1427 28),(R (R Z5849 u56 56) u120 120),(R u28 Z1427 28),(R u28 Z1427 28)⟩,(R u62 (R u45 Z2332 45) 62),Z3465⟩,⟨⟨(R u28 Z579 28),Z5115,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6937 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2519 113),Z3761⟩,⟨⟨(R u28 Z994 28),Z5298,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R Z1870 u108 108),(R (R Z7363 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R Z2757 u56 56),Z4144⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4163,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z999,(R Z5317 u84 84),Z999,Z999⟩,⟨(R u109 Z1905 109),(R (R Z7382 u44 44) u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2783 u120 120)⟩,⟨⟨(R u65 Z221 65),Z4495,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u8 Z1218 8),(R (R Z5594 u56 56) u120 120),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u45 Z2089 45),Z7552,(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R u62 (R Z3181 u61 61) 62)⟩,⟨⟨Z478,Z4932,Z478,Z478⟩,⟨(R u29 Z1474 29),Z6713,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u62 (R u45 Z2337 45) 62),Z3493⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z5127,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨Z1712,(R (R Z6945 u16 16) u80 80),Z1712,Z1712⟩,(R u49 Z2525 49),Z3767⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4220,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1095,(R (R (R Z5369 u56 56) u84 84) u120 120),Z1095,Z1095⟩,⟨Z1951,(R (R Z7418 u16 16) u80 80),Z1951,Z1951⟩,(R u113 Z2934 113)⟩,⟨⟨Z282,(R (R Z4539 u56 56) u120 120),Z282,Z282⟩,⟨(R u28 Z1310 28),Z5646,(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨Z2171,(R (R Z7667 u44 44) u108 108),Z2171,Z2171⟩,(R Z3261 u125 125)⟩,⟨⟨Z504,Z4990,Z504,Z504⟩,⟨(R u29 Z1506 29),(R (R Z6781 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u45 Z2394 45),Z3591⟩,⟨⟨(R Z722 u77 77),Z5173,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1759,(R (R Z7021 u44 44) u108 108),Z1759,Z1759⟩,Z2574,Z3852⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4296 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1136,Z5438,Z1136,Z1136⟩,⟨(R u39 Z1978 39),(R (R Z7455 u16 16) u80 80),(R u39 Z1978 39),(R u39 Z1978 39)⟩,(R Z2997 u126 126)⟩,⟨⟨(R u39 (R u8 Z309 8) 39),(R (R Z4608 u56 56) u120 120),(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨(R Z1359 u92 92),(R (R Z5704 u56 56) u120 120),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R Z2211 u44 44),(R (R Z7801 u44 44) u108 108),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3326⟩,⟨⟨Z536,(R (R Z5053 u56 56) u120 120),Z536,Z536⟩,⟨(R u29 Z1565 29),Z6813,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R Z2459 u16 16),Z3671⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5216,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1818,Z7105,Z1818,Z1818⟩,(R u113 Z2614 113),Z3882⟩⟩,⟨⟨⟨(R u8 Z152 8),Z4424,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u87 Z1184 87),Z5474,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u39 (R u8 Z2034 8) 39),(R (R Z7478 u16 16) u80 80),(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,(R u124 Z3035 124)⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R Z4693 u56 56) u120 120),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R Z1410 u92 92),(R (R Z5785 u56 56) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3434⟩,⟨⟨Z558,(R (R (R Z5084 u56 56) u84 84) u120 120),Z558,Z558⟩,⟨Z1641,(R (R Z6886 u16 16) u80 80),Z1641,Z1641⟩,(R u113 Z2508 113),Z3722⟩,⟨⟨Z934,Z5262,Z934,Z934⟩,⟨Z1850,(R (R Z7231 u44 44) u108 108),Z1850,Z1850⟩,(R u49 Z2688 49),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4176 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z1004 28),(R Z5340 u84 84),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1924,(R (R Z7402 u16 16) u80 80),Z1924,Z1924⟩,Z2787⟩,⟨⟨(R Z244 u77 77),(R (R Z4500 u56 56) u120 120),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1254,(R (R Z5604 u56 56) u120 120),Z1254,Z1254⟩,⟨(R u109 Z2116 109),(R (R Z7598 u44 44) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3216⟩,⟨⟨Z489,(R Z4940 u84 84),Z489,Z489⟩,⟨(R u93 Z1485 93),Z6723,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2357 109),Z3505⟩,⟨⟨Z671,Z5137,Z671,Z671⟩,⟨Z1730,Z6955,Z1730,Z1730⟩,(R u49 Z2531 49),Z3774⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4237 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1107,(R Z5398 u84 84),Z1107,Z1107⟩,⟨Z1963,(R (R (R (R Z7427 u16 16) u44 44) u80 80) u108 108),Z1963,Z1963⟩,(R u62 Z2952 62)⟩,⟨⟨Z292,(R (R Z4574 u56 56) u120 120),Z292,Z292⟩,⟨(R u28 Z1323 28),Z5658,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨Z2182,(R (R Z7741 u44 44) u108 108),Z2182,Z2182⟩,(R u62 Z3268 62)⟩,⟨⟨Z508,Z5001,Z508,Z508⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R (R (R Z6786 u16 16) u44 44) u80 80) u108 108),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u45 Z2398 45),Z3614⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5179 u56 56) u120 120),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1763,(R (R Z7061 u44 44) u108 108),Z1763,Z1763⟩,(R u49 Z2579 49),Z3861⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4312 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1143,Z5447,Z1143,Z1143⟩,⟨(R u39 Z1989 39),(R (R (R (R Z7461 u16 16) u44 44) u80 80) u108 108),(R u39 Z1989 39),(R u39 Z1989 39)⟩,Z3016⟩,⟨⟨(R u8 Z354 8),Z4655,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u28 Z1366 28),(R (R Z5721 u56 56) u120 120),(R u28 Z1366 28),(R u28 Z1366 28)⟩,⟨Z2235,(R (R Z7826 u44 44) u108 108),Z2235,Z2235⟩,Z3333⟩,⟨⟨Z543,Z5062,Z543,Z543⟩,⟨(R u93 (R u87 Z1581 87) 93),Z6823,(R u93 (R u87 Z1581 87) 93),(R u93 (R u87 Z1581 87) 93)⟩,Z2475,Z3677⟩,⟨⟨Z883,Z5242,Z883,Z883⟩,⟨Z1824,(R (R Z7138 u44 44) u108 108),Z1824,Z1824⟩,Z2626,Z3886⟩⟩,⟨⟨⟨Z161,Z4441,Z161,Z161⟩,⟨(R u87 Z1193 87),Z5488,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2041,(R (R Z7488 u16 16) u80 80),Z2041,Z2041⟩,(R u124 Z3079 124)⟩,⟨⟨(R u65 Z434 65),Z4706,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u28 Z1415 28),(R (R Z5803 u56 56) u120 120),(R u28 Z1415 28),(R u28 Z1415 28)⟩,(R u109 Z2318 109),Z3455⟩,⟨⟨Z562,Z5091,Z562,Z562⟩,⟨(R (R Z1655 u80 80) u92 92),Z6907,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,(R u113 Z2512 113),Z3738⟩,⟨⟨(R u87 Z979 87),(R (R Z5273 u56 56) u120 120),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1857,(R (R Z7295 u16 16) u80 80),Z1857,Z1857⟩,(R u113 Z2719 113),(R (R Z4108 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4195,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u28 Z1009 28),(R Z5352 u84 84),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1937,(R (R Z7406 u16 16) u80 80),Z1937,Z1937⟩,(R u87 Z2828 87)⟩,⟨⟨(R u8 Z258 8),Z4519,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R u93 Z1286 93),(R (R Z5621 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2136,(R (R Z7615 u44 44) u108 108),Z2136,Z2136⟩,(R Z3237 u61 61)⟩,⟨⟨Z496,Z4956,Z496,Z496⟩,⟨(R u93 Z1493 93),Z6736,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u109 Z2364 109),Z3525⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z5143,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨Z1749,Z6974,Z1749,Z1749⟩,(R u113 Z2551 113),Z3810⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4250,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1116,(R (R (R Z5408 u56 56) u84 84) u120 120),Z1116,Z1116⟩,⟨Z1968,(R (R Z7433 u16 16) u80 80),Z1968,Z1968⟩,(R u62 Z2965 62)⟩,⟨⟨(R Z296 u72 72),Z4594,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1343,Z5673,Z1343,Z1343⟩,⟨(R Z2186 u108 108),(R (R Z7753 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u124 Z3297 124)⟩,⟨⟨Z512,(R (R Z5008 u56 56) u120 120),Z512,Z512⟩,⟨(R u93 Z1531 93),Z6793,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u109 Z2420 109),Z3619⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z5189 u56 56) u120 120),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u39 Z1783 39),(R (R Z7070 u16 16) u80 80),(R u39 Z1783 39),(R u39 Z1783 39)⟩,(R u49 Z2590 49),Z3874⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4334,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1147,Z5457,Z1147,Z1147⟩,⟨(R u39 Z1998 39),(R (R Z7467 u16 16) u80 80),(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R u124 Z3026 124)⟩,⟨⟨(R u8 Z360 8),(R (R Z4660 u56 56) u120 120),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1376,Z5738,Z1376,Z1376⟩,(R Z2239 u108 108),Z3359⟩,⟨⟨Z547,(R (R Z5069 u56 56) u120 120),Z547,Z547⟩,⟨(R u93 Z1591 93),Z6857,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R Z2485 u80 80),Z3707⟩,⟨⟨Z908,Z5249,Z908,Z908⟩,⟨Z1831,(R (R Z7181 u44 44) u108 108),Z1831,Z1831⟩,(R (R Z2653 u56 56) u60 60),(R Z4060 u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z4451,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u87 Z1197 87),Z5494,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2067,(R (R Z7505 u44 44) u108 108),Z2067,Z2067⟩,(R u124 (R Z3100 u92 92) 124)⟩,⟨⟨(R u65 Z447 65),(R (R Z4719 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u28 Z1421 28),(R (R Z5839 u56 56) u120 120),(R u28 Z1421 28),(R u28 Z1421 28)⟩,Z2329,Z3462⟩,⟨⟨Z567,Z5096,Z567,Z567⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6933 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2516 113),Z3758⟩,⟨⟨(R u28 Z991 28),(R (R Z5281 u56 56) u120 120),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R Z1866 u108 108),(R (R Z7306 u16 16) u80 80),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u62 Z2751 62),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4208,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1077 93),(R Z5362 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1946,(R (R Z7411 u16 16) u80 80),Z1946,Z1946⟩,(R u113 Z2921 113)⟩,⟨⟨(R u8 Z262 8),Z4535,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u93 Z1299 93),Z5637,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2157 u44 44),(R (R Z7645 u44 44) u108 108),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3255⟩,⟨⟨Z500,Z4979,Z500,Z500⟩,⟨(R u29 Z1502 29),(R (R Z6764 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u45 (R u39 Z2384 39) 45),Z3566⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R (R Z5153 u56 56) u120 120),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨Z1753,(R (R Z7002 u44 44) u108 108),Z1753,Z1753⟩,(R u113 Z2555 113),Z3830⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4268 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1125,Z5432,Z1125,Z1125⟩,⟨Z1973,(R (R Z7447 u16 16) u80 80),Z1973,Z1973⟩,(R u124 Z2986 124)⟩,⟨⟨(R u8 Z302 8),Z4600,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R Z1354 u92 92),Z5693,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2204,(R (R Z7781 u44 44) u108 108),Z2204,Z2204⟩,Z3318⟩,⟨⟨Z519,Z5041,Z519,Z519⟩,⟨Z1553,Z6806,Z1553,Z1553⟩,Z2435,Z3641⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5197 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1813 u103 103),(R (R Z7077 u16 16) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u113 Z2604 113),Z3878⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4352,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1180 87),Z5463,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u39 Z2003 39),(R (R (R (R Z7471 u16 16) u44 44) u80 80) u108 108),(R u39 Z2003 39),(R u39 Z2003 39)⟩,(R u124 Z3031 124)⟩,⟨⟨(R u8 Z369 8),(R (R Z4678 u56 56) u120 120),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1406,(R (R Z5757 u56 56) u120 120),Z1406,Z1406⟩,(R u45 Z2299 45),Z3395⟩,⟨⟨Z554,(R Z5076 u84 84),Z554,Z554⟩,⟨(R u93 Z1595 93),(R (R Z6865 u44 44) u108 108),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u49 Z2502 49),Z3716⟩,⟨⟨(R Z930 u84 84),(R (R Z5254 u56 56) u120 120),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1842 u44 44),(R (R (R (R Z7195 u16 16) u44 44) u80 80) u108 108),(R Z1842 u44 44),(R Z1842 u44 44)⟩,(R (R Z2677 u84 84) u120 120),Z4071⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),(R (R Z4456 u56 56) u120 120),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1201,(R (R Z5505 u56 56) u120 120),Z1201,Z1201⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z7546 u44 44) u108 108),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩,⟨⟨Z469,Z4920,Z469,Z469⟩,⟨(R u28 Z1430 28),(R (R Z5853 u56 56) u120 120),(R u28 Z1430 28),(R u28 Z1430 28)⟩,(R u45 Z2333 45),Z3467⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z5116,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6938 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2521 113),Z3762⟩,⟨⟨Z995,(R (R Z5299 u56 56) u120 120),Z995,Z995⟩,⟨Z1871,(R (R Z7370 u44 44) u108 108),Z1871,Z1871⟩,Z2770,Z4151⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29494 ok29494)
