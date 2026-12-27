import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s28853 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 83572547584016) (lf 90117) (lf 90117)) (node (lf 7046897673) (lf 963864885774172204) (lf 7046897673) (lf 7046897673)) (node (lf 15906480331) (lf 140754334695542) (lf 15906480331) (lf 15906480331)) (node (lf 139104127639725) (lf 8781623047872106397734) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 774698310208405636) (lf 6420178589958019465240) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12282388627) (lf 963870381587365942) (lf 12282388627) (lf 12282388627)) (node (lf 65426781003847) (lf 891813885987192840) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986913385) (lf 1153052359779008582) (lf 7986913385) (lf 7986913385))) (node (node (lf 47830836387863) (lf 112161729380396) (lf 47830836387863) (lf 47830836387863)) (node (lf 466997) (lf 130852286480392) (lf 466997) (lf 466997)) (node (lf 1827037) (lf 9002839848374808018958) (lf 1827037) (lf 1827037)) (lf 3490079)) (node (node (lf 86441664369572064459407374) (lf 123159530176596) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819226783) (lf 1130531060959739942) (lf 12819226783) (lf 12819226783)) (node (lf 1990887) (lf 9076843001849941131286) (lf 1990887) (lf 1990887)) (lf 3285391))) (node (node (node (lf 872488965) (lf 116557896908816) (lf 872488965) (lf 872488965)) (node (lf 130303739125901) (lf 7822284274044454305838) (lf 130303739125901) (lf 130303739125901)) (node (lf 12322920480632667160590) (lf 675621309442588680) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 131407344877742) (lf 1153030368606601272) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 96217938927759) (lf 783709905562746904) (lf 96217938927759) (lf 96217938927759)) (node (lf 101716973625493) (lf 963875880890449984) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116164807) (lf 1107994367903711240) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056435) (lf 1153051262549065832) (lf 2056435) (lf 2056435))) (node (node (lf 100615985488007) (lf 11677859886) (lf 100615985488007) (lf 100615985488007)) (node (lf 499739) (lf 747682759824424974) (lf 499739) (lf 499739)) (node (lf 6510321749) (lf 9076870019049658892302) (lf 6510321749) (lf 6510321749)) (lf 3522875)) (node (node (lf 53330676293649) (lf 774706004842872862) (lf 53330676293649) (lf 53330676293649)) (node (lf 1614019) (lf 972885282054144068) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 972885277557686304) (lf 16443613413) (lf 16443613413)) (lf 3441021))) (node (node (node (lf 4764917767) (lf 783705505234534416) (lf 4764917767) (lf 4764917767)) (node (lf 131403384938639) (lf 1135002771931119662) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929188018558074372242) (lf 1044917583901540360) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880243) (lf 8707755023276515573828) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140957193) (lf 963853888912949272) (lf 1140957193) (lf 1140957193)) (node (lf 93696104703966975552176150) (lf 116555749425230) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287348809) (lf 140753461166088) (lf 53332287348809) (lf 53332287348809)) (lf 210014640652350)) (node (node (lf 31338296188951) (lf 116560447045686) (lf 31338296188951) (lf 31338296188951)) (node (lf 1400987) (lf 1130494776001740822) (lf 1400987) (lf 1400987)) (node (lf 6510338079) (lf 7969885233938512265236) (lf 6510338079) (lf 6510338079)) (lf 3391821)) (node (node (lf 1026915284114751620) (lf 7896161313535881281566) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630279) (lf 1130534361642156102) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 1108013059601661984) (lf 16577847527) (lf 16577847527)) (lf 13087719478))) (node (node (node (lf 11476787339) (lf 9298113855443775946768) (lf 11476787339) (lf 11476787339)) (node (lf 7583686673) (lf 8265006135112823734324) (lf 7583686673) (lf 7583686673)) (node (lf 121510599237781) (lf 17180131336) (lf 121510599237781) (lf 121510599237781)) (node (lf 1135041812513980596) (lf 1153052359644790852) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10182981059645284720644) (lf 98966650126366) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9076653868811560468630) (lf 90170355646472) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441764505) (lf 1153049057351761932) (lf 119311441764505) (lf 119311441764505)) (lf 3547567)) (node (node (lf 119309428007063) (lf 14362001480) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564735) (lf 747687708499165220) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315872) (lf 1044917583901622294) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3391835)) (node (node (lf 2617548809) (lf 7084369473998944649260) (lf 2617548809) (lf 2617548809)) (node (lf 48933166948361) (lf 1071984265065775208) (lf 48933166948361) (lf 48933166948361)) (node (lf 1908966) (lf 8560262117887677497380) (lf 1908966) (lf 1908966)) (lf 954870333990141982)))) (node (node (node (node (lf 1106053) (lf 7084234350616960499728) (lf 1106053) (lf 1106053)) (node (lf 11611234443) (lf 7896017207143898185774) (lf 11611234443) (lf 11611234443)) (node (lf 14832738501) (lf 747674506507681800) (lf 14832738501) (lf 14832738501)) (node (lf 139104127393965) (lf 9003056034351061729318) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 918828891648401540) (lf 7822131139562495524888) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 64324987297813) (lf 100063074959414) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151126) (lf 140749836845064) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986815033) (lf 8781695132953935151192) (lf 7986815033) (lf 7986815033))) (node (node (lf 87421443301523) (lf 123156845821996) (lf 87421443301523) (lf 87421443301523)) (node (lf 466969) (lf 17181138952) (lf 466969) (lf 466969)) (node (lf 1810587) (lf 8560181040999756775438) (lf 1810587) (lf 1810587)) (lf 3277089)) (node (node (lf 999903581552459926) (lf 14362214486) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362543137) (lf 140754334040102) (lf 4362543137) (lf 4362543137)) (node (lf 1925315) (lf 972867685371379744) (lf 1925315) (lf 1925315)) (lf 3252619))) (node (node (node (lf 4630683653) (lf 138548129792016) (lf 4630683653) (lf 4630683653)) (node (lf 1062952877763674276) (lf 954858784151896110) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1835212) (lf 828743699054886920) (lf 1835212) (lf 1835212)) (node (lf 131407344877742) (lf 9002983986652628320312) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 711647915559436422) (lf 8264952076524132401176) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 6936804533563976614036) (lf 1008922871206674504) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116066455) (lf 1071975465952673800) (lf 135804116066455) (lf 135804116066455)) (node (lf 1711436585663037500) (lf 1153055660595642472) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 6715326495144419672198) (lf 12080185396) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564861) (lf 1130534357884059662) (lf 1564861) (lf 1564861)) (node (lf 8389369941) (lf 6789077440436839301140) (lf 8389369941) (lf 8389369941)) (lf 3506497)) (node (node (lf 10625756967207516176400) (lf 7084360459103108497438) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 1613893) (lf 1130531062973005892) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 1044943972181000224) (lf 16443547813) (lf 16443547813)) (lf 3383707))) (node (node (node (lf 13355835527) (lf 9297969740255699828752) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664260750) (lf 9298113871936450363438) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51132995510293) (lf 140747554865160) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389566549) (lf 8560262135479863541828) (lf 8389566549) (lf 8389566549))) (node (node (lf 9731948684) (lf 963853888912998424) (lf 9731948684) (lf 9731948684)) (node (lf 135802102669491) (lf 963886876006727764) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106505241) (lf 738667307118886924) (lf 48934106505241) (lf 48934106505241)) (lf 141304224555201)) (node (node (lf 18143619751945) (lf 138550679928886) (lf 18143619751945) (lf 18143619751945)) (node (lf 4362575925) (lf 90170355646496) (lf 4362575925) (lf 4362575925)) (node (lf 778319) (lf 8781623037976501747732) (lf 778319) (lf 778319)) (lf 3359055)) (node (node (lf 3691372583) (lf 1008893185466564638) (lf 3691372583) (lf 3691372583)) (node (lf 127008023044231) (lf 1130538759688732742) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577781927) (lf 6789149506826970382372) (lf 16577781927) (lf 16577781927)) (lf 1597518))) (node (node (node (lf 1155085) (lf 95667712540696) (lf 1155085) (lf 1155085)) (node (lf 4362444817) (lf 98963563282484) (lf 4362444817) (lf 4362444817)) (node (lf 134705007206597) (lf 1044925280483049480) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023543) (lf 8707836089169320017990) (lf 2023543) (lf 2023543))) (node (node (lf 99516071190661) (lf 112160789856286) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772813337) (lf 101165472088072) (lf 31339772813337) (lf 31339772813337)) (node (lf 1008925627905638552) (lf 972855590743441422) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3244301)) (node (node (lf 972878684850667668) (lf 13690847308) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 532543) (lf 1044925283906158628) (lf 532543) (lf 532543)) (node (lf 15101305049) (lf 6125057705276382412822) (lf 15101305049) (lf 15101305049)) (lf 3318163)) (node (node (lf 860199) (lf 7896071249239915102252) (lf 860199) (lf 860199)) (node (lf 5302231115) (lf 1108013062084804712) (lf 5302231115) (lf 5302231115)) (node (lf 15906726091) (lf 8781695104366632828964) (lf 15906726091) (lf 15906726091)) (lf 918828887084204067)))) (node (node (node (node (lf 1597573) (lf 86871082516496) (lf 1597573) (lf 1597573)) (node (lf 8633859947400709554314) (lf 7822239238048180518958) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306960629957) (lf 1062926485121237000) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135037413930401964) (lf 9076861025044543668262) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 43433863553039) (lf 774702706307989528) (lf 43433863553039) (lf 43433863553039)) (node (lf 101716973740197) (lf 1008906379606097974) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748167) (lf 1062957271447273480) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852466233) (lf 8781713147352444665944) (lf 7852466233) (lf 7852466233))) (node (node (lf 100615985504407) (lf 100067235512366) (lf 100615985504407) (lf 100615985504407)) (node (lf 106115288703129) (lf 85221546655756) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826971) (lf 9002983963562884136974) (lf 1826971) (lf 1826971)) (lf 3391797)) (node (node (lf 35736342749209) (lf 16912449648) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115624304824) (lf 1130522266074546232) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852597349) (lf 1044926379994693664) (lf 7852597349) (lf 7852597349)) (lf 3449251))) (node (node (node (lf 11074183301) (lf 711647911196475408) (lf 11074183301) (lf 11074183301)) (node (lf 1062952877763625100) (lf 918829986730311726) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15034056848) (lf 1062930883167813640) (lf 15034056848) (lf 15034056848)) (node (lf 7584194665) (lf 9076843020541638803512) (lf 7584194665) (lf 7584194665))) (node (node (lf 783713206178758790) (lf 819738702581776408) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857884217955877012) (lf 117655261069384) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076770979996205891734) (lf 1071984262045827080) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304224719085) (lf 9076897093423981297774) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 7896026205551489900678) (lf 117659824472116) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 2056381) (lf 1130504671472320532) (lf 2056381) (lf 2056381)) (node (lf 16980386013) (lf 828743699054985236) (lf 16980386013) (lf 16980386013)) (lf 3195205)) (node (node (lf 1400995) (lf 86866653675550) (lf 1400995) (lf 1400995)) (node (lf 125908377247941) (lf 1130537660042870852) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274567) (lf 1044953867785797664) (lf 7047274567) (lf 7047274567)) (lf 3506559))) (node (node (node (lf 891803995751956615) (lf 7822284257551779889168) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 4362461229) (lf 1008901981559586862) (lf 4362461229) (lf 4362461229)) (node (lf 102762974726248130400632852) (lf 107756703186952) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664576213) (lf 8707908145663846449220) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14161191059) (lf 8265096191712208519192) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 85221546491912) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332377) (lf 7969732107153134878732) (lf 53332287332377) (lf 53332287332377)) (lf 141304157438144)) (node (node (lf 48929945329673) (lf 116561118134336) (lf 48929945329673) (lf 48929945329673)) (node (lf 8389107765) (lf 108862053597216) (lf 8389107765) (lf 8389107765)) (node (lf 15101321375) (lf 8707908119275567382548) (lf 15101321375) (lf 15101321375)) (lf 3490127)) (node (node (lf 127005338427527) (lf 783720898397323308) (lf 127005338427527) (lf 127005338427527)) (node (lf 1035945575395639430) (lf 1130531064315183192) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584161865) (lf 8781397866791225835556) (lf 7584161865) (lf 7584161865)) (lf 1597552))) (node (node (node (lf 9887797121270329483274) (lf 10201137176) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 925761) (lf 98963563331636) (lf 925761) (lf 925761)) (node (lf 8117540287063797563540) (lf 140748494503944) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986667575) (lf 8707908146763358076998) (lf 7986667575) (lf 7986667575))) (node (node (lf 810731505810817156) (lf 123155906297886) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362543159) (lf 108862053597192) (lf 4362543159) (lf 4362543159)) (node (lf 778333) (lf 6125057700878335901710) (lf 778333) (lf 778333)) (lf 3244303)) (node (node (lf 221195) (lf 13691125836) (lf 221195) (lf 221195)) (node (lf 4228243487) (lf 1098968479434702884) (lf 4228243487) (lf 4228243487)) (node (lf 843811) (lf 9076680872263355498518) (lf 843811) (lf 843811)) (lf 3473761)) (node (node (lf 303113) (lf 918828887218683948) (lf 303113) (lf 303113)) (node (lf 1679437) (lf 1071986464089030764) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 9076861023945032040484) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 107214061289518)))) (node (node (node (node (lf 1597575) (lf 100065222246416) (lf 1597575) (lf 1597575)) (node (lf 7315234853) (lf 9297978763947629002798) (lf 7315234853) (lf 7315234853)) (node (lf 52232104501263) (lf 747675606019325960) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584210991) (lf 7305793459875714990136) (lf 7584210991) (lf 7584210991))) (node (node (lf 87420906365067) (lf 783709902878392344) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702322573461) (lf 918839884616663104) (lf 134702322573461) (lf 134702322573461)) (node (lf 122610110881943) (lf 972886377069330440) (lf 122610110881943) (lf 122610110881943)) (node (lf 1693418338862694456) (lf 9076897081329353392216) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 118209782161559) (lf 11677581358) (lf 118209782161559) (lf 118209782161559)) (node (lf 105565532897432) (lf 1044920335097200652) (lf 105565532897432) (lf 105565532897432)) (node (lf 2056395) (lf 9003056021156922195982) (lf 2056395) (lf 2056395)) (lf 3424567)) (node (node (lf 53330676293663) (lf 774706002158518302) (lf 53330676293663) (lf 53330676293663)) (node (lf 140750441922744) (lf 1130538758749208632) (lf 140750441922744) (lf 140750441922744)) (node (lf 15906709733) (lf 1098979471933243424) (lf 15906709733) (lf 15906709733)) (lf 3219847))) (node (node (node (lf 1105927) (lf 7527046280379342618640) (lf 1105927) (lf 1105927)) (node (lf 7449468943) (lf 954858784151945262) (lf 7449468943) (lf 7449468943)) (node (lf 16309199059) (lf 82465519747080) (lf 16309199059) (lf 16309199059)) (node (lf 16577896691) (lf 9076897063737167347768) (lf 16577896691) (lf 16577896691))) (node (node (lf 18143082831881) (lf 7822284261949826400280) (lf 18143082831881) (lf 18143082831881)) (node (lf 65424633258007) (lf 1135019264605536332) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332287348821) (lf 1099008059235991560) (lf 53332287348821) (lf 53332287348821)) (lf 9445872513900345000124)) (node (node (lf 13745439023113) (lf 105565330604086) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056383) (lf 1130531059751780372) (lf 2056383) (lf 2056383)) (node (lf 1826911) (lf 1071938082556870676) (lf 1826911) (lf 1826911)) (lf 3211591)) (node (node (lf 99517413499013) (lf 963857187447881758) (lf 99517413499013) (lf 99517413499013)) (node (lf 954875284410613892) (lf 972886381565771846) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040927463) (lf 140751984590880) (lf 16040927463) (lf 16040927463)) (lf 11544059948))) (node (node (node (lf 1006739467) (lf 9298077826646756917264) (lf 1006739467) (lf 1006739467)) (node (lf 385041) (lf 8264961099116549947444) (lf 385041) (lf 385041)) (node (lf 134704470319301) (lf 129749620097032) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664461493) (lf 1153049061109858372) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7748434236364146507923) (lf 9298122867041077215256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 85222083428360) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288969) (lf 8707836057283482812428) (lf 6510288969) (lf 6510288969)) (lf 3195139)) (node (node (lf 48932092911641) (lf 138551351017536) (lf 48932092911641) (lf 48932092911641)) (node (lf 16980123837) (lf 130849265942555) (lf 16980123837) (lf 16980123837)) (node (lf 53332555800609) (lf 1153056754470141972) (lf 53332555800609) (lf 53332555800609)) (lf 3408215)) (node (node (lf 1035927981061849222) (lf 7527082324569524437036) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57730333745223) (lf 1130538760896692312) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638249700) (lf 8560118002699601379364) (lf 15638249700) (lf 15638249700)) (lf 878300893987373086))) (node (node (node (lf 95117487743109) (lf 117657945423896) (lf 95117487743109) (lf 95117487743109)) (node (lf 3691421747) (lf 7527136373262611120182) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834291348) (lf 1062940778772611080) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 135805928259766) (lf 1153049061244076102) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 954862087049461892) (lf 98967589650476) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362543157) (lf 127553751547912) (lf 4362543157) (lf 4362543157)) (node (lf 778323) (lf 1153012773601722382) (lf 778323) (lf 778323)) (lf 3424537)) (node (node (lf 1302559) (lf 15033172046) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 1130511269750145062) (lf 12953575599) (lf 12953575599)) (node (lf 1990885) (lf 8560262110191096102934) (lf 1990885) (lf 1990885)) (lf 3162467)) (node (node (lf 7046733833) (lf 9298077842039919706156) (lf 7046733833) (lf 7046733833)) (node (lf 12249124496039062568972) (lf 140753461534830) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129722466349) (lf 8560118003799113007142) (lf 62129722466349) (lf 62129722466349)) (lf 954870335466537012))))) (node (node (node (node (node (lf 155653) (lf 5829855753602429288464) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 1135001672419770412) (lf 1400875) (lf 1400875)) (node (lf 13758980237) (lf 639588113840177160) (lf 13758980237) (lf 13758980237)) (node (lf 139104127590605) (lf 1153040263003439142) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 918813498284261508) (lf 7084261376612771282968) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16308953267) (lf 100063074910262) (lf 16308953267) (lf 16308953267)) (node (lf 65426780905495) (lf 972878680487821320) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913369) (lf 1153055658313941062) (lf 7986913369) (lf 7986913369))) (node (node (lf 47832447000599) (lf 11543363628) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825639449) (lf 138004682096648) (lf 3825639449) (lf 3825639449)) (node (lf 1810643) (lf 9076626824669780443150) (lf 1810643) (lf 1810643)) (lf 3522847)) (node (node (lf 105014031999119) (lf 14227996756) (lf 105014031999119) (lf 105014031999119)) (node (lf 864796144030826654) (lf 1062940781927301158) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1892547) (lf 1153049058022850582) (lf 1892547) (lf 1892547)) (lf 3375473))) (node (node (node (lf 1409359877) (lf 117657408552976) (lf 1409359877) (lf 1409359877)) (node (lf 130303739076749) (lf 7896071250339426730030) (lf 130303739076749) (lf 130303739076749)) (node (lf 12322920488879339945998) (lf 81366008102920) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 131407344877742) (lf 8560262128882793775160) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 96217938911371) (lf 9297942723055982067736) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702591025317) (lf 1008911877164236864) (lf 134702591025317) (lf 134702591025317)) (node (lf 118211661586583) (lf 140750776483848) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056427) (lf 9076870068527682142312) (lf 2056427) (lf 2056427))) (node (node (lf 118208171532423) (lf 138550143057966) (lf 118208171532423) (lf 118208171532423)) (node (lf 516147) (lf 882790748645785614) (lf 516147) (lf 516147)) (node (lf 6510321741) (lf 1153052356020912142) (lf 6510321741) (lf 6510321741)) (lf 3350935)) (node (node (lf 10625612834976808763408) (lf 7084333437505344225310) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1630403) (lf 1130522266879852612) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 1044942872669356064) (lf 15906676933) (lf 15906676933)) (lf 3473789))) (node (node (node (lf 4765048839) (lf 783705507516235792) (lf 4765048839) (lf 4765048839)) (node (lf 855780147877691534) (lf 7896161322331974303790) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1744981) (lf 1062931982679457800) (lf 1744981) (lf 1744981)) (node (lf 16309182643) (lf 8781541999571487998020) (lf 16309182643) (lf 16309182643))) (node (node (lf 2214731789) (lf 1008889885857742872) (lf 2214731789) (lf 2214731789)) (node (lf 93696104730989123407757334) (lf 117655261069390) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288983) (lf 140753863868424) (lf 6510288983) (lf 6510288983)) (lf 210014640521278)) (node (node (lf 48930482233367) (lf 117659958689846) (lf 48930482233367) (lf 48930482233367)) (node (lf 2056363) (lf 1130504671606538262) (lf 2056363) (lf 2056363)) (node (lf 6376054863) (lf 8707754996888236507156) (lf 6376054863) (lf 6376054863)) (lf 3440973)) (node (node (lf 1026919682161262724) (lf 954849989938020382) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 47834058006599) (lf 1098987171132375110) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911047) (lf 140753058463776) (lf 16040911047) (lf 16040911047)) (lf 13087801408))) (node (node (node (lf 13624270987) (lf 1134986279256981520) (lf 13624270987) (lf 13624270987)) (node (lf 532525) (lf 9298023803242437673012) (lf 532525) (lf 532525)) (node (lf 134704738771141) (lf 747687700647411720) (lf 134704738771141) (lf 134704738771141)) (node (lf 1135041812513849524) (lf 1153055658179723332) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 99516071190675) (lf 100066161770526) (lf 99516071190675) (lf 99516071190675)) (node (lf 1515577) (lf 137999715434504) (lf 1515577) (lf 1515577)) (node (lf 123709622509721) (lf 9003074034455920082956) (lf 123709622509721) (lf 123709622509721)) (lf 3383707)) (node (node (lf 119309428007061) (lf 15033172040) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362592311) (lf 1130494776941264932) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401323098144) (lf 1062931982679539734) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3473755)) (node (node (lf 7046750245) (lf 7896026213243641315372) (lf 7046750245) (lf 7046750245)) (node (lf 57729259970569) (lf 1130534363923857512) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908964) (lf 8707836070477622345764) (lf 1908964) (lf 1908964)) (lf 783720904101576748)))) (node (node (node (node (lf 1138821) (lf 684626313432203280) (lf 1138821) (lf 1138821)) (node (lf 15772000427) (lf 810743597954924590) (lf 15772000427) (lf 15772000427)) (node (lf 15906480325) (lf 891789696731021320) (lf 15906480325) (lf 15906480325)) (node (lf 1135037413930598604) (lf 9076843010646034153510) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1171471) (lf 711652311524687896) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337380) (lf 954863184077553718) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511405016791359471638) (lf 891820483057057800) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986683961) (lf 9003056061838852423768) (lf 7986683961) (lf 7986683961))) (node (node (lf 100615582834835) (lf 11543642156) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288719541) (lf 17181925384) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827027) (lf 1153030365788028942) (lf 1827027) (lf 1827027)) (lf 3162407)) (node (node (lf 999903581552459918) (lf 138552827412566) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11806208975238779568160) (lf 882806692436803640) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990851) (lf 1044925280483049504) (lf 1990851) (lf 1990851)) (lf 3375481))) (node (node (node (lf 10000375941) (lf 6641539514444890226704) (lf 10000375941) (lf 10000375941)) (node (lf 1062944631225090188) (lf 963865983540854830) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1671312) (lf 891794094777597960) (lf 1671312) (lf 1671312)) (node (lf 62129856946281) (lf 9076770962947600744504) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 783705509597364358) (lf 7084369463003828371480) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9002857885867424759972) (lf 116555749425224) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571270) (lf 1108004263508508680) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1711436585662906428) (lf 1153056760107286632) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 7895918115861830975622) (lf 112162266251316) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548467) (lf 698140415546802196) (lf 1548467) (lf 1548467)) (node (lf 8389369933) (lf 7969669061156398088212) (lf 8389369933) (lf 8389369933)) (lf 3522881)) (node (node (lf 319523) (lf 7084369466302363254814) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 1130533261996294212) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 1062958370958917664) (lf 15369543845) (lf 15369543845)) (lf 3408255))) (node (node (node (lf 11208417415) (lf 7084369458605781860368) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664227982) (lf 8265105211006091182126) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135043605) (lf 90162369658888) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389566517) (lf 8707836088069808390212) (lf 8389566517) (lf 8389566517))) (node (node (lf 1543675923) (lf 83570400542744) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 1135023662652325972) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973401625) (lf 972854491231813644) (lf 5973401625) (lf 5973401625)) (lf 17249042656)) (node (node (lf 31338296188949) (lf 12885491776) (lf 31338296188949) (lf 31338296188949)) (node (lf 4362575917) (lf 91269867290656) (lf 4362575917) (lf 4362575917)) (node (lf 6375989279) (lf 9002983966861419020308) (lf 6375989279) (lf 6375989279)) (lf 3408207)) (node (node (lf 88859811120685952352403462) (lf 1134993975838375966) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 126458200121538) (lf 140750777180230) (lf 126458200121538) (lf 126458200121538)) (node (lf 15503777959) (lf 7969741127546529169444) (lf 15503777959) (lf 15503777959)) (lf 14228676692))) (node (node (node (lf 42334217707533) (lf 98966247473176) (lf 42334217707533) (lf 42334217707533)) (node (lf 7583834157) (lf 7896125296833490157620) (lf 7583834157) (lf 7583834157)) (node (lf 121510330671253) (lf 1062939679260966920) (lf 121510330671253) (lf 121510330671253)) (node (lf 974935) (lf 8781623065464292442182) (lf 974935) (lf 974935))) (node (node (lf 117108257235077) (lf 10603839518) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825655861) (lf 138001057775624) (lf 3825655861) (lf 3825655861)) (node (lf 119311374647448) (lf 1071934784021987342) (lf 119311374647448) (lf 119311374647448)) (lf 3260685)) (node (node (lf 118759605084310) (lf 116561923440716) (lf 118759605084310) (lf 118759605084310)) (node (lf 4228309039) (lf 1130531060825522212) (lf 4228309039) (lf 4228309039)) (node (lf 17248821469) (lf 8560027923010472411158) (lf 17248821469) (lf 17248821469)) (lf 3375457)) (node (node (lf 7046897703) (lf 864785693971841068) (lf 7046897703) (lf 7046897703)) (node (lf 15772262603) (lf 1130538761970434152) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 9003056033251550101540) (lf 15906726059) (lf 15906726059)) (lf 918841537910636588)))) (node (node (node (node (lf 1138823) (lf 94567664025616) (lf 1138823) (lf 1138823)) (node (lf 1417261) (lf 7896026214343152943150) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 1107962482066030600) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135037413527748780) (lf 9076870032243798425638) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 43433863667727) (lf 9297933715856727310360) (lf 43433863667727) (lf 43433863667727)) (node (lf 101716973740181) (lf 1135007169977909302) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415315) (lf 1071964470836232200) (lf 135804250415315) (lf 135804250415315)) (node (lf 7047159865) (lf 1153051261475323992) (lf 7047159865) (lf 7047159865))) (node (node (lf 118208171548823) (lf 105564793733166) (lf 118208171548823) (lf 118208171548823)) (node (lf 105565532897460) (lf 738675560435449868) (lf 105565532897460) (lf 105565532897460)) (node (lf 1728715) (lf 9076770939857856561166) (lf 1728715) (lf 1728715)) (lf 3522869)) (node (node (lf 53328528793625) (lf 6420241643651337650206) (lf 53328528793625) (lf 53328528793625)) (node (lf 1153027620231151800) (lf 1044936279022436408) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258181) (lf 1071947978161569824) (lf 7047258181) (lf 7047258181)) (lf 3506553))) (node (node (node (lf 13221666949) (lf 9297870661063897497616) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 7822338317239982850094) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1071938082556772360) (lf 1728595) (lf 1728595)) (node (lf 1657386792662171752) (lf 1153049060304551992) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1187857) (lf 9297978751853001097240) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424645268) (lf 123152819290184) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061472918) (lf 1099005860212703240) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304224719037) (lf 1153056760509939822) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 7896026205551422750854) (lf 123157382692916) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564851) (lf 1130512368053829652) (lf 1564851) (lf 1564851)) (node (lf 14832804045) (lf 972858889278324756) (lf 14832804045) (lf 14832804045)) (lf 3227973)) (node (node (lf 1466531) (lf 963857187447832606) (lf 1466531) (lf 1466531)) (node (lf 117111747289221) (lf 1130538759554515012) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274535) (lf 1062968266563715104) (lf 7047274535) (lf 7047274535)) (lf 3539327))) (node (node (node (lf 40133852274697) (lf 8265006115321614434320) (lf 40133852274697) (lf 40133852274697)) (node (lf 3154485265) (lf 1135002771931398190) (lf 3154485265) (lf 3154485265)) (node (lf 119311307530437) (lf 108856349032456) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664576181) (lf 8781695121958818873412) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12013723795) (lf 954846691403137048) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 137998104625160) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385289) (lf 8560036924712169029644) (lf 5973385289) (lf 5973385289)) (lf 17248813248)) (node (node (lf 48932092846101) (lf 117660629778496) (lf 48932092846101) (lf 48932092846101)) (node (lf 8389107757) (lf 138001997414432) (lf 8389107757) (lf 8389107757)) (node (lf 14967038111) (lf 8781695095570539806740) (lf 14967038111) (lf 14967038111)) (lf 3391829)) (node (node (lf 819750800901554310) (lf 7895990184446622285868) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166964805) (lf 1130534362850115672) (lf 48933166964805) (lf 48933166964805)) (node (lf 925801) (lf 9002758795676143108132) (lf 925801) (lf 925801)) (lf 16913031292))) (node (node (node (lf 9887797121270329483268) (lf 112160387203096) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 925713) (lf 954862084565925940) (lf 925713) (lf 925713)) (node (lf 9003002018649834406036) (lf 828753594659684360) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 135805995245751) (lf 8781695123058330501190) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 954846693886673028) (lf 10604118046) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3825655833) (lf 138001997414408) (lf 3825655833) (lf 3825655833)) (node (lf 761939) (lf 8560027918612425900046) (lf 761939) (lf 761939)) (lf 3260687)) (node (node (lf 1302683) (lf 138552156323916) (lf 1302683) (lf 1302683)) (node (lf 516143) (lf 1107975678689460260) (lf 516143) (lf 516143)) (node (lf 106994141370981130044981282) (lf 1153029266813255702) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490145)) (node (node (lf 860197) (lf 7822338316140471222316) (lf 860197) (lf 860197)) (node (lf 59928551661581) (lf 1130537662861443182) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 9076870031144286797860) (lf 1941613) (lf 1941613)) (lf 107214061568046)))) (node (node (node (node (lf 1204363) (lf 105562780467216) (lf 1204363) (lf 1204363)) (node (lf 7315234829) (lf 864786790799114286) (lf 7315234829) (lf 7315234829)) (node (lf 61028197523471) (lf 972855590743293960) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856700463) (lf 8560172056890246201400) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 96216999387275) (lf 783709903281045528) (lf 96216999387275) (lf 96216999387275)) (node (lf 103916265447589) (lf 963875879145553984) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415303) (lf 1044943972181000200) (lf 135804250415303) (lf 135804250415303)) (node (lf 1693418338057388088) (lf 1153055659521900632) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 100615985488019) (lf 116559910174766) (lf 100615985488019) (lf 100615985488019)) (node (lf 105565532881048) (lf 1130531059214909452) (lf 105565532881048) (lf 105565532881048)) (node (lf 1663131) (lf 9076842997451894620174) (lf 1663131) (lf 1663131)) (lf 3506487)) (node (node (lf 35736342700049) (lf 774706002561171486) (lf 35736342700049) (lf 35736342700049)) (node (lf 140750441906360) (lf 140754334187576) (lf 140750441906360) (lf 140750441906360)) (node (lf 16443580645) (lf 1107986671322202144) (lf 16443580645) (lf 16443580645)) (lf 3375485))) (node (node (node (lf 4764803079) (lf 774698308261478416) (lf 4764803079) (lf 4764803079)) (node (lf 61026049777679) (lf 963865983540903982) (lf 61026049777679) (lf 61026049777679)) (node (lf 14295916691) (lf 828744798566531080) (lf 14295916691) (lf 14295916691)) (node (lf 16443662547) (lf 1153056756886061112) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140973577) (lf 7896071238244798824472) (lf 1140973577) (lf 1140973577)) (node (lf 65424633159703) (lf 954875278705459276) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106603593) (lf 1108015258624950280) (lf 48934106603593) (lf 48934106603593)) (lf 9445872513899808129212)) (node (node (lf 31337759301653) (lf 12214403126) (lf 31337759301653) (lf 31337759301653)) (node (lf 1466539) (lf 140754333892628) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 140747420729364) (lf 6510338135) (lf 6510338135)) (lf 3227975)) (node (node (lf 125906229502117) (lf 1008893184392675358) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026932878448541828) (lf 1130522267014070342) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577798375) (lf 1062977062656868384) (lf 16577798375) (lf 16577798375)) (lf 13087637548))) (node (node (node (lf 9597722763) (lf 954842291477528592) (lf 9597722763) (lf 9597722763)) (node (lf 925743) (lf 819754095744565300) (lf 925743) (lf 925743)) (node (lf 117112149942421) (lf 130849265942536) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664330421) (lf 8781713136357328388164) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1220629) (lf 1134990677303492632) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 85222217662472) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288921) (lf 1153040261258608652) (lf 6510288921) (lf 6510288921)) (lf 3219847)) (node (node (lf 48932092846089) (lf 13690830920) (lf 48932092846089) (lf 48932092846089)) (node (lf 12685058221) (lf 134150821412896) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457348696) (lf 828744798566613014) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3424599)) (node (node (lf 8486322024707295297670) (lf 7896017206044386557996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964745) (lf 140751985139800) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638249700) (lf 1153022670682914852) (lf 15638249700) (lf 15638249700)) (lf 878301993499017246))) (node (node (node (lf 112709673787525) (lf 123155503644696) (lf 112709673787525) (lf 112709673787525)) (node (lf 12282405043) (lf 864791189248278582) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 1098969576328445960) (lf 1761367) (lf 1761367)) (node (lf 135805928128694) (lf 8781713137456840015942) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 954862087250813060) (lf 100067101294636) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 35737953542169) (lf 138004279394312) (lf 35737953542169) (lf 35737953542169)) (node (lf 778315) (lf 7969822180245194080270) (lf 778315) (lf 778315)) (lf 3359007)) (node (node (lf 18144022421519) (lf 917582) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953575583) (lf 1130512369261789222) (lf 12953575583) (lf 12953575583)) (node (lf 1876163) (lf 8781623039076013375510) (lf 1876163) (lf 1876163)) (lf 3342691)) (node (node (lf 466953) (lf 94565516820524) (lf 466953) (lf 466953)) (node (lf 12249124504285601153036) (lf 140754334629998) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68726792233005) (lf 7969876236634862157862) (lf 68726792233005) (lf 68726792233005)) (lf 117660831105102))))) (node (node (node (node (node (lf 155659) (lf 6420151563962208682000) (lf 155659) (lf 155659)) (node (lf 3154485291) (lf 810743595270570030) (lf 3154485291) (lf 3154485291)) (node (lf 130305886871749) (lf 76967961526280) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590573) (lf 8707908129171172032550) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 918828891648401546) (lf 711652308840333336) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8929043885775664726162) (lf 918834387058524214) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038939215151174) (lf 1044936275599491080) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986913337) (lf 1153056757825585222) (lf 7986913337) (lf 7986913337))) (node (node (lf 47832447049751) (lf 116559775957036) (lf 47832447049751) (lf 47832447049751)) (node (lf 532537) (lf 138005084798984) (lf 532537) (lf 532537)) (node (lf 1810635) (lf 8560172033800502018062) (lf 1810635) (lf 1810635)) (lf 3178785)) (node (node (lf 855771350710796430) (lf 138552693194836) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1581121) (lf 1071947981182058534) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 747687700647411744) (lf 1892515) (lf 1892515)) (lf 3457393))) (node (node (node (lf 1409392645) (lf 123154966773776) (lf 1409392645) (lf 1409392645)) (node (lf 130304812884109) (lf 864786793483468846) (lf 130304812884109) (lf 130304812884109)) (node (lf 12322920488879339913230) (lf 738671705165299720) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040935598) (lf 8707836081472738623544) (lf 16040935598) (lf 16040935598))) (node (node (lf 96217938911367) (lf 6715425574329711493144) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702591025301) (lf 112157702848584) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116164759) (lf 1044953867785797640) (lf 135804116164759) (lf 135804116164759)) (node (lf 2072701) (lf 1153052362060709992) (lf 2072701) (lf 2072701))) (node (node (lf 118209782210711) (lf 100067638165556) (lf 118209782210711) (lf 118209782210711)) (node (lf 516123) (lf 1044920335231418382) (lf 516123) (lf 516123)) (node (lf 8389402717) (lf 9076897040647423164430) (lf 8389402717) (lf 8389402717)) (lf 3375425)) (node (node (lf 10625756950164884619280) (lf 783713201815928862) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1663171) (lf 1044942872669356059) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 140750642249760) (lf 15906676901) (lf 15906676901)) (lf 3506557))) (node (node (node (lf 10134610055) (lf 810727102998806544) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176664260774) (lf 8265096203806836424750) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 46734814781461) (lf 1071939182068416520) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224480056519836713138) (lf 9076689904751377694788) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2214731785) (lf 83570400493592) (lf 2214731785) (lf 2214731785)) (node (lf 101717107957927) (lf 123152819290190) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348761) (lf 140753998102536) (lf 53332287348761) (lf 53332287348761)) (lf 210014103650366)) (node (node (lf 31337759301641) (lf 123157516910646) (lf 31337759301641) (lf 31337759301641)) (node (lf 9224227824150015983770) (lf 1044920335768289302) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778327) (lf 1153030366190682132) (lf 778327) (lf 778327)) (lf 3457357)) (node (node (lf 8412526040113556504708) (lf 9298113863140357341214) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 1130537660177088582) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911015) (lf 140753461166112) (lf 16040911015) (lf 16040911015)) (lf 1597512))) (node (node (node (lf 13624500363) (lf 86871619387416) (lf 13624500363) (lf 13624500363)) (node (lf 368657) (lf 98961281581108) (lf 368657) (lf 368657)) (node (lf 119311307415701) (lf 828752495148040200) (lf 119311307415701) (lf 119311307415701)) (node (lf 1103514964915290292) (lf 1153056757691367492) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117108257235091) (lf 105563719991326) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737953558581) (lf 91269867290632) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622493337) (lf 1153052355886694412) (lf 123709622493337) (lf 123709622493337)) (lf 3178765)) (node (node (lf 101165338640532) (lf 917576) (lf 101165338640532) (lf 101165338640532)) (node (lf 4362592303) (lf 828752501791981604) (lf 4362592303) (lf 4362592303)) (node (lf 15101321433) (lf 1071939182068498454) (lf 15101321433) (lf 15101321433)) (lf 3490139)) (node (node (lf 466983) (lf 819749697698054188) (lf 466983) (lf 466983)) (node (lf 57730333745161) (lf 1099005862830047336) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449976939) (lf 9076770951952484466724) (lf 7449976939) (lf 7449976939)) (lf 878297596391964716)))) (node (node (node (node (lf 1204357) (lf 7822104113566684741648) (lf 1204357) (lf 1204357)) (node (lf 11745452171) (lf 7084369475098456277038) (lf 11745452171) (lf 11745452171)) (node (lf 13758931085) (lf 972854491231649800) (lf 13758931085) (lf 13758931085)) (node (lf 1135037413930598572) (lf 1153049059096592422) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 25840603766799) (lf 9297870665461944008728) (lf 25840603766799) (lf 25840603766799)) (node (lf 93091568025198314593337364) (lf 8265105215404137693238) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215052822) (lf 972885277557686280) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7852597337) (lf 9076843038133824847960) (lf 7852597337) (lf 7852597337))) (node (node (lf 118207768879251) (lf 138550008840236) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107974297) (lf 698136016963354636) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827019) (lf 8560262105793049591822) (lf 1827019) (lf 1827019)) (lf 3211559)) (node (node (lf 8191210140077751713934) (lf 15033303136) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 141300197744825) (lf 1130511270958104632) (lf 141300197744825) (lf 141300197744825)) (node (lf 8929278100447367282850) (lf 1062939679260966944) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408249))) (node (node (node (lf 11074117765) (lf 6715326490739862650896) (lf 11074117765) (lf 11074117765)) (node (lf 1062952877763674252) (lf 95665028399150) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15034056848) (lf 972858889278226440) (lf 15034056848) (lf 15034056848)) (node (lf 7584211053) (lf 8781695115361749106744) (lf 7584211053) (lf 7584211053))) (node (node (lf 783713206245908618) (lf 819738700300075032) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 9002857885867424759956) (lf 1135023662652096584) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8191327264458147414166) (lf 140751984590856) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1711436585126035516) (lf 1153052362329145452) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 7896026205551489900690) (lf 12080234548) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1548459) (lf 85222083526676) (lf 1548459) (lf 1548459)) (node (lf 15101305045) (lf 8707538824106122330132) (lf 15101305045) (lf 15101305045)) (lf 3547567)) (node (node (lf 1351843) (lf 819741998432305182) (lf 1351843) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 1071964473856475204) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041038983332) (lf 1071965570347876384) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3441023))) (node (node (node (lf 13355901063) (lf 819734302253563920) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959233624260750) (lf 963865985285799982) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762974726248130400632900) (lf 91262015504392) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852433461) (lf 8781623064364780814404) (lf 7852433461) (lf 7852433461))) (node (node (lf 10134659219) (lf 1134990677303214104) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091735) (lf 1008923971792142422) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287332425) (lf 1062926485121400844) (lf 53332287332425) (lf 53332287332425)) (lf 17249042624)) (node (node (lf 48930482233365) (lf 112163071557696) (lf 48930482233365) (lf 48930482233365)) (node (lf 8389140541) (lf 107762541953056) (lf 8389140541) (lf 8389140541)) (node (lf 778271) (lf 9076770943156391444500) (lf 778271) (lf 778271)) (lf 3440975)) (node (node (lf 100617059360903) (lf 783720897994670124) (lf 100617059360903) (lf 100617059360903)) (node (lf 117661100425350) (lf 140754334302278) (lf 117661100425350) (lf 117661100425350)) (node (lf 9076870068535266164902) (lf 8560036937906308562980) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 14362894422))) (node (node (node (lf 9887797105876965343236) (lf 100065759117336) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7583670289) (lf 918833287546896436) (lf 7583670289) (lf 7583670289)) (node (lf 134704470204565) (lf 1098968476816801800) (lf 134704470204565) (lf 134704470204565)) (node (lf 974903) (lf 9076770970644182138950) (lf 974903) (lf 974903))) (node (node (lf 117110136316053) (lf 116558836432926) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362543159) (lf 107762541953032) (lf 4362543159) (lf 4362543159)) (node (lf 123159866687640) (lf 1098956382188863502) (lf 123159866687640) (lf 123159866687640)) (lf 3162383)) (node (node (lf 118759605084308) (lf 117661435084876) (lf 118759605084308) (lf 118759605084308)) (node (lf 4228309023) (lf 1062939682415673380) (lf 4228309023) (lf 4228309023)) (node (lf 17248821465) (lf 8560036930209727168534) (lf 17248821465) (lf 17248821465)) (lf 3408225)) (node (node (lf 7046750217) (lf 94563235069996) (lf 7046750217) (lf 7046750217)) (node (lf 13758980235) (lf 140753058881640) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 9076843009546522525732) (lf 16040943819) (lf 16040943819)) (lf 107213927071788)))) (node (node (node (node (lf 1204359) (lf 95667175669776) (lf 1204359) (lf 1204359)) (node (lf 59926403964965) (lf 8264961095818015064110) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854107422429315212) (lf 78067473170440) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 1153052357631524902) (lf 1957999) (lf 1957999))) (node (node (lf 81604190059559036492267526) (lf 6641611576436974796824) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 134702591025331) (lf 918839882334961728) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311441748119) (lf 1107993268392067080) (lf 119311441748119) (lf 119311441748119)) (node (lf 1693418338862825560) (lf 9076870059731589120088) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 100615582834823) (lf 11677532206) (lf 100615582834823) (lf 100615582834823)) (node (lf 864792845495992472) (lf 747682759690207244) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056403) (lf 1153040261392826382) (lf 2056403) (lf 2056403)) (lf 3359031)) (node (node (lf 35736342749201) (lf 6715389548831227346974) (lf 35736342749201) (lf 35736342749201)) (node (lf 1153027620231151800) (lf 1130531062167699512) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693637) (lf 972878680487821344) (lf 7315693637) (lf 7315693637)) (lf 3539321))) (node (node (node (lf 13221798021) (lf 6420241635954756255760) (lf 13221798021) (lf 13221798021)) (node (lf 3154436111) (lf 918829989012013102) (lf 3154436111) (lf 3154436111)) (node (lf 5839167571) (lf 1107966880112607240) (lf 5839167571) (lf 5839167571)) (node (lf 1990771) (lf 1153051259327840312) (lf 1990771) (lf 1990771))) (node (node (lf 18143082831885) (lf 864774696171208728) (lf 18143082831885) (lf 18143082831885)) (node (lf 1499191) (lf 138546787516488) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 1108013059601661960) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224653533) (lf 1153056760912593012) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1253401) (lf 12080513076) (lf 1253401) (lf 1253401)) (node (lf 1564843) (lf 1130522263658627092) (lf 1564843) (lf 1564843)) (node (lf 16980353237) (lf 1044916484389994516) (lf 16980353237) (lf 16980353237)) (lf 3293509)) (node (node (lf 1351717) (lf 86868935376926) (lf 1351717) (lf 1351717)) (node (lf 125908377182341) (lf 140750642962500) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449927751) (lf 1071975465952673824) (lf 7449927751) (lf 7449927751)) (lf 13087473688))) (node (node (node (lf 4899086345) (lf 864770300809052176) (lf 4899086345) (lf 4899086345)) (node (lf 7583686701) (lf 7084369478396991160372) (lf 7583686701) (lf 7583686701)) (node (lf 134704738771155) (lf 118753161641992) (lf 134704738771155) (lf 134704738771155)) (node (lf 134706483601589) (lf 9003056050843736145988) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14161207443) (lf 9298113859841822457880) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 85221680726024) (lf 135802102669463) (lf 135802102669463)) (node (lf 48933972287513) (lf 8707754992490189996044) (lf 48933972287513) (lf 48933972287513)) (lf 141304157438144)) (node (node (lf 31338296188937) (lf 123158187999296) (lf 31338296188937) (lf 31338296188937)) (node (lf 12953559221) (lf 127553751547936) (lf 12953559221) (lf 12953559221)) (node (lf 123160269340830) (lf 1153049057888632852) (lf 123160269340830) (lf 123160269340830)) (lf 3424597)) (node (node (lf 1035927981531652258) (lf 8264925065921484406828) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729259987013) (lf 1130537661385048152) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584161865) (lf 9076545771971115532324) (lf 7584161865) (lf 7584161865)) (lf 878296495940796446))) (node (node (node (lf 95117487743115) (lf 10201186328) (lf 95117487743115) (lf 95117487743115)) (node (lf 7583834129) (lf 963869283820683316) (lf 7583834129) (lf 7583834129)) (node (lf 9002984002601856041108) (lf 972868784883023880) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 135805189939383) (lf 9003056051943247773766) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 954862087250813074) (lf 138549069316126) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 466999) (lf 118757658394632) (lf 466999) (lf 466999)) (node (lf 761931) (lf 7969741115451901263886) (lf 761931) (lf 761931)) (lf 3277077)) (node (node (lf 1269907) (lf 14227767374) (lf 1269907) (lf 1269907)) (node (lf 516127) (lf 1130504672680280102) (lf 516127) (lf 516127)) (node (lf 1892581) (lf 8560181045397803286550) (lf 1892581) (lf 1892581)) (lf 3514795)) (node (node (lf 3825508361) (lf 7896125292435443646508) (lf 3825508361) (lf 3825508361)) (node (lf 12249124504285601153092) (lf 1108016358136594459) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 68727060930637) (lf 1153055656032239652) (lf 68727060930637) (lf 68727060930637)) (lf 878301994975412276)))) (node (node (node (node (lf 7158066364012550996100) (lf 9664266256) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403915789) (lf 7527136368864564609070) (lf 59926403915789) (lf 59926403915789)) (node (lf 12322920488879339946054) (lf 1044913185854963720) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7449731119) (lf 1153029269094957112) (lf 7449731119) (lf 7449731119))) (node (node (lf 87420906365063) (lf 7822203197156533583896) (lf 87420906365063) (lf 87420906365063)) (node (lf 103916265447573) (lf 105560633098304) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441649815) (lf 1062958370958917640) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693417238545760312) (lf 1153056759033544792) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 118208171532435) (lf 117659421818926) (lf 118208171532435) (lf 118208171532435)) (node (lf 516157) (lf 1062934733606715404) (lf 516157) (lf 516157)) (node (lf 9224371956932425629850) (lf 1153049057485979662) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3359035)) (node (node (lf 53328528744465) (lf 7822194193255813709854) (lf 53328528744465) (lf 53328528744465)) (node (lf 565315) (lf 891820488761327684) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 140749836845088) (lf 15638241477) (lf 15638241477)) (lf 3391869))) (node (node (node (lf 1543626759) (lf 9297933711458680799248) (lf 1543626759) (lf 1543626759)) (node (lf 96218744414351) (lf 1008901980485697582) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309215443) (lf 882787994900283400) (lf 16309215443) (lf 16309215443)) (node (lf 16443662515) (lf 7969885260326791331908) (lf 16443662515) (lf 16443662515))) (node (node (lf 2214731791) (lf 8265006119719660945432) (lf 2214731791) (lf 2214731791)) (node (lf 93696104730989123407855654) (lf 963882477960216652) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973401685) (lf 140753326931976) (lf 5973401685) (lf 5973401685)) (lf 9335178535360133824700)) (node (node (lf 48929945346069) (lf 112162400469046) (lf 48929945346069) (lf 48929945346069)) (node (lf 1466523) (lf 85222217744406) (lf 1466523) (lf 1466523)) (node (lf 6510338127) (lf 8781397857995132813332) (lf 6510338127) (lf 6510338127)) (lf 3342663)) (node (node (lf 810742502000967812) (lf 86868935426078) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1026937276495052932) (lf 1044943975603830854) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257863) (lf 1071984262045827104) (lf 15638257863) (lf 15638257863)) (lf 13087653934))) (node (node (node (lf 11476770955) (lf 79172354031632) (lf 11476770955) (lf 11476770955)) (node (lf 4362461201) (lf 7527136372163099492404) (lf 4362461201) (lf 4362461201)) (node (lf 134704470319253) (lf 134148203479048) (lf 134704470319253) (lf 134704470319253)) (node (lf 134705544077493) (lf 1153051260133146692) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 46732801155093) (lf 94568603549726) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651925158) (lf 137998775795720) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973286937) (lf 8707908114877520871436) (lf 5973286937) (lf 5973286937)) (lf 3449251)) (node (node (lf 84628054252200188107210772) (lf 639048) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16980091061) (lf 17181138976) (lf 16980091061) (lf 16980091061)) (node (lf 12986944728738600517664) (lf 882787994900365334) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3490135)) (node (node (lf 319525) (lf 810742498443296812) (lf 319525) (lf 319525)) (node (lf 57729259986953) (lf 1062977065811017832) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638249700) (lf 8560181053094384680996) (lf 15638249700) (lf 15638249700)) (lf 107212987498526))) (node (node (node (lf 112711552868493) (lf 10201464856) (lf 112711552868493) (lf 112711552868493)) (node (lf 12148170899) (lf 7896071254737473241142) (lf 12148170899) (lf 12148170899)) (node (lf 65426915254343) (lf 140748628738056) (lf 65426915254343) (lf 65426915254343)) (node (lf 1112522164304265398) (lf 1153051260267364422) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1237015) (lf 105564659515436) (lf 1237015) (lf 1237015)) (node (lf 4362543157) (lf 129752774836232) (lf 4362543157) (lf 4362543157)) (node (lf 680011) (lf 8560117990604973473806) (lf 680011) (lf 680011)) (lf 3440927)) (node (node (lf 86441664369572614550798358) (lf 16912449614) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819292335) (lf 1130522264866586662) (lf 12819292335) (lf 12819292335)) (node (lf 1876131) (lf 9076770944255903072278) (lf 1876131) (lf 1876131)) (lf 3178861)) (node (node (lf 860217) (lf 1135001672419491884) (lf 860217) (lf 860217)) (node (lf 12249124504285601103884) (lf 1130538762775740532) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 110016382146554406048989228) (lf 8560262118987189125158) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 13087146062))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 6715299469142098378768) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745468587) (lf 810743595673223214) (lf 11745468587) (lf 11745468587)) (node (lf 130305886871693) (lf 738667307118723080) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307497500845) (lf 8781695105466144456742) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 918828891447050372) (lf 711652309242986520) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1482805) (lf 963870381587415094) (lf 1482805) (lf 1482805)) (node (lf 103366625961301253300994070) (lf 1107986671322202120) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986815065) (lf 8707908156658962727000) (lf 7986815065) (lf 7986815065))) (node (node (lf 84022336846697872777953286) (lf 117659287601196) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362543129) (lf 138005219033096) (lf 4362543129) (lf 4362543129)) (node (lf 2056413) (lf 8781532962685419290638) (lf 2056413) (lf 2056413)) (lf 3211553)) (node (node (lf 999886538786652302) (lf 123159664394326) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362575929) (lf 1130537658029604902) (lf 4362575929) (lf 4362575929)) (node (lf 1990891) (lf 828752495148040224) (lf 1990891) (lf 1990891)) (lf 3482023))) (node (node (node (lf 4630618117) (lf 9664593936) (lf 4630618117) (lf 4630618117)) (node (lf 846771849111306380) (lf 95662746697774) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15101173905) (lf 747678904554258440) (lf 15101173905) (lf 15101173905)) (node (lf 16040902830) (lf 8781623057767711047736) (lf 16040902830) (lf 16040902830))) (node (node (lf 6420178585566483398790) (lf 7084360455804573614104) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702322458773) (lf 7516831816) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804653068487) (lf 1062968266563715080) (lf 135804653068487) (lf 135804653068487)) (node (lf 1711436585663037532) (lf 9076897090125446414440) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 118209782145159) (lf 105565196386356) (lf 118209782145159) (lf 118209782145159)) (node (lf 11584834534455200006170) (lf 1071941932995690510) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6241820749) (lf 675621310113693716) (lf 6241820749) (lf 6241820749)) (lf 3408193)) (node (node (lf 87046201075363972919787536) (lf 783713204097630238) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1728707) (lf 1044942876092203076) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 972886377069330464) (lf 16443547845) (lf 16443547845)) (lf 3359103))) (node (node (node (lf 11208351879) (lf 7822230214356251344912) (lf 11208351879) (lf 11208351879)) (node (lf 1071952929991475342) (lf 954858786031042606) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327403610181) (lf 1107967979624251400) (lf 64327403610181) (lf 64327403610181)) (node (lf 2007157) (lf 1153030369411907652) (lf 2007157) (lf 2007157))) (node (node (lf 9731956877) (lf 954846689524039704) (lf 9731956877) (lf 9731956877)) (node (lf 101717107957911) (lf 138546787516494) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973401673) (lf 639588115048153100) (lf 5973401673) (lf 5973401673)) (lf 1720439936224313406)) (node (node (lf 48929945346057) (lf 12214730806) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548349) (lf 140747891458070) (lf 1548349) (lf 1548349)) (node (lf 6376054815) (lf 8560262109091584475156) (lf 6376054815) (lf 6376054815)) (lf 3490125)) (node (node (lf 1368103) (lf 963857189192777758) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 1107994370387132486) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 140753863868448) (lf 16577781959) (lf 16577781959)) (lf 13691805772))) (node (node (node (lf 7453250302387237781643) (lf 94568200896536) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 925741) (lf 954862082686779444) (lf 925741) (lf 925741)) (node (lf 134704738771093) (lf 972867685371379720) (lf 134704738771093) (lf 134704738771093)) (node (lf 1135041811574325428) (lf 8560262136579375169606) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 117110136283283) (lf 10603790366) (lf 117110136283283) (lf 117110136283283)) (node (lf 3825655861) (lf 137999849668616) (lf 3825655861) (lf 3825655861)) (node (lf 123159866687700) (lf 747675606019473422) (lf 123159866687700) (lf 123159866687700)) (lf 3195149)) (node (node (lf 118757524684948) (lf 16912449608) (lf 118757524684948) (lf 118757524684948)) (node (lf 4362592287) (lf 882795697320525860) (lf 4362592287) (lf 4362592287)) (node (lf 17248821471) (lf 140747554947094) (lf 17248821471) (lf 17248821471)) (lf 3539291)) (node (node (lf 319497) (lf 864785691690139692) (lf 319497) (lf 319497)) (node (lf 1663051) (lf 1130537662458789992) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 8707908128071660404772) (lf 16040960235) (lf 16040960235)) (lf 878300894926897196)))) (node (node (node (node (lf 1335429) (lf 684626315713904656) (lf 1335429) (lf 1335429)) (node (lf 15772016811) (lf 819750794927980590) (lf 15772016811) (lf 15772016811)) (node (lf 15906480269) (lf 1044912086343319560) (lf 15906480269) (lf 15906480269)) (node (lf 1067481769849749676) (lf 8781713119864653971494) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 43432789811215) (lf 7895981166252251250712) (lf 43432789811215) (lf 43432789811215)) (node (lf 93091568025198314593222676) (lf 963870383332311094) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103367511432038389123694614) (lf 1044942872669356040) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7852597305) (lf 1153049062452035672) (lf 7852597305) (lf 7852597305))) (node (node (lf 87421443301511) (lf 98967723868206) (lf 87421443301511) (lf 87421443301511)) (node (lf 106115288719513) (lf 1130484879725854732) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056415) (lf 8781623034677966864398) (lf 2056415) (lf 2056415)) (lf 3326247)) (node (node (lf 18144022437905) (lf 138553498501216) (lf 18144022437905) (lf 18144022437905)) (node (lf 141300197728441) (lf 1130512370469748792) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315726437) (lf 972868784883023904) (lf 7315726437) (lf 7315726437)) (lf 3424633))) (node (node (node (lf 13221601413) (lf 7084261372214724771856) (lf 13221601413) (lf 13221601413)) (node (lf 8707709974640019669132) (lf 1135002771931070510) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1835152) (lf 1044916484389896200) (lf 1835152) (lf 1835152)) (node (lf 7584211049) (lf 9003056044246666379320) (lf 7584211049) (lf 7584211049))) (node (node (lf 783713206245908614) (lf 7822239225953552613400) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 9002839869819446395028) (lf 1008923970718318664) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571222) (lf 1062977062656868360) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14020088509751603462204) (lf 1153055660864077932) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 7896026202252887867526) (lf 116560312827956) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548443) (lf 1130494775867523092) (lf 1548443) (lf 1548443)) (node (lf 15101305037) (lf 1153003977911222292) (lf 15101305037) (lf 15101305037)) (lf 3178821)) (node (node (lf 1368227) (lf 819742001116659742) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 1130534361507938372) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 140750776483872) (lf 1892455) (lf 1892455)) (lf 3473791))) (node (node (node (lf 13356032135) (lf 864770298527350800) (lf 13356032135) (lf 13356032135)) (node (lf 385069) (lf 9298122879135705120814) (lf 385069) (lf 385069)) (node (lf 102762089264516544363790356) (lf 101158828113928) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727329169461) (lf 1153040265016705092) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12013707411) (lf 7896161310237346398232) (lf 12013707411) (lf 12013707411)) (node (lf 135802505339063) (lf 1135024762163953750) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288981) (lf 1098955282677235724) (lf 6510288981) (lf 6510288981)) (lf 141304157438144)) (node (node (lf 31337759285257) (lf 12885540928) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094074925) (lf 138001863180320) (lf 4094074925) (lf 4094074925)) (node (lf 15101321431) (lf 1153040261795479572) (lf 15101321431) (lf 15101321431)) (lf 3457359)) (node (node (lf 127005875364007) (lf 7527055302971760164908) (lf 127005875364007) (lf 127005875364007)) (node (lf 126457193447558) (lf 1044953871208480856) (lf 126457193447558) (lf 126457193447558)) (node (lf 1908841) (lf 8707610890496253411364) (lf 1908841) (lf 1908841)) (lf 15033983072))) (node (node (node (lf 81000834017446539126980612) (lf 105563317338136) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 532497) (lf 9298077846437966217268) (lf 532497) (lf 532497)) (node (lf 9003002018649834406084) (lf 1107975676205760520) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986667575) (lf 1153040265150922822) (lf 7986667575) (lf 7986667575))) (node (node (lf 117110136283269) (lf 117658348077086) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953558553) (lf 138001863180296) (lf 35737953558553) (lf 35737953558553)) (node (lf 123159866671256) (lf 140747018076174) (lf 123159866671256) (lf 123159866671256)) (lf 3211535)) (node (node (lf 253979) (lf 123158993305676) (lf 253979) (lf 253979)) (node (lf 516151) (lf 1071946881670430756) (lf 516151) (lf 516151)) (node (lf 1153045214564942040) (lf 8560172038198548529174) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3440993)) (node (node (lf 466981) (lf 94565516771372) (lf 466981) (lf 466981)) (node (lf 1053954476615417994) (lf 140754334580840) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15772246187) (lf 1153049058962374692) (lf 15772246187) (lf 15772246187)) (lf 878300895061114926)))) (node (node (node (node (lf 1335431) (lf 98965710602256) (lf 1335431) (lf 1335431)) (node (lf 3020201997) (lf 819750797209681966) (lf 3020201997) (lf 3020201997)) (node (lf 61028197556295) (lf 738668406630367240) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584211023) (lf 1153055656166457382) (lf 7584211023) (lf 7584211023))) (node (node (lf 81605370723237347941498886) (lf 7084333434206809341976) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 134702322573477) (lf 7896125303430559924288) (lf 134702322573477) (lf 134702322573477)) (node (lf 122610110881991) (lf 140750642249736) (lf 122610110881991) (lf 122610110881991)) (node (lf 1693418338862825528) (lf 1153052360986968152) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 118207768879239) (lf 112161863598126) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717040857240) (lf 828747552983023628) (lf 101717040857240) (lf 101717040857240)) (node (lf 1728667) (lf 8781695092272004923406) (lf 1728667) (lf 1728667)) (lf 3408183)) (node (node (lf 53328528793617) (lf 7084324430306089467934) (lf 53328528793617) (lf 53328528793617)) (node (lf 140750441922748) (lf 1071957876786708536) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852564549) (lf 1044936275599491104) (lf 7852564549) (lf 7852564549)) (lf 3187075))) (node (node (node (lf 882795696851353733) (lf 7084324422609508073488) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 7449468967) (lf 9298077843139431333934) (lf 7449468967) (lf 7449468967)) (node (lf 14430150867) (lf 140747420631048) (lf 14430150867) (lf 14430150867)) (node (lf 7986913395) (lf 9076870042139403075640) (lf 7986913395) (lf 7986913395))) (node (node (lf 1140973581) (lf 864774696573861912) (lf 1140973581) (lf 1140973581)) (node (lf 65424767508503) (lf 112157702864972) (lf 65424767508503) (lf 65424767508503)) (node (lf 1777753) (lf 140753058463752) (lf 1777753) (lf 1777753)) (lf 9445872513900345131228)) (node (node (lf 18143619768341) (lf 138550545711156) (lf 18143619768341) (lf 18143619768341)) (node (lf 1564827) (lf 1044920335634071572) (lf 1564827) (lf 1564827)) (node (lf 16980353229) (lf 1062930883167911956) (lf 16980353229) (lf 16980353229)) (lf 3162439)) (node (node (lf 3557138469) (lf 918821192918990878) (lf 3557138469) (lf 3557138469)) (node (lf 1026937276964839618) (lf 140754334285892) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 6912794663) (lf 1098997064119549984) (lf 6912794663) (lf 6912794663)) (lf 13087522846))) (node (node (node (lf 4899151881) (lf 918813496337596432) (lf 4899151881) (lf 4899151881)) (node (lf 532527) (lf 819754093462863924) (lf 532527) (lf 532527)) (node (lf 119311307530389) (lf 127550328406024) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104664461525) (lf 9076843027138708570180) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14161436819) (lf 963853890657894424) (lf 14161436819) (lf 14161436819)) (node (lf 135801968418967) (lf 137998238859272) (lf 135801968418967) (lf 135801968418967)) (node (lf 5973385241) (lf 1153030365653811212) (lf 5973385241) (lf 5973385241)) (lf 3187075)) (node (node (lf 48930482233353) (lf 12885819456) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953559213) (lf 138004279394336) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 1153055654958497812) (lf 1843297) (lf 1843297)) (lf 3359063)) (node (node (lf 1035923583015338118) (lf 783720900679024684) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 40136939708425) (lf 1108004263508508699) (lf 40136939708425) (lf 40136939708425)) (node (lf 860233) (lf 1153012775078117412) (lf 860233) (lf 860233)) (lf 878297595452440606))) (node (node (node (lf 112709673787531) (lf 116558433779736) (lf 112709673787531) (lf 112709673787531)) (node (lf 1466419) (lf 1135006070466281524) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 1044926379994693640) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 135805928259798) (lf 9076843028238220197958) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 7822230218758660702340) (lf 95669054717996) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3825655833) (lf 138003205521416) (lf 3825655833) (lf 3825655833)) (node (lf 761883) (lf 8560036925811680657422) (lf 761883) (lf 761883)) (lf 3162391)) (node (node (lf 1269899) (lf 14362001486) (lf 1269899) (lf 1269899)) (node (lf 12953575607) (lf 882796796832153638) (lf 12953575607) (lf 12953575607)) (node (lf 1925349) (lf 1153030366324899862) (lf 1925349) (lf 1925349)) (lf 3539297)) (node (node (lf 7046897701) (lf 918828889500385324) (lf 7046897701) (lf 7046897701)) (node (lf 12249052438445024641036) (lf 1108016360619688046) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 68727060930605) (lf 1153056755543883812) (lf 68727060930605) (lf 68727060930605)) (lf 107214463942708)))) (node (node (node (node (lf 1089541) (lf 9664315408) (lf 1089541) (lf 1089541)) (node (lf 130303739125925) (lf 864786791201767470) (lf 130303739125925) (lf 130303739125925)) (node (lf 12322848423038629232654) (lf 1098956382188716040) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16040935654) (lf 8560181064089500958776) (lf 16040935654) (lf 16040935654))) (node (node (lf 96216999387271) (lf 7895990173451506008088) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702859493557) (lf 9298113881832055013440) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804250415255) (lf 1071965570347876360) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072827) (lf 9076861061328427384936) (lf 2072827) (lf 2072827))) (node (node (lf 118209782145171) (lf 123156980039726) (lf 118209782145171) (lf 118209782145171)) (node (lf 499763) (lf 1071941932861472780) (lf 499763) (lf 499763)) (node (lf 1810525) (lf 9003083042754686468110) (lf 1810525) (lf 1810525)) (lf 3391803)) (node (node (lf 53330676293657) (lf 7895981169550786134046) (lf 53330676293657) (lf 53330676293657)) (node (lf 581699) (lf 1130512371275055172) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 891820483057057824) (lf 15638241445) (lf 15638241445)) (lf 3416479))) (node (node (node (lf 4764852231) (lf 7084333429808762830864) (lf 4764852231) (lf 4764852231)) (node (lf 131403384971407) (lf 95665028448302) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430134419) (lf 972859988789870600) (lf 14430134419) (lf 14430134419)) (node (lf 16577880275) (lf 8560181070686570725444) (lf 16577880275) (lf 16577880275))) (node (node (lf 18143082815497) (lf 9298023787849274884120) (lf 18143082815497) (lf 18143082815497)) (node (lf 93696104730989123407855638) (lf 1135019264605814860) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106603545) (lf 1108016358136594440) (lf 48934106603545) (lf 48934106603545)) (lf 210014640652382)) (node (node (lf 18143619768329) (lf 12214452278) (lf 18143619768329) (lf 18143619768329)) (node (lf 2056371) (lf 738675561106538518) (lf 2056371) (lf 2056371)) (node (lf 794719) (lf 7969822183543728963604) (lf 794719) (lf 794719)) (lf 3375437)) (node (node (lf 1026919682631049378) (lf 1134993975838097438) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8412670172895966150788) (lf 1130531063107223622) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257831) (lf 1099005860212703264) (lf 15638257831) (lf 15638257831)) (lf 13087703092))) (node (node (node (lf 13624254603) (lf 1134986279256702992) (lf 13624254603) (lf 13624254603)) (node (lf 7583834159) (lf 7822284277342989189172) (lf 7583834159) (lf 7583834159)) (node (lf 134705007239381) (lf 135247849324552) (lf 134705007239381) (lf 134705007239381)) (node (lf 1135041812513980628) (lf 9076870048736472842308) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10182981059645284720658) (lf 95668115193886) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 9076653869361651925142) (lf 10402136072) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622509781) (lf 9003056020057410568204) (lf 123709622509781) (lf 123709622509781)) (lf 3482023)) (node (node (lf 101715094462613) (lf 14227767368) (lf 101715094462613) (lf 101715094462613)) (node (lf 16980091053) (lf 17181925408) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457348640) (lf 972859988789952534) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3359067)) (node (node (lf 3825524773) (lf 9297969755648862617644) (lf 3825524773) (lf 3825524773)) (node (lf 57730333745221) (lf 1130533264412213352) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638249700) (lf 1153030367264423972) (lf 15638249700) (lf 15638249700)) (lf 107212987547678))) (node (node (node (lf 112711552835717) (lf 138548666662936) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308936883) (lf 100060793208886) (lf 16308936883) (lf 16308936883)) (node (lf 65426915254295) (lf 882806686598234120) (lf 65426915254295) (lf 65426915254295)) (node (lf 135805122822326) (lf 9076870049835984470086) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 30238650343447) (lf 11543314476) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825639449) (lf 138004547862536) (lf 3825639449) (lf 3825639449)) (node (lf 12765570287955020955674) (lf 8781478919489890746382) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3473695)) (node (node (lf 86441664369572614550798350) (lf 117661971955796) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819292319) (lf 1044926383417786406) (lf 12819292319) (lf 12819292319)) (node (lf 1925351) (lf 1153040261929697302) (lf 1925351) (lf 1925351)) (lf 3309933)) (node (node (lf 860169) (lf 954857686519414828) (lf 860169) (lf 860169)) (node (lf 13758980293) (lf 140754334679156) (lf 13758980293) (lf 13758980293)) (node (lf 139104127639757) (lf 8707836071577133973542) (lf 139104127639757) (lf 139104127639757)) (lf 963886881576763476))))))
set_option maxRecDepth 524288 in
private def p28853 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x128428e4fdb823205aa7ecc63d068907660d781d89faf16f47de4fd58036021a7e9c5e70c1d3f4616981d8896712cc3054fcf841e0d127e6c5bf08d13f2e23280f29f931cc439c40f788ce0a9407b46298b821e9c2c386289f8f126424a851c8967161c32f44b18962142c2594f4f809e3d3a3c4c437095d1c2e1d0870a8de31e243784fc5801a002409443cf801204aa1e5c3a307950ace02483ce855f0acc19582ae9f8705bc29f83750d863b0c0be4f37809e3cda7e0c1130aa612ba7dfc49b07953ef62ce85d882b704c469881511b2904c60a7815b1a6504b609880150259361e7de8d871b1607d46cb4d8783f208046c34fbd98ae313c0fb8c4a9f7706b401681bc8ccf0c2418288a68cc7033407846138cce15e433146118c2615dc3084a9f8c96193454f41c58b5607127dcc45b0a393ede2f386209f6b016c0404fb38c7219820c5c32f065215440c54fb1859e0b241a24d1986fa0b6a67ecd1919f93ebe2ba85770c4133f667d8cfd0d1a340268ccd190d261a3c6884d199a1a1a4468c4fad899e21da7d5c29901e119fe34f86ce8cf719ec2c0867e9f5318243654ef182e63bc428e41db8b92076a7d2c3791e851ece19a82288db71b6c7d247218f660c9c39687209f4f0afc3c8c7ad0e331e4438c4fa590f6063c4784fa38cf219dc16c84ac9f430b5425646bb8d7606840ce886e9f3f3e7c0cd819510c93e7e437818f11c93e7602d80829f3710e43224f9980b602a27cbc1b10412007274cc3790721005e00b858c9c7316dc1e2c39f078938ae71c868f0d1a38aa71cce390d263a627cac5c30c3d3e4e1cf8043078d3e4613d83449f1f1a143418e229f1b06bc2e2858c90c3035424a844090930cbc28e484790c22124324884690c3192c32688609f17005400d80a89f13081c1214f878f421d563c887548f1f1e8434c86dd8dba1e3a1d6c39d07591cde3cb87369b0b36146c881dd1b1536160f981e91b093e164a588e7032221c2694c149027e055469446238486188a595cb55166e052457c4ad996562b6c09b8ad89657052409f8b2a9f0716e42ec4f818d4218ec28e40898cb61ae2042c0850016022276dc37f1db53dfe0b7836d01fe05f27bec16f06e2024c0bf4f7b8cae19442c64f798cd61afa394c3530bf61ab21fec7730eea1ca20c4c17303110fe61fc84f507f9133629084cd0ab53dde244875b0df93dd643e818f11e51b6e0ce819710c91aee43d819b12a90e6e29b86ba81f71a7c35c86bb0c7216842c640f581ea003407d439987360ca41cc46d980660ee2003c0070db61b627b9c5ed07dd0f4602683d09ee3157c7b7c6c51edb3b043b546f98f221be21e8c3a30952171c1e84f6b8b3a0eda2eec59f0bb911a60d782d103b1116622c84690a3919f616c867c9ed30a0c1a24d1b9ece346c68986931a053d9e7b38d0d0d1233ea7b3c68b0d0e33f21e6c3a307993d961d081ad006a00727b1c4370a392ca61038226964f2ca4593851c8ed316ac01a83ba8e6b1da439a467d8c7219f21e6c49d07993d862de8f569ebf033c1a24f5d80620a9c07b406782ee019a7adc06301513d661d183cc9eaf0e8c1e74f558b863d4e2e582449e9f0e8c7a74f47803604ca37dcf470df53b5e30a8248883f107c37fc6df0dfd1d3e76b874e9ea3179c30f4f4f8b960f3a7a6c5c903b13d2e0d781da9e9303340944f478f521daa7a2c0e501d600727a1c20704913d0629984709e7f0e8c1e84f3d9e6a157a79dc3a30b960f42399c43708ed1ba639987890dd11d263d487488deb1e0437a47138c72197a370c6e10e253ce634f86ba8e631e643984f378b9607623abc7a90ead1b7e36f874e9e6b1e743b6475d8eea1d723adc6dd0eb51c6e3ae87750e353cce29b84149e630d5c77e4f2f82e605dc0544f2d84c22072795c64b06a21aaa794c5e70c193c9e4b2827310393c962e08f130cf13c8e2e0861e9e43081c1224f1f8b76176278ec59b0cc23c6e2c085d89e3315d433c4f1789ae2aaa2f1c5e30d1a1a3c6ca45e39b2e1a446d845e18bc215d42f14f159b3236dc3498dbe9e2716042c3861e9e2315d42bb861e9e1f152476847a78b8219e23c1c7a70f521e0a786c5b90bc11e1636f87849e171b0c784cec10f353c1e2a486170d7d3c161ab83909e070c4475d4f01863e0afa126c2e10676093277fc1b103660d1277ec20704593ade75b86c49df71a143418d949df30fb428e4ef78d3e0d7c30486bc8e2b1a0c3408db08dc71b8c38a82be9dbf0d8c76f4ef5881e08a2779c0a503153bc606a81888e231e7c3884eef874a0e9c28e4eed886a1222775c07f037208ba774c2911dc93b9e13d8ee5840e0d6c1a24ee38f3a1c9a770c35b04593b7e13c82be9dbb03b40b64edb82e604440c44ed98b361762385c5a70779189e3cb870a8c4b18942bf8626815f023c76240ad815a004c057472b8dc21caa360c6190cda1b023bcc6170a9219b435f46d78dae1de42b94ed78f0e1eba76ac6191da715343624ed18c2e1b12767c0cd00393b360b9818a9d9710dc239479d8f3e1e72764c7251d8f1ea437d4ec58a9605bc30b83750d8a05fc761c7b10e031dd43804ec18f521e9a16ec32b05b93afe3d387af0dc61b7c3cd874f0d5a3af627a84229d770d541c84eb986b608a275bc7a70f521c922b1c53d0abd15862b184f10ac117c62f883410a39) (ReplayFast.packedGroup 6 0x109c2f0907320f20e3c1bb87a9210e416c68688f2a0ff1e8436e869c9a1b3434844907f05a2081c6fe82351241421e21385e120e641e436483770f5218444c8908720b642241688dfd03ce329283fcbd1179e3f7c844507986ee0e5c1cc835706b20c3c83f856f0a5a231483c50899a1a36c40bd8d78a10f26dc4da89a10bae17ec743507f8a9e420483cc611132225c47478e930bf6419a83ac3ef0a3941ce83b85e106ee109c063907120ea1b242b5856720e60d5c1c8830f20fe41e2842c2270416182a841c5d715553c5e239846f11a700cc77948c59e2e231426988d29e2f137478b50538062414a840d081118a131c46b508189961374558507fa0fa08b41158061041616a41a083ef1f02198283ec5a10cc241ee2c3860aa0f325944c8893510fa015c2eb864b196541ce21385e120e241d42b6907320ef0ddc1858ebaa0e741d4364861120e60c3c0b5811920b225944bd893513120c042eb83c31c3d41d61bb839707320d5c1ac830f0c2241ce4b2890b132221f402b85d70bf632ba838c42712e141be01881bca0db0dd40c086c320d703f433482dea0d3175c55250678bae27ba832c61d13ad418e4eb809313f54186563809314a5417e2cf81bea0bb175c553505b8bae259282cc04d1eb1415e1bb830f0729201640588050126200a767c0451d9d415606782849fdb011c7f64f5d88ce3d72083c045020e04ca829c0d101e141462a98188a09f012480145978896165a3ccc0470f3140fe2d5903ea06b00c481a504d8aa63b327eacfd501f1412e31e8284a09300ac07c400582f60012234c04b08d1411e01885a9054e070a822c02f0771410e1bb8f029ee7017c7b950418b0e15dc332503f806a0ef224bc4970922147281ec40d1f3940ee23286d8a07316ac3bd50378b3a1dea7c7c0331f1d1dee017877a8ec70fec3a2c7450ec540d62cf90338542070a74fc5bd0565384613d82de9be3172c0eb4cbb997638440f88df09c2332ec74f81e71c213a7e65d81ff201a3a7a818c5bf0bb540be2d481c2a05b09ec1be82dea057140425750298aea3d5a37bc35b1df91bb60768eca807b043406c4005807a1bb437b80050129409e0bd8810a04b16ac0e1502386ae0e44810c3350459407e2d581c09fdb09042e28f4a8f3309043cc446188c23fb233ec5c90cf93fae187839080bb08842f5805c87270ddc1c94fe7807e3fac11c8fe6a03b09ec154428385063e6a384c20f0b191bce38486f2a03711b41df42118afe182a02ec05d042140661bd83968dd3165402c8027043601bc37483aca02f142c23850158dda0252809c5310d6d4046163812ea01714b423849b381ce03622cbc597075d26b64d689b301fe2a024d6c103020226b27fbc32905c13f261bd81848bbf16ec2ef4dc983d237227d5cfc9078d3e8e2a881869f1f11b4385424d86fa09327bcc4c309b6230278ac5990bb13bce2d183ba80db01b437386ee9dbf3c4c7ff47a98aa23b320d4c5b91ea1009602c802500da06a438486ea8f3f07946e647998b8a075a3c3ceef1fed1e062e48fa28be31a8c2f845e38bc63c523bdc3a1201503de0b180f68bfb18b42fe4775819e3eaa0aac6811f1d04c60aa813081131a7c04447738a8a3de20bfc16f02fd1d9e1728ede830305bc0c0417d82de05f20e5c1ab03950f1e1cf83c68e5b0e0477947038e5a1c0a3b0c7750ec11d963ba87728ea31dd43a847478eea1d1a3a2c7870e891c7e3cf871e864f1e7c19347418f3e1d023afc7a90ebd1c263c087088dcf1e6437345738ef615ca27fc76709fd1d8e3b184fe8ebf1d7c27f47618eca13fa38fc76109fd0c9e38f8326a01f170c1e54feb807e3faa159c3a3056507160d681c49f371a847cd4861874e218271cc0431c713dce1d28f7287371a7c1cd4f7d8a963df236cc3a10db13c161bc8f04879b01341e64f6b87423daa806c5bf0bb903660ba80d88c8b1a843224211836208420ebc1af03ad07560d781d487df0e941f741c3835a070a0dfc1ad037d07060d681c083a706bc0e943b987420ee21dfc3a1077d1ae634f86b88d6f1a7c35b428583660a12220c3a7088106f60d681bc830f05cc0c3418d82e606320c2c17303091af634f86bc87770e841dd43b787420eda7a6c04b1e993f360258fcc8ed30e843b44ef78a6e3bda805c40d077540263368818a00f10dc255423182120072115c22b065a08c2802c01b0101400e2e18f569dcf179c30544138b46104a391c37d1dcd1c3e391870ea0030b141a24fff8b8219da7fec06301553dc629f8f709e9b06bc16c8f4c9ff706bc16985c903a93f460d78fd09f7f171c7df4ff98eda1d4e3cf87529fef3e0428e80d508813cee0278f3a9f73034428e446b88d63ee21d7c39d075d076e02581af05b2076a7fac1af1fe93cde0d782d31e6d3fd61688f369fe7012479f4fd18b923f427f8c5c90ced3fbe2f4851c9fbb129c7ee4fed88ae14723cbc53308e51bb63cb86ec8bfb086c2ca83f30bf9041e00d80b0800b0014083471d8f521c741934feb8b6a106c1e24fe98c7219e223cc1af1e6d11d623a850308f10ef61d083bc9fcf025c378873a9fcb0cec12145df8bbe15e433b4fe386ee0b6c19583908def1e5c37b44138742104a14ec2a508ce1992149c29d05260d122fec5e50bf93f862c1858500393f7e1638344882700bc20983ba9fbb)) (q (ReplayFast.packedGroup 6 0x23cc46289470a9a41924d7c0690be608b2462c2a70ad60e642968569062223145eb42a7842a343421382a720d215b42b38f0b20e242045448a8514b626bc2a483e91e560dec3cd87a90e92022c05084230c3a285a840d07106de19b4840854914e226f413c8f2b05d60dec0c4879b01fa1b8a849c61d0d893c2e838816f06ea1534849908114b62a3c795866b1e15424e838908115122a1452d83e91e561e6c760875f0d8a1b0c21986150c3a19a450b84ab21070de41038479048942068389065a0ca421a834c2a7042a0d5c213909d203241a220fc54b020a0f0c20f8180954b2a9420e506986ae0e5c1b0906920e314ac4b8506991e627fc2a686c520cb24d482ec7ab20b71e7479542a7854e08541ab909d0bc2189482d8ea513ff27fc4bd4bd78bc2416c74742a79a1a0a9c4a34bc78d8a1d3c21142a7a0e208541ab84271a1a15b42b382a712f60fa42958549210e1eac3a08753178e25944c183ab09a619241fa844d0be610cc1fb8ba3174201a428e822d00ca1ece2f783ee854f0a9c4bd432185620cec11442a7928e0fa429583570a9219b484387ab0e821e745e38bd70c8e1a9c35585f306421c7c2198471054a0a9c3d98390978f0ea45e385f307e92f5e2378475086610dc076871f210219ec5eb4bc787521da41fb8069045512ee10a83571a1a109c84e901920ce28d210acd0d084e08543648991097625c2549c5290c921aaa25dc52b12161ca43cd8ec1212625ea10ac21506aa3434213909d097614b404490672032189451a8bc7158e2a4c4e58ac9159e0fa42a4836d20c219c455ec423154b1d3c3634a35950a2a9455b8a35157a26dc1b685490c3a0f0c33880930d8e1d3c2124bc7884e12ec296821506aa0224833909d1a1a184433d905d0bf63ab45e3897aa0bb27944fd90650cda3aca4ffc61d124112ee2138215097615a4298907113fe0e62545ca47075628b24ffc311118a1784308905b1d0e41b448544bb842a0d5484e8d0d084e27fc25d8a85154a2adc51a8abb157a0dac2a1861d213619c484586c689773434213821506aa427454589ff132214ac48585fb12f60fa44b289471312260c1d584bb0a8619bc1e1843507ea12143ab873e93ff109c686821506aa4274545854f0ade12dc27189ff150a2adc4fb8abf146a2aec1b7866d0a920d4c30e85290c921b1c5fbcf090d5527fe5fb89910bf627944fd889113fe0dbc336854920ca0bdc32486c71ccb1a6472fc6dd0f592fde30886251d5a2b242958bc7151227ec56088cb0cda1ca432482f70f1d2f1e29585490c3a419450b87291e12421a564cac70c3a294a3a3c7470f612a2e1aa869f0d723ce432986590c8e17cc30783b70afe17a42f386790bb22b242a7856f096e2a2c5418aa5154e2aac851836f0cda0fa4293854917ea2fdc363851d0f5610cc38f4a8b95162a2455b8ac10cda0eac82e8e5695172a2c5e38a85146a19b430e90691d452f1e1f48bc69517291c545861d0cda420c7514bc78a4e0eac1fa87430eaa11342198bb50a392b261e58bc706de2b245528aa715622aac851866d07d2152429384350d8e2fd43b0c7610f612b265648ab7158219b41d58e64959342945648abd149a0eac336861d1cbd429633883c3214a391451a83ab148d2f1e5418a89142e2a3c33590a4842b343421382150a621b241ac86b91e72168430785870afe17a42f3909d215219945448a830a621a7c33c906707962a3c3358bc6a15308543648359084e14c435c8f390b42183c2c38665042a1b2429890671a1a08541ac86c90a621ae479c85a1084e183c2bf85870cf20dbc84e85e7079642ac5268a01158629d430e82050a920d3c13c866d215142ae686821506b21b2429886b91e721684213860f0afe161c33c836f213a179c2f4869f0a8a19c44bd8bc714d227bc51690a3069e09e410290a997ea429e39086c6978f2f1c852c61d078639fa5e3cbc7147d428e553861d145942761bc8396978f0f0c5e3909d0aca42862638e6ca13f0de4124509d8ade425622a851c94070f0c24642159a1a109c5019095150a2adc5368abf0a92085284dc549078619c425d8435090908561b7834f04f20bac32590870f561c443ce828b0d561aa427b8215064d425684a8990a13319c436150978cda040c15f509592f6280c49a83530bf614ac686864b0d5e1e6c7609093928e42462a4908786de19b436150678a9e419a83cc0a10f5141ce272852d0add419e26f856e9407343421389f713ca27ec50189dd0a5615241b7866d1e163caa831c0a10491389636e87a09a1b109c1bb85e11a1a15b41cb835706b21844485905b12e241b47504d0d86ee41cc2f0842720f21b242b585671a1a0e44197833106ae25c4308908720c621f41848e2320ce3894836c5fb1321418e21383770bc241dc83987a920f21b242b585671a1a0e44195832f06620d5c1968971210e184484890930f36418c2fd8e2503fa3a1a831cec11d8e27ec4d0854b06ea41b43628ed720c5424e29587291e562772848cac713962ad42a5837502d603f408c8acf078619ac361848d21171d743d85087a10e42448458ab511b6131c7ed8acea117242c29585fb0e52423c845509187ce0fa428e8aa7098e134c56184371581422e1fd806901913436187908b1a19423e3a387a4a11b16a40df508b90fa421e26e89649a1b) (ReplayFast.packedGroup 6 0x740d68b6d042e0cbc1a0822d0f711f961978341045a1f945c1910b03ba2db2885c57b03811f960ba8177035e171400e85898b12187a3f1c17502ee1f943f1801ca213086458940898a6a0d7404441978342065a883c2a3037d44162d185a108dd440e35185ed0a3944060cf8800a1ff083412450fd8a460fea329c6530cb2163287dc53f21663db42ae50f986fe154c0928188a1ef16042ba8664a1eb0dfc0888184a1e7154c0898186a1e3154c0898188a1df0dfc0908184a1db1bec2b050eb8a2614342574f8782fe379e37d855c832f065c47246af8a52193c3578f8718d5373e2f483ee98d710d425f8450849731ac6f381ed1b9d091e1258335048d1ca62918a350e5142be2a390aea1d3185c7594f858d86397c17e8f84a1cf19ac3ca50e58cd610d41f485270ec21b0a556c64b0c9a2ab2353c6a712c9434e29890d2a1c717240ea50e18a4a3caa06cc43f01b13afe2a68375011e3afa86fc3590d92415a86ec3591e71435e1ac86c9072d43362a683750ce24332353c6a721ad0e561aa83110729436e2728edca183011c0e947a1a1821e82769c3751da543663658398a1af099c47f46e18dc21a7276ac3711da90a3e1a781b706020a3a75fc6171d7e3c3a86ac3791e05434e3648f38a1a314ac35647218cda09e439086c2a0ab190482a50cf9d823b444ae50cd820a1b1c76181809daf022c76b50cb8b4a06fa833c52d20cd432629084cf0ab5431e0df85a90b4a1af2862c52b0e51430e191828c87f70fa41fd4795886a12f424446e18dc21e52860c75508a134660e68d18a17f0da480cc545203142f633590bb86d21b0a353c6a711cd3fae1bb8feaa173422c24450b78eca1e4a85acec1216714fc84350b18cda1a62857c375203142a603c90a8a15b3b04768c54b06ea3b42855c6190d8942a603a801ca14f15348434e258a521a6471286aaa14b1e0c31950a3838e0af2840c5a7077541ee0238248a0f319b43618e5f0d2d1a9e3539065129541c621d80d8a0d3073404f8242a0cb09c44b250198cd61b0a686c54b01260602683c227138f16940e146a78d4e25947828d0c8d4f271c187893b05c6259435390191a0d41861ab909ca03315341ba85d30cda1b0c3d686dd0d2e191c77b84289e5b10dc25647918f220af2683c6a7138e341c187831112763cb44b34d079a0e259a7c2c64d0d31341e683835707220ddc49d8f2d8a9a421c3d5879d12c6149479589289a0f0d5c1c883771276259c1ab8391066615341ba90870cda1eac3d6879d0e321b747968d0712c614944af80ed055a191c355831f05ea072415e4f2d8c92258c26782f50d311a9e35389649e0309e433681c9057a1c643d69086950319ac3368a808d4f0d5c353909d1a1b096c48a4abf8a9e29fe271856e8d4f15341ba89c70d4e0c3c4b28abf0d8a1b0c30b866d14fd2afe36489c70d4e0c3c188896505c61eb436e8967127624a4336864b15911a9e4b28f050a9a0dd43538abf0d891a9e3538d079e0a2452353c6c90d4e259a5ebc3e908451a9e3d5879d06ae3cb41c883330d4e109c4ad46a78a5617d479586a70c8e19244af8929159f03b41564ac98ba61a5a563c04700392afe30c8617144d2a962bc907a938f271c4384a358f4a1d942ad49c7826a064c4e38a35154a3e1255ec2f70cda421c32484d71cc92aee03e822c954b2a942138962956b14a47954aa592b6258c4b28aa50a9a0dd436287ab0f5a1ec43ce87190e022ad41cc83910d920ddc4b3893b0a5617d407f82f70cda3c043564ab586ea0b8c55a86c912ce14ac2fa8f2b0d5a24a418f9077127603fc33682be956b15341ba8397213a0ddc48a893b01fe0604049895c954b185c4ae4a85854a184a529c04d1e9128d60c7881c94171bfc21149c786ae3e124e1c5511db526d63388279214d23161ac909c8e7f0e0483c471b8986158225dc3750d86107e761817e854f171c1e542159a1a251c1538a35084e08541ab88c509761c6c22184f5054e427480c8399072e0b8c1b0906714a6022420f897a8e3725c42938982897708541ab82a7084e1cfc51a909d20320e5c1b084bb15822aec52389c307d215240498a84897708541ab8427054e231439f8a35213a40641cb836114a60e6417180890976419c4bd83e9083f107c4da89a7138e19b42a4861d07862a9220fc54b083e024c5168a0b149a19b413c81050786131c15f871b0919107e2a58a85145a107c5264a858cda187455e4a53958e2afc55a8acb14a6272c1f490670126107c567473f842a0d5c153873f072e28d636489908e7f0dec1bc8361054e109c39f86c9158e2afc4e58ac920c226de2a489af87d22f1a39fc37b06f20d8410a8357118a0a9c21389ff135e272c4db89b5137a3ce41f483ab0a9217cc39f83f4935f25ec2a6821507320d5c1bc862506f60d8419b8335088623141538d0d084e26bc03480c700f20ee44b883e9146a418479c85f307f61cfe39f8ec1150928d61f48d0708460eac3a58ab50e823ce42f983fa935f15342218227045a16944d78bd707ce0fa455f8a350d72153c1518f0b9f0219925ebc4230dbe1ebc542c66d0d8d26be04580c8918b0a9c10a8357084e147c2b5852d0a62406484e839715962b1c55f8ab513962b2419a854907d20eac83084230e961d041fa89af07ed0a9e10a83571a1a0a9c28f856b2032))) (q (q (ReplayFast.packedGroup 6 0x11a40ff81f1177a2c945a28b69073e00ec05d85a516ce003c58c80190012008402c8f8d0386070415082a304262cdc32280cb1ff608cc04b86ef0de21b9c003873b002215c41e283f10ed22e9a586c1ff16192d9e0168b6696e30d0419b8ffb20f63f4258bc033162d2dbe2eb86a696db2ef41eb8ba696cf169411181c096cb1f0c0cc87ce96a33e7c400473582ea05dc39a4afd890628ea120c24115f927ce2d389f2969b0d041978177010602140168228878b0f5c1e24b3f80960b440e94b2789c60f2a591c54d02fd2c8600480b0963f013c6f84b1d96aa07a45a54b1782ea3f2a588c1e703fe2dfa572c54d214e3b0c7bf49f58bc2003c4fa8ad5008e2b6e57281e915f127d600789f500962b6c04587ed02e603248138ade95a32b8457c49f581160d0419b8ae5048608d43f680c910291fb63f680c501862b423f6cb1101822b7a357c7ed0d5e0f541ef8bb88fdb2e745d383d917411abe3578bbc8e6b15ec2be801c83af075c5a646af87a62f3a144c0dd0d5d003e3f685e115f2003c1a089f5066e2c4c12481e71be22dfa007c7ed0bc22be458c89f5001e0d040ba832f066e05dc5de8735048a06bc58b83a10b463d94205801d044e00cc14489f30fd32f3c1ed87e8962f2ef457c8ba707ae1fa2586c1fb17251fa60b98b168e6b1fb42f08af913ea2f8458c8735035e2c745d383d70fd22c345924b1d9632003c1a08175065e05dc0b983a10b463d94205801d044e00cc14489f3179e0f6c3f480b116490a2659b8b69042e0cbc19e8be505620a2239ac7ed0bc21cd457c49f993f22c7441b825510a92c76128825f107527e641a89f910852c062b190ad0ed527e6135883e93eb003c3f689f513f22c0258bc6a716a92c067a885c50e6927e60d4800e93eb1fb400781a915f11fb6007834102ea0cbc0bb87ed13f227d47b282270fc927d68018ae107c60f744fa4ae195e20f5457649f983fe1f8c3f6834102ea0cdc0bb8f6515c22c04576862f07aa2bc45898ad5049227e2570c17702ea3d941f183dd175a2e743178ae116270d0419b817702e602c47a982b295c32eb41a0833704922c8c4fcc23912411fb60ff87ec93eb400c5ce49f388c60eda3f6c1730d4e2b7a3f4c059016e106c7f347e58bce168c205860e8fc707cc57047d58b863d423dcc5e71f191dfe2bf860e893b05d40b9849d02551df60dc82268c6b168c20583ba8bbb05d40bb8fe0801f003c57e800f048309040ff8bdc848307c45b6859f03ce40c45c1401180b202dc037400f80220cbc1a0822d15a2086c28d8509001e0ea41f984151201003e1978341045a1ee4007801115a2086c3f18adf0186204c0da80c9161a09045b041d796a20f545aa40118022003c0ff8b190b722c640f885dd1625004600787b903ae18d400881ff164a2c34120873583ce2dfa008c1ff00222e9c01a86e983e22da2008c0c107ae004231ad00303fe2ef2144c28911f1075e0f881d68b6b16e47de41d7801e16e43dc85dd04360cbc1a0822d0a1216d435e8b7103ae16e428d85090c6a3ef420a463593f23ef43258649006e276407789f28b6b166c7c141d78b720fcc7de8b6680230fcc374400f8f72003c008832f068208b428d8511066e142419e85170be2075c12287e503e207fc0fd87350b6a2dbc5f08635172d1cd619e851716262c6458b86358b3e16fc7e88b1e8b6b142428d87b90a22145c2f88341066e075c12287e503e207fc0fd8b1d082a092400f800f00220cbc116821b0b6a18d43f683f31d3e2e7231ac7d5174d16d62da8ba70b2a17f41f983d7075b1dfc39a83ac8b6b16d41cf821b0bca16fc4fa8b651716167c2ca85fd07e616343be87e90c6a1b5a4fac5bf067a145c7e68fd113ea167c58fc58d220e19124fac5110782145c25a8b67167e2dcc1f9848313e92c760078011067a145c01a8b69163a2d923f2c341066e075c12285090a22146c28b85f10f72003c008833d0fca0ea43f181f303de2be45748b1d8b7e16747e8858d1db219123f2cad104360cbc1a0822d0a36142420a87d515d91f8e576803515c1075e3f187e503ad2c562a08f8683af2b845b081ff03ae16fc5b447e58fc62d840f881f303ae16fc57c47e3865e0d04116851b02ea14240bb8f65082a1f945d687e3163d1fb610d89008fcb142428d817702ea3d9420a832f068208b43f28ad103ce2c540eb85bf03fe2c623f2c21b0fca0fcc4e7861d13e11f9657681e716ee075c2df81ff174d1f8e10d87d587e624023dcc32f068208b43f287b9065e0d041168175066e05dc3f687d5048a06bc00e8b1d0f751f5658e817502ee1f8c3ea8bf1046e2e0c0d7801d0b06075a3eac7e302ee05cc058817502ee2c840d7801d07421f5258ecb2722122c723f6c7b9065e0d04116851b02ea0cdc2848177082a0e8400e81af048a2c3459087e3164e1fb458e4b27842e086c5b64b21964208e411a8b849643146c28885090a2e2c8411b8b26961b05dc0b980b08fdb2c545868b13046a08643f147e582ea05dc3f647b98fca0cbc1a0822d02ea05dc3dc821904362c4c3f6c1c1035a15ec00e47b9865e0d0411687b88fd70d9c1c547d582e61fb43f587d501262c8c1f98b0c8f7305d40bb87b90f7600725b0cb6103ba07c45724b6196c2079c570510ba21607cc0f48b60a2172da40ee8b7e8fcb05d40bb8b1d0fca) (ReplayFast.packedGroup 6 0x22a63908307115146fe1af8344a37b0ecc01b51bb89e2416a8dcc2e9057d46de2bb86608c7b18f433051b58c8610fc14251b3816610ba8d8d0f10cf546be00d800d010546b67638ec11dad46ae3659060a2d315148b451a989c211ca8d3c3511ec92b165628a51234b185c51e4ac58c322b128d1c103232146861bd8357072d467e1b49196a33b1c9445ecec1203112ee33684ba8e430bf418188bc849b03f43348615049912ee1b782eb04f205bc2a68b8b09761c843d6808b04061c648518242a33716f42c641b58c8e06d2211c61b08450b7e19582dea3333b0479e515386fe454a31cc63921ee19e28cbc2fd0715465621d84390509464e0158fb4a3230dbc3388fa71705463e1408344a31b081c77e8229005a0a2e2cf81c2836b06d4145518b86c60e2a76bc3751dad0a3613c87ab0f5a1c4438c86dd051a0afc09e86989eef0db47bb51898aea19828c3c0d3050946160fc8e32a30700d48125181845a08a48bfc02d205d45f61c08390951b19b4546517b86d23c3a8bcc00901e541e61ae90790d7945de1248245008e3e628bac54d06ea05f28b9c35d0cb614d435e4b2386ea2c8a8b7c3b301de3d02468c533082a144c23b48c39186137426b8aa89187234426988c29e37174c8b78a928b37166c78d865ea2e30d5474c516f89ae192483f516d89e612228b5c6150116091a0d8c1b1035e091220fced306ea153420f51698ce21b1a7e7c6a31f9d18362bf860c8243048408d801ca2cf4594025824285730dbc2a68b8b057205f280dc6a12035459612482430b8a07627b1c5331ec5458e00480aaa2c318e478c865ea2bf10dc20984768dfb422c24246f9887e14720aec6fd0df205728aec6690d29456e7c0865ea0d715341ba8ec71d8241aa83cc2ab0b4a41e28acc7b10e022da28abc045025145562a9818ca2a7154c092818ca2a3171c33c514f8b9219e28a6c37b1e05452e6398c6303ee31da8a4c5150a0e11c28a3c6d301112dde2a38b76a28b1b4c79c4bc78a922f1a68cc1151a310a5e19d8297045144e634f835b1f9608a428482a30d791b061b586c085230d6c14891388b13160c2c451258b76449433c514383f607fc0f38df89c7719b471d51418cd612ea886c3750a9a4434769513f996e07cc6384b0d88d2407c0c24a8d8cd62a32574cb0d15f207f4574512186ea448289ecc7d03d232da89dc13d186d44e610f8344a26f06240228ecca26b1b2c1cb513395d607f457d51318cda12ea897c33b044d447688e8c7ca25b03b42708168a257110428e51298a8e0dd45c181052219449e1b99018a24b15e42ed4ac58c3a2b12891c7190581448610382431e42022c30a8b231d863b4a776c5451e793b961c08ee4897f12fc776511f81fe0afa88ecc7103c632da88dc1030ce20b0288cc123030d445e1a686aa96bf19fc5af51158cd22e2a07dceef01f5424e2a49092a22700bc2385111808a059a887c161031103867a784b081bf11e4258400381c2000c06f510d9d8605f2835cb8b20d605f2884c5030a2610520d9c1b320953b5e7698ed716453de6351820b06890ade15b8f788463043c1185107821241c284cc17504fa3b92052c0a52131389632484d71c494406766805b1fcd434e1f68fe6a1a300ac07950ad86760cb41a08708a1570cec19682aaa133028c00e507b83123bc4097507985560ab401881c0a09709f400e4b6796ce0ac2813c245203e0922384ceff0e120d1280fc04703b1406e13f83449ea73d4c1585011868a3bfc105858c9f970d6c7e54fe783123b3402280aa9fc3006c0974ee9840e0d6c0038ee9044d3f560dc822a9fa32d743914fcb84523efe14883449f7b10e42374f798e560e2a7bbc1050a8e05f27b2c5f521a13d4e19d822e816b0dbc83c4025816a0092424c53710913cf61b990aa964b14ec59246e9831e1ba2144c35105112b860d091008c8b191457044bb8a9a12ea715c0d3202138a626c8f78971715345c54b8386de2e0a24ec04d0939165e01485968cfb127c33e4df187463efa5f8c37b0f511cb671586810d121a1c714429982e61cb2067c299019d285e2d38a1697d300d480f4bdd86b2434a0e2c0350389212634f840b07fe212479c4bad86f643c25cec5230abd2e5e2a884e50add2e4e3b48413044d2e2e1ba86c2970b0d74076865b05592e0e2a29098856f15347638ec102fa0adc3614b7f8a7e15725bbcf7702f92dce19a832904512da62a3810102f92d162a0855f1ee21dac30a8ec71f4a022c0bf4b378aba3db43614b2589723bb258cc4f309e20da433590b90d852b1e122824900b62b1a1cdc34d15250c8e304839a85871014208851c85830b0c19182c095fb00ac7ea40cf819e412a50bc03320351f8e3f181ff03ce33da3f1cc1903d2307239dcc1903ba305a065c17502ee032a259c5a109651bc635886ef8ada1b2a374c193104919161ee83e3173915c650b8617141d14460048f568837011405840178032005a1e2c19910c90e7e40b80dd1001032e0d6802d0039025e79e86ac8023102c3b44007848217840088b1100762d9c007804f0bc2004401d8b67001e2c34588804700960d0428883370a2e07fc5de8b45164a025c0038b7104922f8425a8be904722bf204bcbbd08362f842e28f50807707fc37440118bc227d457c8b670fc5001e2f385e1067a145c58885c5161a)) (q (ReplayFast.packedGroup 6 0xe42e581e915cd00e619f83df07c616a42d285750b260e741599029007201340278add15ce2bdc57f8b0515ae16cc3118b030bca08ec15d9263160d0aee0d58637057615cc387c70f03950cfe587833f15f52c3e0d6859f161d0cfe1f08bd1079a0cfc23c926583ce2e0219fd26306720cfc7a782e08b971a8c35083a30b9519fe19883390ada0e4433f4ff18d423fc2931c6a1093545463509150a4c30f542cb449b8b8e126c33b525f8d0232ea926c03506860cc492648a98d421a7c15188a88c471a8c1a183390b86413c311524da07218d4116519b8b56466c3bd8b1aa3370d0c1988069002208b2587c6a30d420e8c8cd40238042008c58746ef8d3e1bbc9264a2d8c2e28b292ec6a31f29496e5e883dd15ed49663358a12a4af2edc1eb8b0aa4ab12b433d5253878a21ec478819112a949465cd86891801493e2e382b2a49b1a243438b908de31bc45db524b977e2ea41eb8afa8b23164c2c88bb0a20b0d648824cd184323342431c569092d21662d38eca90af216443185fb10ad21662fc85f710b148d61b4852524694926267852116fd491e30c8f70812f0d4c2fb8096a3bf150429291dea2ff0bc48c54f938aa20dec0c445b7854645fa1f9c3f30b6e328a253c4a7054d17f6059842a8b6f391c1f08e6e87e70fcc65683d71c9d0fce1e983db192d0eb62db8f92804f0fcc01383ad0bf9491630b88cca48715042af8f6d171549062a78f2ca47f14cc2375179802a45e291ec07d045548ee26d8560a47303fc1b68dc8a20b1b2435c4ecb8a5a137c7654fefa20a182c3518feea34709e48d152378622436291ac34d16fe2cdc3b687770f3a1cac88b868507152b3e13d830d159d48ce3c79116a4630d5c7f5522f87fa15823c9c557085d1d763ae8792a45b16f41e5522b8ac20ff48cf52299eda1582913c6030cae1af28cbc349232d48962ab92238da60c8a910c53b098615723d0cab50c9e1e820c0c3750301487e335848ca43b0dcc59b521b837a06fc004857503b12c4e8278b1296d306445b451d786da475a883c0e5220d424e1b99092972f14b45cb4b458682001c2f9832f04592b1e1ba8b44836306c456349b586de26d204bc525012d3e161b48f84a4331edc0c987b4a3cb03542554f6f8a7e3dbc2ae42ab85563e3c1544cf5a3ca33d411b8d0ea42f0d4c35541ef83fa07ec0f78c689e9b004c00480869c3f133c476403d81c600f25b2cb650f6d2da61b38b68998f0e0c1a24c158026002404045cb8b96163205bc0b7182a03046634c819e9a12aa63fcc7f07aa320270dce1b07ae387a7a9cf530771480671e8c8d2402329290ac5130a0a11ca909c35d0d79484629f90baa41f0344079520d86d23dc2905c061068948262928966a40f13b42385205867609ec81346e98aae1ba24d9c43b13653e6e13f8f9aa26744cc0fd81ff172912d61d3858b0b0619e425a4e3d9c7a39241eb8e66a40738f4646920187aa326271ec3dd07c638f28ffc5230a4228ca01ec43f007909768ff88fd04ba23da8ffc26923fb094c48951fb89b21f128fcc4d912b547de26c8914855f1da41db86d90b4e0aba8fac5230a4225aa7a9c0351ea51ba636d86e90aae1b6c40846e98dd220028a1c66d128544ae26184cf13810a5e1ad829698e70d7432986bc966f14fc59b41e5a28607940f481fd18e507968a18c7703ca32126e5c27d067e09fc8954c759cbe1a72633cdcb18ea07746334dcb83e2079c6e551f39bce1faa8f8c07b003926ce13e89b2807b09f401e51efa3de06642618952a3df130c47750958a4a148c4b94f9b8caa3e6a22fc45f212940461ad9010a3db14942908984a29725340cc88e886430d6c19043c5878a452c47283c5833e0f128a5c19310dd3efe2d183b69bfb0ccc19482b0935709f415849a3860a26aa4c9c993134530160748036816f02ec05b8c049bf3003c28e4de786960d34486479f89b61e7a6e4c5411bce05f23cfc4c3099e233a14dc29b1f7d07ae0b382a102d5077e0ef81eb1b92078c0fc914a83d7077c10081eb2295077e3cf8df903be07d48a54df99bf20784642479f8f3e3762570cae11bfa078c0fc8c749bfb319c0f68dca95c3378465281e11bf91aee2ab8ae10d76206a8f5c5a70cbd3d4e1ad802f00663d4a8f4c33b065a0ac2825c5810881065e0cb881b0332204277fceff20960d128f3c239046a364a8f2c239046a38028f1c5810aea197a8f0c4db099e22224d1c9a3049e265a8efc55f0df605fa4d5c2f51355264e12b826313253e1e2a083671f0d477626d869a900f0bc440351db85ee212a7f0c0131fc13b5e7608ec7040e0df476b51d9802a002407c51d78a8e04140c0516da2da3caa8eacf3d1e123d928e4cf090d59298613c91c8915316a43304641808a04aa053c0a722ad0b5e16b86408e431c844548a60a2c7002c8b151d38016002405440a780360054053464181a6190414249af8a92185c4d74eed89963bb433585d323a3397c34d51cf861e0e62780c10523210b9e17383731e0145a61b791688dff1bfc5eb48d1a11a432c7dd81c520de23428e2c5f7238922a61c288a8a39b00c411351cb869a1ab2869c50d21a531ae06e8c6aa38f1c648e351c9840a0d3c19351c78cda447a8e2c64b0d51447e13c82e9223d45661ba91592031470e3ce8f64849b022c12651c19e223b9a191c35f0645) (ReplayFast.packedGroup 6 0x3cac2618a348f771f4413387ba96870dec2c48583014209247e48247065a11a41c84b418f92424c3de42df85be3faa59dc6cb166b189c2b68b3495a70d0c5694b358c4e15a459a4b39811e450259ac6270aca1bba599cf0921892cc61bf8188965f07c40ee81f318ed2c6e2af855b0d4e12dc2c84b0f861e3c12585c3331e050e4e1aa8392960f37bc0f48dd6960b0f0c7424aef992e2bbc65144478142111a581d1c91da52bbe1ea8cb695d70e942144add95ba001a351c6a30f6d2ace27190570cf519163228ab295bb18c45aa4ad3800608a2567c3a307422d5c5a783d516a52ace5b68ad0955b000c1a1833104512aae1a68f6488870e842218da48f9714843e54aa7878610721fec3fd07151ed60cf87b494cf156c454d05b0ed91ffe3b585608ff714f42a087de8fd73cac26d8a348f03148c3e3477fa16e1a7225ac3a30aa6044c87c84b48ebf03c423b43a781da0e9a398c7311c36321239ec37b22691ce677187ea8e1f0da4387439386160e4a398cc7f07ba0f8c70c43a787420e9c32d853508ed1cbe1eb8c568e1f0d248ce919e8e1b374c0f38c6c8deb0ccc01c43a5874a0e84304807d1e650b6e13d830b06ee0b6a221c3a31b5e110c1ea8dc28de30dcc7b746ef8dde3bbc5ae83a1176a0e8c5e581730b0615ec35383d50bb22fb2377c7c507462f341d092568daf3db42ad46a38f8606443da45c18a621a7c1d283a70b811a3e11d86a68cff03140618c108cfb153c25545c182e6170232fc2791e0118de2a784ac8c4f16443e2462386f64132310c61f048d17961bc8f888b9748c47a545c18aa214722d9c38121e116c690c87ce8b5f085c66c459187420e8c2c884430b2f38f41ed83e507c238fa2cac3d307b2323a2c8c3a10746160c2bd85912406176465245918af6160c1d1859507a616422cac57b0b060e8464683a319160f642ec8c8e8b270f7c64d459187be176464d458f9b42369c1eb8c548ae71a94365444787023b32221c5830af6176220bc38103110f1e1aa8396878314f429d87fa875f130c3ff43ad832621f2165c2cb20010e762f385eb04910cfe2ba877e847715442b741fd83f6315405d8ce883f7031405e8c1a8357196c567416386a617dc29286ac809f270c8d8404388e2420423940419b6207f46ca403987320e441ac86ca8053174c2eb8ab2804f14c48824003809e00a4013800315f62c3c5794003804e0104014800300722e7c5df839d0b2a167c021903511522ccc5e285970e5e176c2d785b90b7616fc5e08bc916f6179431b81ab0dad010e01481fb171d00e60138b0f03ce3d3c5c040278052009c01c8b9f24ba2eba01cc02700721a8c0218f951605010e0148af2807300a400180390086058c454823b178a141c28a8bbb08de111c5554163805208045c740438c62010201cc02702c622a492e8bf317f600e43468bd2804f009c0ff8aee804f010c020858f0006009c0b181ff15a616dc5828681160e07a479b8ae682c7173c8994043805207fc57940418052010457985e103fe2efa020c1ad161e01045ef85a50b962c2a020cf4f03d207fc57340298bc201045d48029096e000c283869f0a2a0cfc2378be7155a1a44223868314ce2e545f582a10c4d010601484b707821a8428785150d1a1a1c19f8b0517fa07b43c08b868053010c014862300821a3c5c840418c4600a402181630081072e20b875e82c7010c33f40418d1e2e6a014c6230052164c2c7859117461bc45d540298b66058c82385a90b62010c2b980030d421a7c0fe8b99171a2cc4014865f08860ebc3978737039619f47f88b4308f601041e341cb96ea07b45754043954e22a4021816380722ffa021caa70ae6010c01c8c0080872a9c2f080030d461a8401c81630c4e16c42e086770cf211ec24f82b505a61bbc02181cb075a188439e82330e1d1bbe5bc8b2f1682165c0208faa8b832a9c01c85c91712170455388a90006178401c81630c4e072c15a867b08f61bbc1d641cb954e22a401c86f503951bbe37787388deb1bbc38641cb80862a9c2d8803900061bd40e546ef8e621bba37ac49b17f5189e5d48b390b2e1cbc313873715ba16bc2e485c117022f8c02183ad1c7211ec37a867a95bb1a8433b867908f60b4c1d68b8082c717841508163062e0b4c56e8b0ba4ca2bea56ecb0b03da2e22553c5730bc20f0400186a10a1e14545e88ba317b216c44548bd5154e2cd437585750cee3e8433c4aa787821a8428a850f0f022df402185970e5e189c39b8e39075a11ec76f867b17a61bd615a861d03951b6e006800905a204ba2d9cbd5067f16a419f45738c4615cc2d9868100721b6a2d9c5b30c4515ce2f08bef0cd215cc45492508ddf2ffc5db926116751bae01890328db722a45ea46238bc22f4401c8bee8b6719a437792508ae72fbc3408bfe867f1a8434f9047067d126e30e8619154d0cfe8a4865e847700e45e640038bc2000a01cc56d00471a7c3654003847600e49258afb177e2fa48c18769207e0f6c109828707e2110c92d903908ca2c6c59c802316ae02fc0a4807300061bd437542bb8db61ba4412423b85760f741ea823a857700e457983e3009e2e7a01cc2bb00722c3c19f8ba9161e466c5f4433f80720f9402786a117460cfc24d8bb2867f1a243408b8d11522ec215dc03904772bbc027d24d17d100e619f83e3035a)))) (q (q (q (ReplayFast.packedGroup 6 0x41ea07dc69f01f526d62a289b497333efc7a9433d867a372a5cac33324092e460cc8f86971f0d3c8e24b8d85ee425a148c00305210a6e001829a97130db488f47dd86861f7255dd04704550ff61fe855c8bb70d7c3048aba847308e469182351c29161634f91be8afb18746e241afa3ce2e220d6c5850afa176c0d681af03ce07740f48c68835f06b40d78b8d1b9a07fc6314b8d835e2cba5c4cce7046e33aa5bfc44120e92dae85a872496cb15440c4483d8a52192425e92328e7314940cc834d05fa1ce47954219907a333410d821919912d4e29291169687132c337869896832c8c8b58ed2967732b46bf81391a9d2cd626787f696371e748704b058a82136c575c5250ab92b9e29f86c489a313443fb485786d23adc8cf470d8c3a024c8664239847208dc67c41598e1a07c40ee8c7a8297052c6104131826205340ab8159185104c60988c83029630b2098c131029234fa3e5c7cb10ae04fc0a48d2a90af1f2c6168137187d1f2e0a68157028630822c7c7cb0b1d1d8e0b7854b07d21d8a41ec21b042e363241dc27923711bb632d86ec907316f47f947b990ae20e441d85f51079092612487b904852b4e2ca8c8a8107004c0048082959f0dec86b4a6d8026002453642ad84f60c341564ac787864282561cd9b1b2a1a1c6cb4aaf87021ea2554c5430786109253bc101098a3722537c38101420612536c551046202740c345b1897216c2516cf930ffa2fc22c8c2070b21289e1038f430b23090c77e8591044d0a662a8829893bf18744db417d8a6215ba0aec15d02f927761ae86b893b310cc23947fd80b600ac00c47fb8cb6457c8b947f980923d623fbc5210ab91fd62a790068fe7042c08a87808fe3169c35e47ef8bd2017c1f7401980323b3a3f3c01920211f8600c8c72836700640d947df80323bfa090c019024108c600c8230814b0064052470980321c223eec019215906c600c81b08f7300643dc47db80323d12329c0190ca51f6600c90a88faf00647cb47d380323e323e8c0191ef5163600c858c803b006400e47cf9eae15fc1f747cd8dd6178a3e5c7cb18a60f4c62847cb87c20f6c6cf47a18a521e823e4c72b05ca462a330c50f0a2a454492a45078d42141c34f85150cc2184c2d384708bf71f242fd89d90bea27722fdc5fb0bee29b23e4ca6f13be17e453b47c58f8a178457d800303e22daa3e3c1d712111f1600181f303fe2b8a3e1c56d09d91f0600183430662089c2098ad28f7f07740f88ae68f7b1ef430e861714991ef651d86191585126e24d8a2d144d1eee21b84df08dd1ede01a8be90dee40921d1c3a312111e0600c807723e1189e3138d5b189e04e469846279a5230a409b8c3a8b2300642d287b881970064065800e879f00341e74589955e12f455443c182da0b1c0b343afa29625ba1d3c3a718ae079c6c843a783fe07a462643a391ba066447e41d791ba064c4334019966a1f3c8fd85910cd20ebc00c8589166a1f3c1d183c10f960da46e480fd03ae19b41d384b50f810e9e00c8b350f9e0f043e583a70ff615743b58ec116810f061e081d709c2189a2c8c589166a1f3c1d387fb003248a485d43a38cd20e8c33685910fe90e8e1d7801907461e043da85910fed1ed68498ec31ef91e062c887ee87470f041d181d7023212c427083af0b122cd43e780190b221fe4924876b1dae098c3f34591966a1f3c2c480190b150ebe1e0858906d22cd43e783a70032075c3ee859109c21f842909249166e1dac33483af1d8204643ef90930fae12d43ec858b869248aa25ac30d20590f062c48b350f9e0e9c3fd8019078242ec3d887650f9a158459a84c30f9d0f0633587cc875f0e9c33687da874f075c1d783a70f9e139431343a7a3f60ebc0b980190b12075c91a87d30d3e14d477785530f9a1c3c1d387be875f2cd43e787cb0032075c25a83af16fe1dac76083c10b1242f43e645838cd63e1200ccb3503ae00642c183a30b162d9425a87c50f9a1f2436986770cd62c12377c0a121e91a8e13d906a8b831d543a145b18cd6072e2a284350a42156c3b58ec10eae1b0c35f8485064a072a2c4c0190f8515ee05083811e850bee1a482fb0715110e1c09062874b1b5c79e43a18aa6111a0ebc7c5074a1f3c31385830af617641d183a108862b3c0eb85690aca3bba221c3a50f9e00642c483a50f9e2cec313844309d6153c31385690ddd110e1d287cf00321b3422185510d45110e29686ee874b155c3e283a500321b4c22145898b821a8a1d2c0190f6a1f0a00cc019166a1f3c29f83a480331e045a987bb166a16247d28b7d014200642d843a58fa21ef41d291990ed50e9659a87cf0f6e0e9458d47b78f762d4c59a91a115d61b2a3c0c3a5166a1f3c3c087fb0abe1dac76087d10f761edc79e8ac70f790e965a987bb166a1f3c29285230f8e0e943e9478196a61eec59a87cf0a7e2e241d287810abe1dac76087fd0b12160c2bd85db16861fcc3f886170ba636f23fecf3d0ff92e2659a87bb0d9646825c3c4c30ab51ff684987fc96db0ddc5b64b818a7e3cf2587cadd0689172e1b9924680331eec2c4858300320de41038b0f204d00663dd85830032172a5bec3791e412dee26790fa96f31b5c8594b758c2e1dca5b6c30b1c21080688e81e103f238320fbc20103ee31c25abcf6d21910ebe26783ae96a72cd43c987ce969f) (ReplayFast.packedGroup 6 0xedc2d38b98a17b018c28e465d8cba42f28afc437095601343c451538cda24428a8d0f9127d1f8629b87e0a293133c4ba514189b2133c4af513385fa0da41fe4dad899e0ff207dcdad01f53b267649196936313644d851238a4a256288fc52112a1447681f822aa15b0d7c281843d0d7242b479c4beb8226154c5f58fc097a3081c5e8511786fa445618a88a51b3910c62ab8430a20b1f6c239472fa20a44541ea872ea22b36a41f18c52a20b367c6d183dd18a11be60ba86f8a1df00cc0b3439f873e208254fc64b1089298e3b4859d03bd201e403880894ab0c1c8ed45ed8bda229e03183ee914b22944538a54914b229c452411f824e047c00e48a5860e0bf44524a5591560c0c52a4a5f953e298c3248a5ea15742ac11350cd8c2e2f5a15bc3690ed60adc3bb502b8a0640aa860c27b05c1005e33a8673002d0bee1b482fa88a319242284a47899e291a63ec38118f942fe8c1902f08dd31ce25187cf0a392bbe6398aeea17b0ec491f4ab78c322ada790cf4f209e3c8285dc01b087e41d285bc119096942d63bb872b232d420608b9080a15b181433250a989b6133c46350a587de161c2bf86789d9b0cd489b87d6823b154c1c08ecd0312047405250a19876206284bc5d10d4d4206086801ca0ff193483dd0b30cda0bac732506396ae424a82dc04900393e9e3368fa72165375e26c855a97e72fcc6eb504d86b23faa823cf6d247540e6835876aa067235c30b88c8a05b134c814c64d0d39386e70d82429d731e7c75c463f8c7e035422050258a4625b2808c6050c021632803c61b17ad1f263bb83490f9129f63368a7ca00b3f7c41150019e260a127f8c66d151d3cd679a89889fbf09cc4c44b798a7e2de27ecd1230f593eae29785671991169610383571e62089c2d286eb230611d27ced07d23013e5e7848ed087ef0eac1fb4f8d9876284a7c4c66d13c53e1e2e983010d393e161a98e3c9ef719b492c4f7186a614fc71e4f699d8245ec4bb46a18d423da24dcd17b13713d4e84989769e9740140954f458ba21a6a79bc37906ae081c7ef8f049e6b09b4483474b8c2e15241f48bd719061d2c18e91c29dff3694777c56d1b413b9629e89769dc7208c13789528f1f0c0c3c74ed786f244d2767c08b01fa3f22370d0c103a6012c7e4428f8ba60a3c18086e09d873b0488a46ff87022abc0c481090149152e2a5861b01261bfc7be4a0b8a7e0fa47be80930c3a282a75cc4e91b71386e0698e1a9d6f0c1c1fe4e3d95263cd459a4e1b809604ba5a9c61d24191c9630b920c8e3b0dc404991de87171c943b5879b07162bac3488b5285730dd40b78ec71d820ae438e4bcd837a42345e64e198cf62f9a351c37706161a8a70ac5a7076d37561518eb89b970c2c8b84dc19b223b326d6c5e91e71366e34186aa915322a42ae4d31a4523b425c4cb890e3234c26cac53d0e51364604e80990039356e04e90ee9a7f19ac69f4d4f83920b0269fc3030d3134c63d68b8a9a57174434a4cf98d920c8a675cc4d13e61ada674c5310d9215ba5e9c54f17a5339e3ed801d19b30ecc2384ccd8cb63bda664c7c50a39323e1e58f590aea00241dd4c8d87761eea5f5d24f0959170615a8bea87eb0fd42e0844c976f2edc1dc4beb8cf62faa37ec66b0dfa4062645c373178d320e30b8bc68e8b1d141fb4c7198e21d6c3d690ae99030d547c84a3f947e024404689bc947f28fc04789a698ff454c33b4c7d814a063263cc6470d392d9e8b9865b16cd31de016801c98e731cc72c83d71cf131ce1f183dd1c8d1bee37d871a98e313cc278866b0909318e30e8bc6914f0bc417b82eb114d317e29886bc989b102c7df4c3b8a4a41748594bf786d20d3491a852507161a2c3488bf7242130b608890f502ca026404e87da985318747b84c2183ce07c46ea4c1b9b5a11f46da4c118142091a600d17b0c2e42920e6c92910e203744af41ad835a0732513c1ad144d1ff60d687fc94db06b453647f3835a1fca516c1ad14591e060d68780803306b400c47e1835a1f82090c1ad024108c60d68230814b06b405240fb835a03ea3edc1ad0fb5194e0d686528fb306b43ec47d1835a1f422c6c1ad0b1900760d6801c97ff064c91c4bfd9fb21ae25fdc03517612fce0f88c7c97df079c638473b8e76079c0f88cf094cf149426c853d14cd2fae33781828497092c5f58e0503c232ba5f5c1f903c631e2583c35d0cc908061008b0697cf19b40c14be38a4a28d455a4bdf8cd6060a5ecc39b0f363b0485f4bd597ee42ba5e9c43709be12ba5e8c3810b092f365f4803108e92f2e23c8c80979314dc35e4bc58cd6406426591d0836706e40d94bc1805a3e725ddc6b10965060e62f85e11775029e0228183014d2efe2d586ea830702ac0c1920a977707fc6e04bb780123d623c7c5250c961e3c7954b8f8606192c83f8b8e976b0c3c33d4bb387760ef4204c40907fe114c28e4bb1854640ba5d7c00d001204ba513c1750fb22d120e6c37d040e090c0e6869f06be289c3ec8175231d289e1af869f06fa081c5a28f69144d2eae2a2921e8ddb138437647fb8a6a1fea5d4c53f21792e8e0b98ee48b2b0f6c2ca4b9f85d2468a3fac4df0fe91eee29687ba83570d740d54b138a6e489a0c0c54d03011f7619a87dc8fdf01245894407880e1fba5b1c00316c52b8e0018ae2851b0bac1464b9ba26e)) (q (ReplayFast.packedGroup 6 0x1b244624041808245d443e465384d6219a020c87d10e61d2c02086528e2b060c38a8db70d0e36fa3e6c2972301010602088b50ada159c1af85310d3e189446387cd0b7a16ec0c1858f23861da46768f6b06760d048ef87f508b20ac444a86191836097c45d48c78ba236f430c862d112e300444d47cd86be176476c860518bd0106215856d0bc201043e6835f040e470c46388710e5e170c5c948c795ba0d7c103869f1dfa2eec46340418f9a0d7c103869f008217cc3028bbb000e17644634b93818e091c7a7872e918f178c460c31b1f220c62020c35f040e14c434f86bd1dfa08a476c8add230216dc7c88fe910e2060c02085d50d16365a3e6c35f040e470c2f088c70aea1cfc103835f0a62230435887bb08ea11bc21d88cf0f9a089c3ec80c703a201440d6812c919f1fe494148c78a62231c460c5311181231e3588fbd2021230610388b986be45cc8c086bc8ca7194c3bac62517ce3712329c74b085614c4103835f1e7218042f986b91726369432988b90aca1dd245cc871075622e493f88c68eeb2d7434f808908be44541f7809b0359194e39f85310ca6081c5ae835f0d721a7c6dc856f0a16153c3ba90f71f2204b433d8d67030611fc46784d311811dd61038b5d06be1ae40448471222a0df40d68585018e47343ba4653840e2d741af8f390c021ae434f90110ca6445c5fe4ad3a402165c569528587c2394a45ac8b504be2262941c5c31e9e091a44ac897112a1c3c44f527f8ba230028c5c54d229f174405a48ab85ea22aa3a5c87b24fa21f43a5826710cd22b684988748e9721cc43e88ad0e9621a4130880097cf18648c5474b90fe2f9c4328bf101161d2c43a4be797ce21fa456c87310fa21fc8a7927f10d221941b9861917e221d404589b68d83221c4648f93024a1b04456528191022fc444d808b0a92433293fc87f229e21a42a58874a29f1cfc4328be7840e0de42fa800706ae44848d6879b234e21ac6e5901b10da453c5f34c8b87d2322a8d8d085067646c293ec87d04e221ba93dc87d10de09d44004f979f2e469a922d24511b549e6262853f06de19c485c84f3166d2dde1b6866f16ed42e65c1810321711e3e262878ea4ef136c4544d4f8e32353a25fc1030ce212fa93ac7010f6245a24fcc25d13f149ce12f890a836b08a40da86bca03b0c2c80e4eb98aae3ae2938c93101ba25fa937c20d1f211c96392892ca17319c485c4325864a2462936c1030cde1222935c325127d120636b8b82864b0fa430b8f071e1e107424083250e3d49a616a8bdea4c70dec10392628f1f19ac3c752678bae3782932c6710395498e050916714dd498636b92359706449c488521d8dae449a6cdc67b17bd2fde893891294ef19ac90e472786e229da1c5c34d06d214fc91a8bf707161c9c760879d1b3648428bfc61722192dae5b5917ea4bb1e740b1525b96361db28eec3e906de320a640c6dd23b9279e4f0877913cd0b6e640823d05b5217642e88189d6f14fc1b48eb68f931f245ce52578aae46aa92acf05233e0c5a8bac86704d621ba06fcec11d8e45d45a080fd01bd3e461be8f90a4a3026c04f801ca27323e4135893493470c644d18d9c8ccf0c6c6ce82ff0ccd3ba684c91390be618140038ee920361f6404f8248a49b23ec83b88f8937f186c4df524b8326237a924c53d1c211afe29f86d70d7d48ee91d879aa0db17e4836415d81fe0bdc0ae42f385e6353a530c37314c13e1629e8f84a48f18943658dc4956f187455b523f89b621d2442c4d909b6221291dcec1212623aa2f7c5ef07dd48e67a680c8912717d42fc8892a457155c21452298ed63b04913c8df1da2246290fc617123117be2f78344a43314f45ce49a58c2e26927d6c4db1f592276267889c99db00cc67650ad886e42b2906c37313bd3e9e1b78fa696cf0d745b341538262054a04bc53d012d32061bb8c808b8311ec2e04b0583262c1217dc19f05f5467e782820706f22d141ab919e839712e40e54fcb955a3f2a5a1c2f7168529de0c98a76a40b1494902520b81262c52902c34d1d6f136c75b520386ba194c35c51cb8bea472a8fdc523122d47c65808a1ea3cf148c47451df8412082c1f751db9246431447b4f79a2f624825a9c52316a538461b9861d0dae1b1242ec4db16f1210642e861910812d3630c8a9c8faf196c23b4127800e2d345a2401786ae09ec6408f790fae049c00b8e10a3931cb47454d3b81ea34ea8e2c5230b95470e3b48b93045146fe0ff81e71c1919ce0ff81f11bdd0b263398675059146e60fb8cb697af14f45eb51b58fae089a8d8c5a10561468e85988ac8d430ddc350507582be00dc8404bc1840e0d5c5e046b58d6a180483a4b4d8be62d328cfc29b044d462e30b889a85930b248c54abb8c122aec77b519d80c6373a8cdc37b175a43e48ccc31707213c662bc8f189b1f006c0784d078b8e3fa2676cef31f1e1af205dcced017631725e0cf31178208a2627cdb103d2363a0a2c1451845056e10383571a0e3cc20a9c15b1846313c0a98c54a32f14042868414842315d4108518f8a2e463a841d04f21053d7e0ba8f5ea10b42141154091811a02444435001981e07a460447d386f20d5c7d285e520023c4c7888fcf0fa540061bc820722ca3e9400a9000a31f14548da8344a3173de42c6516b899e2542376c5350dd93bae1ad8eea9733) (ReplayFast.packedGroup 6 0x1f34280921284431c840b986c10b122b341af8ec306f60e44312907705c622cc56282210dc21b1432d917305220ac419d827d044e01e43fd8d910cf619b451e8e13046a3482362c6e1158a189436281351a7a364c0a684ef1c010886566835f1d861c841bd839105c61b0483b858902e61a7c14982a1119245cc07380ef0442364406448c9958a189409a917903a61b146e881f30bc2381a362cac5116626d41b785490d8a1eb436e81c914a229142e9866d09ae1a6a459ca1504b62a4225fc4bf211645a23a3c0791fa91c863608acd06be1a7c3908747040e45c41bc8ee88e8f263412d891e8e4323c42c48721026a494c46447218d822b3439190770e411c8e34f81ad0e46027c51347218b1204d49298dc511e11b0656686c10e42081c0b9844301422f445378f13035a461a390c9330e8e1c843608acd0b1222cc4a2896f04f20dbc33689c9171226ec78789af0f5a022c38c90a30bc91d1e360896f159a263447883750e8d1b0649986c10e4216245258a030c46022c4a2896f131a247c4bc836b135d292e2c486c1128a2e7c4c34a039406263251eca4b14a228f433584cb0ba62a9a360c589159a1c8436090f906be0ddc1c882e3131a247c77689868d83247c4b783730d813c8e2f988b88d83263436088f09c77002407847219d86162409a87211e460c5436989451c76494c88a4e3b959a081c2218f130f4e38ea791cacd0b1204d40d680a10da6494c3334ec39d862552780d1df0a393b0e4c6825f123d05a627381688f4705ac15281668217045408587d88b131e8c214858910f5399615180388b132b342ed8209066a182403e822b1dee16a41af8efd1fd6408c5d88bfb0dd603240048f3322121784058850d00522eb48878a8d0cf61fe47a08e8d196a165c2c44e398aea3c448134d9786ea365a707c04b02d522e629a88b8807b43cc01e8d909b8b247c3da8978897f151425f4c8b8c3a223a444c34f040a2222608cf4d1821306e9418f569823021c3ed911285030a04072907097d70de425d4acd97d626324e4cb9f159a0e845c489c897d7099c4844bc98c8e2f225eacfbb01912e4e7868fcd18212c0e6ad811b11b122ce17488b2940722c45014aa7a3a23c1a52cc4d72051280e47883751da625148e387ac936f131c50149b5839228f246dc0a114de043c08488d98f02032246bc5d317892356265888a919719ec546818291932b944a248b386062962458c61923491b8e18f86e2915f083c79148a386ba4512450c1c521961052449c4c71e891f8633490b68c07180c3f0439d8b420e7430748919fca0b82447d1690e9f1d3c553488d97d643ca0dac711064e080c0da488b8cd63994893427f867609fc12448898c3a26d2443c0991103038c0b2487380ea42040b547a392aa09c44c64761886a1d848b44747835a022c4d789788e6f022c4d746c19b2e25e206fcec301bd19de53780a10212043c3ec80c8836b0d7c0da43f78126401a071c0e301d20072020c04108550b162f08aee8123024444d808f1101076e325835117a9010643e81db24fa21ec02088730e7e2f9c5f8808b159e05e423d888f0e6e221c2a48f6511361e6c76086c0808321cc43d81db24fa01043d1867706ae222c1bc90611e0a081c2b5856d0f8a470c162843708de11c41528f5f20fa03c40158efc858b1a9c445835707ee1f14445820706f20d5c0038345058a18544448864858b3c145be8fa5058a031c92a43f78be617d477e88cd111a23540348ed10e8e0fda444cdc51da51e8e2a78531112a009c3648ce921ae2f9c312864720ce0e64675837705c61a9c3d183ab1cc11e8e444918b115d19de44888930d4e228433b8f650f461e1443a8617212d228692288cd111a3b443c1c783212d224644a8bdd0d922f9c312833f1e2a1a9c2e88ea48cef0d4c43341dba4fa21ec0ed867702f22fc439f8acf011621f444888730e6f2f9c44788870e6d22462a285491191221e18e88b28e6f3d948ea879b0e924a0233bc87d0e6e224478282e310e6219443c887f110e0c7c33b8f011b9621b2443c5f50a563d94581879b0c2e3b04443489190e6222e4328be706ea306c4344737912a1b2486b862506ee1cdc46b888b1196228438688b08e6f19ec5f38bfd1d6519de1a8886a83b702cc93e838510f6010433b817917e23e4c39f8acf034e022c30887050e6e21cc31281db11ae224446d88a106e649fa0edc89310f22f9c2a2866b0ee632ec3d781db07a21b7c3c28e0f1cf6433484b8e38911f2f9c4668c8b114519de93e887b10e619dc44788d711164a1c46d488f90ca224c4db888f11b240cc1a9852b160526de943887e8cef22545ee80270d920cfc2d0860f0b0e19dc312887d17ce3acc5c98255136d221e44390af11914a1e1ba927f10cd114621a8450a4ff2ccc80c527595de1a9a8e6c08b178d22b63cd8ec1115945d60b790e4a22f185c43a50978ba218ca7dec6470169306e60d8874901f3dd440743f78a4e0fa41fb4dc58f5e1e1484b86329b2f186460dc3e918352a9e2a183e9154d306e0498bc697fb21b43388878977719ec4678182972719ac44749b78cd6227a467c66b10f1231e2968472918b1f6411548b3936e21d2176c2ed116522d646783ca82b73e948bb91d302b51dd67bb861924e91d2e70d8584808321ec3a5804110fa22543648774912b))) (q (q (ReplayFast.packedGroup 6 0xc441aa8fd507220d8461489b08ffb1ff40b54fd58dda2db429f855d0ed63b0469e4d958ae200f46ca8c0511d6219426d92489b2b3f349158d95199a23727e6c25511e536568f0853f11d636544764fc38c3a18644de4fbb89b2252a466c7b511993e1629087b512e93dee04989029e83448c1b88b150126253a799c4db10dd301629288f49723133c4ce4b6d8a4223b24e2c5250a422712524c7b5129d291e2b8803d14922db40cc8a4696db096c4ab4a49949226242b88a4904be254a524c57114922db45c8825f148b29144c84b918ae2256438e894e96db29242b88b6d180a2e44775c4db099e21f437689829ba714844c14b9192f6374c04989710a462e426e9c97b01262e442908251130633344854c0584be15c25b6c57114922db426d84cf1ba621ba5b6c94f21da3df2524c03d0ae2291e4728a1984be23ca44bc1ff1b8515c648784cd912e13342b883550a4a3fac48891f716f11fde2ab92368ae300f47a084cd0a4a0e2c48944cd912e00f477589230ae2237c79985410fee24440d58eed1236133444e891c899b150408c8b6d0cd22e2c3d886a70eca13323fbc3110aae1fdc37ac6f517091fde7768b788ae30c4446f85410ae2410c50c8c05216619b43d88fc30eca03f459a912d149115c62b884c3099e1fdc52181ab18091fde26786ed148e3bb45808a388ae315c41888c0506ee09ec0d587f68ae31bb477683551fd63c0c1b090fb0ae23dba7a2c11902c93bae01e8eeb1e83237c0cc89129e673ccc7a04eed8a42246a775ceeb1dda3d06261891c9ddb00f477588df1246244c2a08eed23f615743b58ec117522472776cebd0aae292a5bbc10516ed3bae01e88df1246225c3768eeb1dd93cce3768eea9ddb248444b8eed0dda47fc01e854124521572776c557112e1bb452589211d7a447c8f84eeb899e246a44bc897121d227636b90ae912f00f444b88692496237c26d889d06ee09ec185906b0ffd3b0e81c855c8fef150448d90390fed22765728910912f00f42ab889724a6244c434889d0a820d9c9028922913b09c44d34897a456155c9298ec3199a3bdc323889704e2248244bc89d112e2894510853f0fee0c242e9877e9d87244c75ec8f704d6248244ec4db1139348636a8a3c8e7b487c35f403d8e7a00f43c9890f2456244c1aa837b0aae44d41bd85571a42248413388f69d6f16048c4473d8e7a096c49a46438c860a12732c86b033a205a53dc959129e23f47c289508e7b00f439e8793229a29ea703c24f120d29ee2ab86d3110e189453d867b169b29f47598aa78c3a2d3253dc88714f529f63358a7c94f72b3455384b7223e14fc7088b7914f53806260855a8ea31d943a88ebd0ab534f68498d3c9ba71bb44a8473d807a1e4c9158dd306f6155c39e8d211bff093c12d890a9baf25ec12a89028e7b0d542ab873c9ba721bc91585571ba6292c4ab825511f9374e29f89590a4a136c1d289569ba319ac4c44dc5898648726cac5211c21364e17b90b09a7b2e044bd4d219dee1824732923c99cf14f46eb403d807a243c01e825f126931b62618a778cd6339a41ec2f11079181e2618a76807b1e4c01e922b0c0e221c48889190a7a0e142ab90b30f621d946368923228e432448d4c6da1661ec43b2853d0a4a47dc2ad4c058cf63dec0c14aa789c22b32303c60710d2067c1c28557228e246c2908eb70696292c47b460790d2067c553403d807a1e4a161c53705850d962618d94807b0e142ab86d306ca221c01e84058cf6189420284118c4a19ec8a187bd1d6510163358eb30c3a18644bd403d870a05cc01e855321e22b34074833306520cd42708c6d03720ac4202807917323012202c1b900f6292c7758c050c0e1044202915a9a1b130c267897e99e3148c2618b78910f43d418681111ab6221a1b2c3652455339e30c86be99a719ac7f8436586ca0e142ab86d3064631b21b2c36518fb097c43e436586ca067c29f920518f7097c4c842c38cb645cc21b82c30e6531b612f82511215308e4b68969127a49944b54bd1928e26244c1926512f52e2691a8f5296933d4c599896c959b00f40748ac58226059a553ca45124520f6337883c9523149449b4a5189863b8a525c5370c12228a45ed221117a1daa522c525071528f62ab8e2909da36e251ac6711706422c5924a15946a472a501c663139300ac06446998c961a643c5878d0eae1e748b649bb86e234324dac53319cd1fce3f982810f0125be80081e703fe334a450cfbb114123260f68cf091870df483546c58d8a31b46f581ed1ba522ce64f8cb107aa324a3fdc32b1fed1c86006800902651b862ba81be8d8b1b140f181f918f51b1670481e119651b065aa8adf03f22d222e2cdb318b2054469b45899a66349c0a38c2288db00cc1dd427d994e3a1c0f68dfe8443002c5904019959a0d7c11086091dee09f491e85db066a0064151839080332b34110827d0bb6082419a835f00fa182477e8537158a189491e8ef70b1204d42e280c9003211b48c1919b2212481a236c13509de230c6a48ca9029236d200cc0f5006211b400c8f330a1a06222e2cacd0442176c1048ef70c1248f42d4835f00fa3bf406480b10012070a221c5db066a0d7c1c8427d959a488c110cacd06be1a7c360872102e60884103844301420e045e8901b0b22090c84c80790fb21714025901118fa) (ReplayFast.packedGroup 6 0x8c0fb85410dda0ab42ff84b504d61a8c57584d912c91a8e3bb872b060a47ca2ffc27112150ab601181f721aa1bb4891843709c203b447e89590bfe1e943b2802321aa0ab22ffd217218a058c3238797153112d61358990855b1504891855e852f1a8c3b541f7814a07dc14b89a10a7e02940fb8297133a2db42ff835d0d3e008c5c88b3521f61dac3b789951d821b741868483055a191c25a899f175243544cb44b5919a42da14bc1f70b2e07dc482852100460dd459b88bd052e19a485b890683ef029425a88f303ee09ac47244b584c612d40fb89508d9f2c044a744b58a42008c86a802322d60dd459b90fb1b9219a449c80fd09691a8e13d830d118517fe2ff91ed00461a8c86a838b11f91a8e48685ff814a17fc01186a321aa0d4c2a082631c7a2542351c02321aa098c4ac45ff91ea3dc44764597899e241224cc525121907de86a802283eb07d48dc8c8883eb07d48c28dda83eb07d40fb8dee890709ec68c80e302ee49ba052c023014a10b6537810f0212155c1cec0a101921e0421442ed86ba1b4c451839d0d71029601180a5014709ec088830d1a3243d405188808587330c0f38e16814b02941c0802321e2366c771427f86763d52052c3811e06008e01182870d461e4c2ab80a50e46372c3678dcb16be3f42052c2c304fe155c36a80a506321dd46ce88ab07160bb2161c023050e1a8c3c982070bb648aa13fc0230f260a1c351925722e20de41ad82070d3e3ba2052c793014a155c14386a3004648ac13f86cb20c20d6c103807d168a089c0018f911182367418384db22462ffc49c40a58aae0a1c3518023245609fc3658793050e1a8c052802320c20d6c103807d168a089c0018f91134509fe1038a4b1dee18246ea9170849b3dbc59b8b15049a372210bcb7910d907460e790c0804748ac0118c610bc2225a011c557116e220c14386a30f2602942ab82c31c52008a033c20d01360fb403b8066804704b44d98023085a1b2c33d835506f245c48b98b131f3617cc2ff858d000e085c0778293041a00742cb81d10b720e9a10bc67b0306196c09689b304fe13b423a848319962fa47c482171b1109fe8b98b670f02027c13f42c3850e1a8c2ab802311061e4c052842d0d960de48b891730be6001c16189b30e6603bc149820d09320072399c65b22e614cc2058732858745cc2f9800705863d2424cc09f13790b0e32d8437058612643cb4597813e165a441cfad110522de83b86d29107155c27785e11b6207fc62a46038aea15dc30146419f16190241cc48320091f5e1388267106d165e84f824703a21f722cac5f507f5164e9008ad30b2e16542c9479f9eaa3fca339c673227d05168df913c827704ec0a246218aae13a43cf8e9c890711ec6cd442da28e1b3a1b0cf3b116e091a052c0a506c211ec51e40a58aae029414386a30906028421644838aae1b4c1aa86cb014a008c1b0847b050e1a8c1c0817309060c2c7e488831f9e2e8c3eb9173067e11a431047d78aae008c14386a307020d8423d86d309060c2c7e48883174602944d8842c8907155c45f86d2814b155c05286d285b70b6c316862f1d0d0b6e74886311d11029614386a302e6155c01189cb14320b6c1c084830a6626cc05280ef0766062428587d70d95120e1b0847b0f3e155c2748a19139619ec6af81830906369c79d8839189d28667e489cb850e1a8c4e580a10f25272e14386a30aae1e4c2c886cb136226fe8b989bd881e03224d8c2870d460e041b0847b20ee2ebc8b88b930aae13a43cf8db1189e2c342ba81c103e63622036c06d012922fe14386a306aa45f2441c33b1c350d861b082870d461e4c1d090770cf6498c0c18ff104ce3e221b0c79306c2220c2ab8d20916f090c7898f110b861f722c8c0a1070205cc103835b0af601f480d859091070a1c1d086a28efb081c1ad877c86c31e4c14386a307420d82402c4b71f5a1c9e21b916e878b005c2b8803d0d461c9c1e2880520ee21b43868874900b2194393c3c520ee064c4718373203219ac08182f71a9e1eb2351c6a320ee1c9a048c09110091dd6292887e8e4f1c9c00b8571007a1dd443246fb8df63dda393c0170d4600f48ac907724f2238a38ec557228d181e29086068d47005c2b8803d0d461c9c63e8883117e1c7445b48cd8ba64572393c8cd14321c9c2928c7a919b448c39388e48eeb21f43ba886c8d47005c23d83618aae1b4c1b04017802e15c412d8988888709544c4436181123ae200bc01707e248aa14bc8fb16f6241200bca470ae20d8400b83110a82155c14b89711daa1ec43b290d90dda43244b542978fee1e4c18885410dda0a5c221890520c6240a14bc6ed04aa25ec4c18eeb0a4249220bfc7b512f5005e1b08571002e096c1d64017948e0d843c98571002e05fc3da923e82ff14941b88541162a1574049876b1d821a8c4df4017a45626f400b88cd199a26c200bc9bd02fe024c4be922b00fa2d141b885410d3e3bdc66686090bb62aec32c82971f0a48f43a383350aba3724151876b01fa3b0406c8017137f468c5ff8ed5151126f60bf80931bad233626d88cc93631ed4854417f8a820dc40bf87010f6234f21b0ca470ae200f46ca83610622155c86c86ed16da1a9c4d889bd09b249224d8c53f09b20e921b0c55706c21a947e1924686c3155c1b089cb137e491a1b0c6ed16da)) (q (ReplayFast.packedGroup 6 0x43d4377834b8116318c77642ed89ee09e4172888923223bb407e8a6e832f185c35f40db85da036c410819713062eb44bf84c3175a25fc29f855b0ed63b045ba897481b7036c5d68d0d06950e6e85088288697036c5d682ed200a036c1a5839a8a3f072c33482de86970dec2ab834a898314ec93040db85da130477185b301b5130625c853f0933156c3b58ec10cd648440e5894e86970c3c01c42ed85da12640b1c8db069634f43d5879d0982260c48281631309130669e87ab0f3a00f455a890d04aa26421a5cbad11b63434826834b0dae2e2225ac2e7127d126646d891b175a0e8e48e84b9175a2474490866b0e790a7e760829e869714ec77242ed91b6036a14fd0b3122105a60db88f681b701b447e895704aa244a052cd3d1ef22462036c2571d79007e052806d2456007c051c5570f8e0d2c1c5401f8f260a1c03683c5014a036c051801f0ab2149427984f1074241dc0b48775131642e44a44169814226fa06dc0a500da007c29280db0eea067c4ac40db8e3a028e03680a5003e0a1c1e285590a4213cc2788877033e1e4c88f83a120ee25fc85c894080db1e4c052801f0a460a1c03691f5212a028c01e829f2295028e84a91f50dda40942ac852321aa25348a58a6f01fa2c62036c28701b600f4052801f0a421494036816901461fdc14fc31116162e12051c557014505a614384cd003e148448282551ba501b62ab8385033201b206dc0a5003e435446d85210a4a155c0368199223e028e8a3912280db23d48a388ec803f047400f80a30d76029200fd22b050e028c1e28557014a047492980a114de0e8403383f1016608cc0b480db0242007c03d84ed1c5241643698d1519b639bc02c803f00d9036e14380a3078a02942ab811d24a60e8429f86d3053e451c17680db0ab6136c26188ba85db067c433826b10f90a7e33d862114fa067c5fe40db8ed61db4760879d01b6279c4f540a38746028c143803d14de042408780a111b2028c14383a3007a111c28785010a1602841c090f102e60bb425b8d0d01da3b742398295053e0d141068c1101910bb614383a3007a028c377838121e2111c280853f014204742ab82ed0982126439484b504d625c224cc51f0932240228fcb7913c11306308867b121a262c3358cbb20da25ca25acb7914f1126650a890a89031a742f98bc88747029408e81690aae0e8c1c5c26711e506863908f4d1e8e021a0cbc1a112a1028e0528287023a065c01e80a3023a12040528287032e00f41c090f107163b8a240c0a5050e065c01e838121e229421c5c0a5023a14ec24089390342206210bcfd917050476143838b078a047483b8499074229bc5d7867b06aa427474c855717261b2c2768e292456180c0e082170cd63a340f98de4842f19ec4c491431d1a18bc35f411d814a0e2c08e9077096a38a410b411d814a0a1c1c583c5093243e408e922b096a201410b44b5833a217224cc28707160f141aa8e9905c641dc0b488f311c6221485987ad0dba120e2e9866d0d3511465c18940871745341c5439b8cd62de40e5893e8717029414390d5002e0e2c26086a6871705a4479828721aa133453b801686e32ccc843416982d215041438371099a371400b43718aae05e4052819924a60dc43d887650d4e339c4a74371a14e42bc5c589390fc2254a0b4c0a5032615040bc816920ee21b484387b10eca21d467386a682d305a43fb41f7820a28d20b4c169014a06640bc855724a607dc0d586ed127247bc5bc41f782d202940cc854122d622740cc81790aae494c1438a4712a607dc1ae869f061a120c7a241f796f224e20b4c0a502d207dc1a5c267075907de0fb82978986150444e41f786220a1c8b8801682d302940c9886706ba0a1c1888e99099a005c636890a81b725640b18956814b036c14380a5007a13347e688dc81b70a1c0528017098607dc06d8169050e0294266912304a212620fbc287014a13341b88b150126036c0b4890304a23d0206dc287014a005c2618287004605a4052801708f6036c29290430d45036e14380230622036c05284cd06e203b46e480fd02c905a6143802301b605a40d580a5099a005c23d84b504a21bec47d41698046036c2ab83110de9036e14380a5007a005c29d829701b6271423d912b03ee157206dc297050e029400b91ed0986036c14380a5099a0a5c00b853b0aba1db43ce816904a229ea0b4c90d120a0e6c47e40db850e029400b84c3050e008c14b91ed014a13341b880170a7611ec2ab855d1b921db407e81050ea605a406d9043129211444a04297850e029400b803d052e133430388ec852f0a1c05284cd052e0d2c290911f04a224121a5c287014a005c23d8d0d052e13341b88b1501260d2c128894e86970a1c052801708f6343426683711ef62c5214bc287014a13341b8801708f6008c1888d0d052e09ec1bb834b0a3e374c83c86470cd641ac2e9878b0d290d2e1438017099a0dc414b837704f611ec6868023062214ec761429788f6343445e84f30a422ddc4a041f78ed63b0489384cc82d30c440b440a5852e07dc05286d511ba0d2c3998c05071623d2399c02303562dac47146d5852e008c05290d511c91a8e4a486fb13150a5e14b82ad84c617fa14bc2ad004607dc86a86a30356448c14b922112a50a5e01182970d470ab401190d5096b24e437d8952855b) (ReplayFast.packedGroup 6 0x5a2208d21912f5101639c899086c7036c47242f985f2254426782f901b60d8a1fec251129e1ec43b2842c86e30d9c85a42f986e2104417c82630b2d0be617c840486e310441b880db1c3d0dc61fe80db06e1104606d81991c3e066406d88f301b606644768b6d003e09a432682fd082110b629e855a85f30be42908dd304d62412208c6a711d617443bf8ce687fb036c5b683490a7e44ca17cc3670a820d2417c83fc880b007c89c439d84d623e21b8c01f11c10d2e1a5856086cb175c47343638a7e447c2ad834b8ed63b04128426984d2249a192c0f902ea3ee216fc8ef0332254a134c19911c109464a789571da223920b4c5330a3a0fb44da40fb85d619bc44940db81b61e4a01cc1610071036e128832502d203ec06d82ed12861bbc1a5425182d20d8c01e80fb01b609441348bf705be48d21b1c6ef064a05a407d88fb127e0d9449e432582d20c9461d803c8697241c5a4891c864b0c940b480fb01b60bb400f844714de14e407e834b021e276a1a5c10f06e229aa192c16917061ec43b2853b0a4a2e1a0b4c0fb01b60bb42ab8169064a0d2c084836305be15621b1c9e314260954547434b81f6036c176832502d20e144a190f50dde022c48389770c0e2472192c32502d203ec06d855702120d2c87a82df129e022c47e860712250d2e48888fb04aa251a192c0fb04a30da429d832504a2148c26186d7203109464808251122d0c961b4853b14de03f4261901916321b5a16fc30f185905a606d82ed02d2007c16f89070886247216fc3a114de24c4140c0fd021d05a65c187ab0f3a0ad429d80fb085a00f41a58169064a476a0b4c0db01f60a0416f803d056a11ec33d801f0a6a0d6431290c7086205a21a5c2e7122d0b7e15a82df12990b96493810f85d609e47d3410994de0424087839c850303ec00f83630ce22e0c3d687af0e321b7c140803d04f20b9415e834b11ee08dc11a890317ae24021a5c385056a188416fc52309861302140c67114de03f43b38cf1125503ee06d801f11b600f414080fb05da0d2c7c68c3b05be2a1a1a5c0db003e0a0407d88db007a0d2c1349126869714ec23d852506961ec43b28e0112290a062998edb21ea356c088850d01321fcc14088a1003a1f6c8de40fb81b603ec202898b05db1384176440591b603ec491803d0a760c96173894881f70c9406d88db0aae1894202845101f62eb470340fb8da603ec2084451880a007c06d88db0c4a00f42ab847b0cf610441ac8b13037e10c44a3866b11f618640db8df2886314ec17344118cf61b4c5a6440581b6236c2ab83850da6101420880fb8d3e14cc0b980fa880b155c1c286d308f610121d1c32b220d0c9606d88db0aae3af419283a3175a293413389d287471a7c299817314461b4c07d432581b6007c46d8ebd0c4a00f42ab847b0cf60c941ac8b13037e05a648c89210cd605a430b8df2864b11ec33d86250da6287c512866b21d103ee2a990f10226138421b84ad1f823d8c19485c701f50bb621b888c85bf424c134cb1b0f55072e420861d0c2e210a0b1cd9b1045036e0e58163120a208406d8bad04d2254206dc1cb12fe0bb44a880db0e3625d41bd876b1d822e0c4a0811105be19a4783898285db072c4bf801f125e036c38741cb85da072c01e852102c6036c29f832508a22eb468683a30aba1db43ce8ab5209a10c448643a381b6072c29f85211a1a15743b58ec106972e2491a891c864b148440f881b102a18745d68d0d0de10bb60e583690b61072e0b185b3200a16cc06d8381003e366c08882ed064a12e429085b30a7e0e04686855d02221dbc36e82df0cd2072c4bd864d06022b2216fc30f05bd0c96493892d061e147a176c16301b6007c38788f904d2205a0b1c32505da036c482891b02c625042e0897f175a09444a8416385da0c9448d890521ea022c4ba920d04a225ac4a88163209a47b2192c2ed01b616cc37789410b8225fa176c2ed0a42036c1a58bad07460c9429f891d12da3d4c7b68b9c87470d2c5d682ed0a42058c1d1434b85da148429f869d21f212641a5469d85da148434e45b1807a036c1a4853f0a420bf46d6434b92a62474128890685db14843518a6f0212043c2d9853f0dde028406d801f11b20bb41a5895312861f244b64451a3fa23f2218c82904a6248a06dc0db08a210c225cc5b1129d114625c80db23ea25ac35f845112fd1afe87985b30116246c906897488a325d4261853f1c22156c48d876b0dde3b042284559a1ea43e40458a971446483454d44b981b647d42ac8bad0d461afc87a808b0daa0c9629f84b90ab61dac3b68ec10e9234f44908325122d1afe06d91f50ab21a8c5d686bf120e247412a8bd08d7f14fc25c92608d4714fc5d68a6f0dde03f435189431a1a2de2351c4b90ab61dac3ab866b1649156606d91f50ab21a8c87a90f901161afc36ac96d123a48344bb46bf9db614e424c4607a41a181a24cc4b909311a8e06d91f50ab21a76267853f16f224fc70889108c43245c303c2511299156606d85b30dde0d2c4a9890704d62f421a5c4b90a7e47d42ad876b0eda3b043a48bd1170649ac61142ed807a16cc3778931125a499449240db803e036c29089050f261484497852112ea47b427b82ed223e2eb446d904d12fe3bb4444894085db148427a83690ab22504176897f21e616cc1a5455989ea))))) (q (q (q (q (ReplayFast.packedGroup 6 0x606d8001246202944a380171322155c365839918760c4449a40a5814a005c06d80012462037c0878911129214cc870410f81be30ec0b480df002e000406d85570d964684087416981be029400b8c3b1245043e47a854105cd037e052825b0ae102962ab80db00020d5c76b801781b600049188017014a251c33685c106de42cc0c189890f5a1ec45d687190e0223cc59180df011609e417582bd038e17944908629035d029600b80db000248c405281a302d2148c8e291532485029600b80db000248c41038f0506f20b7c15685db05c615041ba91ad22421dac0e38b9d127a19b485982790f21005e06d800124620b0c2a08017128e0294490810f05ce24d2087cf0306220b2419981f7170a260a052d231128e42cc3d786df0f5a1c64336836d040e3c1486a85db05c624d44b88279021e0af40bd81c716fa18545eb897a802f005c06d8001014a0b0c2a0923102d209446cb84b484a30dd44888251071505a606d800102d21504918891712d224f455b80930ef21ec48fc8750802f02942b880db000205a4161923105ca365c49680170a460a5a172c571125625a449e870d059105a603e8ef70c1248f40b482a32045029600082c3055a036c10385db02f248c42ab80a523ea0be417240a5840e176c1bc906121aa48c429a88b90be61ac400385850fa6035c04d809f014a1f6c8d4855485f315041ba82f9127e25045ab8f0e85f30dd40878b7902f626bc8a442e592d224f430b877916f2174c3d784cf0f0a25ac7918632855b036c10385db21aa48c4492892b0a460ab45bc42c381b6000491881a311e6251c16186770a7e0b9c49041a381b600040d182df01b60004143922b02d31a7c03e8ef70a6e1824191923d0bb62d143129023071a08248178bfb0bc20324006800922121054058850d175a443c0b48d0d05b50b7e0d182872462081c78292630bb60b8c47191e711d214fc85985d3016a1eac5bc86470e8212dc70f85a5117201a42f990fd11d5068e16188e121aa096c0d1400185ca0dc4472895700020ff417c80db040e176c16f894c87fb448c367437185ca036c33b891312ae00048e28b81129a1ec41b88765129e448c2b142e587fa09c420888f3080a09c420888f307fa000406d835f05ca148c4b8807d0c123bf4490836712f63b247be4411882209c406d8677124200042ab86d112f618942be441184e200041b8897101b619dc4908b5312f50ff6138800107fa0d9c52280df926a036c218897101be15c4505897a81bf148c06d8723128e037c25b90fa81bf251c894898901be1dac208443186b601f43048ccd1dfa068c6e982c912f6130c90543fd81b60b0c13888f280030004915438b935e2462134c431136900061f8838b000214941348fbb07f909a61f8838b0002066447988eb06d23c3c3d5879d04d2097c46f4269869a149435685f301b601f437b8f2b04d100061f88000842f19c410b455f897a160a1d6c3ad11e51566265926c8a7b1f2c2c445398a8626da28fc30314b1133619d87cc856f066415b44c18a8a439a1e2c0790ef90ebe14383c485930a1c00b40d781ae190a0d1c2870999029634f86b480e70b3c164407182ea42ea000c0db0cee05e403e838b0d4a02cc10981350aae1b4431280a512ae068c4a789130e0e186c3738ce500e6000403840a58716036c161867706a2149432586ab0f363b04052438b8aae0e2c1d7894d12e2036c33b844384be245a1c5c0db06e225640cc88f50cee248c4c8825f12b10dc691280da84d309a4161c677007909460bd810e81b70b0c06d890d003e23e447f8a671205036e12882c31216036c46e88ff09b2158428f876a84a30b0c128890b06b223fc26c89030586094406d88dd0a82007c47c8ed10c2e1ec43a8817b1fd6043c47d42c389820e2c06d82c30d4e2594904837085871304161801f0aae110c0e281bd20be06fc5e680090aea138479f86cb15dd110e00f82510586110c2f08538898309441c582c3003e0d6429a90c70982110a29cc1b70602099c4b285d71bb214e426c84e11bc114e64c4866b176a37b2260c5e1098206dc133896509b2499a260c4b709c2099c4b2897b13120a5c1e18c708887099c49a438b81b60e2a161c2c3120a0b0c29c844309821504161859717c62432221c2c30a72242c128835904a20b0c2cb864d20f623ec1878e99088623da29cc01f11f114ce7848b808a3f3b0476889028983036c16188dc89733f0c4d244ad836e17546c544998932086c66844998b5e378a228d06f02d90e963fe816c85874504161437196022572161c37104a2155c36591cf003e0dc42ab86cb08a2184c1d281b705850e9632583a4858737d490d82c2874b261483f894886e30dc41338251003e260c326907b128e0c3c4b285e1036e0c042eb8dd9211a38ba1b8c251003e24d449783590a420dc41d2892486e319b41b843a58a7e0c3c74c83a50ae111468f68937125e0d4c54987a50eca10b449644438602174c63a8b8086e3065c4964363815e253a1a5c0af12050be6524891285cb15041b8855e855b13644944251855a3eec12842df8a461b3a128c2ad04a2036c1a5425184a20ab47dd425186c60ab41ba89570a820be406d801f0aae0ff44a7825109ea185c3d786a7178e1b7c0bd841d07860b7c27086d305ca35fc08c893886c70ab41b1443182ee) (ReplayFast.packedGroup 6 0x65e011819d0d4a065c87c81c683af21a429d8250839f0ff443640678a46000401185570d76494c4378067124e073c48983a10f1e254a0e7c0010a46008c2ab92530d76019c493853f0a4a255c82e8f3c838f1e3c80241978736205a000c535000104865538532814734fc3c5878d1d821c4486186c28003008c051882912b20004915887f057a019c49b812114de02841d0898b173e2c0c4a441218046000415e897d00ce24dc090898b21f20c9c14089488243008c00082e50579028e09087930002065c1bc80a302e629bc05083a1039e0bec0e341cf8f26000405180a1004648ac161801f14de280c1d0855701b60b7c0e7867b0cd613b46a681491955073e05180a114de2c0c91540a38046000491582c30145065e0e7819700020ebc1bd800106b246620e7c19721f2073c4c4825b1239073e2aa837305be093c01e82ff11ad065e0118001075e48ac1d6819704ce075a0cbc07d0c123bdc2ed923d041240bc59080c8824314fc011855712ae206c000886f1e66494c0338927024224e45cf89530742244c2688b810f560ab447e8a6109ee156a090c0230aae00049298f3321f2356c4a9894f12963d641e185570da613b4737406780020b241d7402380ce148c011409794de111c28781730405019e0338121126e1e4c0cb8935039e249c0fb88e102e6111c04b850f14de080e79b926283ef019c0908a91160224b20e7c06702422a44392412180ce24d40338793000221ac0cb8121124e0de41ac81cf074224c4537839124f249a449241cf80ce1e4c000886b09b623840338d311259048603381970f2648ac161839c80cf148c03384db09b221c206dc4c505bd019e09080670f26065c0e780db03ee49e410183a10505080e06d84cf131507de12680da839f065c06d81f706b2080c1d081ce8407386447183a11b36250a0fbc0db032e080c13c927905d207dc14783810142455407e8fa6851f065c91582c311ba23941a78b6a83ef07dc4a9420381b613f449c412180ce1e4c090820315ca0936267894884070dd42a08001032e21b43ba887f0aba3dbc58a83510ed60adc30a808b057221bc101909e82431e4c033812115ca251c698893e824348ac0cb82c3000221b4433834f0b162fac43740678f26019c126812081b700040cb886501b60e8443c41218a7e00040cb855702420a0c1d086cb14790a0e26788f4849b1e4c03381790a7e000409084f31a6210c2090c775115221fa033c7932456065c1618571049a0a3c1ac80670242073c1d08907131229bc74c89611726234425641cfa45623cc18188eb0c2e15843b8876f0f0a1b7447385d1090218ca090c24d24560a3c1ac8b13032e14fc3ff83750d3e0df47638ec1235a1b0c5a0833b0682083c33481cf0e121f441414067832e1e4c126922b0a6e019c000855708f60a7c050844714de142c2768a0319b2048214fc57122b223cc181866b0ac21dbc36e889311cd0a3e3c980010aae15c43698666849b15c40cb879324560b0c000855701ea0a7c126828f074249c42748d32851f23b446e88f301ba1934147424d832e1e4c915829f058612e412685211ba6099c482424d86ea00040cb8557166e3724126866901fa13bc07044b9920e0bee1338988853f1e4c0008571245614dc0cb82c30aae11ec14f835909d2456425c80a11f923a642f082d1218e2b8214fc5710ac21ddc39582fb053d15c60cb879324560b0c000856390ce099c43e44fda45e0bea156d22524550a7e156895083ef0d245b541978a6a065c40a84fd032e15540fb819709fa136c2b0891d0ed643e414f455585ca24620fbc19703ed14ce5128617143d13ce267897c89a31dac3bb8ec10e56424c17d894e832f13cc29a84fd0a66148c4008197007a036c1b984f510f221f426886230c3247320cbc19710f914ee29283510c9622b4355453581661e4a299c4fd007a14cc291853f069221d430e88568a6721bc291c0010f2513f627e88df0a460dcc27e8169208e2b9a291c4fd0f26000443244fd89fa148c4909047244d148e27e81f783ee1e4a27ec7b50f261344279d0471a7913460008874899f149429f927689871c043d89018812f23e404b892c838f071c48344b9855a23b2218c431132112d63b6925d11f11226244886a82b7081c0ad448983262382239c093011a207a218c8f324b62c12208c3170731101640f809310290ff687c9004878319ac8a1432786f6414215ec2bd10fd0816102832683d335a40f48d6a830b3d6482c804903090e26118818686e303744a8436d9eb20c8e02480c885f313f420e42e5849e0b7c01e8617060619ac3b987ad0ba63202127c2df007a1e3c16f803d24562644490830311aa191c77b824f12150b7e00080db007a21ac164d22b0b22007a0cbc5cb10d1036e00081970d4a149406d42c380fa18241af8efc832f0b0c29d847b000221f443788cf098621d40cb86171e0e13cc3d687b10eb61d447678488858748ac000887f070a21f42ab86d30646194a08ed22b0002155c92988e1023a0eba15ec19311e90ab629d84d10a4219347fc8c6a823b047414bc07d233d09461d7886a83ef000443441c7840e06b43a541a3969e21fa06dc0db10fd05a67e184b9134d043e103837d035a161404d809f0fb60f0206fc73721e5036e29d8b4e814b14d42398ced08dd005e39883890e5d)) (q (ReplayFast.packedGroup 6 0x4e459e403b800e17cc1a08175065e0de401d8127168a08a403f80cb0362011c14581bb1f060e7201dc17702e602a401d80070be60d041bc8047182a09144fa83af17ba1fb400385f30a3614243dc84150b6a2c421d7c1730576079c5a5428b96c20a2c00480ca80770ebc187834102e60de401d8245204e011c23c85dd0b7e032c007802f0c8a1a9c360403b80760ebc187831102e63fb482783f50d4e17841fb43f58bc200a45aa403b875e0c3c2f0803b07ea3fb458e43f580760ebc2f08add061e0d041bc824516e20fd40c1866d150500ee0b9803b0d4d0fd61d7832f0bc20c3c0ba817706f2011c23c801d001e0e5c017856d0d5d00ee1d785e1061e05d40bb83f5008e11e400e800f019600bc01d8ad087eb0ebc2f0830f06220fd4271910b07ee420c02486e11e7d0fde88591830c890fd61d783110bc21fbc357918316c10ebe1bc832f07210eb604f80c7001d0a2e5b0828b073b2c4456d439b8cf6321a0d9c35b068a1f7c0d9807906550dce6d78c6107ae36921accb2f1b9a079c63440378fb200741158c4d006d0d3e65981e71c110cae195912e83a30df433a81d085ff149c1fa4001800222c200cc00100310106000804085fb00044654029800200a2012c00100490bee00089d485e3000442942e98002261a0d2c0010349069e00081a685cb000447842df80022a8a164c00110f50b0e0008908857b00044b142b98002260215bc00110490ab60008978853f3a24844816884c300044a2854f09be09c449c826119d22522130c93f000209c449c8945053e238c8338bf101160dec0b98437055a206413688fb04c23eac20084031e62434a130c00104e224e44a2829f11c62fc404584df055a206413688fb02e61a9421b854f0a5a3fbc1308bc112210ab600089450e7e109c488893d06e626ba14fc001128a0a7c213893f127a17d449d8ed10c2e1e0a14fc27310310a0630b83c3098e0a0214bc957032223ca147c959032223d2141c3750c2e19ac140c5430d8e1eb43d7875b0dbe0be424242639d2e3b7c74e425184b6095c42a424f86524082126c0011289080e000898e83ef000448f41d7833e073e0008954802f005c35341c7a0b23d640dad1d902cd06b66cb8902833f098c087419d8cf62b1a0aac983107a251a087c10f02aa06740cf898b033e06b47b4879a835b00044c391a7084e25b20cfc2fd06920da433590190f561eb43ce86dd1126259c32586a90c621a5a0cec0011266043c0aa893106d240643d5879d126e0d347b281ac82ab05540ccc0011319064e000893282ab24d4087898905fa1b341b4866b0a8a1c3c80c855f13061eb4272852d0dba1a3c26385d70d35043e0aa8001032600640cc84e5126a06744988001126a00640cc8427033e043c496892b124a185c4478928833f0da480c87af0dbe1514487892d11c20fdc495419d94da270c33b8f590cf6067c1b4866b20321eb436e819d158e24a20ccc931000200640cc89350a8a0da40da82c3125a24bc4709175125506d6000836920321ebc36f85450032243c49688e107ee06b6213892a833329b44e186771eb219ec0cc8a75033f097c50441998c4a0da433590190f5a1d6c36e8199033a185c73f83c304be28120ceca6514ae0bc4449419994e229cc534909b14b5043e000801909ca043a0c9c193033209c44c4419985fa06741b4866b0e1e40643d686dd0332067a0d1c38b122d067e00082fd00321394479865f128e095c490810f835a027c513810e833b06744b0819d131217440d1819f0c2e25da0cfc2fd033e3b4a0d1c5d105fa27044dc8e5f2059067617e83690cd6151438790190abe1eb436e89830333224c35341938cee064c0cc8989033a26242e882fd06d2068c787819f8f5a1b74816897e83330bf41b4866b0a8a40642af87ad0dba260c449825f1451064e0008677003214c4272862514da3d644e1867b03261ef40cc819d0346067c8a18bf48347097c51d419f8ba20bf41b483491e1e1eac3d7878504be18cc50985f304f206d20cec25f1455066633d8ff11562065e74a8e7f07b632fa0c9c2fd06d219ac80c87ad0dba064c12f88931229064e335897b158e25920aac8f902aa0004213801882ab000400c81550e7e270c1b482fd032619ac80c87ad0dba065c12f88931399065e4fd89f713de279464589d68327280412f89d282ab0da40aa899f134219ac80c82fd0f5a1b74449899882ab241c17e866b0e1e42bc35387ad12161b74449411d8abe241a06dc0db23921cb4717868b1d4d036e32381550e5a3a343488e30812f10348224067818a02f460f403d8aa21bfa011c0011519007e21a84bd0f4100060118001033e148c0cc88650f26007c43c83a118fa21a200fc7930a46008c000819f070a155c16f92528003008c00085250a46019c01e811d0326007c24483a1125a24c406d8097126a12d4216401fa4560a5c00f4193832614fc29287ea8327047401e819307420b7c43c4193804621d453386a6823b00f41bc80230aae1ba40b9811d1cca007c1038f0520c23f2c7d4922a823b008c3748287032e008c29f86e90a4a1a940d18c3b039d00f6292802303ae064c0ce81c7007a04720e3c1c703ae1e3c0fb891d21f230ec48841f7987643843cd8ec11ea6424c8a841c78046075c9258023032648ec870419d8046075c1d78e650dd2) (ReplayFast.packedGroup 6 0x5f665881491aa5053e1e3841081f7096c04440df894a429428e40959f7e4472044c0df01121f1404a852d17e2026404e855102e643e421b84270a3a0fbc3e785870afe19e43fa4095884e037c1bd818501f6025439f80411232247431284cb122a0f0c30b856d1cd503ee04480df0a5a2b3c1bd80950e7e15442139067234215bc02081850c2212dc1e3814f148228bc527866b01f628da0a7c625029e3ab473e87bd093618bc1e189d1171e281a044c73f01be2fc40458197084e0254020808902fa068c8ee8a328347152455e417d922205f487c891c832f037c567873f124505f60cb873f1235037e04a817d01be1cfc1b481a3113e226c1408898834724741b48307034a2f120bec73f1436037c511866b084e287450f80fb8c2e1d3c78340df812a037c08e90f90e7e05f451084df1436137407d417d812a037c08e90f90e7e05f425b84df142228e451482ef22f619b42e891d082fb1cfc87c817d04c228420bec73f1236109c39f8369086e246448a81a30a9245ec045817d0f5a062c49186dd014a191c26e866d1a55037e04a80df023b109c02040df81be1cfc0cb811d21f22444177891922f6135c33687ad0dba1a6c0d2c5d11229065e0448551034a065c0c441a58e7e0dfc0d28617097e24420d2c73f012a21a20cbc0fd0cd613048458f0682e30bdc0ed40fb8e7e2834336862502423a5450d91250ba23a2206fc73f1225025621380950e7e245a04ac9c30e7e244439f862512320dbc04a80df0e6e2fc204ac3e90a92185c1b780fb0a4e04d40bc80b322f626bc3d7808b0dbe43cc20e803f023a1d840b88b59034a1bcc04a411d8e7e247206fc61706de1cfc08e80df144504764478a1a81f71cfc12e80fb14721cfc12e80fb138628441b78281148643cc213808b135e28ca07dca6d13861cfc27282ed1eb219ec07d8a0f1426496456340fb8c4a065c51d866d023a224c07d82e31dba281a0cbc66d0c2e065a12ec73f122906b62718acc82fb05f43d5879d035905f61b48f0f02f906b6555873f088505f61a6808923aa25a2044c73f1231007e0d682c3003e022446e85510bfe23f4674890d06a23e4c07e825d10ce05f43258277120e43e447d836f0cda20ec14686c323761c5a13bc5450cd6132c34c425d8112237412e8bad11fa16cc93988f684bb241c0d6808911ba0b0c4e188fb04f20a1c2a8817d232203f47c9818911fa0e040cf825d1025047672f8b82803f0b0c2b684b7035a0b0c04488dd1216007c5cb906710ce241c47f817d0ba209dc5e2836911f9007e0d68287011223741618905003e43e427188fb10ce03d4336864d01ba356431c8d56803f241448581ad120e151415a886701ba241c2a281ad01122374161811d003e23f4567890c856b06b404488dd0586270c47d88ff05d619348a74277811223741618f9301fa06b48338907159e05f42a2866b0d3224320d6c08911ba0b0c13b88130e7e06b403688fc84ef06b447e8275121506b647c81ad20ee23ea0d6c2c30112237447c81ad120e19ac2a28bf11f26011407e837b06de2e0c3d687190eb61b743ca89050a5a09dc781886684ef0ad41aa81350ab22e345a1812f086609dc32380e705622fa423b41ad811223741618bf1011615440b990f911f60dbc0d689050a5a10dc3e2890b0a3a0f9c6418902835b022446e90f911f62eb4433837b035a0f1a0edc66d06de19246c98e250dc61e2a0d6c2c30d92243455e8549120505f604488dd05860c0c1758867138623ea087c4e31fb50226485808904e6204a06cc10d01ca0362044c90b01120b0c0be88fd0d922434087844710ce0d4447c90d511ee109c0d6890082fb043c18e844710ce379c1a488f911fe076c3d686dd02fa134c26389050dda241a0edc54d088e219c79e8b8b203223dc334866d120e42dc47d417d821e23fc2e882c31bce14c41a38903180217cc1c38c790d79043e1618089021e24044818ed10f561e747b2890d0d9209c447e410f884e0b0a044c44710ce0b0c044854f09c605f4223886705860224271854f1216076c47e810f102606541a5410f921a242c1619073084e241448086110bea23fc2698e928113111c4338907090a204c0ed88fd021e151c485836702de406424087ab12021e74555890d011224148728902890b242c0ed827511f9076e2238867090a1224308890b120224342fa852b03b60c441c98e3505ea23ea0edc90d058623e432581db1d5e241c83386128913242c161802717ba437c2d0860f067e23ec2c385e70cf219b4759861712051216223886712160dd4240c2c3120623fc2978281090a29fc48344479206111c2ff88fd121623fc2e8854d06ea0b0c30b8ed105021eb43d789070dba1e1431985f317ba243426f89050a3e2af492644478bfe23f4485837511fe121426e8447031e120440944858586153c4818907050319ac1404481921623fc2e882c319d2109c4868611120217d474389030c2e3c34748444791fe13742ff88fd12160b0c8ac89070a9e111c2138ce91202243430885f51b65111e48588ff09ba174440980530bc23292218c36709862da2216ce0f03b10ff675f82ac87ef099c0cc43f58c2e37a21d7c5750c19053e2fb85f5139d052e313814f029630e20a7c14f1a52349a1d6c9010bee25ca1cec90b20da25c201dc3ad0075049e56c8b2d15be))) (q (q (ReplayFast.packedGroup 6 0x34c1768132878f109c1e383f7013e03221fbc3c706f201cc1fb873f1e92435c1548611042a15b42b383ad1e5a0e8a1fbc0e501d6494406443c786f201cc0158f4d010e026c8b242a980e60de48308397065a0fdc21382a9078e03940759251247245921e3d06106f2435c1cb8427055218442f083c720de0cb439f86d923b22bf41d68aef0d4e086400f42a987320de41cb83f7084e0cb41e3906121ae1cfc03982a922ce058404f83ad0bc210a457786a70862184c21a856f0a0610fc221cbcb074d10fe39081bd0ce510d62f0854f176a1c52218c52d202e41ca214c73f0852419c3908e3907750aa61bc839707ee109c19680730bc2059c27184e5116a0aa457784299c720eda154c5e1042a1cfc35385d305510fde1bc8073029d0eb67aa8f56874719ec1e0801f197641b41d6439d8c9619344c242b5827e30c2039c2b500e608521c3c0f502a50716325864d159501ce15a8427074601cc187804105c60de415a90d70e7e071433485d311ea2e2c3d686dd0d3613744b3435b848622bc1234073838a0de41c38357040e3c141ad82d3144e09141fb8f1100e50e1e1ce8301056a0714334873f073a10a45c58f07070d10a632587ad0dba2b221fbc379048a1a847ff439da0ee24d41ce83a39e0a0d9a1ced077126a174c0e28669056a1cfc4708b8b0f5a1b74171830f0d3621ac26e8928856b0e741d182b4873b0fdc00f434796c6079c57141c5868e00640e28202868f08541ce85e1038a0de486b873f061e0b8c83b85d3023a10a447a896706ea2f144c584df068d10a61bc90d70bc2184c49b837921ae174c39f8985085219343538dbe885313741bc90d70ba626143268e8b0ada3aa220ec531003110465f981dd17dd0e8e35291aa838b0e7418783a1084e01040e285e1042a15b439f9077068e239c494895d1f2e256a1a3c5d309ba015c65241c587421cfc1ce830f05c641dc1be9061072e007c1a3832d074606f40e2803117aa432c82f81bf0aea3c4410a8427056609142fb804105a249d409c43a3882224d443583a31e36419c49744118d4a192c20890670c2606dc6fa4411836e099c6e88df6874724d4470886b12620dd446b43a18ae60fdc830801e873b3c1400f83f704ce08521c3c26713350dc61ce836784ce007a1adc37d20d10d361be889086970bec6464349829204fc697431d986e04dc624430786e2249a17dc7bb00663b2a178c3b71f7e1fc2177c5691f8d0bb626f87f505ae3cb2035c06b003d0bae01091b305e106e61ad8747037246c411342b58032080a0f1c1e3183a33dc0f08cf283c70ad460c81e3182d0ad60fc88c8855315b46e141a3834625c2109c21311d10a364758191129d0a061e98c9e84ef36d462d81471ac909860b48191024109766c281d783ae2b8209ccd6302723162124c49d024d04e609c8d368463359409c8d38842706444a641db86320aa20ebc14d02ae309c61781e3184904f63e5853d027a04e40a88d5e827b315409e8c388357169c62f41a38c32185c518419d9b223e8a0b8c3411e0105560cf8a5e8213138c03bc95700ee2622050c4d702e101ee21b81291f8a3d2403884710aee0eea03bc109033201ec272807708f623cc4bd89c314da251c7ac80a112c901de02c807b08f60e140bc8077033213940cf81ab01da45cc32d8475084e3bcc39081668213016443e407b930625941b4854500f612f421a86fc814319bc0ce407b878625ea03bc991033211ec1c2887d033e01dc171807a80ef0e1423d819f00ee0c3403dd0db17b2260a03bc38508f6067c2a3816f128e0554082866f0a5a03b4272842712f625944b88539098e14ac1f4875924661c7c32389d880b3016421888f280df24d406e898280b30664037837f16ca016407e8369099640648458baa80df251c1b481030cd640643d689650eb614e44bd405992f60f0c4b2403f860609da014c54f09c633a2011c53113b90086010837b00520e840c280a1003200040d180c908521034365802280730064365402980321b2c01091a104b600a2010c07b00321b4411983810142075c7888f130212081c12182491e9e10a410981a302f202cc1f8807d247a403401c8d1d1cf2338465b803f00b2008403b806e83af15ec084c1cf04d6007a03dc1cf04be07da03bd0150dc900e63188e7d0c620f7465e402389da0fca000c0fb00020424312400180464534000402381f6008c00086250b66075a000c0fb007200041c080a114de43fc064823100f610a201cc0fb00321b440d18cc1007239841f183d71d4a3a0474f85bd21e60f2a01cc0fb00321b4401c8ea50c623ab42058428807303ec2ce877b0192073c12f80a103ed008e07d842901f6008c00c803900f601dc11881db1f9100e607d80230032032401c81db9b222eb41bd86cb09ce0e8c1cb4039834603ec06480a10c4a00045d6837b030a008c01c83b309cd00e61bd8019007206248cb81db1e2a0ebc7d491a083b722cc0ed83dd07ae394a0edce7307c6390a04cce7b0c6239ca011c1a301f600640118bad0b66044c879888d0da20004312809d013210fc74b801d198243bc1f08e60804703ec0ed80190d96008a014c26705f5008e8e78399176a00a401141db81f6075c07d80190da2221c014867b0047008c2f08eaa834b390c1ed8c92834703ec15e4197a1f2044c566831302d5) (ReplayFast.packedGroup 6 0x17842c94037806e006420e835f046203dc22384270d3e0af48208208857b10dc22e820ba0b2052e0b3814a84133d3c31d85170a160c4c18d84cd23020cd410482bd20b211740b342098a2e144c7ee84a305c100de00c841d06be08c431d85170a1603dc0ae84270d3e196c5cc8295054a0a8c32c8229066a082410587e70bc2164c15e83c900e200da162c149029a32a2118c50b01ee006420e81db8d6215ba02cca4d00b2289207bc01902ba109c20e835f0d3e15b42b289f31e7217cc3008605000e04cc22f8f8101ee199480882070546089c0639283058904ce20383ef00c6032207bc41d06be00642b68f390be6001c302842713e61594223815d0d3e189407b83350412477c0b8805d08be3e0443080c9053a062405884490092110427180410266076c1a48cc083b708c462d4133808209841b940f7883a0d7c00c856d1e7217cc00386050c02109c4f98565088e1a7c09984e300e2120403c80c7080e088c3ec80f70a3a0bbc4318051215a0b2c14a81da890310741af80190ada3ce42f980070c021594213869f044e032415190ad114e1472099c15d02660db416241338be6001c06384070266061c28e847b88be3e0443041338be6001c03a84070a3a117c7c084eb0882199400a830d070604ca223c019084e10741af86c917ba009c22390d70c0a0cd419b91c308f601e42038223090200a418884110aca139478544118bc205742c98f3b082112263128cb1250a0a7a240d0d706ee0cdc01386c9159e057402084810ade153c096813d054a03c400a8f5907e51216242815702863112242cd7b027e32a2240c0270d92057434f856508be13ac43182c488f70d7c00c8027088e435c19a807d159e089c06482a3044240ba23bc5d102b911be3ec91b488a343dc7ab417f924205fc479444980360054058444780321b241cc444580f22ca411041c981de07220d5cef303560eea21fc019043110d620e8531043110c60018769207e0ffc7b143c387860572214c66b10450fde184830511550f1e52a8806875b057457787690ce5015e02b815c87571cfc01081988577164c0ae425384a60aea1d1c3ab02b90e1e24684f909150d86031905a865b13740ae40a38606132c335854501450bae3188dc285cf0bac75482e71d690bae17586810d1a3a72175ceab0d063a3a173c6871d350b0e6ab8d590d023552035c81700d624aa15ecf59002600545bf414b827a010209dc6270296050409d41cd8a1a15ba0aec2bd05d6259c0ae89650d9209c44a5415d85ce239c35382bd05d6259c832894b02ba437c43881cd22b225820e6d06512960af4175896702ba437c1c982e70d4e07320aec2e711ce0bac4b382bd20ca252c1ba854d0a6243740b786a70d3e24ec161866d0a9e00a483381830ade21c4626895f093e124c25b8f7f01fe05746ae8b3d0a3a1c0c222844907ce13fa0e6d067039a34ea155d03f05550bae17382eb103a239c3538965015e2572175d06512960af410a906512960af4213895b05ce239c35390cf0f36431447f807d122a152c4ae42e7a0ca252c79382bd01f6085216fc19110210b5e1dd885907710b0e33d8a8103050aee05982c3047a0aea0d4c357231a06a42cc8360847b086400c86cb047907a60bd81e8847b0d5c84e81f706ae415c1268399062246840c982e50a9a0b9a10cd1b3056d083e1aa901c838b071449a41c98cb647a20d9c52b0b2a423c55541b189c6059a099ca27036504a612681c903ed049e336824c80cb01941a2409d8aa6027488c40df870a067a04fc2eb05bd01ee03e807b05520de486b873f00e60324213856b042a15b42b3808b0076026c04f86110f8a1784093813321aa010406f8f591eae400c3e78fdd23c60b6c38a84dd0d4d037e02087c501be04f414982a10db208f42c986a71b09037e096812901be4792099c5e10f8a0c5c1078167043204cc5f4921b0b261a9c1d341338bc218440998593076e099c78881b105b5086663981c6841f1784308906f0db204cc2c9900305b6099c0d8c4d3120904ce35388e704323b144f6412786f245c41c880d3065a05b422883ad0db2164c3538d8681a70e1c020407d85521f1403e90d506f201cc1038e391e0a0d5c03d873f024e00ec04f8f21068a035c2b681b102ce034c16b867d026506c67af86eb2092089a093c20722ca459c8ec856d02cd01f61bc8073040e38e4782807b21ae0c5c84c83c5233e03cc928807d0362459c0208ee7024e3f2a03dc2a90ada01ec782820706ae14b41bc90d7041e10dc21391c308e211bc1528f9c841f01ec103837905da083c03d820706ae178421391c30b250d868188b7c841f0de403d8207041e435c1ab90d500e638e41b0867b09ca14b439f87c50d4e17840c18cd315ba0d143e991950c7a026c04f910486c3109c7ce834a841f01ec782820706ae14b4154837921ae1cfc03987c50d4e083c26f8437084e08548e1847108de0a940678f1d161d0bb63cf8360841f1cfc09682070a5a1f143538bbb135a2cf41a284270ada470c09e8293019e4654237407b8a5a01ec1a082a90ace0d0c107820d084e0fbc28e843700e60de486b86110746085203dc52d05520de439f8073078e109c2b685670f8a0bb4020813d025a459c04f807a85db0aa43e285670ada1cfc039837921aa059c0b69167071e00ec04f8345075a)) (q (ReplayFast.packedGroup 6 0x103c224854f17a61eec7968f190b8e1dec15980b6889302cc41c440fa366435c78181c584e6071206bc3c5081e08f406b8198888f19ac802440f878a11bc271840f078a3f7c5da8bde881f03142f082810ada32da0cac957032a23ca1c5c05f088d08fe11f838a874b00bc81e438b98a2315c15e8c5286c323ac0ca894e81030834103808085db0a6462a80c119950a6606280c31819096629684371e5a0d8428e40d784da007a04fc27304b209944eb403d807a09641398920807b00f40cc826d04ea0e2c04f407f84de09cc13289ea807b0f141c090f1007a270c2a880b3200a0a6406280c301ae081c78282ed221e19ec215807f08910a66059838121e2401401e8551030a178414c82071e0a0d5c88783d9238600bc1d9840b22390a662f0827304ca27ec14083c31b5108fe11f8da305be36a211fc31d0706367a06bc3c50b6617f429789c3007a15441c0818905323d6406280c31e6a11d433d823b1e062abc0b983a5071e11243e2867b0bc200bc201840f1f56035c1a2823f08fa334c6508cab053e325223ec34305b511d60b0846f8ada0e621d2c3a508933034605847d18250f1613783c4888f100c1f7444584420eea212c54f1ec502ae05680ab008a3e4a01cc039085d108e00483bc884304fc6e1441188ee104220ec3090bc20a0402b8c848823015c6584407879e30547a543f389ea13c421143e585021a6a1a9c353003d0a0e1a183c305050f8e2a7856704c50f8627180de87bf11dc41343dda0562afa1ecc3d91b5236c414f8da287b736e46d283731b850f661ec82ef06e6367a1eccda7057a36821ebc95111da065441043d587aa0d7c47643d586be20840ca8950808714b4021425784ae24821e9c47700ed073628281cc878b09cc4ab4251806e094441f438b847a007a0aec3e102b90e0e1f1815c86e70f7c0ae405580aa05721afc4d302b90d26264815c8687131c0ae431d87ba0572178c3db02b90bbe1ec815c85bf0f5c0ae42bd87aa057214fc3d302b90a4e1f2815c8503175c0ae41a389c2068a13bc349063905c61a1817084d3121413b4095a08a0252128c25904a1044609a811084bf10d490140fb894a18fa010c0fb0041008e011843e81130224010421f912a0062105c4352425082600a8e3a83b70f3c33141c9884a13ec21041ab89aa05720d2cf39160e1ada0d1c43722be1e240868268833f03b4188816c832f081c1ab8379068905962f7851c80a7014c0ae413b95520572090c4031ec500de1378036822305cc052cf9f05be206a01bc27304b2289200dc01b006e02947a7922d03c9029620e835f0032109c01b80a501a633b411840f7a4a2091a069c16d02a60102052c01b006e0064213841d06be1a7c2b685651e721ae42f98601000e04cc28e845f1f02218422080d102ca04ec020401b806e0064213841d06be1a7c2a7801b0ada138c26f8f390d7201042f98601000e01c409982ef02763d740798079057a089c19a8b64803700642a78427083a0d7c34f801b086e02940b8865b03b64602027c15d09563c7c2c9401b883a00641af842705e2153c0ae869f009e006c00a80710df215dc2bf87cf0bb2164a027c0190a9e10742b78037088e0d7c34f80d3032e05b40b5804f057a045c8408873144e42f406440d3806e0064213835f0082034c0a980f300f200c43a386b12155013e00c841d06be109c178803702ba067c0b54037888e00640ae8427083a0d7c34f80370d7a1ae42f986010c0a159c2b680070266147402782f100ba03c421e901101ee065c088819f02cd04460ae82bd01f20a842f08593079211ba07bc56d084e0174078856702ba01040d580f501e6044403c83c513920af4113862501160cd40c484a30b1e03dc09081a306d206944ff41ab82ba04f40cfc4a3041103c6825837280bb034406a814a809f00641af841d006e1ae42b386bd0be6001c34f84270c0204cc28e856d0c0a111c1a5843b009e470c23a805d0222089c46080f082230a8482940f18c4a109c02091c302ba01e406387d901e20a4c08882cd20b2012c096858f01ee1ef42648cf504150446020815d033a0e0c7d885e102222dbc38a41118c4a0a7c24484c90f7901768e1815d01da067c075815f033a08c491687f9116a04844ab85d10911013e20e835f006e1af400c86b9084e18141a5856d088e057419a820700ba087c064836d03563bcc0e4844516ca097c0208001033e04440278cd315422b1c54e425f826a0c6a105c08900ed06ae2b68230834b097c1c540f781ee055c14081a481ef39ac65483d71c9900de00c815d084e10741af80f7006e153c2a885671e72082c103805d043e03241b6844503560fca15ec031088a2722105c54f084e470c2b3823106da088c2084037806e0af4105865b01ee0064213841d06be1a7c0b891c308e2101c2f986010d62001c839851d07de002c6c74407806e107415e820b0032109c34f817111710af600c8427083a0d7c34f86050b523ce4114856702e1082e20e801906be109c17880f7057a153c1b990f7054a082c118437382ba17641e58592857b107400c8427006e03dc34f8171057a14742b78019084e0d7c358822d045201d4151904107dd0af600c8427083a1a7c0b8835f168a001c2f985b7045100de00c84270d3e142c2898517006e116470a4037806e03dc118c15d0413) (ReplayFast.packedGroup 6 0x342215bcd6f1aea0b7c62042b5926a17e452e42afa0b20aea156ce4d1c860bc464942798cd6406412cce5f0d290416082866f1b0235c41c18c46847b08f412c82ef063a329a12ccc9d052639a2129c54f08f22f2c31b424d99420e0c722423d995e3a1c1788e70846b32f473e82df1cb9089e10b8ca719220dcc6574217842e392c1498e50842f0e0c0ae8e86840b17dc2fa89f080cb019428e4203817639420fbce771cae0b7c65a404f9e321294254804e83bb15dc1d883ee827304e40ee8149026e310a0eec2b51a59073e2b68ca5029a315a0cfcc5505de314a05bcc57016e31520cccf9f1035064e476819112a105be039852d0a5e05bc1db9045055e15d406482b3025105be2f080730a5e06040209077086a43e40b7828f04260cb42b582971d1e393c2fa862f057a3a4c74b87d51cdd05be03985e102dd060603984e302320c340b5416f8ad60f6a094c5010a063e84255409388ee0d0c34d407380e6024c0e7412787860d241c3409384e20662039c07305c600e41cc407381260b9411381f700e609341568549024e421c3d6871902de08f4164812905e6446c07e832705d105be1138dff03ed024e039824d012609e40c9843f04060c7c2a68179210e1eac3ce8a93057205bc0c081dd059213840cf418180e6093411381f70a9a421c3d887010f5a1c6409382c1046a06020b7c073049a153484387b10e02089c0fb82e9020a085c11a91d6812705e411381f7012605bc101801904a60ada0b7c54d02de05e4039824d044e07dc1b58127210e1eac3d68719057e0774164823d003e0d4c1024227874210fc10141fb865a0f92049c073049a46cc15b81fb03ee0eac17280930326435457282c8812701cc12691b3056e07ec0fb83ab05ca0de400c820301260d4c25d41fb9bfe024e8d982b700e6093411e82c905ee024c1d582ad03ee049c17e9091064e1eb407e8d4e812701cc126823d05922b941724073887e024c0fb80730431024e0fd822704b2080c0cc864b01260cb47c340938f161e343a4879d05ca3cac156809307e509660cc82c9047a007c12c807304aa07da12cc2270406066411e801f0bee0d4c17283fd056d089e10c801900e643e4101907703ee0ba40c983010c960d0c44540a3807e04dc05141fba0ee064a05dc373053e39c2033c0670175077612680ff05c9076e16c80da823b047416441c985920104213880104e621f2012c879004a21d20e2c7bf068d00860968fe106f600842a88fe6804b0d0c01241a98a5e08ea012c3c320b200943e1887d0c2e39ac76f88cf1cd900961e190591cde03f482c83c3035204b482c838500820fc427684270c8203641c98daf1a16101c0ed8cd7004a35120d4c87d004208642a1887d17e2022c30b81c90e9a1d6c24384331d0201042978551159e21f40b986251e223c4c88190611e5216342dc8e7d0c6239e2090c379040e0d5c7d291770076474c77e82270536271a06cc0d920c249ea06cc625015a0244677880f17ce348a06bc3ff08d503164a883a31299030e65b8373192d02f66498373196102de1b98c50810701fc11587b7006d02061a18ee2808f32b465b82ef1945011605b80c5017a011c02280d7222200f40598f99016e030c0628082808b02dc06180c5007a02cc02280811f32020e2f08281181d020605b80bd018a011e2f082811839011605b80bd2366035c00a8009008a011c07c831107321b242f08d1b22c233f2023c0b7018602f406291b301ae02cc56a8c0303f62b5c0418403084a0d0c8024045816e030c06280d7007a02cc0238045009205ac188808105da302406c903503ba301a06ccc0b05de303a040c04700123ed40418357015a2df40408f1103863bd2060c0c10d161a0c68040c19a4a1a4468140b7818246cc06b80d90306071401480b7024206a42cd83a4824346cc014803d01660c443098120838b03645ef8fde816f030404f91b30a5a0d5c06c80d7016611242a78bd3086e043405b8391066a0cdc19c851d03460d2a05bc0c1016646cc06c8449007a02b421b8bd30a5a035c0af80b7081e11c42d3877a81b3030487191b301ae02cc04f867b1e3244940148b1d01b21c4c12c85e306220e340e28dc684b300f40598f030243071405680ba81b319ec014854f0a5a419c21b80d90a322ab47d58fee81b319ec21b90670a5a00a42a7851d04b20ccc19a838d01b20d2c0908401049d0d2e1ab8fef204608a402f808318ed096633d84370a9e14b428e80291e323c0c7d987bb07fe0d2a060c0c101ae09642f183a5224a060a1d2cefb1b321a2c6db4259a36603041bc90d71e06035c75b8fe91e3a06a60c18ac30d161a246d840e59f1603e2060d1b306f23c0c06b80c106ae081c0d484490a9e463c07282590886059a12cc357040e0de48c7815f23b212bc8b290550cc200ec0cb40e581820d5c10391b306f23c0c224918f01ae02cc12c815f08de039212cc20702ce402c8b39183074a089a060d1b306f2435c78180d701660964060840f0a0e3adc7f484490a9e068c215440f9d961122060c25923660de486b8f030c26103c06b803d0166317405d80c122223e646674259a3660de486b8f030166057c23780e50c26317405d80c12326333a072c15f23660de486b8f0301ae039407584490a9e2f4c78c86611f662d6c12c80ba88df46cc1bc80d70c8e)))) (q (q (q (ReplayFast.packedGroup 6 0x41898485059a091420d4001861a1bb4390800100ed025615d8043003617cc04a816702da042c8b98e150415042e15d87690626004c16880df036d025621a869f0db23e3c676803308b6136c19783dd03d21474031805f0191010e15d804301a605ac2368f8f0aea298c0ed842c80870aec3b481a1012a112402183dd09ba042c00382b5047a43bc07583b5005e3fbc773821108d2182c0649085037210dc2f5832901be0914110800112ad042e04a84490f821da42f9822b0ef601d42d381dd0216059c22d846b02e20cbc8e1410b8be608ac0af810b06420c4a26ec04307ba0aec0d0809508921f043b4830f042a01f41c780010c4a470c1a091df02e211ac21b81670e422cfc779805185b618941a184770f7a2cbc6f440438342010c15d8095097e142c22482b5047a03ac0178f17037241f2021c2bb0342025425f850b0ed217cc1158b73018e1dec01780750b4e3c4402184dd1e86057c0288ffb05cd068630883710479041e08381a10191138638580da89bf0d0c1e182811ccd13763ed8042843b02ec3188e791d1e0a7c72c4073843a01ca0e7c1cf00e5016e02d807285fb0bf403942f385e601ca129c25300e5136e809807287b70f6c03941b1836201ca1f1c3e300e50f861f08072835b06b40394043808601ca26cd00b00e5109621280728043008403941a9835201ca26accf900e5134e4638072839b0734039407d80fa01ca16bc2d700e501ee03d807285530aa403944d1959e01ca014c02900e506760ce80728213042403944cf957e01ca266cfab00e5132677f8072898f3bbc03944c599d201ca261cc5f00e513065e98072897f41cc039423b847601ca25ec7f500e512ee516807289731eec03944b5956601ca256cecb00e512ae7c98072804f009c039449d90c601ca24dd0d700e512665f8807289272e5c039448d964e01ca245cbdd00e512263d48072890f419c0394485938601ca10ac21500e512067d180728317062c039447d8a9e01ca23ac56500e511c626f807288df139403944498a5a01ca221c55100e510fe3648072884f109c03944158ade01ca207c56b00e50fc62b4807287bb159c039433f8a5e01ca0b7c073084e0aec15a8c4d11a6104c006813d01a603241e7816f22ad0c9619f801b042104ce2f48132817b173c16d8227052618ac05e42fb87561892174c0730a5a42fa16ec1810a39051e59d8147227631220a3c151028e34ba169cd7902ae3582145c8a507e1099e2e1821986463d5a0fdc37705ba3faa0cac3c31dc505066248c61028232220c0c0491eb505be16a87f482530c240fd86c2821f0c3c36640e1832a209a03fc07f003e099c413401380e605bc094856b09c61f1408c816b061a1784009810f01c210aa087c4e302ce153c31b82bb0a2643bc19240e18252138c08c816702d60c34187816f002647642b5854f13861f140878f570cea1b348758ef7064a474c60d89f88027138c08c812902d60c3c18680e102ce153c087843717a6490417d87bb0cea18d47ab801307fe1b3417482f28027004c3e2828b03d105be09484e30232109c0b78bd3081e49020b7c4e3084e04640b386d9023217842718129084e043c0b5816705760c3418780e123b23d5c33a86cd0ff6317c00d833e8253046409485e100e6138c8338427157e0f740d886d902de19d48ec8414825304a483382188253046403984e3157e0f740d8816b0252060433a91d91ead038616980e0885f0a4c0ae8e588187030c65643fd89c601ca0f4c6d907760774235410f80e6043c86f83fd085d043e08781e90d9910be03984e302321e8c30941e983d201cc271811902ce1e8c2f08f8f23b243dc20acf57057507a6039810f03d2138c2a7853108561ac408c843717a63cb432886570cea493c7a7858d02d60fac2f882cf06b618920f4c07309c6153c0878119084e07a45e98f2d081f0ff433a924f1eae0324203c6cd00363d320f4c073021e101c30986c900e6138c2138e15080e184c298810f0d66046400d90c721ee3b64820861f13860aec7a782b3048e36142078b2f03d2264a207c2bb1e9e078a203c07309c604643d1410f80e6419c087830d080e184a10ec4e51946103c10e8e46881f0e0c2f08e78843b025c626903f1bbe335c73e821d0456007a203c531157d0ff626f83f382320c3c0b543f19c66387415e8e2087cb015c62581f318ad07ee3d686dd03f50eb61038f2104850c7e1d68f4f02890c0618f8e4f060232b21edc56d017505960328164859339641648cb684a309441d8c271104d080e01c8e5c81770ec405d820305de39021d8ce4b1d0e0af473443a59cc20e8674082df19810e1e68986851a210dae10e801e86a7126400f434b865a0d1e1af880c86730cb40484327864e330a055cbe710f9016e29780ab00c6016c20a43279cc60b7c741431f863e0bc40ae8e46863f328c14f8c9686030b7c73742fd8082109c4014019a026006421740398ada00e217bcfdd054d0bce2b58cc8803300642b6901285d30cbc62f419192a606444774205840a2ae42fc89fc85cb11b4235857503ba004c7ab42d9842617e400f42c985be39e2160c66b1d550afe82c8166856b0aec779823c836f06dc4f4834315c106de15a8ae1050206dc6ee82f118d10ae66b58c4103c235b20d3c2b91a0900160bd80050e0a069a15ccc1d05be) (ReplayFast.packedGroup 6 0xd5c1cb83770a2e145403a848708c200841e5807c80eb2a9400885170a2a2184275920f093a01f2034c5e1002e085400d8366802f109c0088415000e145c28a802f018e005c00d8225044601e403a8aa500d2061c244812303ae0e24430833308be11841588315051501a600b801b084e004419285f3000e10cc0178069017a0f2c11f80c5097e0474146828f04260a5c0d9852b0ec62392062c427064a0f2c00d8aa50446089400885f30866110406884b3005e08fc00d8069135603140aa8326818b006c213811d051a0a3c0c98213052e06440d9852905121d8c4d440bd802e01e42138011082a001c28b8515005e0ff4243849d1f8e0474907807d84ee08fa00bc4270022001c0638611002e105428b85150316061c23d86b8804711543c34017805e109c1928f4d1eae08fc0088415000e145c28a8017090e12fc230843b023a04ac13b4017800e14542f984270022105430883251e9a3d5c017823f0a2e10cc063807d099e008c062801707c20c3419e835d04be07642f385eb048e331a043c3c300e5008e0178427010e008c4c1827112a1021e4b8801f04d62a5c54a83c308ee38fa011c4b700d20fe429387430eaa1134323802301be253c084802f018e01a41f48477034e38fc5d284190e8901f625b8069084e0474146819304260a5c29383a307f60fa43a182ff0eaa191c2278023003e09ac18340079992001c2f98cc902861054017842700fa006c7a685e101960aec7a78b6080fb05dc213814d010e1b34017807d042a189405e85e1000e18b45f0414d800e109c0a641439992001c197842700723ce40a1814d80f20dc20a1ccc9065e00e41a08177084e021c1148143046e12fc2f0814d0dd62ba211bccc902ea08dc07985e1029908de01c84cf0bc22fb41978337072e0f4a0ddc3831b49050e664832f068205dc2138087045205d401c8f39066e0e5c017859f037616a40a19049029a133c0aa83d317c90536664832f066e00e41cb8173005e109c08e8237165608fc0a68296828712fc3af402f884e1dec8228769005e104c2bb84490716050c23a845319920cbc1a083870e69053631880071991050e81b8427208a0ed41af811d0ef615dc1c5802f056a050c0cf8631049205343e28293063a05245dc846b1a8105363bd8427208a112481b83b506be047401782b50286067c2bb838b0c62092410a814d15ee2bd428e843700ed092610a8248829b0854177814d15e22bcc615846b0493110c14b4143884e40dc1da90450ef615dc1c5835f023a015c64d8c57194a2be457d814d028630bc620846b019a110c23e83dd025a04ac124839304110ed63bd8577071615d42098769208a3d5c647847d090e10dc179832f06820e1e1148f4c87031854083435f884e11bc0004353996e0b7c72c42d3820603fc477410182060404471424983220f0c1464237849201020ebc37f023637020e7c1730902062402487f907023ff424b416f83560e8c6fd82371c99055e6558e8d063a39b20a8c353016d004601c83dd0be61784008842b064a000400381331eae0f2c179804d064610dc016816b0622101a008c03902de055c0a880410bc200e400888d301a6052c215832506be11a40eb41578bc20aec2158123864a0acc1e58f57024612020a8c0410bc200e40a88157194a073c0a18c2f070e31020abc04102a204fc0ab814905a6351c1c3c8d30576013421583251ead054662b8db102a20d4c4698d3486bf00e40cf85e1064a0acc0648413065a0d7c05b416f885601042f0803907ba17cc192813302de001c17983cb09423d5c251915f22f2052a1b0c0b706a60a4c1afc383098d0d4e6d8815d1b45067e0cf8293063a369a162c2c51b7a36d41498c5a858b0b146a98d49052630ca190cc21165e31ba052c0a516a10c7e16f8ca885d339ac156815d193d0b9e122861701c10a9605f880084b320a441088191022192433690a706be0962122c361103d088623e9081094a06d210fc487086e10ac105c3ff0999026604c862f0c5a39c2102c3730c5e396a0f4ca3f104d07760da842a83b711dc07041c784560d4a0dcc40510210306060838719f506d619f81771df1043621b84d8821710dc23e82e91796077a031c4a901b500b61fe8117036900ae01683fd000211f40098f570afe0c94015810d0226128c08588c50892121c0dc8063019230441c5817705e5018e3f7841b00c60bca0dccc1b01361fbc3e782f2805b0ff40008f4f1eae15d419281c3037e00b401880c9049e2b140dc410b8226043400083d1009a042c7a78f570aea0c940e181bf005a032412781b9875a0882085c45108fa400c7a78f570aea0c941db88c502160c4c06d410b844e131410a8205017a2cbc1fa402b837200040b3816b00a23d5c2e3810b0056272418984ab00f608820dcc11702ce01448ec41b786220a9410586cd063d05c6028800102ce05ac153817106220a9410586cd05cd05c68ec8f5880a300040b3816b02e211e407681a1079622d480785750dd60c4c02882148343130468384b882e31b642368c8f1e321302085c1c701f211f402e84ae820f08f416d86310c5a025673982f11961010e23e845880030aec021801b0002134410f904d091600a408388d302cd000602182bb0036025415a823d001643bc0178033064a31342d187e5019205b4234860f0bd6)) (q (ReplayFast.packedGroup 6 0xac213846d0776002c004800d114e1f3c6e7857f001e00e42f08011811201c404c400fa42a3b64083400d800a109c1dd8009001e00342368001005e323c02c85e1084e052c00c8001089200ac1af811d0256110c20a801107020b1202cc44908ea114c6644019800a0324000842700f217b42f0835f023a01643b48f1108da02741dd822b0012003c017862507560f3c09e81390072118c00c837080b301e42f08068803739c416f8cae8003178401580770136000400d803900f2022200dc001013601dc2138059076e00ac03c82db044e18b4729815d1961000604d842700b20edc0158075017600041ec811d043a018417d807b017a006c16c407b800a01ec3124075813601dc2138059076e00ac01c8075195e394416f8e708137109c1928051084e01641db8011009501de2138059076e00ac04d8011064a0274028862f00ed02762138ee700363f4a04dc09b013a089c01c807900950276318802a813700ac318802b013200e410282da813318bc756408980e23a8202cc02b1e2201642f080710aea02247508c4d00a2012a044c02b0c5e00ac78880590bc201c42ba8ead189a014403bce61057a3a02038c6310c5a3a9202ccf110aea00ac21380390022014402c85e100c30b6c1ed862d0c62026414f8e5280b33dac083402b884e0184015807100b23ebc03b83b680b30014015842700c21da404d8071007202244f9801900f2016408e822b042a0eac1b882971b1a07cc6dd4071800a03240158799013601e40308059023a109c3b4825d0056109c03880618056018401c80791e1a012a04dcf0d00550186015809b013a0eac7868060813b1894015409b80f200aa044c02b084e0c947a8407d9e9e0eb203cc00504cd01c6788846c805701c410a807d00560eac12b895680571784015805100b201e408e407d8bc201c4015805100b20474213876907c90166002842700020d7c1fe83b7077215e42bb800d08820162038c5e100560144034c06d046101460028218805708542138971000a15fc01583f108ea00e4034807d0f8a01441e68f4f06da0c8c1fe849100e2003c08e80591992067407b88a7052e08e45458da480a300ac1f884270072001423a806900a101f6015807788e2085403b4073800a11c41b6806d8072012a030c4270002047410a829707b100ae0158f4f0bc2109c2e4857500c20edc15d40619e9e109c00084bd057611b41dd814b0db6034a015c5e100fa08cc015811d084e15d400280c900c205cc222807280c3109c2bf80050192229c2f0807d046600ac2ba80610b9a0aec1db846d077600bc0a580d305aa2eba030c4270afe001406488a70116178403e8233005604742ba821512e20db401783b702de255c1b489df158100be23e8449086e3322015c427064a0014000836d0792032401581ad01620184770806d005d01f62f0807d1242109c2bf80050192229c000836d0792003c015847d0aea026c071814b09460bcc24383b7005901f621385750bc2047449083ab00e611b43b4825c80e7085414b805e80b311d41f8805880d315fc2ba83b70776114c02cc00b00121f141f78df8805f08544ab4005800a11d4017847d00b248b41ee830080b300141ee847500b1017e05b815107060a4c6d04005800a17841f8840f00b300bc016c0c3085e3a3c1c18e4e800b109c002838b00be15fc016803900b20f346f887cf0796123400a800909821784034811d01e609da034c02f00bb370c0dd8c6080b300140168039005e01462f0804b802e39e47238383194500b60178231039a0e2c2bf8577084e3dcc099805f005e031c3e78f4f0796013412390eb013a052c78f822706c20084025804100260144016404b84d218b410a826080433d3c0f2400785d20ab414f831e800b178400280070a2e145401780c700d2047402e8039004208fc1e684971e9e0f2c7ac900f116a160400a81af0882118409c82eb042a0162010c05d007201a408e8005000e145c28a802f004212747e3807d0469008602e803900d204740028007018e02cc06a80230d6e008403980bd07561224312837f025e012c03b8239011102f62138213052e17d41474021818e109c1cc82a9042a126401082cd02560e5c1ab8f4c8047145c28a802280e7017401c8005005e01cc11a40b380e6017401c8069023a0014003807d0272115c275407d805e031c240807500f3085414b40758c620b22039c05d007201a408e80070a2e14541e683cb1eb2160400a844108c209da02ec069023a0014003802f018e089c20a82bb00ba416480788b5090209a4316821504c20d8202ec02f0576109c02e8437094643440a5402d836e00b40154069800a001c017842700d2105402e82bb1e9e01cc03a807908824164153814b02e205ac22e87fb0986043a03cc02f0576109c2518013029605ac0db831280eb00bc15d842700ba01d421b84a3029605ac0db904880eb00bc15d84271eb241640b892311e9901ce2bc8439087a03c2034c02f007201cc2c0848d00d101ce1fe846f007200bc22080151eb201a6039801786a60af418e8c96800b001c01780c7084e02cc0088325082a178400b838507320aa410a84991f6e01a4308835700ea04d4267848d02c212d411f83a50f7a05a423b8105034e0adc30c800480eb109c008861100f20c9415482150bc200bc08e80110c22) (ReplayFast.packedGroup 6 0x10a2018c587236d00a62f0809b0002209c018831100ce460c187802907fa174c060843704a60d62060c613108e37ac0f88cb2813700c4187804480cf019c060803100520ff415d830f0622068404d406787fa00040608031061e033c0d8802905760c440d08a85175a031403340cf80620ff415d830f062203040d0802901110306018830f07fa0c44014815f021a011404dc61300020aec23c8827108e174c1a7406387fa11f408683b3020900c63e283fd08fa05b40b58117006203c41aa80e300860cfc0da84cf0946026c15d8333055500c601883fd02d605b40148613019a03e40198063057500c606083fd02d605b406687c508fa00c40758104806303e4019803105763d3c0ef409b87fa05b40b5811701c603a41aa81190f8a033c04d822109c1033e0bb847d0576128c254840f01b6033c03240c187fa05ac08b811902da026c15d84a901b600a40768eb703b2079204dc3fd02d604640b68a170066036c04d80ed0215026e0198f19077d001e8b8808d20ee01147818333062200041aa80f1013619a4155800681370c44000914d015a0e6421f90770c4a03c404d9161037233fc68f86911a1d026e1888399087e18940788e951c6e1a4c3488ea30b363ac2046c9ff0c2e186448c40078622001c0e5809b01ee2eb41f980ad02d20304046808f0cda283a060c029062203c42cd80c081ef03dc003c44706221894083816b022e3d840034107820e18941888e2d0d163a22083c6250622173c04d86890d0e389a04dc1cb01ee2eb405681691ece11cc04d40f78cd61ef2078c0f701e2010c205917281ef03b4237816d06221b3407b41058442068a080c19f18ae36c41788da881ef1784237800101da11242678493200a040418882bf01ed04062378edc81ef03cc6dc8dc305de36ba079c00103b609141e183431ccd03c623780ed021a059c2f082ae81cf23ac0c7881e8147192c1a880a281cb253c0cd881e81bf029402f40d580022042059c5e10165004633d801081a301541408ca4802319ac0088156816f2b8405b8293057103261fe8ac4818f0c1417a884a818b474c072405180a207da007c101001d01ce58b80728187209c0cd8a9c817f000405240bd88862cc205dc93701ba261205bcc3f187a0dcc62040b388e202c408680b3086e112423e8cc90802100c1048471021a12e415d80011eae171c75b84c10916198c018807f845601fa059c4b90caa10dc238844901ce1974393847d0bc20aec04e8cc9016302c40598bcf02ba2e9a059c29307062e82058caf915ea0dcc576409d87d60fb42c683c90039026e0478918813337f418b4089873a24bc324893680a713ac00bc01708de0724029803900eb17841408cb6802f11bc0e4808908de000400b80a50112005c02b8099000211c404d809d004e119c21f80750bc2331402583d104ed026e04c8089002e015c2f084710002208c2a2828102520c241ba836f105a02c409b809b08ce32cc642864b061620aa058c8230a8a04a41ba836f105a00fc83b882a813b208c2a2883306ea04a200bc05708e2026403a846f013a02c42f083cd193600e400b40b1888612ac058409d8886026403a84710b9e02740c4818706fe1fe433d8018816306241bf831907ee0e6a04ec5cf013a0f44036409d879a014204dc471185e177c61a4099800211c42234095831e23ba044c00108e2022404a818300aa10a204ac07508e2177c6f8823e811300e4630407b82222b7a03ac03908de0724232800108ea1f1402184090bc22c2402983df165500ae10d801e803700ac00080750bc208f400d842b00f60224000840d012a21f404c831d054a337204cc4771ce102561fe9005012a39c466a80bf07bd025618e83c319ba02fc40f40738f8a0fc423a903b006611941ff8bb3199215e403980d107fa110203dc08907e211d41208135029201ec81d846507fe01cc66440899b560c746dd407b9aa20c746a14075805601d42f0823c80eb00e465e40738066483a015c00b075217841138039197a0e0c01c8ea08017002c0158f4f0bc2079c702406988e245e2021c001085500ae0058c91195e16742de802b0a220eea015c59d15fe09049168f6100120ef41ff8424801709042e7802b19222bfc0348001194e01cc65c800b00ee3d3c65d807508fa10c4125400b8b4e38541dd800b0012323c3e7804280f3129c03b85c7054e01e47ab800905ad01de19f83ff05ed01d6802905908fe310a039c0690d1a329a034c06908e240fc2e78f4f049501a6034846300e632e2015c02b00ee01d203cc2e50db101de000805307bd01d614985cf00ea01dc79d827c80ef0a4c03a824108fa10c40fc8de280eb090402c806080e737c492f40699eb201a41e5407187fa11bc2468f5900d315d42114061808211bc1fe8bb680b30fc423a83ff00b233242488f5907960054825402b8b9e080c10b401b80363944648831d1c81006e00d8383057a327200cc019065a00ac0ab4051849a0af418e8c94805700e47428039063a331200cc32d1d1a00e47554011802232841778cb480230bc41498e76801f21e41698942801b0c6c8608318800b025474440018bc200140648001001a003c15d400180020014213805106da1fbc2bf88a7005d003e00680730001003600c802b001a15d42ce85a300a2041c01c8010801b006400280c90002))) (q (q (ReplayFast.packedGroup 6 0xc7457a402b979e2be41788bbc80372ee41498af0802b0004003881a8013443441740058bc200ac0008005002a002415d840b081a006c01a8055006611dc43e807b006e3b8c23e8431045500de000834919320f0c061819e806700d402a80090056001415d840b081a006c01983ff00022bec57c8ca5084a020201ac009002a00ac00282bb0816103400d803307fe000441387c508ee00d44058037008a10943f48bbc808b000426f8ee2806f2be464d8425032900d60158001104e11dc00287c500120aec205840d003600cc1ff805700f6329421283491dc5006e15d8001003500ce88e82ba800b178401580090576102c2068015000a3cc40198562800b00ac0048015006621f405584770c4a0012019c02b00ae0a041968ca4805700242f0806d0bc2005c00a833f081600e481f802b00a2017418d8603034900ae00b903f00720054039840b091600ac8f583990132053a015c40b091600540398053002e40fc01c80010bc2002487c820f008a00cc06c849500150086405884d01fe20c200ac0150042460c078903e804300240118230802b17840118009002a103415d40158012005200dc0830fae209a00ac0230576102c000800700fd003600384cb039100267a785e100120792005c05704ee3182004c00d002a000c2f0800b0012032c0008009004200248018f591e9e474c8b18b7d0035008680180071e9e126460d87e3006a0242005c00d000e00542f0800b1e9e0004010802b093217943f180910c4a00d6046841103d100ae7a782b300923cbc827857516fa070c056805b06f60a42010c015000206f40e082a10aea15dc1598f4f0bc21f8c0068499000e0e9c0158f95011a0a040be8090801b00042f08021001a22d401b400d802a1784005800d0046004c18982a1019207ac011806300bd00362f0800b063200341e68096801b005418d8319000617840058f4f067e0034058803700ce0df40e8924f18fe021a006c3191e9e37c4006837f017e0e9a00ac0150bc200d2015c379005500d67a780390401005600585e1006a3d3c000910b15c201c40e2801506f20eb400d802b05660124054820d1ea900ae7a79283048e090c78887dc803711f47a7833f0956126426884a305660ebc28e801b080600ac4b74015800e3d3c885847d067e0054255837b21a6128c6644015815a0052043c0011e9e021c04e8fdd069a0b8413f82b2813b43ac0c0835a810f11f402684a305ba306a038c0010016178401a847d1e9e0cfc88581df15c21f1401b808700e2128c0da851d080641d418c8097824a037a043c7c51e9e0cfc2e3924f1fba0fac200858d0b5a3fa4167835a80e3000423e833f0f1210541b0841707a9019e009837d001900de0008036806b3d3c153905900ce014c00080351dc5014e011805280cf001c029800703923d3c1968ae0806b02dc570806708fe0dcc1498c9480173f5c000800a802b0ce40f1400b881600540388f4f03ca1dec005903f006a07045d88bbf0f6e005c12784d3095a142c3fc9059200a1f8c0c681e905b60d240b38090801701c43bd83ff0752002c7a781c5067e442c115896f0436021c45a824708fa3d8c28e83bd0946105c8e94087813e209c12d883480e33d3c2ba85ab1eae0acc885873b009a091c02c803718ce001c2558338802b00542bb8f94802b400c0048015201e11f47a781c5077a02747b18b110ef627d201bc03704a10176366867280a307bc0288c6503fe3762028c1f103e63212013c0270112056201dc03b040e0d5c165901e8047000401c85e100e2017423783fd0182008c04b8051010d008e23a8435189a21241ff802309b501461fe805d090a19ec1e685e1000e0ff4771866b00a103062f0805d00e210d423783fd19d6025c0438485079a0f0433d8050812f0f3411f4071800e1b342378071207e178402e816103e901c62f0804b079a01762f08039012e0304038805c8183025c01c80298052318204bc00707fa00047718475010e12142408417031219ac33d87f906520cd4028800108de001c81f8c4d012e08bc4fc40878072001c1fe8ee3048a021c0038ee303b60a9c1604063800e091403183fd079a00e40438ee280c7001c0318ee320b203ca031c09b000e1f1407084770026018c06880c707ae388c0af83131a8e030415d8e491fea112c57082a31d15030681f8c4d012e071a04dc0070f8a0d0c1ea8ee300c7018c075847d0209019e57082b908fe32d470581e11bd900a66e1831d1b5d004600e83ed0855001e00380390732001c01c846f00520c4418780110bc20512008c5e1163e07540e9857521ee002401383bd002100a61bc849b000e00e41bc839520c2010c2f0800708de184c0148045091a3cec2ba81bf01121b12022c613067e00cc28988a100221034626801b01120a046f5836b19bd00463098089002100ce23a80390c2602243e2833f00220ffc28e8b0917ca0c745e14011850239d472a82df1965001e2f08011005200cc033800723060004022867b08520c82008c0330021001e188800680670c3c1cc83dd00ce0c3c0b69077006605ac06680f908b6045400e8feb066200040ee40118bc200a40008f3b00224012033c5e1057600a479d8067061e3f8c1e881fa80cf178415d8029116a00a433d85e105763cec000862500ce01140e58cbf03ce384a033ccd304e6) (ReplayFast.packedGroup 6 0x3489b402d815e0012014c00d17350096000800d2201008e0068ef08043063c0024015811e0012009c0010109003e006851c801709cc0024009801a1052002c04300020ec4000800b001e0014411866b0a8a209c42786171e0e0a0c3d687af105e1d6c36f80bd01fa0112002c00b21f20004005800f109e004c413882f001200e40cc800480130004005800f105e209c42786170026202405280091d8a17840458477065a4222004c00101fa0494004400f801a00041bb8827002a208c01b866b09960084262847720ee009401180bd030a03f4014885f126e0c0c00740298002209c23b84cb007e21141e185e11ccd0096000882708ee0dd41418279153e217a011c0011046132c419882b014600ca010c01500a5006601c8398802b0004413801508ee00e40008471000e0e4c07a839f0bc2355200ac001000e2004000882708ee0cb42f080571949003e093875d0125001600280fd22fd002e0008015103600044138019001e001c23b80230042002c0c140218002209c2f08d610042185c7928dbc804703f4011866d0306178424f83d10201008e0008827105a45fc42640198002001c41381730956058c01684770016060c2f080fb07a2370c105823e802b005401180011032000424c837b09a212ac0b98029005e009482c867b0852178400c402f80021f141b780fd0116001c19f8827005a010464183e71f8e00ba020c001008100be0038ebb005d010642f8041101500be00080f5073e184c4238131068e352a016c001009100a60008029103d004623880108053003400082e30f8a0dbc24c808b06f6001c0b9833f104e1de464187ad07ce1b745cd802f0002209c23b866d06961a6a011c00d0002005419f88271096008c016884f0ef215243d687af0eb61b7c0238417005220fc17182550d9a20dc23b8fbd1ded011e00088270c2e152407e8113008e208a011c0011096202401188510356209c42787790f5a1b74000884b0096209a011c001002a212c40480231dc605cc024c21f0165008e00086711706040c3d6875b024e039200ac001002a0124011884a80970f1c2414023800220fc413882f1daa1ec438087ad0dba15344278255137620dc07f8023101101260008827000e072c312804908ee178400080ad1d120ce468b4049800218940e5804900720ffc0028e61079a0e82024c00f0f8a0cfc01c800517f23f1a020c0a110b5005600080150082001c425882f05ce153476987ad0dba008a023c671008b0f0c17c848e80470034000833f0046105400381db0d9a19b477b8647016a1a54171809b005101060008827014a3c141bc800f09aa048478987a700fa11dc25e8258805700e415d40158002209c00a80a500560de400f80d51da61ebc3c2849b08ee18cc2fb8828801f0004214800e804b001c0124035802e2f32016c023047500a6011816a803b0a1c00380f50c2600a405d802d01120072016c985005300a413989828053193c06e82870c26001c07a801d89ae352c01c8d568037000400f839f04da01ba006c00100520074413800d0036001c221802b00590076000800d0886006c01b800701ce3dd430b801c805b006c01b866b099611d41f1401d88ea0f7400e80298002003423e801b006e110c04a8822801b000423e800d2009007623e801b006e19ac2658262801b11d41ee8db9001a006e000844300362044472827511e5006e000801b0762206a00dc01d04ea006c1b1801d92f6000400d847d16723b8a00dc00108fa3b8c22180e1048a0b9c00d808f06ea3c3c3d786df0275006e000844301c209c440d40118f8a00a4016801d0036000421b844908fa1474066803522be004201ac47d1e32013c06b83ba8037007401480f102e6294c2f0801a803b00a4016847d090e10dc08684ad006a05dc0ba801d22be01347f485bb003500d63e28355089214741ff80d3071a0a540b2402d800203c47e280ef02e6087c08640298f8a10dc23e835508920c2c1bb827b0052047c39380ef01a500a60bb8064801f00a401b8007001d00a6003812d0cf600dc1968d7d007200d2005c001201100160168023005216040228073001600140204045805a0fc423a800100461f1401a80450092173c02581cf008e1fe43f78181093901260168023008a21f401483f108ea00043e285e10096370c2e181cf00563a92022c035008a17840244045805a002c01485750b0212dc01a85cf00a2012c0a085c7053a01146624029805a11d401180350bc200a402582b3030e011c00583cb00d23d5a028c383027e1322024c421196d011e43e8477196e370c68e80b902f60bf2014c02d0bc2000401180730016010443e840d0052011c23b8cb6808f11dc1528ce0805300a45ae8058808b1a04661402d8bc200b46568e8f063a39bc7a781ed1c0500b62f08045005a011c14982f11cf100b6024802d0f8a01e2024cb0905262fb2022c0490bc200b4000803500a211fc022847d09621e2481f8f4f00aa1a1c65b4055852637bc0f08e0c80a333141498eaa8093178401681471f1e0cb401680010f8a2f6c6568e9b1d1e0c74737842b00ee1a0474e40459dc600de00381c8806b00d42f08d82806b00d46bb831d189100d66248b4705260e0c6bf8d73006a016403082771acd00d60118073070635ca019c5e11b6100ae88b861701cd006e015801b05de)) (q (ReplayFast.packedGroup 4 0xdec00181350a2610dc01440078f8a112402a837b005e05cc001813500222ebc0148fe10f661f7a001c02100aa0ddc001801906ae005c0a9813d0f8a0b1c00381730932046c0204007800e000c00b832d00ae17841b28ca48033015483b8003083a00d40108003002e04f4168832d18cd000e02a8021000600640a940038006015400584d10062184c87c8377005e12ac16882d5004e184c0108135230606fc82f85750066006c16140339e7e00aa001c03100aa002c26890f906ee00bc255811b093205cc09a835707220b447158033000601061a28f3700960132019c613004e0152018d07700a9002e003800a8043001c010800b801623ca016c61106e20102010c05500420cb425d805a804300e402b80748003015426886130c2217ec000808919c5007e02a84d106e1005601888a6800f002c00a887d000e01144ab4015805a01144ab8021006605e4016817f002a44c44a3837d083e1854021801f1b96014a016c021005a00ce005897a803b00cc8ab4005803a0012006c00d1991016e176800480b30a640024055878a001201ec03d00090006000806a80a700040ad405180022f02027c001235d01360068ecc809700048b14049801a1312023c001014d011613780048087099400240418cfe001201fc1fd000900ce0008f8a805f) (q (ReplayFast.packedGroup 3 0xc09a832d003a00fa000c021027a000c02a813502e60dec000833f03520cb402b87c518aa0164201840d001a00a425185e10055000602a8049000e0014004835506ae004c00040098f8a01540248021027a00240078011005a007c2e2401180aa12640b98003026a08b4028833b008d003e02a800906f60e5c20787c5093205cc0248021027a054c00181350c222a9410891c1233a008c007804706760cac14d8284801f00ec5be40098f8a01541bd849902e601240018013004a013c0cb8051154a08448e08b950509001e02a849902e60124010813d02a6112400487c5071e001c00884d3002a003a008c44900aa) (ReplayFast.packedGroup 1 0x401e800a8003000c000927c800700dc000c5e10502000402b8039196d00060008021027a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28853 : (runProg 6 (evenMask 217) (s28853,get4 s28853 0) p28853).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [12] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h20 h24 h60 h63 h64 h68 h78 h80 h88 h100 h103 h104 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s28853 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4733 u14 14) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z1009 20),(R Z5495 u120 120),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u104 Z1953 104),(R Z6712 u64 64),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2769,Z7614,Z2769,Z2769⟩⟩,⟨⟨(R Z294 u78 78),Z4923,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u93 Z1292 93),(R Z5666 u100 100),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2203,(R Z6830 u68 68),Z2203,Z2203⟩,⟨(R u60 Z3054 60),(R Z7793 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z519,(R (R Z5093 u14 14) u78 78),Z519,Z519⟩,⟨(R u60 (R u20 Z1428 20) 60),(R Z6014 u68 68),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u109 Z2313 109),Z7125,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3465⟩,⟨⟨Z750,(R (R Z5173 u14 14) u78 78),Z750,Z750⟩,⟨(R u93 Z1593 93),Z6428,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2512 113),Z7386,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4761 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1131,Z5535,Z1131,Z1131⟩,⟨(R Z2000 u40 40),(R Z6748 u68 68),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z7704 u64 64),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z334,(R Z4975 u120 120),Z334,Z334⟩,⟨Z1347,(R Z5739 u120 120),Z1347,Z1347⟩,⟨Z2229,(R Z6854 u68 68),Z2229,Z2229⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7836 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z555,(R (R (R Z5111 u14 14) u78 78) u120 120),Z555,Z555⟩,⟨(R u29 Z1471 29),Z6118,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2330 45),Z7168,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3596⟩,⟨⟨Z797,(R Z5218 u120 120),Z797,Z797⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6542,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2553 113),(R Z7446 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4818 u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1193,(R Z5564 u103 103),Z1193,Z1193⟩,⟨Z2133,(R Z6773 u68 68),Z2133,Z2133⟩,⟨(R u113 Z2934 113),Z7736,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u24 Z365 24),(R Z5015 u100 100),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1384,(R (R Z5819 u103 103) u120 120),Z1384,Z1384⟩,⟨Z2247,(R (R Z6880 u64 64) u68 68),Z2247,Z2247⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z571,(R (R Z5131 u14 14) u78 78),Z571,Z571⟩,⟨(R u93 Z1496 93),Z6244,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2386 45),Z7258,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3672⟩,⟨⟨(R Z932 u84 84),Z5292,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1765,Z6588,Z1765,Z1765⟩,⟨(R u113 Z2612 113),(R Z7477 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R (R Z4144 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4887,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1211 24),Z5603,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2175,(R (R (R Z6792 u64 64) u68 68) u80 80),Z2175,Z2175⟩,⟨(R Z2994 u124 124),(R Z7765 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z485 u14 14),(R (R Z5060 u14 14) u78 78),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1412,(R Z5974 u68 68),Z1412,Z1412⟩,⟨Z2272,(R Z7026 u64 64),Z2272,Z2272⟩,Z3339⟩,⟨⟨Z601,(R (R (R Z5151 u14 14) u78 78) u100 100),Z601,Z601⟩,⟨Z1553,Z6350,Z1553,Z1553⟩,⟨(R (R Z2460 u40 40) u64 64),(R Z7301 u80 80),(R (R Z2460 u40 40) u64 64),(R (R Z2460 u40 40) u64 64)⟩,Z3735⟩,⟨⟨(R u20 Z992 20),Z5443,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1833,Z6658,Z1833,Z1833⟩,⟨(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),Z7546,(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124)⟩,Z4228⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4740,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1076 93),Z5515,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 Z1961 104),(R Z6718 u68 68),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2780,Z7620,Z2780,Z2780⟩⟩,⟨⟨(R Z299 u78 78),Z4930,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1327,(R (R Z5683 u103 103) u120 120),Z1327,Z1327⟩,⟨Z2212,(R (R Z6838 u64 64) u68 68),Z2212,Z2212⟩,⟨(R u60 Z3061 60),Z7819,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z539,(R (R Z5097 u14 14) u78 78),Z539,Z539⟩,⟨(R u60 (R u20 Z1433 20) 60),(R (R Z6026 u64 64) u68 68),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u109 Z2317 109),Z7139,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3472⟩,⟨⟨(R Z773 u80 80),(R (R (R Z5179 u14 14) u78 78) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u24 Z1623 24),(R Z6448 u64 64),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u113 Z2516 113),(R Z7404 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4766 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1143 u88 88),(R Z5544 u100 100),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120),(R Z6753 u68 68),(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7715,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z348 u103 103),Z4986,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1354,(R Z5769 u100 100),Z1354,Z1354⟩,⟨Z2235,(R Z6865 u68 68),Z2235,Z2235⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7841 u64 64),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z559,(R (R (R Z5117 u14 14) u78 78) u100 100),Z559,Z559⟩,⟨(R u93 Z1484 93),Z6156,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2335 45),Z7177,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3618⟩,⟨⟨(R Z803 u14 14),Z5236,(R Z803 u14 14),(R Z803 u14 14)⟩,⟨Z1712,Z6548,Z1712,Z1712⟩,⟨(R u113 Z2557 113),(R Z7455 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4836,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1198 u88 88),Z5570,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2154,(R (R Z6778 u64 64) u68 68),Z2154,Z2154⟩,⟨(R u60 Z2958 60),Z7748,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),(R Z5030 u103 103),(R (R (R Z400 u68 68) u80 80) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1390,(R Z5839 u120 120),Z1390,Z1390⟩,⟨Z2251,(R Z6932 u80 80),Z2251,Z2251⟩,Z3306⟩,⟨⟨Z576,(R (R Z5136 u14 14) u78 78),Z576,Z576⟩,⟨(R u29 Z1501 29),(R Z6294 u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z7274,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3680⟩,⟨⟨(R u20 Z941 20),(R Z5303 u120 120),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1811,Z6596,Z1811,Z1811⟩,⟨(R u113 Z2616 113),Z7490,(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R (R (R Z4160 u14 14) u78 78) u103 103)⟩⟩,⟨⟨⟨Z247,(R (R Z4907 u14 14) u78 78),Z247,Z247⟩,⟨(R u24 Z1215 24),(R (R Z5613 u100 100) u120 120),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2179,(R Z6800 u68 68),Z2179,Z2179⟩,⟨Z2999,Z7777,Z2999,Z2999⟩⟩,⟨⟨Z499,(R (R Z5064 u14 14) u78 78),Z499,Z499⟩,⟨Z1416,(R Z5986 u68 68),Z1416,Z1416⟩,⟨(R Z2291 u124 124),(R Z7075 u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3375⟩,⟨⟨(R Z614 u80 80),(R (R (R Z5157 u14 14) u78 78) u103 103),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6378,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u104 Z2472 104),Z7307,(R u104 Z2472 104),(R u104 Z2472 104)⟩,Z3756⟩,⟨⟨(R u24 (R u20 Z996 20) 24),Z5458,(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨(R u45 Z1873 45),Z6666,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2713 113),Z7553,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4751 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1091,Z5525,Z1091,Z1091⟩,⟨Z1967,(R Z6726 u68 68),Z1967,Z1967⟩,⟨(R Z2784 u120 120),Z7625,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z310,(R Z4962 u120 120),Z310,Z310⟩,⟨Z1335,(R Z5698 u120 120),Z1335,Z1335⟩,⟨Z2217,(R Z6843 u68 68),Z2217,Z2217⟩,⟨(R u60 Z3068 60),Z7823,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z544,(R (R Z5103 u14 14) u78 78),Z544,Z544⟩,⟨Z1451,(R Z6042 u80 80),Z1451,Z1451⟩,⟨(R u109 Z2321 109),Z7155,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3564⟩,⟨⟨Z783,(R (R (R Z5188 u14 14) u78 78) u120 120),Z783,Z783⟩,⟨(R (R Z1653 u80 80) u88 88),Z6508,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2524 49),(R Z7417 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4776 u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1147 u88 88),(R Z5551 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R u104 (R Z2082 u100 100) 104) u120 120),(R Z6759 u68 68),(R (R u104 (R Z2082 u100 100) 104) u120 120),(R (R u104 (R Z2082 u100 100) 104) u120 120)⟩,⟨(R u24 Z2853 24),Z7721,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4998 u120 120),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1358,(R (R Z5775 u100 100) u120 120),Z1358,Z1358⟩,⟨Z2239,(R Z6870 u68 68),Z2239,Z2239⟩,⟨Z3195,Z7849,Z3195,Z3195⟩⟩,⟨⟨Z563,(R (R Z5121 u14 14) u78 78),Z563,Z563⟩,⟨(R u93 Z1488 93),Z6192,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2358 109),(R Z7191 u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3633⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5269 u100 100) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1755,Z6560,Z1755,Z1755⟩,⟨(R u49 Z2578 49),(R Z7468 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3885⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4852,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u24 Z1203 24),(R Z5577 u120 120),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2159,(R (R Z6783 u68 68) u80 80),Z2159,Z2159⟩,⟨Z2978,Z7754,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z441 65),Z5037,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1394,(R Z5954 u68 68),Z1394,Z1394⟩,⟨Z2255,Z6952,Z2255,Z2255⟩,(R (R Z3314 u120 120) u127 127)⟩,⟨⟨Z580,(R (R Z5141 u14 14) u78 78),Z580,Z580⟩,⟨(R u29 Z1507 29),(R Z6314 u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2412 109),Z7278,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3686⟩,⟨⟨Z981,(R Z5423 u103 103),Z981,Z981⟩,⟨(R Z1817 u103 103),Z6632,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u60 Z2645 60),Z7497,(R u60 Z2645 60),(R u60 Z2645 60)⟩,(R (R (R Z4176 u14 14) u78 78) u120 120)⟩⟩,⟨⟨⟨(R Z271 u14 14),(R (R (R Z4911 u14 14) u78 78) u100 100),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u24 (R u20 Z1219 20) 24),(R (R Z5628 u103 103) u120 120),(R u24 (R u20 Z1219 20) 24),(R u24 (R u20 Z1219 20) 24)⟩,⟨Z2184,(R (R Z6805 u64 64) u68 68),Z2184,Z2184⟩,⟨(R u63 Z3018 63),Z7782,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z5068 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u60 Z1420 60),(R Z5994 u68 68),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2297 45),Z7082,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3385⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R (R Z5161 u14 14) u78 78) u120 120),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1567 29),Z6390,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2498 49),Z7360,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3761⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),(R Z5473 u103 103),(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1924,Z6674,Z1924,Z1924⟩,⟨Z2731,Z7559,Z2731,Z2731⟩,(R Z4392 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4756 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1108 24),Z5530,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1995,(R Z6735 u68 68),Z1995,Z1995⟩,⟨(R u63 Z2796 63),Z7688,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z328,(R Z4969 u100 100),Z328,Z328⟩,⟨Z1343,(R Z5721 u120 120),Z1343,Z1343⟩,⟨Z2222,(R Z6849 u68 68),Z2222,Z2222⟩,⟨(R (R u60 Z3075 60) u64 64),Z7830,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z548,(R (R (R Z5107 u14 14) u78 78) u103 103),Z548,Z548⟩,⟨(R (R Z1464 u84 84) u124 124),Z6078,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2325 109),Z7160,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3575⟩,⟨⟨Z787,(R Z5212 u100 100),Z787,Z787⟩,⟨(R (R Z1657 u80 80) u88 88),Z6528,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2549 113),(R Z7441 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3868⟩⟩,⟨⟨⟨Z88,Z4804,Z88,Z88⟩,⟨(R u24 Z1158 24),(R Z5559 u103 103),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z2115 109),(R (R Z6764 u68 68) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2921 113),Z7730,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z358,Z5005,Z358,Z358⟩,⟨Z1376,(R Z5794 u103 103),Z1376,Z1376⟩,⟨Z2243,(R Z6875 u68 68),Z2243,Z2243⟩,Z3207⟩,⟨⟨Z567,(R (R Z5127 u14 14) u78 78),Z567,Z567⟩,⟨(R u93 Z1492 93),Z6212,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2382,(R Z7198 u80 80),Z2382,Z2382⟩,Z3644⟩,⟨⟨Z926,(R Z5286 u103 103),Z926,Z926⟩,⟨(R Z1760 u100 100),Z6574,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2602 113),(R (R Z7473 u64 64) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R (R Z4130 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4874,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 (R u20 Z1207 20) 24),Z5593,(R u24 (R u20 Z1207 20) 24),(R u24 (R u20 Z1207 20) 24)⟩,⟨Z2170,(R (R Z6788 u68 68) u80 80),Z2170,Z2170⟩,⟨Z2990,(R Z7758 u64 64),Z2990,Z2990⟩⟩,⟨⟨Z455,Z5045,Z455,Z455⟩,⟨Z1406,(R Z5962 u68 68),Z1406,Z1406⟩,⟨(R u60 Z2259 60),Z7017,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3319⟩,⟨⟨Z584,(R (R Z5146 u14 14) u78 78),Z584,Z584⟩,⟨(R u93 Z1530 93),(R Z6333 u80 80),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2448,(R Z7292 u64 64),Z2448,Z2448⟩,Z3718⟩,⟨⟨(R Z986 u84 84),Z5434,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1826,Z6648,Z1826,Z1826⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z7516,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩,Z4204⟩⟩,⟨⟨⟨Z285,(R (R Z4915 u14 14) u78 78),Z285,Z285⟩,⟨(R u29 Z1255 29),Z5654,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2188,(R Z6813 u68 68),Z2188,Z2188⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7786 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z5089 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u20 Z1424 20),(R Z6006 u68 68),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2302 45),(R Z7106 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3434⟩,⟨⟨Z724,(R (R (R Z5167 u14 14) u78 78) u103 103),Z724,Z724⟩,⟨(R u93 Z1581 93),Z6412,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2508 113),Z7377,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3765⟩,⟨⟨(R u20 Z1005 20),Z5479,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1947 u40 40),(R Z6698 u64 64),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2750,Z7582,Z2750,Z2750⟩,Z4444⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4734,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1042,(R Z5504 u120 120),Z1042,Z1042⟩,⟨(R u104 Z1954 104),(R Z6713 u68 68),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2777,(R Z7617 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R Z295 u78 78),Z4926,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 Z1293 93),(R (R Z5668 u100 100) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2209,(R Z6832 u68 68),Z2209,Z2209⟩,⟨(R u60 Z3055 60),(R Z7795 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z522,(R (R (R Z5094 u14 14) u78 78) u103 103),Z522,Z522⟩,⟨(R u60 Z1429 60),(R Z6016 u68 68),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2314 109),Z7126,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3467⟩,⟨⟨Z767,(R (R (R Z5174 u14 14) u78 78) u120 120),Z767,Z767⟩,⟨(R Z1604 u127 127),Z6430,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2513 113),(R Z7387 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4762 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1140,Z5536,Z1140,Z1140⟩,⟨(R Z2001 u40 40),(R (R Z6749 u68 68) u80 80),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7712,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z340,Z4977,Z340,Z340⟩,⟨Z1348,(R Z5743 u120 120),Z1348,Z1348⟩,⟨Z2230,(R (R Z6855 u64 64) u68 68),Z2230,Z2230⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7838,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z556,(R (R Z5113 u14 14) u78 78),Z556,Z556⟩,⟨(R u29 Z1473 29),Z6130,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2331 45),(R Z7169 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3613⟩,⟨⟨(R Z798 u14 14),Z5224,(R Z798 u14 14),(R Z798 u14 14)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6544,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2554 113),(R Z7447 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4822 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1195 u88 88),Z5566,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2136,(R Z6774 u68 68),Z2136,Z2136⟩,⟨(R u113 Z2939 113),Z7737,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u24 Z367 24),(R Z5016 u100 100),(R u24 Z367 24),(R u24 Z367 24)⟩,⟨Z1385,(R (R Z5824 u103 103) u120 120),Z1385,Z1385⟩,⟨(R u60 Z2248 60),(R (R Z6882 u64 64) u68 68),(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z572,(R (R Z5132 u14 14) u78 78),Z572,Z572⟩,⟨(R u93 Z1497 93),Z6252,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2393 45),Z7260,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3674⟩,⟨⟨(R Z933 u84 84),(R Z5294 u120 120),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1770,Z6590,Z1770,Z1770⟩,⟨(R u113 Z2613 113),(R (R Z7478 u64 64) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R (R Z4148 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4899 u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 (R u20 Z1212 20) 24),Z5606,(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨Z2176,(R Z6793 u68 68),Z2176,Z2176⟩,⟨(R Z2995 u124 124),(R Z7767 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z488,(R (R Z5061 u14 14) u78 78),Z488,Z488⟩,⟨Z1413,(R Z5976 u68 68),Z1413,Z1413⟩,⟨Z2275,Z7028,Z2275,Z2275⟩,Z3341⟩,⟨⟨Z607,(R (R (R Z5152 u14 14) u78 78) u100 100),Z607,Z607⟩,⟨(R u29 Z1554 29),Z6352,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2461 u40 40) u64 64),(R Z7302 u80 80),(R (R Z2461 u40 40) u64 64),(R (R Z2461 u40 40) u64 64)⟩,Z3738⟩,⟨⟨(R u20 Z993 20),Z5448,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1834,Z6660,Z1834,Z1834⟩,⟨(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),Z7547,(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124)⟩,Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4743 u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1077 93),(R Z5517 u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z1962 104),(R Z6722 u68 68),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R Z2781 u120 120),Z7621,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z300,(R Z4933 u120 120),Z300,Z300⟩,⟨Z1329,(R Z5689 u120 120),Z1329,Z1329⟩,⟨Z2213,(R Z6839 u68 68),Z2213,Z2213⟩,⟨(R u60 Z3062 60),Z7820,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z541,(R (R (R Z5098 u14 14) u78 78) u120 120),Z541,Z541⟩,⟨Z1440,(R (R Z6028 u64 64) u68 68),Z1440,Z1440⟩,⟨(R u109 Z2318 109),(R Z7144 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3498⟩,⟨⟨(R Z774 u80 80),(R (R Z5181 u14 14) u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1629 u64 64),Z6494,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2518 113),(R Z7405 u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4771,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1144 u88 88),(R Z5545 u100 100),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120),(R Z6755 u68 68),(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120)⟩,⟨Z2841,Z7716,Z2841,Z2841⟩⟩,⟨⟨(R Z349 u103 103),Z4991,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1355,(R (R Z5770 u100 100) u120 120),Z1355,Z1355⟩,⟨Z2236,(R Z6867 u68 68),Z2236,Z2236⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7842 u64 64),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z560,(R (R Z5118 u14 14) u78 78),Z560,Z560⟩,⟨(R u93 Z1485 93),Z6170,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2337 45),Z7181,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3619⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5247,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1723,Z6552,Z1723,Z1723⟩,⟨(R u113 Z2558 113),(R Z7456 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4838,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1199 u88 88),Z5572,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2156,(R (R Z6779 u68 68) u80 80),Z2156,Z2156⟩,⟨(R u60 Z2959 60),Z7749,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z5032 u103 103) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1391,(R Z5848 u120 120),Z1391,Z1391⟩,⟨(R u60 Z2252 60),(R Z6939 u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨Z577,(R (R (R Z5138 u14 14) u78 78) u100 100),Z577,Z577⟩,⟨(R u29 Z1502 29),(R Z6298 u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2397 45),Z7275,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3682⟩,⟨⟨Z962,(R Z5308 u120 120),Z962,Z962⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z6598 u64 64),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2617 113),Z7494,(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R (R Z4164 u14 14) u78 78)⟩⟩,⟨⟨⟨Z263,(R (R Z4908 u14 14) u78 78),Z263,Z263⟩,⟨(R u24 Z1216 24),Z5619,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2180,(R Z6801 u68 68),Z2180,Z2180⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7778,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z500,(R (R (R Z5065 u14 14) u78 78) u103 103),Z500,Z500⟩,⟨(R u60 Z1417 60),(R Z5988 u68 68),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z7078 u80 80),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3376⟩,⟨⟨(R (R Z616 u68 68) u80 80),(R (R Z5158 u14 14) u78 78),(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨(R u29 Z1564 29),Z6380,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u104 Z2475 104),Z7314,(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3758⟩,⟨⟨(R u20 Z998 20),(R Z5460 u120 120),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u109 Z1905 109),Z6668,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2714 113),Z7554,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4753 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1095,Z5526,Z1095,Z1095⟩,⟨Z1969,(R Z6729 u68 68),Z1969,Z1969⟩,⟨(R Z2786 u120 120),Z7628,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z320,Z4964,Z320,Z320⟩,⟨Z1336,(R Z5703 u120 120),Z1336,Z1336⟩,⟨Z2218,(R Z6844 u68 68),Z2218,Z2218⟩,⟨(R u60 Z3072 60),(R Z7826 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z545,(R (R Z5104 u14 14) u78 78),Z545,Z545⟩,⟨(R (R Z1461 u84 84) u124 124),Z6046,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2322 109),Z7156,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3570⟩,⟨⟨Z784,Z5208,Z784,Z784⟩,⟨(R Z1654 u88 88),Z6510,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2525 49),(R Z7419 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4782,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1148,Z5552,Z1148,Z1148⟩,⟨Z2083,(R Z6760 u68 68),Z2083,Z2083⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7722 u64 64),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z353,Z5000,Z353,Z353⟩,⟨Z1359,(R (R Z5779 u100 100) u120 120),Z1359,Z1359⟩,⟨Z2240,(R Z6871 u68 68),Z2240,Z2240⟩,⟨Z3197,(R Z7851 u64 64),Z3197,Z3197⟩⟩,⟨⟨Z564,(R (R Z5122 u14 14) u78 78),Z564,Z564⟩,⟨(R u93 Z1489 93),Z6200,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2360 109),(R Z7195 u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3635⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5271 u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1756,Z6564,Z1756,Z1756⟩,⟨(R u49 Z2579 49),(R Z7469 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3886⟩⟩,⟨⟨⟨Z159,Z4854,Z159,Z159⟩,⟨(R u24 Z1204 24),(R Z5582 u120 120),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2164,(R (R Z6784 u68 68) u80 80),Z2164,Z2164⟩,⟨Z2979,Z7755,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z446 65),(R Z5038 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1395,(R Z5956 u68 68),Z1395,Z1395⟩,⟨(R u60 Z2256 60),Z6965,(R u60 Z2256 60),(R u60 Z2256 60)⟩,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨Z581,(R (R Z5142 u14 14) u78 78),Z581,Z581⟩,⟨(R u29 Z1509 29),(R Z6316 u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2421 109),Z7279,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3708⟩,⟨⟨(R Z983 u84 84),Z5425,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1820,Z6640,Z1820,Z1820⟩,⟨(R u60 (R u20 Z2646 20) 60),Z7498,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩,(R (R Z4184 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z273 u14 14),(R (R Z4912 u14 14) u78 78),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u24 (R u20 Z1220 20) 24),(R Z5634 u120 120),(R u24 (R u20 Z1220 20) 24),(R u24 (R u20 Z1220 20) 24)⟩,⟨Z2185,(R Z6807 u68 68),Z2185,Z2185⟩,⟨Z3041,Z7783,Z3041,Z3041⟩⟩,⟨⟨(R Z507 u78 78),(R (R (R Z5069 u14 14) u78 78) u120 120),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u20 Z1421 20),(R Z5996 u68 68),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2298 45),Z7089,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3386⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5163 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6394,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2505 49),(R Z7361 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3762⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),Z5474,(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1943,Z6692,Z1943,Z1943⟩,⟨Z2734,Z7562,Z2734,Z2734⟩,(R Z4408 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4757 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1111 24),(R Z5532 u100 100),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1996,(R Z6741 u68 68),Z1996,Z1996⟩,⟨Z2797,Z7691,Z2797,Z2797⟩⟩,⟨⟨Z329,(R Z4971 u103 103),Z329,Z329⟩,⟨Z1344,(R Z5726 u103 103),Z1344,Z1344⟩,⟨Z2223,(R Z6850 u68 68),Z2223,Z2223⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7831 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z550,(R (R Z5108 u14 14) u78 78),Z550,Z550⟩,⟨(R (R Z1465 u84 84) u124 124),Z6080,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2326 109),Z7161,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3578⟩,⟨⟨Z794,(R Z5214 u103 103),Z794,Z794⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6532 u64 64),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2550 113),(R Z7442 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4809 u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1167,(R Z5560 u103 103),Z1167,Z1167⟩,⟨(R u109 Z2116 109),(R Z6768 u68 68),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2927 113),(R Z7732 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u24 Z359 24),Z5006,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1380,(R Z5798 u120 120),Z1380,Z1380⟩,⟨Z2244,(R Z6876 u68 68),Z2244,Z2244⟩,Z3208⟩,⟨⟨Z568,(R (R (R Z5128 u14 14) u78 78) u100 100),Z568,Z568⟩,⟨(R u93 Z1493 93),(R Z6232 u64 64),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),(R (R Z7201 u64 64) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3645⟩,⟨⟨Z927,(R Z5287 u103 103),Z927,Z927⟩,⟨(R Z1761 u100 100),Z6576,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2603 113),(R Z7474 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R (R Z4132 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4876 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 (R u20 Z1208 20) 24),(R Z5594 u120 120),(R u24 (R u20 Z1208 20) 24),(R u24 (R u20 Z1208 20) 24)⟩,⟨Z2171,(R (R Z6789 u68 68) u80 80),Z2171,Z2171⟩,⟨Z2991,Z7759,Z2991,Z2991⟩⟩,⟨⟨Z459,(R Z5052 u120 120),Z459,Z459⟩,⟨Z1407,(R Z5966 u68 68),Z1407,Z1407⟩,⟨(R u60 Z2261 60),(R Z7021 u64 64),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3320⟩,⟨⟨Z585,(R (R (R Z5148 u14 14) u78 78) u100 100),Z585,Z585⟩,⟨(R u93 Z1531 93),(R Z6338 u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z7296 u80 80),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3719⟩,⟨⟨Z988,Z5437,Z988,Z988⟩,⟨Z1827,(R Z6650 u64 64),Z1827,Z1827⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z7521 u64 64),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩,Z4208⟩⟩,⟨⟨⟨Z286,(R (R Z4916 u14 14) u78 78),Z286,Z286⟩,⟨(R u93 Z1281 93),(R Z5655 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2189,(R Z6815 u68 68),Z2189,Z2189⟩,⟨(R (R Z3048 u124 124) u127 127),Z7787,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z5090 u14 14) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1425,(R Z6008 u68 68),Z1425,Z1425⟩,⟨(R u45 Z2303 45),Z7121,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3460⟩,⟨⟨Z729,(R (R (R (R Z5168 u14 14) u78 78) u103 103) u120 120),Z729,Z729⟩,⟨(R u93 Z1582 93),Z6416,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2509 113),Z7379,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3774⟩,⟨⟨(R u24 (R u20 Z1006 20) 24),(R (R Z5484 u103 103) u120 120),(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨(R Z1948 u40 40),(R Z6700 u64 64),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2754,Z7590,Z2754,Z2754⟩,(R Z4628 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4737,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u29 Z1044 29),(R Z5511 u100 100),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1956,(R (R Z6716 u68 68) u80 80),Z1956,Z1956⟩,⟨Z2778,Z7618,Z2778,Z2778⟩⟩,⟨⟨(R Z297 u78 78),(R Z4927 u100 100),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1304,(R Z5676 u120 120),Z1304,Z1304⟩,⟨Z2210,(R Z6833 u68 68),Z2210,Z2210⟩,⟨(R u60 Z3056 60),(R Z7796 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z531,(R (R Z5095 u14 14) u78 78),Z531,Z531⟩,⟨(R u60 (R u20 Z1431 20) 60),(R Z6020 u68 68),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u109 Z2315 109),Z7131,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3469⟩,⟨⟨(R Z771 u80 80),(R (R Z5176 u14 14) u78 78),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1606,Z6434,Z1606,Z1606⟩,⟨(R u113 Z2514 113),(R Z7398 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4763 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1141,(R Z5538 u120 120),Z1141,Z1141⟩,⟨(R Z2002 u40 40),(R Z6750 u68 68),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z7713,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z343,Z4979,Z343,Z343⟩,⟨Z1349,(R (R Z5757 u100 100) u120 120),Z1349,Z1349⟩,⟨Z2231,(R Z6863 u68 68),Z2231,Z2231⟩,⟨Z3158,(R Z7839 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z557,(R (R Z5115 u14 14) u78 78),Z557,Z557⟩,⟨(R u29 Z1475 29),Z6146,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2332 45),Z7170,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3614⟩,⟨⟨(R Z799 u14 14),(R Z5227 u103 103),(R Z799 u14 14),(R Z799 u14 14)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6545,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2555 113),(R (R Z7452 u64 64) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4830 u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1196 u88 88),Z5567,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2145,(R Z6775 u68 68),Z2145,Z2145⟩,⟨Z2942,Z7739,Z2942,Z2942⟩⟩,⟨⟨(R u24 Z370 24),(R (R Z5017 u100 100) u120 120),(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1388,(R (R Z5828 u103 103) u120 120),Z1388,Z1388⟩,⟨Z2249,(R (R Z6883 u64 64) u68 68),Z2249,Z2249⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z573,(R (R Z5133 u14 14) u78 78),Z573,Z573⟩,⟨(R u93 Z1499 93),Z6270,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z7264 u64 64),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3675⟩,⟨⟨Z934,Z5296,Z934,Z934⟩,⟨Z1788,Z6592,Z1788,Z1788⟩,⟨(R u113 Z2614 113),(R (R Z7485 u64 64) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R (R (R Z4152 u14 14) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4904 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 (R u20 Z1213 20) 24),(R (R Z5609 u100 100) u103 103),(R u24 (R u20 Z1213 20) 24),(R u24 (R u20 Z1213 20) 24)⟩,⟨Z2177,(R Z6795 u68 68),Z2177,Z2177⟩,⟨(R Z2996 u124 124),(R Z7768 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z489,(R (R Z5062 u14 14) u78 78),Z489,Z489⟩,⟨Z1414,(R Z5978 u68 68),Z1414,Z1414⟩,⟨Z2281,(R Z7033 u64 64),Z2281,Z2281⟩,Z3372⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R (R (R (R Z5153 u14 14) u78 78) u100 100) u120 120),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u29 Z1555 29),Z6358,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u104 Z2466 104),(R Z7303 u80 80),(R u104 Z2466 104),(R u104 Z2466 104)⟩,Z3739⟩,⟨⟨(R u24 (R u20 Z994 20) 24),(R Z5450 u120 120),(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1838,Z6662,Z1838,Z1838⟩,⟨(R u49 Z2682 49),Z7550,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4744,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1082 93),Z5521,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 Z1963 104),(R Z6724 u68 68),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z2782 u120 120),(R Z7622 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z308,Z4935,Z308,Z308⟩,⟨Z1330,Z5693,Z1330,Z1330⟩,⟨Z2214,(R Z6841 u68 68),Z2214,Z2214⟩,⟨(R u60 Z3066 60),Z7821,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z542,(R (R Z5100 u14 14) u78 78),Z542,Z542⟩,⟨Z1442,Z6030,Z1442,Z1442⟩,⟨(R u109 Z2319 109),Z7152,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3500⟩,⟨⟨Z776,(R (R (R Z5183 u14 14) u78 78) u120 120),Z776,Z776⟩,⟨Z1639,Z6496,Z1639,Z1639⟩,⟨(R u113 Z2521 113),(R Z7406 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4772,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1145 u88 88),(R (R Z5547 u100 100) u120 120),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u120 120),(R Z6757 u68 68),(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R u104 (R Z2080 u103 103) 104) u120 120)⟩,⟨(R u24 Z2844 24),Z7719,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4994 u103 103),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1356,(R Z5772 u100 100),Z1356,Z1356⟩,⟨Z2237,(R (R Z6868 u64 64) u68 68),Z2237,Z2237⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7845 u64 64),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z561,(R (R (R Z5119 u14 14) u78 78) u103 103),Z561,Z561⟩,⟨(R u93 Z1486 93),(R Z6174 u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2356 109),Z7183,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3620⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5248 u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1735,Z6554,Z1735,Z1735⟩,⟨Z2574,(R Z7457 u80 80),Z2574,Z2574⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4841 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1200,(R Z5573 u120 120),Z1200,Z1200⟩,⟨Z2157,(R (R Z6780 u68 68) u80 80),Z2157,Z2157⟩,⟨(R u60 Z2962 60),Z7750,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u65 Z434 65),(R Z5034 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1392,(R Z5853 u120 120),Z1392,Z1392⟩,⟨Z2253,(R Z6941 u80 80),Z2253,Z2253⟩,(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨⟨Z578,(R (R Z5139 u14 14) u78 78),Z578,Z578⟩,⟨(R u29 Z1504 29),(R Z6310 u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z7276,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3683⟩,⟨⟨Z979,(R Z5421 u100 100),Z979,Z979⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z6600 u64 64),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2626,Z7495,Z2626,Z2626⟩,(R (R Z4168 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R (R Z4909 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u24 Z1217 24),(R Z5621 u120 120),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2182,(R Z6803 u68 68),Z2182,Z2182⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7780,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z501,(R (R Z5066 u14 14) u78 78),Z501,Z501⟩,⟨(R u20 Z1418 20),(R Z5990 u68 68),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z7079 u80 80),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3382⟩,⟨⟨(R (R Z617 u68 68) u80 80),(R (R Z5159 u14 14) u78 78),(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,⟨(R u29 Z1565 29),Z6382,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u104 Z2478 104),Z7326,(R u104 Z2478 104),(R u104 Z2478 104)⟩,Z3759⟩,⟨⟨(R u20 Z999 20),(R (R Z5465 u100 100) u103 103),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u109 Z1906 109),(R Z6670 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2719 113),Z7555,(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z4340 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4754 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1102,Z5527,Z1102,Z1102⟩,⟨Z1975,(R (R Z6733 u68 68) u80 80),Z1975,Z1975⟩,⟨Z2787,(R Z7629 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z321,Z4966,Z321,Z321⟩,⟨Z1337,(R Z5717 u103 103),Z1337,Z1337⟩,⟨Z2219,(R Z6846 u68 68),Z2219,Z2219⟩,⟨(R (R u60 Z3073 60) u64 64),Z7828,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z546,(R (R (R Z5105 u14 14) u78 78) u100 100),Z546,Z546⟩,⟨(R Z1462 u124 124),Z6050,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2323 109),(R Z7157 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3572⟩,⟨⟨Z785,Z5210,Z785,Z785⟩,⟨(R Z1655 u80 80),Z6512,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2528 49),(R Z7437 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4799,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1154 24),(R Z5555 u120 120),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u45 Z2084 45),(R Z6762 u68 68),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2893,(R Z7726 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z355,(R Z5002 u100 100),Z355,Z355⟩,⟨Z1360,(R (R Z5784 u100 100) u120 120),Z1360,Z1360⟩,⟨Z2241,(R Z6872 u68 68),Z2241,Z2241⟩,⟨Z3198,(R Z7852 u64 64),Z3198,Z3198⟩⟩,⟨⟨Z565,(R (R (R Z5123 u14 14) u78 78) u120 120),Z565,Z565⟩,⟨(R u93 Z1490 93),Z6208,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2361 109),(R Z7196 u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3639⟩,⟨⟨Z883,(R (R Z5273 u100 100) u120 120),Z883,Z883⟩,⟨Z1758,(R Z6566 u64 64),Z1758,Z1758⟩,⟨(R u49 Z2587 49),(R Z7470 u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,(R (R Z4052 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4855 u120 120),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u24 Z1205 24),Z5587,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2165,(R (R Z6786 u68 68) u80 80),Z2165,Z2165⟩,⟨Z2982,Z7756,Z2982,Z2982⟩⟩,⟨⟨(R u65 Z447 65),Z5040,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1396,(R Z5958 u68 68),Z1396,Z1396⟩,⟨Z2257,Z7004,Z2257,Z2257⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z582,(R (R Z5143 u14 14) u78 78),Z582,Z582⟩,⟨(R u93 Z1527 93),(R Z6326 u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z7282 u64 64),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,Z3710⟩,⟨⟨(R Z984 u84 84),Z5426,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1821,Z6644,Z1821,Z1821⟩,⟨(R u20 Z2647 20),Z7499,(R u20 Z2647 20),(R u20 Z2647 20)⟩,Z4196⟩⟩,⟨⟨⟨Z276,(R (R (R Z4913 u14 14) u78 78) u103 103),Z276,Z276⟩,⟨(R u24 Z1221 24),(R Z5639 u120 120),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2186,(R Z6811 u68 68),Z2186,Z2186⟩,⟨Z3045,Z7784,Z3045,Z3045⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z5071 u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u60 (R u20 Z1422 20) 60),(R Z6002 u68 68),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u45 Z2299 45),Z7100,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3417⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5165 u14 14) u78 78) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6408,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2506 113),Z7364,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3763⟩,⟨⟨(R u20 Z1003 20),Z5475,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1945 u40 40),Z6693,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2748,(R Z7565 u64 64),Z2748,Z2748⟩,Z4424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z4758 u14 14) u78 78) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1114,Z5533,Z1114,Z1114⟩,⟨(R Z1998 u40 40),(R Z6742 u68 68),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 Z2807 63),(R Z7696 u64 64),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z331,Z4972,Z331,Z331⟩,⟨Z1345,(R (R Z5728 u103 103) u120 120),Z1345,Z1345⟩,⟨Z2224,(R Z6851 u68 68),Z2224,Z2224⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7832 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z551,(R (R Z5109 u14 14) u78 78),Z551,Z551⟩,⟨(R u29 Z1468 29),Z6082,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2328 109),(R Z7162 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3589⟩,⟨⟨Z795,Z5215,Z795,Z795⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6534,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2551 113),(R (R Z7443 u64 64) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4811,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1186,(R Z5561 u103 103),Z1186,Z1186⟩,⟨(R u109 Z2121 109),(R Z6769 u68 68),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2928 113),Z7734,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u24 Z361 24),Z5007,(R u24 Z361 24),(R u24 Z361 24)⟩,⟨Z1382,(R Z5803 u120 120),Z1382,Z1382⟩,⟨(R u60 Z2245 60),(R (R Z6877 u64 64) u68 68),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3209⟩,⟨⟨Z569,(R (R Z5129 u14 14) u78 78),Z569,Z569⟩,⟨(R u93 Z1494 93),(R Z6234 u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2384 45),Z7223,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3651⟩,⟨⟨(R Z930 u84 84),(R (R Z5288 u103 103) u120 120),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1762 u100 100),Z6578,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2604 113),(R Z7475 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R (R Z4136 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4879 u103 103) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1209 24),Z5599,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2172,(R (R Z6790 u68 68) u80 80),Z2172,Z2172⟩,⟨Z2992,(R Z7762 u64 64),Z2992,Z2992⟩⟩,⟨⟨Z475,(R (R Z5058 u14 14) u78 78),Z475,Z475⟩,⟨Z1408,(R Z5968 u68 68),Z1408,Z1408⟩,⟨(R u60 Z2262 60),Z7022,(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3333⟩,⟨⟨Z588,(R (R (R (R Z5149 u14 14) u78 78) u100 100) u103 103),Z588,Z588⟩,⟨(R u93 Z1533 93),(R (R Z6346 u64 64) u80 80),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2458 u64 64),(R Z7297 u80 80),(R Z2458 u64 64),(R Z2458 u64 64)⟩,Z3722⟩,⟨⟨(R u24 (R u20 Z990 20) 24),(R Z5439 u120 120),(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1828,Z6654,Z1828,Z1828⟩,⟨(R (R (R Z2677 u84 84) u100 100) u120 120),Z7533,(R (R (R Z2677 u84 84) u100 100) u120 120),(R (R (R Z2677 u84 84) u100 100) u120 120)⟩,(R Z4216 u100 100)⟩⟩,⟨⟨⟨Z289,(R (R (R Z4917 u14 14) u78 78) u120 120),Z289,Z289⟩,⟨(R u93 Z1286 93),Z5657,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2197,(R (R Z6817 u64 64) u68 68),Z2197,Z2197⟩,⟨(R Z3049 u124 124),(R Z7790 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z512,(R (R Z5091 u14 14) u78 78),Z512,Z512⟩,⟨(R u60 Z1426 60),(R Z6010 u68 68),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2306 45),Z7122,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3463⟩,⟨⟨Z747,(R (R (R Z5170 u14 14) u78 78) u103 103),Z747,Z747⟩,⟨(R u93 Z1590 93),Z6424,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2510 113),Z7381,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3810⟩,⟨⟨(R u24 (R u20 Z1007 20) 24),(R Z5486 u103 103),(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨(R Z1950 u40 40),Z6704,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2757,Z7612,Z2757,Z2757⟩,(R (R Z4636 u103 103) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4739,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1070 93),(R Z5513 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1960,(R Z6717 u68 68),Z1960,Z1960⟩,⟨Z2779,Z7619,Z2779,Z2779⟩⟩,⟨⟨(R Z298 u78 78),(R Z4929 u103 103),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1307,(R Z5681 u103 103),Z1307,Z1307⟩,⟨Z2211,(R Z6837 u68 68),Z2211,Z2211⟩,⟨(R u60 Z3060 60),Z7818,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z533,(R (R Z5096 u14 14) u78 78),Z533,Z533⟩,⟨(R u60 Z1432 60),(R Z6024 u68 68),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2316 109),Z7133,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3470⟩,⟨⟨(R Z772 u80 80),(R (R Z5178 u14 14) u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u24 Z1617 24),Z6440,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2515 113),(R Z7400 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4764 u14 14) u78 78) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1142 u88 88),(R (R Z5543 u100 100) u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u104 Z2071 104),(R Z6751 u68 68),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z7714,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z347,Z4980,Z347,Z347⟩,⟨Z1353,(R (R (R Z5764 u100 100) u103 103) u120 120),Z1353,Z1353⟩,⟨Z2232,(R Z6864 u68 68),Z2232,Z2232⟩,⟨(R (R Z3179 u61 61) u64 64),Z7840,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z558,(R (R Z5116 u14 14) u78 78),Z558,Z558⟩,⟨(R (R u29 Z1483 29) u61 61),Z6154,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2334 45),(R Z7173 u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3615⟩,⟨⟨Z802,(R Z5231 u120 120),Z802,Z802⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6546,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2556 113),(R Z7454 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4831,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1197 u88 88),(R Z5568 u120 120),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2150,(R Z6777 u68 68),Z2150,Z2150⟩,⟨Z2946,(R Z7740 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u104 Z383 104),(R Z5029 u103 103),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1389,(R (R Z5833 u103 103) u120 120),Z1389,Z1389⟩,⟨(R u60 Z2250 60),(R Z6886 u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z574,(R (R (R Z5134 u14 14) u78 78) u120 120),Z574,Z574⟩,⟨Z1500,(R Z6290 u64 64),Z1500,Z1500⟩,⟨(R u45 Z2395 45),Z7272,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3677⟩,⟨⟨Z936,(R Z5299 u120 120),Z936,Z936⟩,⟨Z1789,Z6594,Z1789,Z1789⟩,⟨(R u113 Z2615 113),(R (R Z7487 u64 64) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,(R (R Z4156 u14 14) u78 78)⟩⟩,⟨⟨⟨Z244,(R (R Z4906 u14 14) u78 78),Z244,Z244⟩,⟨(R u24 (R u20 Z1214 20) 24),(R Z5610 u100 100),(R u24 (R u20 Z1214 20) 24),(R u24 (R u20 Z1214 20) 24)⟩,⟨Z2178,(R Z6799 u68 68),Z2178,Z2178⟩,⟨(R Z2998 u124 124),Z7776,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z495,(R (R (R Z5063 u14 14) u78 78) u100 100),Z495,Z495⟩,⟨(R u20 Z1415 20),(R Z5980 u68 68),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z7069 u80 80),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3373⟩,⟨⟨(R (R Z613 u68 68) u80 80),(R (R (R Z5155 u14 14) u78 78) u100 100),(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨(R u29 Z1556 29),Z6362,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u104 Z2469 104),(R (R Z7306 u64 64) u80 80),(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3741⟩,⟨⟨(R u24 (R u20 Z995 20) 24),(R Z5456 u103 103),(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1871,Z6664,Z1871,Z1871⟩,⟨(R u113 Z2708 113),Z7552,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4747 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1083 93),(R Z5524 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u104 Z1966 104),(R Z6725 u68 68),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R Z2783 u120 120),Z7623,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z309,Z4960,Z309,Z309⟩,⟨Z1333,(R Z5694 u120 120),Z1333,Z1333⟩,⟨Z2215,(R Z6842 u68 68),Z2215,Z2215⟩,⟨(R u60 Z3067 60),(R Z7822 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z543,(R (R Z5102 u14 14) u78 78),Z543,Z543⟩,⟨Z1445,Z6036,Z1445,Z1445⟩,⟨(R u109 Z2320 109),Z7154,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3506⟩,⟨⟨Z782,(R (R Z5185 u14 14) u78 78),Z782,Z782⟩,⟨Z1645,Z6500,Z1645,Z1645⟩,⟨(R u49 Z2523 49),(R Z7416 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4773,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1146,(R Z5549 u100 100),Z1146,Z1146⟩,⟨(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120),(R Z6758 u68 68),(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120)⟩,⟨(R u24 Z2847 24),Z7720,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R Z351 u103 103),Z4995,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1357,(R Z5774 u100 100),Z1357,Z1357⟩,⟨Z2238,(R Z6869 u68 68),Z2238,Z2238⟩,⟨(R Z3183 u61 61),(R Z7847 u64 64),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z562,(R (R Z5120 u14 14) u78 78),Z562,Z562⟩,⟨(R u93 Z1487 93),Z6184,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2357 109),(R Z7187 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3632⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5254 u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1736,Z6556,Z1736,Z1736⟩,⟨Z2575,(R (R Z7460 u64 64) u80 80),Z2575,Z2575⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4851 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 (R u20 Z1202 20) 24),Z5575,(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨Z2158,(R (R Z6782 u68 68) u80 80),Z2158,Z2158⟩,⟨Z2965,(R Z7753 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z440 65),Z5036,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1393,(R Z5858 u120 120),Z1393,Z1393⟩,⟨(R u60 Z2254 60),(R Z6943 u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z579,(R (R (R Z5140 u14 14) u78 78) u103 103),Z579,Z579⟩,⟨(R u29 Z1505 29),(R Z6312 u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2409 109),(R Z7277 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3684⟩,⟨⟨Z980,Z5422,Z980,Z980⟩,⟨(R (R Z1814 u100 100) u103 103),Z6630,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2628,Z7496,Z2628,Z2628⟩,(R (R Z4172 u14 14) u78 78)⟩⟩,⟨⟨⟨Z270,(R (R Z4910 u14 14) u78 78),Z270,Z270⟩,⟨(R u24 (R u20 Z1218 20) 24),Z5623,(R u24 (R u20 Z1218 20) 24),(R u24 (R u20 Z1218 20) 24)⟩,⟨Z2183,(R Z6804 u68 68),Z2183,Z2183⟩,⟨(R u60 Z3009 60),(R Z7781 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z505,(R (R Z5067 u14 14) u78 78),Z505,Z505⟩,⟨Z1419,(R Z5992 u68 68),Z1419,Z1419⟩,⟨(R (R Z2294 u100 100) u124 124),(R (R Z7081 u64 64) u80 80),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3384⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5160 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6386,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R Z2484 u80 80),Z7356,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3760⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),(R (R Z5469 u100 100) u120 120),(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨(R Z1920 u103 103),(R Z6672 u64 64),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2726 113),(R Z7556 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4755 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1107 24),(R Z5528 u120 120),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1989,(R Z6734 u68 68),Z1989,Z1989⟩,⟨(R u63 Z2795 63),(R Z7631 u64 64),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z323,Z4968,Z323,Z323⟩,⟨Z1342,Z5719,Z1342,Z1342⟩,⟨Z2220,(R (R Z6847 u64 64) u68 68),Z2220,Z2220⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7829 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z547,(R (R Z5106 u14 14) u78 78),Z547,Z547⟩,⟨(R (R Z1463 u84 84) u124 124),Z6058,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2324 109),Z7159,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3574⟩,⟨⟨Z786,Z5211,Z786,Z786⟩,⟨(R (R Z1656 u80 80) u88 88),Z6518,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2530 49),(R Z7438 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3866⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4802,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u24 Z1155 24),Z5557,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z2110 109),(R (R Z6763 u64 64) u68 68),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u49 Z2895 49),Z7728,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u24 Z356 24),(R Z5004 u103 103),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1370,(R (R Z5792 u103 103) u120 120),Z1370,Z1370⟩,⟨Z2242,(R (R Z6873 u64 64) u68 68),Z2242,Z2242⟩,Z3205⟩,⟨⟨Z566,(R (R Z5125 u14 14) u78 78),Z566,Z566⟩,⟨(R u93 Z1491 93),Z6210,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2363 109),(R Z7197 u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3642⟩,⟨⟨(R u20 Z894 20),(R Z5281 u120 120),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1759 u100 100),(R Z6568 u64 64),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u49 Z2591 49),(R Z7471 u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R (R Z4124 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4872 u120 120),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u24 (R u20 Z1206 20) 24),(R Z5590 u103 103),(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨Z2166,(R (R Z6787 u68 68) u80 80),Z2166,Z2166⟩,⟨Z2989,Z7757,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z452 65),(R Z5043 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1402,(R Z5960 u68 68),Z1402,Z1402⟩,⟨(R u60 Z2258 60),(R Z7008 u64 64),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3318⟩,⟨⟨Z583,(R (R (R Z5144 u14 14) u78 78) u120 120),Z583,Z583⟩,⟨(R u93 Z1528 93),(R Z6328 u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2435,(R Z7291 u64 64),Z2435,Z2435⟩,Z3716⟩,⟨⟨(R Z985 u84 84),(R Z5427 u120 120),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1822,Z6645,Z1822,Z1822⟩,⟨(R u60 (R u20 Z2648 20) 60),(R Z7500 u64 64),(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩,Z4200⟩⟩,⟨⟨⟨Z277,(R (R Z4914 u14 14) u78 78),Z277,Z277⟩,⟨Z1254,(R Z5648 u120 120),Z1254,Z1254⟩,⟨Z2187,(R Z6812 u68 68),Z2187,Z2187⟩,⟨(R (R Z3046 u124 124) u127 127),Z7785,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z509,(R (R Z5088 u14 14) u78 78),Z509,Z509⟩,⟨(R u60 Z1423 60),(R Z6004 u68 68),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2301 45),Z7101,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3422⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5166 u14 14) u78 78) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1580 93),Z6410,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2507 113),(R Z7369 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3764⟩,⟨⟨(R u20 Z1004 20),(R Z5477 u120 120),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1946 u40 40),Z6694,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2749,(R Z7566 u64 64),Z2749,Z2749⟩,(R Z4440 u103 103)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z4760 u14 14) u78 78) u103 103),Z35,Z35⟩,⟨Z1128,(R Z5534 u103 103),Z1128,Z1128⟩,⟨(R Z1999 u40 40),(R Z6745 u68 68),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z7699,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z332,Z4973,Z332,Z332⟩,⟨Z1346,Z5736,Z1346,Z1346⟩,⟨Z2225,(R Z6852 u68 68),Z2225,Z2225⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7835,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z554,(R (R Z5110 u14 14) u78 78),Z554,Z554⟩,⟨(R u29 Z1469 29),Z6086,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2329,Z7167,Z2329,Z2329⟩,Z3591⟩,⟨⟨Z796,Z5216,Z796,Z796⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6536,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2552 113),(R Z7444 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4815,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1190,(R (R Z5562 u103 103) u120 120),Z1190,Z1190⟩,⟨(R u109 Z2122 109),(R Z6772 u68 68),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2933 113),Z7735,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z364,Z5010,Z364,Z364⟩,⟨Z1383,(R Z5812 u120 120),Z1383,Z1383⟩,⟨Z2246,(R Z6879 u68 68),Z2246,Z2246⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z570,(R (R (R Z5130 u14 14) u78 78) u103 103),Z570,Z570⟩,⟨(R u93 Z1495 93),Z6238,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z7241,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3671⟩,⟨⟨(R Z931 u84 84),(R Z5290 u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1763,Z6580,Z1763,Z1763⟩,⟨(R u113 Z2605 113),(R Z7476 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R (R Z4140 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4881 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1210 24),Z5601,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2174,(R (R Z6791 u68 68) u80 80),Z2174,Z2174⟩,⟨(R Z2993 u124 124),Z7764,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z482 u14 14),(R (R Z5059 u14 14) u78 78),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1409,(R (R Z5970 u68 68) u80 80),Z1409,Z1409⟩,⟨Z2269,Z7024,Z2269,Z2269⟩,Z3335⟩,⟨⟨Z594,(R (R (R Z5150 u14 14) u78 78) u100 100),Z594,Z594⟩,⟨(R u93 Z1535 93),(R (R Z6348 u64 64) u80 80),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2459 u40 40) u64 64),(R Z7300 u80 80),(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,Z3733⟩,⟨⟨(R u20 Z991 20),Z5441,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1832,Z6656,Z1832,Z1832⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),(R Z7538 u64 64),(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩,(R Z4224 u103 103)⟩⟩,⟨⟨⟨Z292,(R (R Z4919 u14 14) u78 78),Z292,Z292⟩,⟨(R u93 Z1287 93),(R (R Z5664 u100 100) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2199,(R Z6829 u68 68),Z2199,Z2199⟩,⟨(R (R Z3050 u124 124) u127 127),Z7792,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z518,(R (R (R Z5092 u14 14) u78 78) u100 100),Z518,Z518⟩,⟨(R u20 Z1427 20),(R Z6012 u68 68),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R (R u45 Z2312 45) u61 61),Z7124,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3464⟩,⟨⟨Z748,(R (R Z5172 u14 14) u78 78),Z748,Z748⟩,⟨(R u93 Z1591 93),Z6426,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2511 113),(R Z7382 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3816⟩,⟨⟨(R u24 (R u20 Z1008 20) 24),(R Z5490 u120 120),(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨(R u104 Z1951 104),(R Z6708 u64 64),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2768,Z7613,Z2768,Z2768⟩,Z4652⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28853 ok28853)
