import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s26537 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244399) (lf 57349) (lf 57349)) (node (lf 59926403964965) (lf 13422362664) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874249) (lf 6494001589552452780046) (lf 57729796874249) (lf 57729796874249)) (lf 15503777959)) (node (node (lf 110510650499205) (lf 11543085091) (lf 110510650499205) (lf 110510650499205)) (node (lf 105564995961004) (lf 9298077843139431333934) (lf 105564995961004) (lf 105564995961004)) (node (lf 53331750412365) (lf 101166076067876) (lf 53331750412365) (lf 53331750412365)) (lf 8389566549)) (node (node (lf 114908697059465) (lf 15033720928) (lf 114908697059465) (lf 114908697059465)) (node (lf 9076653868811560468630) (lf 138551887888456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967038103) (lf 17181802604) (lf 14967038103) (lf 14967038103)) (lf 17249050817)) (node (node (lf 104464276177038) (lf 86866653413406) (lf 104464276177038) (lf 104464276177038)) (node (lf 1564831) (lf 6789149491433807593480) (lf 1564831) (lf 1564831)) (node (lf 17248821471) (lf 8560172056890246201400) (lf 17248821471) (lf 17248821471)) (lf 3440961))) (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (node (lf 26941189349415) (lf 7895990184446622285868) (lf 26941189349415) (lf 26941189349415)) (node (lf 13490495625) (lf 96766955749396) (lf 13490495625) (lf 13490495625)) (lf 16040943787)) (node (node (lf 1417355) (lf 1135006070465912884) (lf 1417355) (lf 1417355)) (node (lf 33538930286629) (lf 7527136372163099492404) (lf 33538930286629) (lf 33538930286629)) (node (lf 123709085556881) (lf 130853024677926) (lf 123709085556881) (lf 123709085556881)) (lf 2023543)) (node (node (lf 5704425477) (lf 9297870661063897497616) (lf 5704425477) (lf 5704425477)) (node (lf 4362543145) (lf 15033172046) (lf 4362543145) (lf 4362543145)) (node (lf 761931) (lf 7231952429390097743908) (lf 761931) (lf 761931)) (lf 3326217)) (node (node (lf 125906229502117) (lf 6715425577628246376478) (lf 125906229502117) (lf 125906229502117)) (node (lf 565315) (lf 8707691939896383438856) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 8560181070686570725444) (lf 1892547) (lf 1892547)) (lf 3375433))) (node (node (node (lf 1613957) (lf 963849490866397200) (lf 1613957) (lf 1613957)) (node (lf 131403519221927) (lf 105564659515436) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114947140) (lf 101165136543766) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 139104127590605)) (node (node (lf 43433863553039) (lf 13087801408) (lf 43433863553039) (lf 43433863553039)) (node (lf 134702322458773) (lf 109963377180726) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134419) (lf 127555697705016) (lf 14430134419) (lf 14430134419)) (lf 7852597305)) (node (node (lf 118209782145171) (lf 9297942718657935556624) (lf 118209782145171) (lf 118209782145171)) (node (lf 516147) (lf 140751448006736) (lf 516147) (lf 516147)) (node (lf 8389369933) (lf 8707691956389057855526) (lf 8389369933) (lf 8389369933)) (lf 3522847)) (node (node (lf 1035927981061849222) (lf 963857187447881758) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111747322053) (lf 1153049057083326472) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564549) (lf 9003074071839315427408) (lf 7852564549) (lf 7852564549)) (lf 3391829))) (node (node (node (lf 11208302727) (lf 954870333990141982) (lf 11208302727) (lf 11208302727)) (node (lf 35737416622125) (lf 7527082325669036064814) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832738501) (lf 9002803823975835500566) (lf 14832738501) (lf 14832738501)) (lf 16040911023)) (node (node (lf 783713206245908614) (lf 1135019264605519939) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 101717107957911) (lf 112163071557696) (lf 101717107957911) (lf 101717107957911)) (node (lf 16443416773) (lf 134153707094086) (lf 16443416773) (lf 16443416773)) (lf 140754468897004)) (node (node (lf 153935386165268) (lf 7822338300747308433424) (lf 153935386165268) (lf 153935386165268)) (node (lf 1564735) (lf 107761266884616) (lf 1564735) (lf 1564735)) (node (lf 6376054815) (lf 8707691961886615994416) (lf 6376054815) (lf 6376054815)) (lf 3211569)) (node (node (lf 57728185999397) (lf 864790088797028392) (lf 57728185999397) (lf 57728185999397)) (node (lf 127007083520135) (lf 114358739402766) (lf 127007083520135) (lf 127007083520135)) (lf 7047274567) (lf 3440993)))) (node (node (node (node (lf 1106053) (lf 3539315) (lf 1106053) (lf 1106053)) (node (lf 11068532865973856059428) (lf 117653516173352) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128106595147973) (lf 8781397854696597929998) (lf 128106595147973) (lf 128106595147973)) (lf 13282128667113555558440)) (node (node (lf 109960357789828) (lf 1135014320024813612) (lf 109960357789828) (lf 109960357789828)) (node (lf 105564995944592) (lf 1135002771931119662) (lf 105564995944592) (lf 105564995944592)) (node (lf 53331750412305) (lf 127554355527716) (lf 53331750412305) (lf 53331750412305)) (lf 112434676543674628493180980)) (node (node (lf 14027202705) (lf 16912449603) (lf 14027202705) (lf 14027202705)) (node (lf 3825655861) (lf 116561923440716) (lf 3825655861) (lf 3825655861)) (node (lf 135804116066455) (lf 17181884534) (lf 135804116066455) (lf 135804116066455)) (lf 3187075)) (node (node (lf 999903581552427150) (lf 6641602572536254922782) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1441187619047702584) (lf 1153012773199069192) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1153045214564942032) (lf 8560181064089500958776) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3547567))) (node (node (node (lf 1409359877) (lf 3473789) (lf 1409359877) (lf 1409359877)) (node (lf 61026184060943) (lf 7084360466799689891884) (lf 61026184060943) (lf 61026184060943)) (node (lf 15638012041) (lf 129752305074196) (lf 15638012041) (lf 15638012041)) (lf 68726792478797)) (node (node (lf 13758505093) (lf 1008906383028650038) (lf 13758505093) (lf 13758505093)) (node (lf 93091568025198314593337380) (lf 7896125296833490157620) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123159329734800) (lf 107763951239216) (lf 123159329734800) (lf 123159329734800)) (lf 7986798647)) (node (node (lf 12147925125) (lf 79170072018960) (lf 12147925125) (lf 12147925125)) (node (lf 106115288719541) (lf 138552693194836) (lf 106115288719541) (lf 106115288719541)) (node (lf 104576584825608356753915930) (lf 7305793448880598712356) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3457297)) (node (node (lf 1026919682161262724) (lf 7527091324072197799966) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1614019) (lf 7305793433487435923464) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 9002947964452679057476) (lf 1925283) (lf 1925283)) (lf 3391821))) (node (node (node (lf 1105927) (lf 9664225296) (lf 1105927) (lf 1105927)) (node (lf 131403384971431) (lf 9298077842039919706156) (lf 131403384971431) (lf 131403384971431)) (node (lf 12249124504285601153092) (lf 129752439291926) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 1135037413930598604)) (node (node (lf 81605370723237347941498886) (lf 954873077803057219) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1098977826827436180) (lf 9298077847537477845046) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 64327135043605) (lf 108864805060676) (lf 64327135043605) (lf 64327135043605)) (lf 1024123)) (node (node (lf 118209782145159) (lf 98965710602256) (lf 118209782145159) (lf 118209782145159)) (node (lf 417835) (lf 6789041405042750504968) (lf 417835) (lf 417835)) (node (lf 1843421) (lf 8707745999584586399782) (lf 1843421) (lf 1843421)) (lf 3309861)) (node (node (lf 22542605918217) (lf 8265096195010743402526) (lf 22542605918217) (lf 22542605918217)) (node (lf 7822338331541218279556) (lf 1153056753664835592) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443580645) (lf 9003074085033454960744) (lf 16443580645) (lf 16443580645)) (lf 3408215))) (node (node (node (lf 13355835527) (lf 13087522846) (lf 13355835527) (lf 13355835527)) (node (lf 35737416622097) (lf 819750794927980590) (lf 35737416622097) (lf 35737416622097)) (node (lf 44535523139655) (lf 9002839852772854530070) (lf 44535523139655) (lf 44535523139655)) (lf 111830139851395719213236274)) (node (node (lf 44531361898505) (lf 1597518) (lf 44531361898505) (lf 44531361898505)) (node (lf 135802505339063) (lf 12885540928) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002017000365523092) (lf 129756331606096) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17249001711)) (node (node (lf 253979) (lf 9664315408) (lf 253979) (lf 253979)) (node (lf 4228309039) (lf 129751499767816) (lf 4228309039) (lf 4228309039)) (node (lf 15101321375) (lf 7305793455477668479024) (lf 15101321375) (lf 15101321375)) (lf 3424565)) (node (node (lf 57727649128457) (lf 1135006070465789992) (lf 57727649128457) (lf 57727649128457)) (node (lf 8486466154191170060422) (lf 134149948997646) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7986798663) (lf 3539297)))) (node (node (node (node (lf 1597573) (lf 3309943) (lf 1597573) (lf 1597573)) (node (lf 130303739125925) (lf 1135023662652096552) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455614601) (lf 7674638246268285353998) (lf 114912455614601) (lf 114912455614601)) (lf 15638249672)) (node (node (lf 1171595) (lf 1008901984982138926) (lf 1171595) (lf 1171595)) (node (lf 12282405043) (lf 9298122879135705120814) (lf 12282405043) (lf 12282405043)) (node (lf 53331750363153) (lf 135250937036836) (lf 53331750363153) (lf 53331750363153)) (lf 139104664461525)) (node (node (lf 10134659219) (lf 6420178585559972954128) (lf 10134659219) (lf 10134659219)) (node (lf 3825655849) (lf 123158993305676) (lf 3825655849) (lf 3825655849)) (node (lf 15101255881) (lf 8560036937906308562980) (lf 15101255881) (lf 15101255881)) (lf 3326211)) (node (node (lf 1368227) (lf 7895981169550786134046) (lf 1368227) (lf 1368227)) (node (lf 106115691389105) (lf 7674638242969750470664) (lf 106115691389105) (lf 106115691389105)) (node (lf 106994141370981130044981282) (lf 9002947957855609290808) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260741))) (node (node (node (lf 4630683653) (lf 878288798419763216) (lf 4630683653) (lf 4630683653)) (node (lf 61026049777679) (lf 98967589650476) (lf 61026049777679) (lf 61026049777679)) (node (lf 5167996939) (lf 1153022669609173012) (lf 5167996939) (lf 5167996939)) (lf 59930162339885)) (node (node (lf 1417349) (lf 1135007169977540662) (lf 1417349) (lf 1417349)) (node (lf 101716973740181) (lf 116560312827956) (lf 101716973740181) (lf 101716973740181)) (node (lf 5839167571) (lf 129754184122416) (lf 5839167571) (lf 5839167571)) (lf 16577880247)) (node (node (lf 1237015) (lf 94567664025616) (lf 1237015) (lf 1237015)) (node (lf 12416630964) (lf 9530466318) (lf 12416630964) (lf 12416630964)) (node (lf 1728715) (lf 1153049058962374692) (lf 1728715) (lf 1728715)) (lf 3424537)) (node (node (lf 88859811084653856798556166) (lf 864777995108745246) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613893) (lf 1153029265873731592) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 1153051260133146692) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359055))) (node (node (node (lf 4764803079) (lf 774708756708950046) (lf 4764803079) (lf 4764803079)) (node (lf 7010555477762724118670) (lf 1135001672419491884) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130305886871749) (lf 6493992586751244533782) (lf 130305886871749) (lf 130305886871749)) (lf 9298226494919463764140)) (node (node (lf 96216999387271) (lf 112155421147203) (lf 96216999387271) (lf 96216999387271)) (node (lf 31339772698647) (lf 117659958689846) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544308434414017740820) (lf 130855037943876) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 14020088513050675347548)) (node (node (lf 963870385950048390) (lf 819734302253563920) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1466539) (lf 7231799291609604079624) (lf 1466539) (lf 1466539)) (node (lf 16980353229) (lf 1153035864956862502) (lf 16980353229) (lf 16980353229)) (lf 3227943)) (node (node (lf 57727649128487) (lf 9298122870339612098590) (lf 57727649128487) (lf 57727649128487)) (node (lf 1630279) (lf 6789077437138304417806) (lf 1630279) (lf 1630279)) (lf 15906676933) (lf 3391835))) (node (node (node (lf 7305658333200028598407) (lf 112163272884264) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 35737416572945) (lf 7527136368864564609070) (lf 35737416572945) (lf 35737416572945)) (node (lf 61028197556295) (lf 8560172038198548529174) (lf 61028197556295) (lf 61028197556295)) (lf 16577880275)) (node (node (lf 1225023080250851336) (lf 14227767363) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 100617327796375) (lf 117660629778496) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426780905495) (lf 17181573200) (lf 65426780905495) (lf 65426780905495)) (lf 17248936127)) (node (node (lf 1302559) (lf 117657408552976) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 17180983304) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 8560181059691454447664) (lf 1843297) (lf 1843297)) (lf 3359035)) (node (node (lf 3154468875) (lf 1008906378532012072) (lf 3154468875) (lf 3154468875)) (node (lf 57729259987013) (lf 6493992582353198022670) (lf 57729259987013) (lf 57729259987013)) (lf 16577798375) (lf 3178857)))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 15906250925) (lf 16912449576) (lf 15906250925) (lf 15906250925)) (node (lf 14027399365) (lf 8707691943194918322190) (lf 14027399365) (lf 14027399365)) (lf 16040960235)) (node (node (lf 13624270987) (lf 878307492533633076) (lf 13624270987) (lf 13624270987)) (node (lf 16308953267) (lf 7084369478396991160372) (lf 16308953267) (lf 16308953267)) (node (lf 12396644407632502259728) (lf 107763280150566) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1135041812513980596)) (node (node (lf 14161207443) (lf 7526983229984559317008) (lf 14161207443) (lf 14161207443)) (node (lf 4362543157) (lf 1135023662652096590) (lf 4362543157) (lf 4362543157)) (node (lf 15034138824) (lf 7305703376888051138596) (lf 15034138824) (lf 15034138824)) (lf 3547567)) (node (node (lf 88255274378863047984037892) (lf 7527055295275178770462) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115624272048) (lf 7231952413996934955016) (lf 106115624272048) (lf 106115624272048)) (node (lf 1876163) (lf 1153049060304551992) (lf 1876163) (lf 1876163)) (lf 3211591))) (node (node (node (lf 11074084997) (lf 918813493921603600) (lf 11074084997) (lf 11074084997)) (node (lf 97318524510351) (lf 9297978762848117375020) (lf 97318524510351) (lf 97318524510351)) (node (lf 1053954476615417994) (lf 1153049057888632852) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 13429720636300764741676)) (node (node (lf 918828891648376964) (lf 1008911880586788928) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 134702322573461) (lf 138550545711156) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430150867) (lf 17181311024) (lf 14430150867) (lf 14430150867)) (lf 135805189939383)) (node (node (lf 5838921751) (lf 7527055287578597376016) (lf 5838921751) (lf 5838921751)) (node (lf 499763) (lf 16509788278) (lf 499763) (lf 499763)) (node (lf 6510321741) (lf 8560081975002093977638) (lf 6510321741) (lf 6510321741)) (lf 3408159)) (node (node (lf 127005875364007) (lf 7822338308443889827870) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115943860034904130) (lf 8560226073697495678984) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047258181) (lf 9003074066341757288518) (lf 7047258181) (lf 7047258181)) (lf 3211601))) (node (node (node (lf 4764917767) (lf 918821190502998046) (lf 4764917767) (lf 4764917767)) (node (lf 8781505959783715618958) (lf 9298122878036193493036) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306155323589) (lf 9002749780780306956310) (lf 130306155323589) (lf 130306155323589)) (lf 1648378493627318318)) (node (node (lf 6420178585566483398790) (lf 13690830883) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 65424633159703) (lf 109964048269376) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295916693) (lf 114362497499206) (lf 14295916693) (lf 14295916693)) (lf 114852565098911132447113276)) (node (node (lf 3825393685) (lf 7822284257551779889168) (lf 3825393685) (lf 3825393685)) (node (lf 8389140541) (lf 90169080578056) (lf 8389140541) (lf 8389140541)) (node (lf 6510338135) (lf 7231952435987167510576) (lf 6510338135) (lf 6510338135)) (lf 3457325)) (node (node (lf 31339370061861) (lf 11543085096) (lf 31339370061861) (lf 31339370061861)) (node (lf 98531217785703672605851654) (lf 96766553096206) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15369543845) (lf 3539291))) (node (node (node (lf 4899086345) (lf 138551552344104) (lf 4899086345) (lf 4899086345)) (node (lf 97318524526737) (lf 109962840309806) (lf 97318524526737) (lf 97318524526737)) (node (lf 100949364644900102929465414) (lf 8707908120375079010326) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7852679253)) (node (node (lf 9731956873) (lf 14362001475) (lf 9731956873) (lf 9731956873)) (node (lf 9076653869361651925158) (lf 112163608428616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430134471) (lf 17181769832) (lf 14430134471) (lf 14430134471)) (lf 140753998954686)) (node (node (lf 10551960982613777399830) (lf 783713199668396062) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819292319) (lf 8560027915313891016712) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457348688) (lf 1153049059767681072) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3522875)) (node (node (lf 11745452171) (lf 1008911876090232872) (lf 11745452171) (lf 11745452171)) (node (lf 57729259986953) (lf 8560027918612425900046) (lf 57729259986953) (lf 57729259986953)) (lf 16040911047) (lf 3457387))))) (node (node (node (node (node (lf 90117) (lf 3285391) (lf 90117) (lf 90117)) (node (lf 59926672416805) (lf 1135017065582231592) (lf 59926672416805) (lf 59926672416805)) (node (lf 12101424440460528091144) (lf 7305658328797149446158) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 1908841)) (node (node (lf 79174032212100) (lf 11543273516) (lf 79174032212100) (lf 79174032212100)) (node (lf 97318457409680) (lf 963865983540903982) (lf 97318457409680) (lf 97318457409680)) (node (lf 44535523155985) (lf 107763145932836) (lf 44535523155985) (lf 44535523155985)) (lf 8389566517)) (node (node (lf 114910844559503) (lf 15033172035) (lf 114910844559503) (lf 114910844559503)) (node (lf 1515577) (lf 954875276826361932) (lf 1515577) (lf 1515577)) (node (lf 16577650887) (lf 135255903092846) (lf 16577650887) (lf 16577650887)) (lf 17248821441)) (node (node (lf 122056462221454) (lf 1008893184392364062) (lf 122056462221454) (lf 122056462221454)) (node (lf 1581121) (lf 7674593206973476683784) (lf 1581121) (lf 1581121)) (node (lf 15101305041) (lf 9002893914660080746552) (lf 15101305041) (lf 15101305041)) (lf 3473729))) (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (node (lf 26941189349391) (lf 8264925065921484406828) (lf 26941189349391) (lf 26941189349391)) (node (lf 128106595131529) (lf 107762072190996) (lf 128106595131529) (lf 128106595131529)) (lf 15772246187)) (node (node (lf 1679499) (lf 1135014320561684532) (lf 1679499) (lf 1679499)) (node (lf 31339638464533) (lf 105565196386356) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085524113) (lf 135251071254566) (lf 123709085524113) (lf 123709085524113)) (lf 7986896983)) (node (node (lf 5704687637) (lf 819734300642836496) (lf 5704687637) (lf 5704687637)) (node (lf 4362543145) (lf 16912449614) (lf 4362543145) (lf 4362543145)) (node (lf 778323) (lf 8560118002699601379364) (lf 778323) (lf 778323)) (lf 3522827)) (node (node (lf 810742502000967812) (lf 7527082316872943042590) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 581699) (lf 8781478916191355863048) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 1153030369411907652) (lf 1892515) (lf 1892515)) (lf 3408201))) (node (node (node (lf 11074183301) (lf 963877532305375248) (lf 11074183301) (lf 11074183301)) (node (lf 131404458762415) (lf 109962706092076) (lf 131404458762415) (lf 131404458762415)) (node (lf 12249052440094493458500) (lf 107762206408726) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 139104127590573)) (node (node (lf 43432789794827) (lf 1135012667535679552) (lf 43432789794827) (lf 43432789794827)) (node (lf 828761849185206420) (lf 918834384776822838) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8929188018558074372242) (lf 129754720993336) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 206716105818168)) (node (node (lf 100615985488007) (lf 7084360451406527102992) (lf 100615985488007) (lf 100615985488007)) (node (lf 516139) (lf 78074452492296) (lf 516139) (lf 516139)) (node (lf 15101305045) (lf 9002839861568947552294) (lf 15101305045) (lf 15101305045)) (lf 3178789)) (node (node (lf 8486322024707295297670) (lf 1008893184392675358) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907840344261) (lf 9003074032256896827400) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564517) (lf 1153051260938453072) (lf 7852564517) (lf 7852564517)) (lf 3424597))) (node (node (node (lf 13355786375) (lf 963877533244899358) (lf 13355786375) (lf 13355786375)) (node (lf 26941189365777) (lf 98967723868206) (lf 26941189365777) (lf 26941189365777)) (node (lf 15906480325) (lf 7305739397988488773654) (lf 15906480325) (lf 15906480325)) (lf 131407344877742)) (node (node (lf 783713206178758790) (lf 117653516173379) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802102669491) (lf 9298077853035035983936) (lf 135802102669491) (lf 135802102669491)) (node (lf 14295802005) (lf 135253218738246) (lf 14295802005) (lf 14295802005)) (lf 140754468896988)) (node (node (lf 1261038683465875464) (lf 112159850332176) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 4362592311) (lf 108860778528776) (lf 4362592311) (lf 4362592311)) (node (lf 6375989279) (lf 8781478938181588418608) (lf 6375989279) (lf 6375989279)) (lf 3244337)) (node (node (lf 57727112224777) (lf 900818886352863272) (lf 57727112224777) (lf 57727112224777)) (node (lf 1035945575462789314) (lf 127552879132686) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 7047274535) (lf 3473761)))) (node (node (node (node (lf 1138821) (lf 3277173) (lf 1138821) (lf 1138821)) (node (lf 97318390292645) (lf 123151745400872) (lf 97318390292645) (lf 97318390292645)) (node (lf 110514274869385) (lf 6789194530728616263694) (lf 110514274869385) (lf 110514274869385)) (lf 128108541542600)) (node (node (lf 109960827576454) (lf 95668451000366) (lf 109960827576454) (lf 109960827576454)) (node (lf 1466419) (lf 116559910174766) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 129753378816036) (lf 53331750395977) (lf 53331750395977)) (lf 139104664576213)) (node (node (lf 114910844559497) (lf 16913031292) (lf 114910844559497) (lf 114910844559497)) (node (lf 4362543159) (lf 9298113888429124780108) (lf 4362543159) (lf 4362543159)) (node (lf 9076798001593970114710) (lf 6494001601647080685604) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195139)) (node (node (lf 303139) (lf 7084324430306089467934) (lf 303139) (lf 303139)) (node (lf 1441187619047702576) (lf 6789194527430081380360) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 843877) (lf 8707755016679445807160) (lf 843877) (lf 843877)) (lf 3178821))) (node (node (node (lf 2483101701) (lf 3506557) (lf 2483101701) (lf 2483101701)) (node (lf 25841409253391) (lf 7527082324569524437036) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560226109437932765320) (lf 135249863294996) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 68726792478765)) (node (node (lf 1417361) (lf 1008913531129298998) (lf 1417361) (lf 1417361)) (node (lf 93091568025198314593337364) (lf 112162266251316) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123159329702032) (lf 108863462883376) (lf 123159329702032) (lf 123159329702032)) (lf 7986667575)) (node (node (lf 14295408773) (lf 9664004112) (lf 14295408773) (lf 14295408773)) (node (lf 105565532897460) (lf 123159664394326) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827037) (lf 8560172045895129923620) (lf 1827037) (lf 1827037)) (lf 3522833)) (node (node (lf 8412526040113556504708) (lf 8264961087021922041886) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630403) (lf 7674728314962298044424) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 1153035866970128452) (lf 1990851) (lf 1990851)) (lf 3440973))) (node (node (node (lf 1006706695) (lf 13087408144) (lf 1006706695) (lf 1006706695)) (node (lf 131403384971407) (lf 954857684640317484) (lf 131403384971407) (lf 131403384971407)) (node (lf 12249124504285802504260) (lf 135249997512726) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 1135037413930598572)) (node (node (lf 87420906365067) (lf 13422362659) (lf 87420906365067) (lf 87420906365067)) (node (lf 1499191) (lf 12214452278) (lf 1499191) (lf 1499191)) (node (lf 12544308438262509879364) (lf 114362363281476) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 1007731)) (node (node (lf 819742003734659206) (lf 9297969740255699828752) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 94905178124558540946620442) (lf 8559928836122088685576) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14832804045) (lf 8560181054193896308774) (lf 14832804045) (lf 14832804045)) (lf 3326245)) (node (node (lf 57727112241189) (lf 116558836432926) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412634141899923931268) (lf 81373390077966) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 1153051262549065832) (lf 15638241477) (lf 15638241477)) (lf 3424599))) (node (node (node (lf 11208417415) (lf 1134993975838007326) (lf 11208417415) (lf 11208417415)) (node (lf 35737416605737) (lf 8264961095818015064110) (lf 35737416605737) (lf 35737416605737)) (node (lf 61028331806791) (lf 9076626829067826954262) (lf 61028331806791) (lf 61028331806791)) (lf 16577896691)) (node (node (lf 44533509398543) (lf 138546787237955) (lf 44533509398543) (lf 44533509398543)) (node (lf 101717107859607) (lf 1135012667535769664) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 130855843250256) (lf 1761367) (lf 1761367)) (lf 17249001695)) (node (node (lf 221195) (lf 1134986279256702992) (lf 221195) (lf 221195)) (node (lf 4228309023) (lf 130851011411976) (lf 4228309023) (lf 4228309023)) (node (lf 1827031) (lf 7674728336952530599984) (lf 1827031) (lf 1827031)) (lf 3359031)) (node (node (lf 57728185999369) (lf 900819985864507432) (lf 57728185999369) (lf 57728185999369)) (node (lf 1035945575395639430) (lf 135249460641806) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7986798631) (lf 3162467)))) (node (node (node (node (lf 1138823) (lf 3375481) (lf 1138823) (lf 1138823)) (node (lf 15906218155) (lf 14362001448) (lf 15906218155) (lf 15906218155)) (node (lf 15638012103) (lf 8560081961807954444302) (lf 15638012103) (lf 15638012103)) (lf 15638233288)) (node (node (lf 1400971) (lf 1008913530592428078) (lf 1400971) (lf 1400971)) (node (lf 12148170899) (lf 123156980039726) (lf 12148170899) (lf 12148170899)) (node (lf 12396644407632502292552) (lf 17181212708) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 139104664461493)) (node (node (lf 12013707411) (lf 6641539514444890226704) (lf 12013707411) (lf 12013707411)) (node (lf 466999) (lf 138552156323916) (lf 466999) (lf 466999)) (node (lf 15101239497) (lf 8707610890496253411364) (lf 15101239497) (lf 15101239497)) (lf 3350935)) (node (node (lf 1400995) (lf 94568603549726) (lf 1400995) (lf 1400995)) (node (lf 141300197744825) (lf 8560081958509419560968) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892581) (lf 1153035866164822072) (lf 1892581) (lf 1892581)) (lf 3293509))) (node (node (node (lf 4630814725) (lf 774698305241579536) (lf 4630814725) (lf 4630814725)) (node (lf 91276186993368266130636814) (lf 9297969755648862617644) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5302214667) (lf 8707800032884510294036) (lf 5302214667) (lf 5302214667)) (lf 68726792233005)) (node (node (lf 1679493) (lf 918839882200670272) (lf 1679493) (lf 1679493)) (node (lf 134702591025331) (lf 8265105214304626065460) (lf 134702591025331) (lf 134702591025331)) (node (lf 7718215763) (lf 130853695766576) (lf 7718215763) (lf 7718215763)) (lf 16577781975)) (node (node (lf 2080563207) (lf 9297933711458680799248) (lf 2080563207) (lf 2080563207)) (node (lf 12886417590) (lf 13959299099) (lf 12886417590) (lf 12886417590)) (node (lf 122060556353738) (lf 6789194543922755797030) (lf 122060556353738) (lf 122060556353738)) (lf 3490073)) (node (node (lf 88859811120682653817520134) (lf 105563719991326) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 46734412161093) (lf 7674737322161552801800) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 8560226107782356140102) (lf 1876069) (lf 1876069)) (lf 3457359))) (node (node (node (lf 2617368583) (lf 878296495940796446) (lf 2617368583) (lf 2617368583)) (node (lf 8781505959783715651750) (lf 116559775957036) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13758980293) (lf 7305649325995941199894) (lf 13758980293) (lf 13758980293)) (lf 1135037413527748780)) (node (node (lf 96217938927759) (lf 954875276826345539) (lf 96217938927759) (lf 96217938927759)) (node (lf 65424767508503) (lf 123157516910646) (lf 65424767508503) (lf 65424767508503)) (node (lf 12544308438262509764628) (lf 134153572876356) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 14020088513050675347516)) (node (node (lf 963870386419851398) (lf 100065222246416) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12752142506) (lf 7674521149379438624776) (lf 12752142506) (lf 12752142506)) (node (lf 1810637) (lf 8707908129171172032550) (lf 1810637) (lf 1810637)) (lf 3260711)) (node (node (lf 31338833174537) (lf 123155906297886) (lf 31338833174537) (lf 31338833174537)) (node (lf 47834058006599) (lf 1153003977508569102) (lf 47834058006599) (lf 47834058006599)) (lf 15906676901) (lf 3440987))) (node (node (node (lf 1122313) (lf 123158389325864) (lf 1122313) (lf 1122313)) (node (lf 11215841098488869093392) (lf 864786791201767470) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 43435743043599) (lf 8560226081394077073430) (lf 43435743043599) (lf 43435743043599)) (lf 16577880243)) (node (node (lf 1225023082331250702) (lf 14228676692) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 135801968418967) (lf 9298122889031309770816) (lf 135801968418967) (lf 135801968418967)) (node (lf 12617996332616565440534) (lf 129757942218856) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 16577847519)) (node (node (lf 34636696838159) (lf 123154966773776) (lf 34636696838159) (lf 34636696838159)) (node (lf 12953575583) (lf 6125057697579801018376) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457348688) (lf 8560226095687728234544) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3391803)) (node (node (lf 11745468587) (lf 12214255656) (lf 11745468587) (lf 11745468587)) (node (lf 40136939708425) (lf 6789140487533087719438) (lf 40136939708425) (lf 40136939708425)) (lf 15638257863) (lf 3211625)))) (node (node (node (node (lf 1204363) (lf 3539321) (lf 1204363) (lf 1204363)) (node (lf 15906218149) (lf 6715398563727063498796) (lf 15906218149) (lf 15906218149)) (node (lf 128107132035269) (lf 1153035863346249742) (lf 128107132035269) (lf 128107132035269)) (lf 15906726091)) (node (node (lf 13624500363) (lf 954870335466537012) (lf 13624500363) (lf 13624500363)) (node (lf 8929043885775664726162) (lf 7527091336166825705524) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12396644407632368042000) (lf 114360350015526) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1135041812513849524)) (node (node (lf 945853788350218387) (lf 711647911196475408) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 3825639465) (lf 1008923970718318670) (lf 3825639465) (lf 3825639465)) (node (lf 15034122440) (lf 8560081973902582349860) (lf 15034122440) (lf 15034122440)) (lf 3178761)) (node (node (lf 88255274414891845003001860) (lf 7895990176750040891422) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140750441922744) (lf 7305739390291907379208) (lf 140750441922744) (lf 140750441922744)) (node (lf 1876131) (lf 1153055657374416952) (lf 1876131) (lf 1876131)) (lf 3227975))) (node (node (node (lf 13221568645) (lf 107212048023568) (lf 13221568645) (lf 13221568645)) (node (lf 131403519221931) (lf 864785691690139692) (lf 131403519221931) (lf 131403519221931)) (node (lf 1679437) (lf 90170020102166) (lf 1679437) (lf 1679437)) (lf 139104127639757)) (node (node (lf 1171471) (lf 12885426211) (lf 1171471) (lf 1171471)) (node (lf 101716973625493) (lf 7527136373262611120182) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309199059) (lf 107764488110136) (lf 16309199059) (lf 16309199059)) (lf 1112522164304265398)) (node (node (lf 47832447049751) (lf 783705505234534416) (lf 47832447049751) (lf 47832447049751)) (node (lf 499755) (lf 828759092217905179) (lf 499755) (lf 499755)) (node (lf 8389402717) (lf 8707655927592038826022) (lf 8389402717) (lf 8389402717)) (lf 3440927)) (node (node (lf 819750800901554310) (lf 7896125284738862252062) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 97926681079912863791333380) (lf 8707800026287440527368) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 8707908152260916215888) (lf 7047258149) (lf 7047258149)) (lf 3244369))) (node (node (node (lf 4765048839) (lf 86866653634590) (lf 4765048839) (lf 4765048839)) (node (lf 8781505959233624260750) (lf 123156845821996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027432133) (lf 7674593214670058078230) (lf 14027432133) (lf 14027432133)) (lf 13503516619794991923246)) (node (node (lf 711647915559436422) (lf 13691543628) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 93694038668630720082395158) (lf 918839882334961728) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14832804037) (lf 127556637229126) (lf 14832804037) (lf 14832804037)) (lf 141304224719085)) (node (node (lf 3825393673) (lf 105562780467216) (lf 3825393673) (lf 3825393673)) (node (lf 4094074925) (lf 91268592222216) (lf 4094074925) (lf 4094074925)) (node (lf 6510338127) (lf 7305739412282139934768) (lf 6510338127) (lf 6510338127)) (lf 3359023)) (node (node (lf 26940786647049) (lf 95662746484776) (lf 26940786647049) (lf 26940786647049)) (node (lf 98531217821732469624815622) (lf 101164599672846) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1892455) (lf 3318163))) (node (node (node (lf 4899282953) (lf 107213927071788) (lf 4899282953) (lf 4899282953)) (node (lf 106114751783057) (lf 918829986730311726) (lf 106114751783057) (lf 106114751783057)) (node (lf 100948774286038799349235726) (lf 1153049058022850582) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 68727329415253)) (node (node (lf 11879456911) (lf 14362894422) (lf 11879456911) (lf 11879456911)) (node (lf 9076653869361651925142) (lf 13422411848) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577650899) (lf 130857722298476) (lf 16577650899) (lf 16577650899)) (lf 140753462083774)) (node (node (lf 10551960982613777399822) (lf 819741997224230942) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564855) (lf 8707601867903835865096) (lf 1564855) (lf 1564855)) (node (lf 193520556818512) (lf 9003074054247129382960) (lf 193520556818512) (lf 193520556818512)) (lf 3350935)) (node (node (lf 15772016811) (lf 12885426216) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874309) (lf 8781388847497343172622) (lf 57729796874309) (lf 57729796874309)) (lf 16040911015) (lf 3195245))))) (node (node (node (node (node (lf 286725) (lf 3309935) (lf 286725) (lf 286725)) (node (lf 59927477723173) (lf 13690830888) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912455614661) (lf 7674593210272011567118) (lf 114912455614661) (lf 114912455614661)) (lf 7047274537)) (node (node (lf 900799099506311300) (lf 13087637548) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 864788446912544912) (lf 1008901980485697582) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53331750412361) (lf 108862657576996) (lf 53331750412361) (lf 53331750412361)) (lf 7852433461)) (node (node (lf 11879456905) (lf 15033983072) (lf 11879456905) (lf 11879456905)) (node (lf 35737953558581) (lf 13690847308) (lf 35737953558581) (lf 35737953558581)) (node (lf 14430036119) (lf 17181818990) (lf 14430036119) (lf 14430036119)) (lf 141304224555201)) (node (node (lf 122058542669974) (lf 10603528222) (lf 122058542669974) (lf 122058542669974)) (node (lf 11806208975238779568176) (lf 8560036922513145774088) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 17248821469) (lf 1153029269094957112) (lf 17248821469) (lf 17248821469)) (lf 3506497))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189316623) (lf 95669054717996) (lf 26941189316623) (lf 26941189316623)) (node (lf 15638077641) (lf 108861583835156) (lf 15638077641) (lf 15638077641)) (lf 1071986469458493610)) (node (node (lf 13758734475) (lf 963870381587324982) (lf 13758734475) (lf 13758734475)) (node (lf 64325255864357) (lf 109963242962996) (lf 64325255864357) (lf 64325255864357)) (node (lf 123159329734856) (lf 17181229094) (lf 123159329734856) (lf 123159329734856)) (lf 7986896951)) (node (node (lf 12147925139) (lf 864770297587630096) (lf 12147925139) (lf 12147925139)) (node (lf 532537) (lf 117661971955796) (lf 532537) (lf 532537)) (node (lf 1007711) (lf 8707691955289546227748) (lf 1007711) (lf 1007711)) (lf 3244303)) (node (node (lf 1026919682631049378) (lf 98966650126366) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 614467) (lf 9002839845076273135624) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 8560226106682844512324) (lf 1990891) (lf 1990891)) (lf 3424585))) (node (node (node (lf 13221666949) (lf 1008895936393117712) (lf 13221666949) (lf 13221666949)) (node (lf 131403519221903) (lf 7822338316140471222316) (lf 131403519221903) (lf 131403519221903)) (node (lf 12249124497688531386436) (lf 114359276273686) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 130307497500845)) (node (node (lf 43432789794823) (lf 918844280247222339) (lf 43432789794823) (lf 43432789794823)) (node (lf 1098979476296319140) (lf 7896125297933001785398) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1744981) (lf 135252279214136) (lf 1744981) (lf 1744981)) (lf 206716105719864)) (node (node (lf 118208171532423) (lf 810727102998806544) (lf 118208171532423) (lf 118208171532423)) (node (lf 516123) (lf 6124958618387998687240) (lf 516123) (lf 516123)) (node (lf 15101305037) (lf 1153022670817132582) (lf 15101305037) (lf 15101305037)) (lf 3195173)) (node (node (lf 26940786663461) (lf 10603839518) (lf 26940786663461) (lf 26940786663461)) (node (lf 125908377215173) (lf 1153051256106614792) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778560549) (lf 1153055658985029712) (lf 6778560549) (lf 6778560549)) (lf 3473749))) (node (node (node (lf 10134610055) (lf 10940039198) (lf 10134610055) (lf 10134610055)) (node (lf 35737416622121) (lf 9297969756748374245422) (lf 35737416622121) (lf 35737416622121)) (node (lf 15906611405) (lf 7674674279463350894614) (lf 15906611405) (lf 15906611405)) (lf 1990771)) (node (node (lf 1187857) (lf 1335374) (lf 1187857) (lf 1187857)) (node (lf 105015777091751) (lf 954868679756595264) (lf 105015777091751) (lf 105015777091751)) (node (lf 16443416725) (lf 17181491270) (lf 16443416725) (lf 16443416725)) (lf 140754468831452)) (node (node (lf 153935386165256) (lf 9298077826646756917264) (lf 153935386165256) (lf 153935386165256)) (node (lf 4362592303) (lf 114358336749576) (lf 4362592303) (lf 4362592303)) (node (lf 15101321431) (lf 9076626843361478115376) (lf 15101321431) (lf 15101321431)) (lf 3375413)) (node (node (lf 31339370061833) (lf 954862082686615592) (lf 31339370061833) (lf 31339370061833)) (node (lf 963880284776317062) (lf 129751902421006) (lf 963880284776317062) (lf 963880284776317062)) (lf 7449927751) (lf 3490145)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 11879686315) (lf 639016) (lf 11879686315) (lf 11879686315)) (node (lf 14027399367) (lf 7231916388498450808846) (lf 14027399367) (lf 14027399367)) (lf 15638249700)) (node (node (lf 109960827576452) (lf 107214061289518) (lf 109960827576452) (lf 109960827576452)) (node (lf 3691421747) (lf 9298113871936450363438) (lf 3691421747) (lf 3691421747)) (node (lf 44535388905489) (lf 130852890460196) (lf 44535388905489) (lf 44535388905489)) (lf 139104664576181)) (node (node (lf 936845489248256136) (lf 711647908646338576) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 4362543159) (lf 117661435084876) (lf 4362543159) (lf 4362543159)) (node (lf 15101255893) (lf 6789149506826970382372) (lf 15101255893) (lf 15101255893)) (lf 3219847)) (node (node (lf 319523) (lf 774706002561171486) (lf 319523) (lf 319523)) (node (lf 1441187619047669808) (lf 7231916385199915925512) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 942181) (lf 8560226100085774745656) (lf 942181) (lf 942181)) (lf 3195205))) (node (node (node (lf 4630585349) (lf 3539325) (lf 4630585349) (lf 4630585349)) (node (lf 61026049810471) (lf 810742496161595436) (lf 61026049810471) (lf 61026049810471)) (node (lf 1663051) (lf 17181081620) (lf 1663051) (lf 1663051)) (lf 59930564993069)) (node (node (lf 1679505) (lf 12215148598) (lf 1679505) (lf 1679505)) (node (lf 93091568025198314593222676) (lf 9298077846437966217268) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1008921229187940496) (lf 114361021104176) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 13798700558169410289718)) (node (node (lf 14295670933) (lf 7527046280379342618640) (lf 14295670933) (lf 14295670933)) (node (lf 105565532897460) (lf 138552827412566) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810643) (lf 8560181053094384680996) (lf 1810643) (lf 1810643)) (lf 3375385)) (node (node (lf 1368103) (lf 100066161770526) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 8560172030501967134728) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 8707908145663846449220) (lf 1990819) (lf 1990819)) (lf 3457357))) (node (node (node (lf 1543577607) (lf 1134986279256612880) (lf 1543577607) (lf 1543577607)) (node (lf 131404458746023) (lf 963864884029276204) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912724082885) (lf 17181098006) (lf 114912724082885) (lf 114912724082885)) (lf 1067481769849749676)) (node (node (lf 96216999387275) (lf 13423370312) (lf 96216999387275) (lf 96216999387275)) (node (lf 31339772796967) (lf 8265096208204882935862) (lf 31339772796967) (lf 31339772796967)) (node (lf 12544200348022960848916) (lf 127556503011396) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 1007723)) (node (node (lf 963857191810515078) (lf 7084369458605781860368) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564851) (lf 81372987424776) (lf 1564851) (lf 1564851)) (node (lf 16980353237) (lf 8560226090190170095654) (lf 16980353237) (lf 16980353237)) (lf 3162407)) (node (node (lf 31339370061863) (lf 8265105202209998159902) (lf 31339370061863) (lf 31339370061863)) (node (lf 8412670170696942895236) (lf 82472901722126) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15638241445) (lf 3539287))) (node (node (node (lf 13355901063) (lf 1135014319085289502) (lf 13355901063) (lf 13355901063)) (node (lf 26941055115281) (lf 100067235512366) (lf 26941055115281) (lf 26941055115281)) (node (lf 44535523106831) (lf 1153022669743390742) (lf 44535523106831) (lf 44535523106831)) (lf 16443662547)) (node (node (lf 44533509398537) (lf 963886874261880899) (lf 44533509398537) (lf 44533509398537)) (node (lf 135802102669479) (lf 116561118134336) (lf 135802102669479) (lf 135802102669479)) (node (lf 47834326425623) (lf 134154378182736) (lf 47834326425623) (lf 47834326425623)) (lf 17249001663)) (node (node (lf 1810581) (lf 116557896908816) (lf 1810581) (lf 1810581)) (node (lf 4228243487) (lf 134149546344456) (lf 4228243487) (lf 4228243487)) (node (lf 14967038111) (lf 8560172052492199690288) (lf 14967038111) (lf 14967038111)) (lf 3408183)) (node (node (lf 1400875) (lf 100060793061416) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 17181032462) (lf 1646665) (lf 1646665)) (lf 6912794663) (lf 3195235)))) (node (node (node (node (lf 1204359) (lf 3408249) (lf 1204359) (lf 1204359)) (node (lf 11879686309) (lf 15033172008) (lf 11879686309) (lf 11879686309)) (node (lf 13490512009) (lf 8781442890692871716878) (lf 13490512009) (lf 13490512009)) (lf 7449976939)) (node (node (lf 1663115) (lf 11678277678) (lf 1663115) (lf 1663115)) (node (lf 16308936883) (lf 9298167915131978907694) (lf 16308936883) (lf 16308936883)) (node (lf 101553310987325458780586000) (lf 96768163708966) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 139104664330421)) (node (node (lf 14161191059) (lf 6715326490739862650896) (lf 14161191059) (lf 14161191059)) (node (lf 35737953542185) (lf 1008922871206674510) (lf 35737953542185) (lf 35737953542185)) (node (lf 15034138836) (lf 1153012775078117412) (lf 15034138836) (lf 15034138836)) (lf 3449251)) (node (node (lf 1466531) (lf 9297933719155262193694) (lf 1466531) (lf 1466531)) (node (lf 141300197744817) (lf 8707655911099364409352) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925349) (lf 8707908139066776682552) (lf 1925349) (lf 1925349)) (lf 3342661))) (node (node (node (lf 1122437) (lf 878296495001272336) (lf 1122437) (lf 1122437)) (node (lf 91277957943850287122169870) (lf 7527091331768779194412) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15772262603) (lf 1153035863748902932) (lf 15772262603) (lf 15772262603)) (lf 13429788191944845590604)) (node (node (lf 13758734469) (lf 954868679756505152) (lf 13758734469) (lf 13758734469)) (node (lf 99517816152213) (lf 117659824472116) (lf 99517816152213) (lf 99517816152213)) (node (lf 5704933395) (lf 134152230699056) (lf 5704933395) (lf 5704933395)) (lf 16577781943)) (node (node (lf 3691241495) (lf 6641611572038928285712) (lf 3691241495) (lf 3691241495)) (node (lf 12886417588) (lf 13959651408) (lf 12886417588) (lf 12886417588)) (node (lf 1810525) (lf 7231916401692590342182) (lf 1810525) (lf 1810525)) (lf 3522841)) (node (node (lf 88859811120685952352403462) (lf 109961766567966) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 55531042086981) (lf 8560181037701221892104) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315726437) (lf 1153035867104346182) (lf 7315726437) (lf 7315726437)) (lf 3539279))) (node (node (node (lf 4764852231) (lf 783715955963707422) (lf 4764852231) (lf 4764852231)) (node (lf 8781442908838841073806) (lf 9298113870836938735660) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15906480331) (lf 8560027923010472411158) (lf 15906480331) (lf 15906480331)) (lf 1957999)) (node (node (lf 96217938911371) (lf 963882476215304259) (lf 96217938911371) (lf 96217938911371)) (node (lf 30239992635415) (lf 9298167919530025418806) (lf 30239992635415) (lf 30239992635415)) (node (lf 14295916741) (lf 135253084520516) (lf 14295916741) (lf 14295916741)) (lf 14020088513050675216444)) (node (node (lf 7896026205551422750854) (lf 7527136352371890192400) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362575925) (lf 8559964864919107715080) (lf 4362575925) (lf 4362575925)) (node (lf 2072797) (lf 1153049059096592422) (lf 2072797) (lf 2072797)) (lf 3309863)) (node (node (lf 57728185999399) (lf 138549069316126) (lf 57728185999399) (lf 57728185999399)) (node (lf 98531217821735768226848834) (lf 90169483231246) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 16443547845) (lf 3473755))) (node (node (node (lf 2751537159) (lf 1335336) (lf 2751537159) (lf 2751537159)) (node (lf 11215908654132547092496) (lf 8265006131814288850990) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 61029271330887) (lf 8707800033984021921814) (lf 61029271330887) (lf 61029271330887)) (lf 1108019665060905138)) (node (node (lf 10035389090457605750792) (lf 1135023662652096579) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 105015642742935) (lf 123158187999296) (lf 105015642742935) (lf 105015642742935)) (node (lf 12618104422856248672278) (lf 130857453863016) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 140753999085790)) (node (node (lf 10551816850382935736334) (lf 138548129792016) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1581247) (lf 6493992579054663139336) (lf 1581247) (lf 1581247)) (node (lf 1585320401457348688) (lf 9002947953457562779696) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3473723)) (node (node (lf 11611234443) (lf 105558351282216) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874311) (lf 7231862345302922264590) (lf 57729796874311) (lf 57729796874311)) (lf 15638257831) (lf 3309929)))) (node (node (node (node (lf 1335435) (lf 3187075) (lf 1335435) (lf 1335435)) (node (lf 1062946280693907620) (lf 7527055302971760164908) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912455598217) (lf 9003074035555431710734) (lf 114912455598217) (lf 114912455598217)) (lf 15906726059)) (node (node (lf 1187979) (lf 1008905283517022260) (lf 1187979) (lf 1187979)) (node (lf 1482805) (lf 819754093462863924) (lf 1482805) (lf 1482805)) (node (lf 123709085556937) (lf 127554489745446) (lf 123709085556937) (lf 123709085556937)) (lf 1103514964915290292)) (node (node (lf 1220629) (lf 7822131135164449013776) (lf 1220629) (lf 1220629)) (node (lf 3825639465) (lf 14362001486) (lf 3825639465) (lf 3825639465)) (node (lf 778333) (lf 8707655926492527198244) (lf 778333) (lf 778333)) (lf 3211529)) (node (node (lf 88255274414894044026257412) (lf 8264925058224903012382) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140750441922736) (lf 7674674271766769500168) (lf 140750441922736) (lf 140750441922736)) (node (lf 1925351) (lf 1153056756886061112) (lf 1925351) (lf 1925351)) (lf 3293511))) (node (node (node (lf 1220741) (lf 954842291477438480) (lf 1220741) (lf 1220741)) (node (lf 105015240155303) (lf 7896071249239915102252) (lf 105015240155303) (lf 105015240155303)) (node (lf 59928551710789) (lf 91269531746326) (lf 59928551710789) (lf 59928551710789)) (lf 139104127639725)) (node (node (lf 25840603766799) (lf 12886237248) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702591025317) (lf 8265006136212335362102) (lf 134702591025317) (lf 134702591025317)) (node (lf 14295916691) (lf 108863999754296) (lf 14295916691) (lf 14295916691)) (lf 7986913385)) (node (node (lf 100615985488019) (lf 7895990169053459496976) (lf 100615985488019) (lf 100615985488019)) (node (lf 499739) (lf 828759096714264624) (lf 499739) (lf 499739)) (node (lf 6241820749) (lf 1153018272770555942) (lf 6241820749) (lf 6241820749)) (lf 3473695)) (node (node (lf 1035927981531652258) (lf 112160789856286) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 97926681115941660810297348) (lf 1153035862943596552) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 9003056057440805912656) (lf 7315693637) (lf 7315693637)) (lf 3293521))) (node (node (node (lf 9597689991) (lf 107212987547678) (lf 9597689991) (lf 9597689991)) (node (lf 1450033) (lf 138550008840236) (lf 1450033) (lf 1450033)) (node (lf 14832771277) (lf 8707610882799672016918) (lf 14832771277) (lf 14832771277)) (lf 1648378493358686254)) (node (node (lf 783705509597364358) (lf 13690830915) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93696104730989123407855638) (lf 7822338327135587500096) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443482325) (lf 129755660517446) (lf 16443482325) (lf 16443482325)) (lf 141304224653533)) (node (node (lf 3825377289) (lf 109960827043856) (lf 3825377289) (lf 3825377289)) (node (lf 8389107765) (lf 96766150443016) (lf 8389107765) (lf 8389107765)) (node (lf 6510338079) (lf 7674674293757002055728) (lf 6510338079) (lf 6510338079)) (lf 3457327)) (node (node (lf 57727649128485) (lf 1008901980485435432) (lf 57727649128485) (lf 57727649128485)) (node (lf 127008023060679) (lf 107761669537806) (lf 127008023060679) (lf 127008023060679)) (lf 7449944167) (lf 3375457))) (node (node (node (lf 79791760605864921497911300) (lf 954870334929666092) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 106114751766673) (lf 7822338317239982850094) (lf 106114751766673) (lf 106114751766673)) (node (lf 100949364644900102929465358) (lf 91270471270436) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 68727329415221)) (node (node (lf 14026940559) (lf 1135024762163740739) (lf 14026940559) (lf 14026940559)) (node (lf 9076626847213796245654) (lf 116561655005256) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14430134423) (lf 134156257230956) (lf 14430134423) (lf 14430134423)) (lf 135255903944894)) (node (node (lf 86441664369572064459407374) (lf 864777994169024542) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819226783) (lf 1153011673687425032) (lf 12819226783) (lf 12819226783)) (node (lf 193520556802128) (lf 7305793459875714990136) (lf 193520556802128) (lf 193520556802128)) (lf 3375425)) (node (node (lf 8633859947400709554314) (lf 954873077803057192) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120437257) (lf 9076536752677232869390) (lf 44535120437257) (lf 44535120437257)) (lf 16577781959) (lf 3244397))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068532865974057410602) (lf 1135019264605519912) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 13490512069) (lf 8560036925811680657422) (lf 13490512069) (lf 13490512069)) (lf 7047028777)) (node (node (lf 900799099506311300) (lf 1135001672419401772) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 105564995960976) (lf 11677581358) (lf 105564995960976) (lf 105564995960976)) (node (lf 44535523123217) (lf 114360215797796) (lf 44535523123217) (lf 44535523123217)) (lf 68727329169461)) (node (node (lf 14026940553) (lf 16912769148) (lf 14026940553) (lf 14026940553)) (node (lf 3825655861) (lf 1135019264605536332) (lf 3825655861) (lf 3825655861)) (node (lf 16577650839) (lf 135256305746036) (lf 16577650839) (lf 16577650839)) (lf 141304157438144)) (node (node (lf 122058542669966) (lf 6420241643651337650206) (lf 122058542669966) (lf 122058542669966)) (node (lf 11806208975238779568176) (lf 8707610875103090622472) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 17248821457) (lf 7674737348549831868472) (lf 17248821457) (lf 17248821457)) (lf 3522881))) (node (node (node (lf 1089541) (lf 3441021) (lf 1089541) (lf 1089541)) (node (lf 61026184060967) (lf 9297942734051098345516) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027399305) (lf 114359142055956) (lf 14027399305) (lf 14027399305)) (lf 1941613)) (node (node (lf 1187973) (lf 963877534855512118) (lf 1187973) (lf 1187973)) (node (lf 64324987297813) (lf 918833285265195060) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912656949392) (lf 101166881374256) (lf 114912656949392) (lf 114912656949392)) (lf 7986798679)) (node (node (lf 14295408787) (lf 900799095143464976) (lf 14295408787) (lf 14295408787)) (node (lf 466985) (lf 123159530176596) (lf 466985) (lf 466985)) (node (lf 680011) (lf 9002839860469435924516) (lf 680011) (lf 680011)) (lf 3440913)) (node (node (lf 1026915284114751620) (lf 7084369466302363254814) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 680003) (lf 1153022668803866632) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 8707800059272789360708) (lf 1925315) (lf 1925315)) (lf 3457353))) (node (node (node (lf 13221798021) (lf 10939924496) (lf 13221798021) (lf 13221798021)) (node (lf 96218744414351) (lf 112161729380396) (lf 96218744414351) (lf 96218744414351)) (node (lf 12249124504285802504266) (lf 127553416003606) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 139104127393965)) (node (node (lf 43433863667727) (lf 109956397858883) (lf 43433863667727) (lf 43433863667727)) (node (lf 1098979476296319124) (lf 112162400469046) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 64327135158341) (lf 17181376568) (lf 64327135158341) (lf 64327135158341)) (lf 206715971502136)) (node (node (lf 118209782210711) (lf 7822230214356251344912) (lf 118209782210711) (lf 118209782210711)) (node (lf 1007679) (lf 6493893499862860808200) (lf 1007679) (lf 1007679)) (node (lf 16980386013) (lf 8560172046994641551398) (lf 16980386013) (lf 16980386013)) (lf 3227941)) (node (node (lf 31338833174565) (lf 1134993975838097438) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412670172896167502018) (lf 1153055654153191432) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906709733) (lf 1153056758496673872) (lf 15906709733) (lf 15906709733)) (lf 3359063))) (node (node (node (lf 11208351879) (lf 10603749406) (lf 11208351879) (lf 11208351879)) (node (lf 26941189333009) (lf 7527091332868290822190) (lf 26941189333009) (lf 26941189333009)) (node (lf 8707854109071898132676) (lf 8560117995003019984918) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7986913395)) (node (node (lf 26939175854089) (lf 639043) (lf 26939175854089) (lf 26939175854089)) (node (lf 105015777091735) (lf 963875879145553984) (lf 105015777091735) (lf 105015777091735)) (node (lf 134704470204565) (lf 127557308317776) (lf 134704470204565) (lf 134704470204565)) (lf 139104597410012)) (node (node (lf 153935386148872) (lf 954842291477528592) (lf 153935386148872) (lf 153935386148872)) (node (lf 4362592287) (lf 127552476479496) (lf 4362592287) (lf 4362592287)) (node (lf 1843423) (lf 1153022671488221232) (lf 1843423) (lf 1843423)) (lf 3391797)) (node (node (lf 57728186064937) (lf 12080021544) (lf 57728186064937) (lf 57728186064937)) (node (lf 1035937878814244998) (lf 130851414065166) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 7449927719) (lf 3514795)))) (node (node (node (node (lf 1335429) (lf 3277175) (lf 1335429) (lf 1335429)) (node (lf 11611234469) (lf 138546787237928) (lf 11611234469) (lf 11611234469)) (node (lf 128107132035271) (lf 7305703364793423233038) (lf 128107132035271) (lf 128107132035271)) (lf 128108541542600)) (node (node (lf 9814001136677396004875) (lf 963865983540813870) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 7717953587) (lf 117659421818926) (lf 7717953587) (lf 7717953587)) (node (lf 53331750395921) (lf 134151425392676) (lf 53331750395921) (lf 53331750395921)) (lf 134706483601589)) (node (node (lf 1204243) (lf 6346391609265000529936) (lf 1204243) (lf 1204243)) (node (lf 3825655849) (lf 9298122895628379537484) (lf 3825655849) (lf 3825655849)) (node (lf 14430150857) (lf 7305658340891777351716) (lf 14430150857) (lf 14430150857)) (lf 3293443)) (node (node (lf 1351843) (lf 7822194193255813709854) (lf 1351843) (lf 1351843)) (node (lf 1441187618913452080) (lf 7305703361494888349704) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 942183) (lf 8707800052675719594040) (lf 942183) (lf 942183)) (lf 3227973))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 34637770711055) (lf 7896017206044386557996) (lf 34637770711055) (lf 34637770711055)) (node (lf 5302231115) (lf 9002803822876323872788) (lf 5302231115) (lf 5302231115)) (lf 68726792429645)) (node (node (lf 13758734481) (lf 13087719478) (lf 13758734481) (lf 13758734481)) (node (lf 101716973740197) (lf 12080234548) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728595) (lf 127555160834096) (lf 1728595) (lf 1728595)) (lf 16577880279)) (node (node (lf 954862087049461892) (lf 774698305979777040) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105565532897460) (lf 138553498501216) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827019) (lf 8707908128071660404772) (lf 1827019) (lf 1827019)) (lf 3408153)) (node (node (lf 30239724216359) (lf 7527136360068471586846) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728707) (lf 8707745983091911983112) (lf 1728707) (lf 1728707)) (node (lf 1597603) (lf 1153049061109858372) (lf 1597603) (lf 1597603)) (lf 3490125))) (node (node (node (lf 2617319431) (lf 1135014318145765392) (lf 2617319431) (lf 2617319431)) (node (lf 131403384938639) (lf 11543363628) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027432139) (lf 6125057705276382412822) (lf 14027432139) (lf 14027432139)) (lf 1135037413930401964)) (node (node (lf 87420906365063) (lf 1135017065582231619) (lf 87420906365063) (lf 87420906365063)) (node (lf 34638441930791) (lf 116560447045686) (lf 34638441930791) (lf 34638441930791)) (node (lf 12544308438262509879316) (lf 129755526299716) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2072701)) (node (node (lf 963870386419851410) (lf 7527091316375616405520) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564843) (lf 82472499068936) (lf 1564843) (lf 1564843)) (node (lf 1810645) (lf 8781587019075087368230) (lf 1810645) (lf 1810645)) (lf 3211559)) (node (node (lf 26940786663433) (lf 117658348077086) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670172895966150788) (lf 6051207674188580175886) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16443613413) (lf 3359067))) (node (node (node (lf 13356032135) (lf 107213926793256) (lf 13356032135) (lf 13356032135)) (node (lf 35737416605713) (lf 9297978763947629002798) (lf 35737416605713) (lf 35737416605713)) (node (lf 61028331806735) (lf 7674728322658879438870) (lf 61028331806735) (lf 61028331806735)) (lf 16443662515)) (node (node (lf 1225005488064806920) (lf 14228414548) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 135802102669463) (lf 8265105220901695832128) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232641372183) (lf 135253889826896) (lf 52232641372183) (lf 52232641372183)) (lf 17248936159)) (node (node (lf 1802388) (lf 9298113855443775946768) (lf 1802388) (lf 1802388)) (node (lf 12953575607) (lf 135249057988616) (lf 12953575607) (lf 12953575607)) (node (lf 1826975) (lf 7674737344151785357360) (lf 1826975) (lf 1826975)) (lf 3424567)) (node (node (lf 3154485291) (lf 963870381587218472) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453701) (lf 6125057700878335901710) (lf 44535120453701) (lf 44535120453701)) (lf 16040927463) (lf 3309923)))) (node (node (node (node (lf 1335431) (lf 3424633) (lf 1335431) (lf 1335431)) (node (lf 130304007577765) (lf 1135030259721961512) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595147913) (lf 7674674275065304383502) (lf 128106595147913) (lf 128106595147913)) (lf 109412288176133265261412394)) (node (node (lf 11476787339) (lf 1135002771931029550) (lf 11476787339) (lf 11476787339)) (node (lf 12282388627) (lf 138550143057966) (lf 12282388627) (lf 12282388627)) (node (lf 12396576851988690042896) (lf 101166210285606) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1135041812513980628)) (node (node (lf 12013723795) (lf 7084261372214724771856) (lf 12013723795) (lf 12013723795)) (node (lf 4362543157) (lf 14227767374) (lf 4362543157) (lf 4362543157)) (node (lf 14363033800) (lf 6789194542823244169252) (lf 14363033800) (lf 14363033800)) (lf 3482023)) (node (node (lf 29140078370853) (lf 7084333437505344225310) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197695665) (lf 1153018270757289992) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990885) (lf 9003056044246666379320) (lf 1990885) (lf 1990885)) (lf 3162439))) (node (node (node (lf 10000343173) (lf 864770297789153296) (lf 10000343173) (lf 10000343173)) (node (lf 97318524510375) (lf 100067101294636) (lf 97318524510375) (lf 97318524510375)) (node (lf 13758980235) (lf 8707908119275567382548) (lf 13758980235) (lf 13758980235)) (lf 13429788191944845590572)) (node (node (lf 1679533) (lf 963875879145463872) (lf 1679533) (lf 1679533)) (node (lf 134702322573477) (lf 123157382692916) (lf 134702322573477) (lf 134702322573477)) (node (lf 5839151123) (lf 135251742343216) (lf 5839151123) (lf 5839151123)) (lf 16577650871)) (node (node (lf 5838725143) (lf 6715398548333900709904) (lf 5838725143) (lf 5838725143)) (node (lf 516157) (lf 16509747227) (lf 516157) (lf 516157)) (node (lf 6510321749) (lf 7674638259462424887334) (lf 6510321749) (lf 6510321749)) (lf 3359007)) (node (node (lf 100617059360903) (lf 918821190637289502) (lf 100617059360903) (lf 100617059360903)) (node (lf 46734412128261) (lf 1153030365385375752) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852597349) (lf 1153049061244076102) (lf 7852597349) (lf 7852597349)) (lf 3178833))) (node (node (node (lf 2617434119) (lf 878301993499017246) (lf 2617434119) (lf 2617434119)) (node (lf 8781505959783715651726) (lf 117659287601196) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121510062301381) (lf 8707601875600417259542) (lf 121510062301381) (lf 121510062301381)) (lf 1648378493627318350)) (node (node (lf 96217938911367) (lf 1008918479804039244) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424633258023) (lf 138550679928886) (lf 65424633258023) (lf 65424633258023)) (node (lf 16443416787) (lf 17181474884) (lf 16443416787) (lf 16443416787)) (lf 14020088513050138345532)) (node (node (lf 1543675913) (lf 864770298527350800) (lf 1543675913) (lf 1543675913)) (node (lf 4362575917) (lf 9002686722688942260232) (lf 4362575917) (lf 4362575917)) (node (lf 1826911) (lf 9003074048749571244070) (lf 1826911) (lf 1826911)) (lf 3326247)) (node (node (lf 57727112241161) (lf 1008900880973791272) (lf 57727112241161) (lf 57727112241161)) (node (lf 98530627489893313900199942) (lf 91268994875406) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16443547813) (lf 3490139))) (node (node (node (lf 2751602697) (lf 1597480) (lf 2751602697) (lf 2751602697)) (node (lf 106114751783085) (lf 105564793733166) (lf 106114751783085) (lf 106114751783085)) (node (lf 61028197523471) (lf 1153035863883120662) (lf 61028197523471) (lf 61028197523471)) (lf 2007157)) (node (node (lf 1225023082331250696) (lf 1135023667417153620) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 7010591510958326464662) (lf 138551351017536) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12618104422856248573974) (lf 135255500439656) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 140753999085758)) (node (node (lf 10551960965571011592206) (lf 774706000279437342) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819292335) (lf 6789140484234552836104) (lf 12819292335) (lf 12819292335)) (node (lf 193520556818524) (lf 9076734929752535203888) (lf 193520556818524) (lf 193520556818524)) (lf 3506491)) (node (node (lf 15772000427) (lf 963875879145439272) (lf 15772000427) (lf 15772000427)) (node (lf 44535120453641) (lf 7305649321597894688782) (lf 44535120453641) (lf 44535120453641)) (lf 16577847527) (lf 3342697)))) (node (node (node (node (lf 1597579) (lf 3219847) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 783720898397323308) (lf 1433647) (lf 1433647)) (node (lf 15638012101) (lf 90169885884436) (lf 15638012101) (lf 15638012101)) (lf 16040943819)) (node (node (lf 13758505099) (lf 12080930868) (lf 13758505099) (lf 13758505099)) (node (lf 31339638579237) (lf 100067638165556) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912724066449) (lf 129753513033766) (lf 114912724066449) (lf 114912724066449)) (lf 1135041811574325428)) (node (node (lf 3556941829) (lf 86871082516496) (lf 3556941829) (lf 3556941829)) (node (lf 466997) (lf 1135024762163740750) (lf 466997) (lf 466997)) (node (lf 761939) (lf 1153018272636338212) (lf 761939) (lf 761939)) (lf 3293449)) (node (node (lf 99517413499013) (lf 95668115193886) (lf 99517413499013) (lf 99517413499013)) (node (lf 140750441873584) (lf 8560117987306438590472) (lf 140750441873584) (lf 140750441873584)) (node (lf 1990887) (lf 7674737355146901635140) (lf 1990887) (lf 1990887)) (lf 3342663))) (node (node (node (lf 1351813) (lf 954870333050617872) (lf 1351813) (lf 1351813)) (node (lf 97318524477583) (lf 8265006130714777223212) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928820162629) (lf 96767089967126) (lf 59928820162629) (lf 59928820162629)) (lf 130307900154029)) (node (node (lf 43432789811215) (lf 12885450816) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702591025301) (lf 105565330604086) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309215443) (lf 114361557975096) (lf 16309215443) (lf 16309215443)) (lf 7986815033)) (node (node (lf 118208171532435) (lf 95667175669776) (lf 118208171532435) (lf 118208171532435)) (node (lf 1007677) (lf 140751447654427) (lf 1007677) (lf 1007677)) (node (lf 8389369941) (lf 8560118003799113007142) (lf 8389369941) (lf 8389369941)) (lf 3490079)) (node (node (lf 1035923583015338118) (lf 9298077834343338311710) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 97926681115943859833552900) (lf 8707908112678497615880) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 1153049061915164752) (lf 7315693605) (lf 7315693605)) (lf 3375445))) (node (node (node (lf 10134560903) (lf 954849988058832926) (lf 10134560903) (lf 10134560903)) (node (lf 26941189365801) (lf 6715425586424339398702) (lf 26941189365801) (lf 26941189365801)) (node (lf 15906513101) (lf 7674638250666331865110) (lf 15906513101) (lf 15906513101)) (lf 16040943791)) (node (node (lf 783713206245908618) (lf 13691805772) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 101717107957927) (lf 7896125303430559924288) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832803989) (lf 130855172161606) (lf 14832803989) (lf 14832803989)) (lf 1153060609204256988)) (node (node (lf 153933104447496) (lf 918813494055895056) (lf 153933104447496) (lf 153933104447496)) (node (lf 8389107757) (lf 101164197019656) (lf 8389107757) (lf 8389107757)) (node (lf 6376054863) (lf 8560118009296671146032) (lf 6376054863) (lf 6376054863)) (lf 3506479)) (node (node (lf 31338833158153) (lf 11677319208) (lf 31338833158153) (lf 31338833158153)) (node (lf 118210990497927) (lf 108861181181966) (lf 118210990497927) (lf 118210990497927)) (lf 7986815079) (lf 3408225))) (node (node (node (lf 110510650499207) (lf 963864884029186092) (lf 110510650499207) (lf 110510650499207)) (node (lf 864788446912544912) (lf 112161863598126) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1712209) (lf 96768029491236) (lf 1712209) (lf 1712209)) (lf 64329148440629)) (node (node (lf 97316511015049) (lf 15033172003) (lf 97316511015049) (lf 97316511015049)) (node (lf 9076653869361651826838) (lf 117661166649416) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14967038151) (lf 135255768875116) (lf 14967038151) (lf 14967038151)) (lf 17249050849)) (node (node (lf 105014031999119) (lf 900806791724859422) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564847) (lf 6494001586253917896712) (lf 1564847) (lf 1564847)) (node (lf 15101321425) (lf 7674728341350577111096) (lf 15101321425) (lf 15101321425)) (lf 3408193)) (node (node (lf 1417261) (lf 963880277192015912) (lf 1417261) (lf 1417261)) (node (lf 57729259970569) (lf 1153011674090078222) (lf 57729259970569) (lf 57729259970569)) (lf 16577781927) (lf 3162479))))))
set_option maxRecDepth 524288 in
private def p26537 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3cfe0c881c09def17cc2048ef69e7b107c3084f3b812203ec06e4f398c32193279bc37f06a53cd617681c09e670e8401683bc9e6318643314f2387523c8a797c5c71e553cb678586489d7f07ec1a9478d9d7e1e32791c0451e453cae2fa860c9e5306342f681b29e4f17d47284f25870215bc37c4f23883e0f32790c22503613c7e3f886089e3b0e042b781849e37002400c85d509c20f323fbc7210ef61fdc3044f19841a0d4a78bce0f0f313c5600480151e27139415f812e9e231f6c3aa452f8a5e119a280c21908c602e227ec50109fa14ca787ce990fe13c3611381b09e17169434b4e2380de388a756c5d509c23ab23f5c3a90fd53bfe16c8efe9e1317a427883da8e3f1f6c38f4f0780be022217fc5fd00c60fa217ec2fd069a0bfa782c03501f23b82744c18b1d113bfe0c68efe8e4b20343924f038a0a0fa2780c00d0012052a77fc5e300ae06ca1f1c3ab07c53bf6214808a9df701a41f34e0d80de383277cc50307c53bde2e5860a94670d641aa835714653bd61bd86f882a700d404180130171053e0a98015029d1a7e34f8ef51912077c6604ef583c607ac640469f96ce2d7c0f08b588d37063c01f81a28ca71a7c2cb869a8c9f194c2ca864e9de7109c2c44ef18d92150473a8633040e20a43acc8070eb13bbe0f782349ddb19ac34c4eeb85d20b8c1a94ee982220532773c77b0fed3b96088812e9dc7024406c4ee1812202e26f5cdeb0a653b7e0938ed688970dc42254edd8122037276dc3750739387e70f81848ef30d2c3c487788edf20643b74ed9875217541e7854f09ce05ba76bc54f02dd3b5625d86749da7024406d4d759aea35ca75ac0511d693b461b883989d9f087c3314ecd8bda0f62765c5fb0cc50f661d183d89d930e8c02d83da9017200c4054ec785220d4a762c1910bf616c2761c0e10e35046608c84fd0985252e2fd8061037d251e761894b0d02251a761c6830d0a25ba760c07d0e8b1d1475fc81f0e391d8e40687629d7b13542994ebb8c1206c475cc0e10fe11ef63ed87bc9d6f3a643db4eb587460f6440ec07d0f2f1e5c40e871a9d67005400d80da9d6307cc1284be98d022fa2757c4cb1aef209c3e1c8190f8535d66ba86bd1aed3ab61d4842100760f32755ccef0d7a33b2754c5b10ce214ca753c5ef0c193a962448b1c9d470c941898abe9d43062c703819c9d3f144c3834e9d86ca0e1a74dcad90c0e27ea40bc8270d861c5638a88168da70d6436943bb87420eea1eac3a307a93a6640e87969d2f3a5c74c8c9d038a322274cc1dd03a231f274bcc7f195e072c64a419983160662386c78d0e1a3a563f986088da71b243694e9380be0212492c32512493a460ab8c4a8cdb1bbc2e786db0c92115423285330cda135c34b46d18d921b42747c6c906ba1b4a746c3a10b720fec1dd4e8b9bc2198a336c66d0a653a2615185bb005e066a743c6950dc53a161c081849d0710bc29c84429d0315bc1c086fa9ce339c42bb4e7f8ad61adc37c4e7d82d20dac09a81789cf705a41b680c702f539e61b28e3e9cef1a4434585b09ceb0d7c31986d69ce715e4738c38b1cdf1f943f387849cdb0dd42b387030df217dc2a386e50c32397a734c5671cd1112e0f9827704ad11162228521089539ae29b85729cd31c0c733c3750df539962b08169026e05dc731c4f51c121cea730c5510dc9397e37186e50cd6173c2d8408d831e00e42eb82bd0351022e04680090115397602283c88e17001c386870a9cb7187c21c4e59812a113c05c43eb80da0faa398c2770731142640c873087d70eac28485fd07d5395e1bf86fc9cab17343074e538b760662728c19105d60702727c37b0ded393627285149c9706442fa81be9c93025c12380d89c8f17243064e4585320d4a721c29105f13906022812e9c7f0d641c54e3d8036053271dc11102a11ffe40e87fe9c73176402383ca8f271f6c3c94e37903e1d1271ac66b0d7538ce2078e318be638aa717c11306a51d2e02182c1025d1c4e389874a846f08f411b83529c5b0eac1f24e2b87560f9a711c3ab1c551c663a085790e321fa239bce230e6d070e0e185fb0bfe1bf2715c60107cd38a60c881c29c4f045c0a54e258222052a711c82f0fb9388609581270049387e08b83529c3b17f470dc3ab07d5386670585789c2f0eac30083ea9c2b1c045704e1396221c0c5704e1196221bfc58947b1905e1ec23fec80d0ff9383e40f878c9c1b18040e047c78ffa20343c747b3905e1f1a38bc7170f65382e41187de9c131c543e54e078f261f6c3a44e058d060d7436a4e038c32192a700c7691032209a309c1f304a5184630885930c2537fe03b8b5c84b70d4412d4dfd832606541a94dfb92ba09bc5214df9886e14ca6fbc6470dcd37d61b18dda9be7377c1c44df18e2e1ca40794def9bbe0e1a6f6c0d7030d37ae08c81848ecf20943b34de9875a0ebc2994de78962133a6f2c4b109e9378e1488de183e60d4a6efc8230efd377625785329bb70a3416e4dd98b92182a3f5c5d507991d363a180e1903a1d3206fc0df002603823c3c7190f0d1c2638487eb0b211d76403875c8eb720bc3ad4dd782220092411c825104537563be8dd3905e1cda39fc7e70e7d37462c887f1103a1faa1c7c55b0af10e361c783370719373e0b4855d06ce05e22bec43508cd15ee2be851d0af5373618583630719) (q (ReplayFast.packedGroup 6 0x3f6e6438e0f183e00c4746843b087e3f6a7f0c43f1d193c260ea8f089fbf1fac20a8c849fbb3f0424b4d0f882a343a7c7c4151f1d3f6e645821902a53f6610f81ff05050ba619982e906693f5e1bd83529fab1ddc1994fd384320a0a7e8c39705110b8617081509ebb015c7ae4fcf8bf2386a75dc0531d753e3e2108d289d733ae47da4f6b9f1e0f625ffc6e917fd3c261898f6a979f3a645e74f078702378e2b7818698a715142334bcf8fe23e0a4ffc2cb02a11fae3f580611ec127ae2e083bc8fd718443f5497f82720f6a3f5c97f1bc62f3c78489eb0a321fac4da49eb826e2bfa4bfcc871bc63c247df8c4f13fe3a5c4f58f0712fd313e082808a93ff314c2368c4e92ff27fc09b897e93d727fc09c89ea9f9b08940d84f098c223c22790c0eb18fd3c267df8f09190d31562f185ed1a5931460f38c7e989f313c0298c5318aa31440e88f209f970a4c08d4fc980c2021a736ce6d1a4634340e88d169f8f3c5c1ed4fc58ade060a7e1c0611ca53f063dd878e8fd715a40c144e789ce1faa7dfc0631c593c1e1bc81808b170eec2c583d89bc7017c783800d029a05441bc8de3030d3ef66968d0f03a234627ddc7f31f053ae675c8f829f5717842368faa9f733e0c2dc80310fe6383c1de4fb78bc20f627dac053044a178c0d84fb38bc23eae1ec8fa79d6e12627b5cecd1e9b3c447944f218bda089473ace751d993c2664483f519093bc604e80249d773ec42f682251ce93a7e1bc8e838ad2061a73ac79f0eae06c2736ce6d1a3607346884e6d83aa079c6854e53848238162fd81be9beb15c428c4ded8596053a417c60107d120962e78e9e9033178c75d481180b22042407c35f1de119b630c866c838706440e1480d87523eaa404c0351f4d1f5e02e87d6900f013c790480380b63d323fcc3a31e111fbe02d8f6a8fcf062c72947e58d9239d23edce6d1cd11f662408e8282eb05a40ba417b82d205ea36cc6c90db106760c5819c8337062c0cd43b987420ee21dfc3a1077d1f561828df482fb05a40be417982d205e20bbc16902ed06d60c681b487b70e8c1ed41b1831a06c23e9c37d1bd91e263648e048dab1b2436a43d787460f5a36bc6c90dad023e3c4808e8e831e243a047358f121cd2395c7890e551ebe3f387e48ef71f9c3d747338fce1cca388c77b0e211c863bd8720800f1f6c003479d8fb61e7230bc8070c2d1eb640387ac8f4f201c3d34729900e1ca23d2c8190f491da640c87688e472094391470f904a1c3a3d4c8250f511dce41787728ed720bc3b547d19006203a3ddc80d0f7519a640486688c2f1fe430b45918fde1642294c7d90a511f3e3e985288eeb1f5429447738f9e14a2391c7d10a510d2e3ba834a8e1f1dcc1a5408f8e46023a003c70f000d1c4638880069f6317b402d846d07b13ebe2fc83e29edf01547b74f2980b63ca277dc3ab1df5252e0c8894a82330ebc08c4ecd80b63b3272dc3ad1cb539ee2b18e7a9d1307847444e5d87523972398c3710e6139260338e4883fb064c0fe41bf832206fa0dec191037910e61d684388357063c0d541a9831e06a20d2c18f0349069e0c781a6837706440dd43c987520f221e7c3a9079d0fa61d583e88537065414d44c3875e130a0d1c18f03450f2e1d483ca878f0ea41e34f2780d63c9a7aac0671ea939fe1bd8e7e9c730ea471c4df78aa237da7d6c05500b62fba7d5c45b07953ea61a8834f05f10f9602f83ab082a0f927d3c10501050f9628283e49f4b032c0124fa3881638aa3ebc0ff01050936294834b049a1f5a7d0c0ff01153aee0e88eba9f3f018c7cec5f91c550bfe20a83ab0a060bfa230c5d108c1378e2b485188eef0ddc6f1424d8fce1dda0e0c0610322252c2fd8249049a07027cdc29d025d3c0e0308f028eaf1dec3ab4f99872e0cd27aec1d51eb907060e08f9785be0d4a75dc18d044e3aea7caceb90c111f2e29487cb09e93e4e0418f91801603727c7cf0f0c113e3617683329f17064417685ff03793e260c881c1037e0b7c11b4f0383223c0a77cc5fd1df13e1e3ef87c1904a1f0270bc06d1c2d3e160378e16877b0e841de41b3831a06ca7aec18d0bc63d727c1c5b90c113e0617583329c1b06447064f0d831a3c327bfc5290f971f2c40c87d29c1b0bac7064f7d80d2386a7bdc5b91e6b17743044f038bfe3cd2773cee70e41207e0368f0289b3136429943e78be60eac03183e68cb7185432d47fb903e1fea400c80d10013de600d80e29eef00dc0444f238b963c8a7bac5670b113c8e2718f228ee320bc3b8834a9ee716743064f21831a073c79046378c2a18da174c18d05960ba419481b5043e09fa7b8c5c71e713dbe2f2847707b13db62d286629ed70b447944f69875617cc20b83e68e4b064470643cd87520f32064c3d901921c943cd4f678b2a198a7b2c35104a13d8e21486109ec300d40444f5f86de0e627aec2d1036511861d4804108c13d6e15f84e50d393d6611c83529eaf0ac41a946398c2a18e2174c2e305d23c62781c5f30756104c7814f55847e392a7a9c2e106a53d4610f80dc9e9f38f406d4f4d87460b647848f291e233c443ce446188c60f2a229c46108a614ca7a5c50702a13d262b586fa9e8f19bc1a94f458be618323f6c81f0fda1642408c5e907463c24278879d0d5a1f6c4084e9f8db63a7c34b4f438b8e18327a0c5f10c19) (ReplayFast.packedGroup 6 0x14e485550ed8d1a1a4c2d84dd18d4a19e436146318c6218b46e850eb86f215b40a38184a1d3167c2c9869ca1cf0de40a18180a1cb02fc244817b21c71cdc2bd50e18af603cc86fc72b0fd143762ea80b3079936ce0bd8da58e6e15da5dccda517720fcc6d950db87de0ff45cd50bd8a7e1a1c85e86d89ba3374430450d989f614ca86bc5550dc943562aa816ea1a30d5c13090d0a1a72dec69781d71a2538662eb81aa84b315ac37c425584b20d3c12a47e58a7238643f250d183de081a7d4cfa904a5433e2e681aaa19b151c2b386ff0b11432e22f8e60a167151c85950c98bfe06f2863c53b0f1143161ba87010739430e0f78263101d43061b88282a17f019c0dd50bd8962428e8518826a1770dd4380839aa1731c04371431d86b6065c18e82aca16f0dc413d8398a16b174c0d350a98e0a42a2859c7050dc942c60db83308ce3045433884c29c4b0bac0358e24a0d719cc7bc4f758caa39a2700c54920d61db63818f748e7f1cfc11a475f8e1e1db416d473f8e7e1d7a154ce01055142be2eb85d30dcd42b62a087e4a15710bc22350a98dc61b942e7869d0b4a1932853c5cf1e7142962b386fca1471f0c26750918a8e159c37f837b0dca1be437d863d2121428614882c6a13f1c5c23e509d8ba20f326f7cdef0da9419e29f86c320ce1b5284dcddf0dad1da61ae8768a1330dac2b0813b0d5605f416e90978ede1cea84ac5fb0379424e1bf8250a12317dc72f508f839234e240dc7871035423641186d4a117174c0d4476985561da441386d4a1130dd4380839d210f155410c86e4a0e709dc8395085885e11f2841c0670049420629f8788a0db0df4836507f90461e2283ec53f0d021b5283dc12d02dd41e61ba839aa0ef1f0c265507584f641ce1b8839c89af135c29950718a9205ba837c13905b941b60698e82a0d71c0c1ba8109073941a61ba87030739419e38a8826a0cb261430389b4a0c700e4044477b8ef620aa830c8270e2a1b1a82fc4390a6541761b783290731416e2e681a4a0b301b471650578e521cf27cdc111007a3e6a6ebc0651bad41562f681b09ef3044c14d4c5580ce31523a5c4e50e9505560328f7902a9414e2b681848697178c0278ee903660a341b482350eba0d2a828c5bb0c113e760348f9c93d713244f54bfd80ce2ff2767cecf03613db62cf8f6ca09f00fc0d34f179e2e3b32818c5d9206141363aa83ed0e3e01f2810c04320413c862e28f20a09715b40c350498b9a3a9a823c66f053541162ec80471fdd39460358e50a087010c2eb82c10351410602083c8a07f176402383cea07b025472d503b8bc20fe401585bb0fed40e60fe8352a06f082c81ac62103f940ce2d285950d393cd62dd8f34905f1414203882ea063011c1e647f78fee01f2817c44d08ae40b627f84f90a65385e2828e16a057138c72e50298bb210644064f6b8bba11ac7b550278b8a0eec0cc843b03fe3b8220dc5cb08362032273c04509cd2036020880ca04b12c43bac4470f5a1dd2811c5f520353c362f38f0ca043173480ec2bb03510a96152901ca03f17141dd500f8be6403a80ec5c30335406e2e6860c8c4b10d4312501985220bea80bc5e7036140560378f88a027179c02780e9046201f476181b0a0231094308500f881e3bea806c2e70665402e7c485930352069c157820b046e0d4c17281baa01318040df500784160d4a802c0610111400e1fa86089fff1d3c71b8ffe8e1b1c341dd500180ba03e40488c8c9fff0c7c0cd4ffd8bae06a27fdc5cd034d3fe63008fa29fef1e54389819a9feb178c7c74ff39d2a1f9a7f8c5f50b9a3fbe79f81bf03521ddc0d34fed8bb206a27f5c10b01153fa62ec81a69fcf017c0414fe58072068a74ace371d293f8e01d80889fbf01840414fbd9c6e066a7d9c0631ed13eb621d84a69f4b00ec21180869f3713940974f8f806616ec30487f31c1e38dc1dd8199087607fc7824f2180660ef40cd84c51f353ae62f18eb89dd3178c0eb81b093ff03846468f29003627fa714c5ed00b6089c2358e74991b17b402d80e11ea206c262ac24f183f17ec7144bff82223e947744bfd849e38125eac5e10fe61fc47078e991d1a120c1ec44d989be1362174c2e917a92fee1098bf98c3a024a3f5c5770e461f7a2c5c4970f721edc7078e990b150a6614c8ed48cbb07ec2d842e985d21fac6438fdf0cba10a4236805507da3c0c64885e907b21e64707806119121af46478421190616e44048f211f6615c428a84c509ca0ef40188c1e8cbb3f7c02a8c8708da0ba43f58429190201841f68c890bc21afc1ec8c9119261e6c2ff86e91002323432e821f037d2fde2e48f2a97eb16743244bf38c42024e04981fc97df07343f742e998aa2fbc3f582e9082a2fdc7d6841517ee0fb45f8842917f210845fa85ed03a23e0c3f88e9901c206cc16583db0b7220645fd8bff0d562fcc5fe83330dd23b6a68cc3730739315663e87eb08523152687c5ef1e6131563f583ed18aa321c6878ebb03a23222687c2e918fd31563f58d0f0fd610a417487eb07da3e3c20a8d2d1f7a346462a8eb89fb7171c75342e985d22f527d8c55302dd2ffe35f8bff17f90ba63f5842905d13c262b8851485d33f7c63e8c89020a1fac1f68c871f621e6423680550f3e1d5c2108c830bda3c246408fdb006e020c78a8c8f0d7a3244649839705d1))) (q (q (ReplayFast.packedGroup 6 0x487601b82c2a2e345c43bb921ca4431c1c65c521d866645c43bb921ca43f090417c521da3b22b563838cc6838715bc1c081c2952b2a5456a51718e0e03948b8521b86b21b5290cc6b70df946b607291aca42f1df41c6521586760e12909c4ab17c14846330865f23a546468c884831641447e05f8df0a1a3447c86842d59ba602f416a852502f5483e6f48e5ea41b0dfc33082530bfe460a905c56f038547ce07291f2952b285c0d78a94a413277405e8982a40f0d9c8c65205832a4752901c37f0ade45641228186a40307dc1a942d582d2374c3ad82d50ee147fe02e8086a3fb0e0405d8de29be337c439e51fb86da05ea8fcc2931bc1477606b91dca3ef1c1c79250ab8d6e0bea833c68120cd1dee856877b215545d605e836d22e947d65ed90bf192d47ce06f89c317b547c60c38091235147be03581be962b1a5c1634acd824a04a401249c993922c5456691ed8ac639f28f5c35104a547a66ea838aa3cf0d9c192912122a947966ea817aa157150431990aaa3c743cc0c241c38386019c6f151b38efa374c73d8b209ecf164c7b3515da366462c32a8a5b152607bc59080c1046a1d743c191d922b947861a981f70cc53d3e0328f4ea3bf0d4432e51dd81aa00926f5c1851bd605428bcd1cd0e0e45e28edc2950ce91cce3998784a3b30c2c56951d7920a24042d851d5852600928e9cde11bfa0a542d851d186fe378a8e7c56b0a2947368c48ab68e7f39ec1b6873e85ab08cc16a8174a39744cc164517b8d6a45ea8e4c553016605bc3e980a3238f049401251c584a646ec12b51c386fe1ad4358865ca37346e40b7465d9bfa19741a951c184d209bc51151bf807e3fea8dec0bb1bc6270a8d9c365236546ee0338f3ea37300f405c516b84de45aa8dbc1af04ce32528dac26717b146ce1b18a6aa3630a541a951af8b2e164c35d51ad81be270c5f64a8581be2f644e1c9c3150a02fc4ce49c3817a03044e151aba24239f28d4c185030e019406e51a7810610aa8d2cdd50709468e1579006a34301041e7519f803605428cec27104d227728c4d18915e9466e22f8cf0a33312a4678519780ba3f128cacb5d192a464e03081baa32302dc58851898e0e0c0c8c4918b071a1dfc411835920fa41ec593518f812e07f28c6c0bf0ac605ea8c5c26f14b546268bf8fd522e1461e10e9185855e0d4a8c1c56f07021bf28c0c6610b6145fe1388a14a2fb09a473c517b8d6216c28afc54f22bd45e61928cc6a157120c85551778f0e0e228bac56102f545ce1b3817aa2e30a1c65c516f8176061a8b6c65f0c4945ae1ac90ad101e20b41a18787071545a61bc8352a2cf0c941c45151827615840bc51318a62119a892c321071919ee33d87ec97ab0fbc5ea511587ea45427d5c0eb1f5543f62f19124a1cb156c87250158c0240527b5c3f51ed5400e2f090029d730fec75c50dd8baa4372153c5c3054d43be1349114a17b0144898503b86ba42f27e6c48121dd1b362b090fc8d97078c81d42e1822e0b82280c0410a0119a60298fcc8c2f1b3430b416b8d9619a2047c16b011d301e0318c06a03f00cc80f505580b641524f5c03113d541ee2a7907a905f01b44174fb583a23ed277cc3ab1df11fe602c87f8a2cb0dcc741465b88ee1794114865a9dd3174c7744e3b857238ea7f4c0471fd1458e2aa86e2a2c343d405c515f82de02447104ef58ace3bd28aec35704de0e1286ed0dd078d456e09a8dcea2b31c1c7405157864a0e32731ce6302f145562b0813702f1454e13e839ca107094c12b80912105411e1ac907c8c8f191c7304f2194f22b64134895c859b0d241b18385059a08ca774c03f043606aa762c5cf1d8938ee08990469827013c7744c07882244ba211ce0f1c6e3c821f3c42307cd300601985c507792d2e02f8e3a968b2d145a581e903ae30025a5cc13039e301a5a2cb45168e07445a54f2d8b9e3cb2153c2a70335454602d8f6aa29f383c89e514d9e3638aa7cacf950361452e0ff87e6a293019407151458b8a45127fbc5c500663fda73ac05b1ce9451601991449fef27ac1538ff69d9f17b402d80e11d9d451e01985c5033145161dd8e070331444e23591129ceb17b473a440f8be6171c207474d8e9a1f9a8a1c46d1d694506073807ca27f048c0cd513d8b720eea403c5ed100d44ee23b8eb488b3101422c5133807e44ca89cc5c71fb63d067a086fca26f1adc18051358bf63cc210bc039042d44ce2e9821b034d42d62fb8662842f085c85a513187e60f62897c107006a021a760c5c500663b040cc512d848a037a895c1c900f944a600480e2a24f3f041dd51258b6a075c304512380ce038a890cdd5071140260379008a23f1d643c14fab87ea3eaa88ec76104e5446e2fc8f30a17b048c85e51198bd2443a307c5f10df9103e207860ea22f24fc4ad911584c224c2889c5e51d6938660218e18903b2074887503b80a240ea888c05b1031032602a80c8a21f01441ed4ec58c323b1222cc5d108b144362ce864ca217174420c845988b20f2a884c0510b6a07a41fc85e10fed441e2c384a4a20b0eec3c6807c8ec338dc3b051038f3a20126d9c55d1b6544067738f82a1ff0d9c1c44ff383ba3fca87ec13702ed3a1e2a68e86a1f718040379044a1f31dbc3c050f78c3e14ca87ac03d21a943ce09f8145004943c628584b90a3538661608e18a1df) (ReplayFast.packedGroup 6 0x9fc2aa90d5057e1b9c5fc8fd684ff067c16a8a2301ca054c194827f053a0ac45ae900713562a120a9c2d50666054c0cf80e513931c041ba828307392676142922093072d9c5ad81cb16b1054e0cf80e502a60a140cf8a2301ca42ac929473f80120372158c0e5239a285a0a9c19f05aa288c072837505620e5c8de907b133a3c1c0a98b4313ae27740f7807713e2282c4c1873f026a19545e685150a0e1bda0a9c19f05aa288c1ba82b1072e03948de923900e6491c0a9499d812246dc06f4153a0f620244d5815300ba27242a98bd702de2a5415f8be885630dd416a819f01ca37f45fb80b30aa6028c0b782bb024a0ac41a981fd0b4e167401281bd133a46de2b791a897ef0dd416a819f144603940a98b5d13ba2b4c5fb91b71429398e7319162a06b025c81a49d780ee275a868d0d111ad45fe2aa90d723221864740515d8aa2398431d919085ab039416a90ab8ade0e048f8506f8d5641ba53ac4c10a650b560cf80e505aa29d41428a8491af0d5c1c542d585aa1c048ae42d5a2ba1c1c16a8b2e901f1cec284816085ab0dd46fe915d0706067c549917f23ea07bc40782d50ade235c4558e131387154c05980a3238d0b568fa819f152645fc0f7835f20f60dd436489d313862c9c922836d02d2374c16a877122ea05d4569828b165604c485551c7a38e05ba46bcde90aa6235a92ac32702cd413e928904f05854916410907ca2bb41e40cf8a75248a039414292531d023c941c090b50c420d4c148915ca4a7039454252518586175c163524f8e5603da922d07915e947061bc82f8a2d30a448b44a75a382491453a524d823a4352925c35f20f949261939066942f01dc50b5247a0ae03ba922c26904c628fa920c065029548f6193807702cd48a602e8082a44710fc80f49dd80ee277290ec373030d482e1938164a41315b40a38188a3eb067c52d4bf183c234e25a3cb471816077c5f851d997022dcc0f08b84a3a7391c5af8c9703ae3302511ca2322ff098c13389d6944727741368a22a10f421c65c508f8ade37a2307c5ef0c1d3f9e06080f29cc70afc86a4447888e149c2674dff8d5612c455ec5611cc5084e8bf8af4833f067c6ff8abd06660a441bd821306a5346e01b8fe6833f2af40cf8d0b8aaa435415f86e694d729ac68d908f172529ae53581d703c6342a8cacfe7200e01841804abd957a46540cf837f1bc2435415c91ad8aaa08643735195957a37fc92050bfa3b242fa771c1cb192d2af6771877701ca3b8c8ca91ad1bfe2af48ec917f194d2af64fc91f5157946b60f99007233b01740308250a32f12a4656519586fe3b8a8c8cf251d0215bc2fb920e9dc737fc7719171994e0c9485fc32713f13b8e8ce89f904ce29d26ffc19f0e02067c8438eda96eb2e5c69e81c91a3d29ae5ba81cb16fd21ce0f281e9039e34fa169ca6b0e75067e8b8819f06ea2bd20cfd17115ea21cc0c8819f04ee07cc05882d30b4217ec8fc908285a70b4c0cf8277016e0ca443980e523763cfc03084a923222d9465680e717c12ece1f88bb290e721cc0cf8277033e07cc128861301ca197c3308ed3003228548e981a11d2e3d0c10e4c3d97122e5c0e88bc090e70b4c0cf81f304ee48346f09187055e3d0c74b8a1485a71cc40cfd171033e0b4c4398af517ef06b41949193037642fc035920b24462fdc8ca8bd900ee482261dc07902c929ae284816490e721cc91e49ab80be465a108c21106a521ce169819f10e637fa4cecee313562774535899d026a30fc61e81c518753b8e02f8065235a48744ee4dff9dc60ca49148a9313572fdc6ff805d17b2482405e91b7135548a602f806524513b8e194924501ca3b8c80391ad24472774535899d00ee04d45a74dff9bfe2fdc4f89223130549160728f010296020c00d80d9245346b4549521d80ee2d6c5ae91f3838a2d628d6cdff17ee48245ec487390e615bc4554dff84ce37fa455c18500ca061a439c19f05a60ca407288ab1bfa0d4c8d681f5016241ec43990f30a2922ae169832901ca0a4c45591ad9dba0602455c0e502a2224e2b691f090e7224c45591b710e5401e01a80829e8335dc3684de39d4e3d025fbc26714290b4e8b8819f07322bd20cfc19f05a649047c58329072e425437b42fba4522e22169c19f05a60ca492042d385a6067c0728287072e329454981af15a50b4e0cf917101ca27e41cb91ad0417378c76e856f00ca06120cfc19f05a6285414880e504160bec2ff81bf00c2401c1628bf70d3d401e148900684170a440358e4b06a6082c90e869e85a7067c0d690c9217e06ec035924505a606f42fa919323e6270c5a181eb17c547d603b830f16bd0b4e90489f123ea2f341698beaa48b482c0cf522fa45e077c0e98c7ca45f2d6c0e38b589c8f391c0ea81d316cd391e64e81eb16b5067e072922f05220bdc0cf829105f21ad41a9820b058a2854723869ea45f28545698a93035e48ba921c2b506a53e4e02e8f92a4830394143419f80be067c041523f83c231f290ecfdf033f067c90e4129833e04a4161523da2e22bd291dc05f02a148e684a90c90ded48de3e0872ea46b00340a8523384ae09442fd923180c23cfa917c311192d307e0308c1ea2e30e0c8b8521186fe4842916c077142948ae6ff8a14a4532df40e58bc0a44f121c07a5171a2fe45c2912c36306160e22911c135187d)) (q (ReplayFast.packedGroup 6 0x420a2c5c3ef0b152ffe0328bfe9a9b07740e28d4ca4d70d7c36a4b9183ce07940ec8b78926f2e440e48d368d1f02f4935467586ce455214ac2950d1e19d2488c937122147ee05e91faa51f4a3c2bc529b8aaa435416086e6a3431004493517188c646825a1d17125362d0c0768be0858b0d3416252a78af639bc1c652a58036003405c4b83838a076c5c152a38aaa1b9a04bc09706a54a5e5ae8caf03ae325276ac2951da934e6566816e90e721cc69c52718a7214dc56e4977a4e225dc1389296a54314ec29b88f692ef25dc48649618a7214dc4b0529f8aaa0d4c15986e69e17173c7858650a53b17242e682c4925b24b44aa45cb8b960f32876d0ed0dcd21ce439929d03a2079c5c0529d90e62e140e68b9e88cf154c2334fed86da4a32054c0a900493696148837b05ed24f62ae8da502ed24de49b8fed12794a6e8b880e701d62d9294ccce719da1b0465f5297921e09ac9384ed58d1e3b52771c53b0a72259226ecee31901135e26e84d6a52b411c53e4a7186da29c28d0c5d1234125ee01b82c886230c44191830d12f54a4e03192918072021a947c73702f145c65ec917119594a362ae8da502f147961b391e49faf0a447eb51d98ab215da688cd11251e4a340e581e323b14a3e68881eb03aa4762946cb7703ae3432688cd11251a071c0ef91d8a51b34fc0e48b9e9a23348c68881d316f149fe2838184930f261c93f4d39a51a34cc69c81eb16fd4a369468b9303aa2e2a946c1d703a6357a90bcdd3242d4a2e2cf84c292ef09bc4bb492d9272098449652899c1e3cca943c53b0a7226fa942c53b0a722b8a52ac4b114a94a0e6e98e7ca3ab37f48ea8352a503377c1c6527f9316265c1318916a4f7167c2c98696a4f349ec93c927d84d209c44bc527b9222245c132890ca4f3265c133897c9be7411c1ac8df2930f49e44c38269121d49e6130826f122149de2ae836724eb15e439b817aa4e7024401a80b8a4e325f44c5826d122d46c60e89054a31f16948c791b0a4df44840bd526b86da36ca188c97d0622269a585c53b0a7214dc5855251858e19ac58ad251162948b63d7857aa4130d5c1ac8932a33f004c8cf421386da05a4109515d8702457251fca3f0f11429e93581889a33458c85390d6862b0c6c50a42d386de0e72115c137101e4552109cdd30ed61dc40ba822b05b503be0a98d1901de084c50a8af513a62adc5908355062a0d9c8d2918c81df0dd41ce8d1905a60974077507986a60b7c12842d39a3239fc83c8303245a274c5908b2b017e1b3409b82d28cdf48243374e358aaa483a34cc66b0d32164c71a526ba4c60d4a8ded26b248134668de8d19042646f465c517f870237f48bf526385e6498a3eac3630fa946f61c0856f01ca3c1c45591bd1db91cfe005873ea4db002c00480daa4d7006c00a80d89d5337a47545269838e321a933c29b06a549968ee90b4a4c7045c930c673053527e61b589f8a4bf32343a1525d9bbe3a728f1c56d23c5462609a9188865b0cb4663525b83ae34f292cca15032e296a860d0c10735495e1aa82aaa4a70864142422184420b6a6f3c1231bcd111e29e84468db30d7436c52498e721d9c15552478016006c0975245a1aa43d40974a85965e2a1452d466f8cde45623eac3050fa948d600e801701b148ae35586c2a3230e046fe9190a443006c00a80dca4331a146f351918dca18f48c852098b56008c14d51f58d0e14fc0918768a39b10bc241847ca38f04dc0b051c3817e1b328dece81048a3c1a8aecdfd22b946561bd9218a3170de4904518986d61dac6e982db02ea06b405d8250a3030c641c45035849640d2827c5d3209d45860f9821d22a300fc87cc5cd0351425e0f18d5ea09f00e40d447d58faa43e41c24fed86d645425fbc0471fd927e609d856105ba425c0bc4239801a0054041419f807e3ff20a9c0e5033e054c11c8bf705220ddc2aa90d521ea0d4c0fc9161209e0ca473182bf13f21b9c144864123024654915504f81ca067c11c90bb13f2413a771cee3198146063758de9238545e6731839aa2e303a45ae4bf7a2e2067c4fc80e506662fda8b8c23922e21c047315171a17608e28acc65f2301415e7ac92350171081e1ab820681df03bc569425784ae094c0338ed29eb3004c00480b8952b1a542a686e6856300d47e4423982a62a540cf8f07047227e48ac8245244108e654a81530472067c07282b11eb20a4c1cb922a85273c1c1be829307393d661be905684732cbc14e80e5047245e411c8af485270914740423982a62a541be839904720a447ac8f068473054c54a837d073215bc78387d3030a08e4122835323060a4c7a55057a00e035c02f818093af275c01c82c2952b2cbc0728a952312415a85fd07b0a29415e54a819f13f20394827c28922e12fe61f6901e952b054c5fc83770522067c194905d20f608dc17c86a114b60d7c54a4bf995a6067c15880ee97ef42fc5f4c289194d03be91680ee979b07545c44a95942a49245934a858c662c4251fc51f09e9288e1b1838481df274c590836b026a02fc07749f9a31627e451f40ef81de415c0ba4a178b4a167435d49f984da27e2505c1930322094a4f8c56b0df92776096904e93af0b0c92881a69357050c09e802484ff09fc035825085ab0dac8c642b1942a09b452d427f84ae09442fd8f3e82a7067c16a81530522) (ReplayFast.packedGroup 6 0x20ea49bcc87170624da6f2c53f0962048c3434b8583b607140ee8b849a2f3dfc6f24d0d9a1a345c0e78b769b8734cc0e58d5e9aeb0dcc2cc801103e608748c381a891f7469433a48a39a62074468a458581a64c2a13cd309120a09e442580ad26122414980827889934c044824279a612132476d85851aea09e486b8dc322ee155c2b588fa9137226c45148fb91f624126e1d0d71b853b6e2c28d7504f215bc8bb922f1b8721bc680458589921bbc6f48585266535d613c85a70b3219346ba86ef22ed35d613c85a70b3223ce8cd864c910b3d2c0c2487990de33a2438cdc310df221448544c984f2169c2cc83ad07524c24264886f08ce45dc325856b0dde458c99e851490df4c24437851b2612153c6f4856b0a3121be2d385a110e221bc2a78de90dde41d4331486f86ea21c443c886f073121e62d385a104f6198a437c3ab0752132498489050b4216641ba88710a2a15ac917860d085607040088279034e321c2d5869726560e743748d75263e35344374871a34e132698485a70b42198c26491771bd248bc25484a5084a42dc13c85a1003221c41248f971e7d21c60088599034e09ec2a788f290df21bc43887e510f123ce4798e9710f113262d385a10cc609e42cc80110ad615bc37786f31db6090413d84c9034e0fb421385a10b3218340118019029a0eac67c8c4d1a1233946528c7d10053b6e3778eda84f3169c2d0930926760dd43318277268209e49a1534186ea169c2d0866304ee4d042a793439bd21bbc1ce5341a612146c05591a6a6774cec98480ab267302dc25442798b4e16642a985550952192413c9338a67f458c99ec4e521a94cee984933319e14cae2d385a126554ce60f985a10b320064008821d01fa3fbc128533786ca0e2a8d3c5a10b320eac00c80110752469a99ac7010c8d469e30691a69d633ac40e08730a62b169c2cc80ab21aa193472686e689af0eb41d483af09b2135c98a53338dde4cc69178706a65f09dc758532d9e223b22995c663264f034c78348a78cea218e6ea90fe90af218c453813710ad23ee43488c111f6242c29d9326a4cf07f4933460b8752182c66b4bab87f22eaa994c32109b94c9e38c8674a64b0fb428d53239cde0e22990c4810af141fe83f87dea63f156c2ae885ca2ef154c6f4439b86520e6a0cbc19704d6345a3b4c3190d060d643c48769105a0d048bb531d8d0633f298dc701073d4c666ef90fe9037206c36353178ad6142a7a5c02300320bbc7a553158a9a13a2989c28d06121aac4fc51a9870246a26f7c3591bdd48be2aa8de891371a0444d42c785220ca41634e5186b248926a7c4810fc9182e1d58ce50c160fc467c489b8d06226a64bce510a1530269178c969097212c24488e8980b16842cc860c91bf237c23b846b1809237e6a7846d1811221646f86331109412e1b9904a9d630dc475852d38b7e4b4a988c203228d132625384ab0a8a1322987c52b02dd4a3e23b88e890c704d409c886291ef15ac29942bd80660af2451c8f70d0a228a7e3c55d06d64a3a669c27d07312db67e3913c91e71b3c2d385990b560ea447985530c92237c34b868119a633f421f863319da221421380ab16da4c36425807710ed4c2e1be8186a6131524264460b87da16842cc860a97670ffc5d9530784f64172982d07d11e548b6916882aa60716142c08de8a60323a424088de8993159c6f443bf89920efa975c5b907fe4bac7994f9785ca3e5a886c59322194bfe0308f76a5fb012c074840100f94bee71c80af1fd14be6245848516094bde97b8caf03c2329a97bc1dd03b2330278bc3ef1e2e488a97ac5bb03ba400a979c03307794ac62a392b0a5e313ac07289fe9dcf075c2f180ed1dcd4bbe0eb804f1f294bb61138c12a5d71e3496052e980aa11b47db4b4b859613ac5a547cb885e14f43e552e7847204ba80ec04320394b9623680eb12754b8e0168fe08cf71fec33d8634a5c31e5c1eb52df8b720ffc79952dd8d7a33fa773c6091dce4b027a6cf4d1d914b6e01f821525b303ec77052d78bc6013c3f8897f81c23a644bf8f28a5ab141482c5127887e16f4893849aa5a7080c0cc529180a607441128f948ec30184948427583ba080c8a3876104e94b462c1902ca59f25d43198962a59b0fbc21f85bd07b200041dd52cb872e0a027cac5e31f2931f64c181e303ae31f2964c36706aa0a341c282130ef94b1e05f848924ed4b162b4837303094b0e09a8e7d060e203a750c02d0b7a0ef215ec5c51d41067e15e819ea3c337848f0512b805644aa960c04f039e01f295fc215237d3b262f68ec8a2073dbc881865a992f320464b81c916bd0676019819ca4b3496455b52bd94a618cc58452bba57625742458962a57712442478af8862b0c5455b52b9a5722dec5d081c7170d4ae695c81df03a6344a95ccd250392350295bc1e503be3472750cea1077d4ad603081bea3c70dcc8f152b3826a0dac94652b18e0a1b8a735c817243510f634085410d9212c42ac8e6b0fba1f7c3e0882309961b54368833d087a1dca957c3891cde15ea956c5f307c5189631d8624a557190434886e6a3030d548c050a38e0239fa343d0810d0e428a954c0671c953eae02a8faa9d73074475c42b1820a0ac28b6c1fb22d90a9e01782a6a15300ac643434b83ae0d2a841c547215127fe03289fea04f00cc8134a0b9416)))) (q (q (ReplayFast.packedGroup 6 0x4b02736c1cf1e19397e1fa84931d6e3eda723c02d07fa013c8824e41812200f40084e218a8e15a40b790f51d0606140488010909f17dc3728619109d194643e86190d1619426f4c02f1c1e38dc89f92f29baf00bc3048fb90fe6048c7de4dc3809645026bac0691c5934e66778beb01d22dba68ec5370aed34161ac907d1bbe39425ffc4b10ab213ca5eac5450942162233fc5c10742451c0cd867f0c612e5607e8ee09707186c57cc095087100460088dd6959b00448f14a0b802234e24f8c01121d9278600892049387004493249ab80224752485c0111599241600889aa91d300448ac48cd8022270a460c011239122be00891dc91370044908465d8022197244cc01123bd2236008917a911300448af48858022282a43ec0111d8921de00890f290e30044710486f80224242436c01117fd21a60088e768fb700443ed484f8022397a2d8c0110b610096008802490970ff491148438bc6013c0ef8843062606ca421c5bb03be00ac7ff483f84324b6241dc3f51f4e4ba2418c46d15f5204608091fe8ff3018c7d147ab81d2450a39bc0431fe11bae2f6805b17aa414236ec4e31c811a1e29f86868d3f00ec1e4460b822200dc21145af807a409a2d3cab9146218cc55545a1809e44aa2ccc5e120a1163607686ca89af16f401982031fe5132600890f521e50e3e244838e89170c5c45340a986ea27c204fc011013e02a21d7c011014e3bc2064c31f064a2782001c0c900063ad21d6d2f915f10eae245848115f50c8e94b832316ce073c64e432383d207445ad4279864609c41c6401f84de235a00cc7c30f55004600c801f118209e42b88011075a212c2bd87e90f0e0c942648359121509e613c80110aaa48bc2ab83af0fba1f843f48dd30a121e1c84790d5023a0c941c6816701ce20ea13cc01104f2423c6f48831109615ac2bd83ab108509e61928571003e09e4295854f0aaa20fc427835920ce1a8438386f4899343fc43443af909615ea1d5c7370ce90ea62b685848047159c37a4011802200669848904802300442b88019264a146400f860b0e0e15ac26b4019919a00462d38023003e24141d78707084e0fb42d78279075633ac66c801101fe4a3c5f040118752332c2d085990c1a339c2dc83ab19b209e46758019002232b426491110db61b7443b8c9b19da37a435e81dd1fde1bac64844c984f20eac6758cd9195a33a407c910317c10ebe011827907563414672842710de33c21d6c2790991008e2d383ad0046163466383af10d9163600f86eb26610ebe2d08599003200443068e471fde1a7a011c5a7075a0fb41d782cb04f20eac01180190752460c1bd86fd0ad6053480c887110fa32ec65e8b5f18821fe440885150f321634262928890fb007c192831f113121c60118019029a2dbc42bc6bf19890ebe1d68279004600641d78b6f198a460c0a586bf82b6312a1d7c279004600641d7918302950ebe1d6887104f2460c1d788571882109435f8c46875f0eac1d7931690e3169c1d6887116ca311443dc15b197d21c648285af815a4c022d3c4a32606159c2a48588893f0dec37d43ad87560ea42d085990c1a10ac24f84a3075a0064008886d16e233e40f181e903ae324c65c900b19490eb600f833304f21c1c1bd83ad0a56153437e86b70a290eb600f833306f61c1c13c83ad0dfa15ac98a43ad8b5e169c2d08599075a1bac754486f88d623a2436c3ed01ca09e41d583a91a0a335c6728b71005a014403e91130e3e33c43fa84251ef633e241dc01f10d245cc46044c99d02007c383856f245d007e26480ab003d13c62788caa803f20ec26480b70b4e166400c801f1e0e422406e864904ee35d4398483b84f2132400f801901b6112c446890510960eac05b84a917c233ac41d8cd890c3189c7e645ab86de16aa429c3291c85184e1b882770c2508c66518d0304622faa41ac7011ccd16ae19490188993169c2cc85ab0aaa3b6c2d585551cda117c26445ab90e222342d591cf22ed16ae2d5888d095213222d5c5ab021213222d5c88d120a214c41a84c9015a21bc43885990b561a5c2d3864b08fe33f4430905d1135214e41a80ad09922e0c783483584f220d41b983990ade22148c1483590e2223448284c908fe15ec3ee87df1ba6208c43688351112214c43e907d066e463443d486d911a2414264847f10e215ec3ef882312160d7c9824861a54215ec3ef8823115e4acc430885310da1a04935487990f2347469281e516f521e643c8ba103b6358243cd2b703b22e52438cdc31e9621e483d84c91706042443883ed10de00442cc81ab020e03942d38651084a09e41d58cf316d233ec5f28c8b19ba32c40ee85dd005644ea7a5c54f1b86169c2cc8edb8c9a39b638086e49b8702b443cc54f02de047483d8878980b13943734879980a006400880830b3206ac264888d10f211fc48283030af61f84284930d02cd34fe17d81c903c635525f8ce6d17e207640ee81c51a7d2fc66e181c717e12ea6860839e90f31a7c43b46f786ea1bda438c4c9111a1292264c871075a13241d484670b4e1664325888d120a212c3808cf090e302b4264c5a70b321934264827910f221c4372852b1ccd21c62d385990c9a21c243cc5a70b321934264870110f1132644684c89707004400f80fd0171223613c8e6890bb0fd42008ba8907711dc42e888d017a) (q (ReplayFast.packedGroup 6 0x16a601085a30b5a166c2d491d68c4b16a42cd90d7210e23ca1e9c4891fcd052e1ab8624804337f41bf909b0042005c6fe837b02961bfc072923507a6219409a888b17a5227615f832e91230dd46fe48458ace1bea06cd12b0de20e5412e8191002e00741bf86ed06f603644328df1117222444548845046202f4186815316622f5c44e82d9259137c64238df1091223926f8c847112a423c05e8df0a257168c2cd8191031e041443a860d130520ee236883aa24315a40c24e6b8a7e1a04735511f86b20c6498c8788a223382c8ec4ddf9bbe0d048fa5105851a47d2881c55d1cf943ce29d921a9bff04ec6ff50ed8aba14ec2bb50c18dfe458a84dc3811bf9423e2ae91fa9fff13542294ff183a22de27dec3fb0e1931f66868b8b039234ca1c3c5a30b3606440c7860d1d2d0d0e0c88017004206540a691c102a1081e414882d0eb21e1c1038343070d260e63e8983193a0724644488b9116211a6efd0811bbe460276dc561026e3b6a445c0bd017e222a7d3c0c117c139be737838c9d5347941c64e9d96d611ac5b14e4f911a393a749c37703e60d4c14b80a101620092742c8af1e0d38fe2f98f7c89232574242c491090a25a271ac489149d388696789309bb712244e2495192a212044a74ad792e62afe240896893e704ec18486ab06d6376a456d12102f11dee364853f0e4518961b3826923d247ea0fdc1fb0c4910f68c68489223d0a4e09b928c81e71dec4d680f314da4c9c14983d315a61dec4d689531596122478380bb21c10a4e1498abf087a254c13889f2887b1dec4d680f3264e29b2079c293157e03cc1348261087a254a079ce21158e03cc4a9877b135a0f4c5698f07159603f407d8481195903ce7108ac705262afc1b2877b135a0f4c56988ad091e15bc1c08f07030a02ec72080f321aa1ca456b87831c7d388610f877b135a2b3e05680a30ade46a251bc6331de11dee567877b12a602b45638293157e28dc1ab8e210fd21e1c2b94e2187a62b4c29c855d1f4d1dee51b8293157e09bc1ab83670ef60e2a567c3d315a602dc56385390156254c1498abf258e2b2a430c37d1e951dee3be8dd3231a2b2a223cdd51cf510b60428b5e87a70a4c55f83d315ae111c216835520f62a7a223c8ad088e26b41c08e20888f2b3c1498447157d0f4e1498abf06b210b41e98ace8ae70c9487f43d385262afc823882d0f0e0d641e989530a9222b41928df321fe45f41b08341135a29b474191f50ad21f4c06a8a0b153d10b61e9895305262afc286851315a22b041928079114e26b42b4907b065e2d7c7498e8487a70a4c55f80ab146e0d5c2168567219a2b5c1928573159e41ec2868513153e0cbc5688ac1091626b483683811e0e3a144558a6d159641640a8826107a6003405692d91ab515ce1928357088e411c4d6882d20da1e1c536855784c23a72216c4a1158e161c0558a37085a2b5c32786331a0110b699f8acf05262afc223917f13590a4e14989ad085a15242aa85530a9e2b4c56b8ac7159e157468e87df104642b451b8ad715a60a4c4d6855d1a3a1f7c411907d066e02ac4a990e5159510b62168293135a155c569857312a602b40558ac7146e14e42ae85770fbe208c856870115ad15ce2ab8ad31d52155c569816f023a15ec3f08509247a27ca2abc703085b0a4c2168ad30a9205bc7008953135a22b456580bf17da3b4c0338e4100ba01a46528c4d16e2339409b807900ee3d32216cacb085a12042448ac7015a254a216c293135a15742bd87dd0fbe374c3d888231cf629b4216907512a510b614989ad1cf629b41b888ad017e4634366833715a215ac37c86fb0bee195432f8e35239a11f456b8ac7085a41f42a9853309722b3a290c84f0df10a4e1498953015a2b1c56588ad09922b4c29087df0f52208c2ab8ad70e02218486b4557a15a10f60558a3685270a4c3808557159e22b42648ad30a421f7c4118ad721022a7c29b83730d0215bc93588ab146e23340588ac7091e10f456880a115990a4e45684c9052603942ab8373073a14544f98283209601dc05887d716e113262a48fbd02dd0a4e5658557159e0dcc2648ad10ade0a4c45581850e061c045698ad7091210f40a88ac702223ec2264cacb06e622b42b6904b030a035456684c901662b5c563877b016228da2abc373115a15bc848452186e622b47f88acf2122155c2b685211596423c7ff8572a123061c4558888a11f3fc4567854f02de04ac45680a3159a2b4429091d89fe322b47f88ac70166028c5668ad10ab234727f8cff10a6e3e9a7ffc481158d3fce34284ce9fe3156c5654fcd8d661abc2d84e6f9cde15da749d23b001a3a4a7ded2c51c824592778c35921360e2a754c489159514865688539158e14ec56b851f0a3a148405689530e0245744d681371de21cf439d87171c122b2c27a80bf09121a8423e86550ded111e1b384470e720c946f98ad70dfe22b473b837f1d5229b2223c7a90f82208c223904715ad111e37f90cd21aa458c86b847f08be047433b8627088e2b1a7dcc5670e060dd437c4fa78af21204565473382ce1ccc1c44fa38ad21f4a7bfc56b0de93d2e2b48e8300220612778c6cd017e2b2a770c42716e13b6e1b3880f901e05e2762c3251d6b0d644534ea99cf62b2a73bc5670a8e1be442786fa903b00ac07683f710391e5e2f6910f0f2e) (ReplayFast.packedGroup 6 0x32440808ca31e7a33dc615802f0376087c1148d0312962dbc20bc0e71e7a33dc0018c911856040465181570d96312c4178ce2837706ec5b780e7094a07749698203223909ce7118ce2837700ec0808ca303ba118467f92d304061d1c3b1827301ca3f22001c0bb1e7a33dc61585d9000600040148b6f03761764023806121f644cc7f78ce319fe17ec68184770cb6106c40283ed0f3a3eda001c5d9008e3cf467b800316de105c03090fb1fde338c2fd80551a0611dc20d83ed1f6e1e6c40091330cb633fa20dd2fb0ec1105e0018b6f0bb202ec79e8cf70377328c1128fb50eaa1e740dd8ce31f3e33bc20e880c83773cf467b8ca303a209743fc85f904aa277a001c5d9008e3cf467b8c2b01ce07a40ae8157198a312c0018ca31f6a1d5438f92fd258233bc1f683f908ae338c27f905880070bac706806b03763cfc671821f0bb617ec1fc800308ee340a207d10b19dd0f9e1fb87aa86971414625420582ae30aa043cea71a0502160808cb7008203ec1028b6f00ba02141f68086810b01740808cb701f601040e585e30b7618243f8900119c6102c0424205820232dc07d80910a0233fc0e585bb01762cdc59c802b080243f497787f30fe2087c71b80e10fce066c10282010696445467180691db90f963608d068203103c5b783e517d603e40808cd5081e2dbc20d8ce30076102c031808487cb103c5b7841b19c6040466a83e719ee1174677840b038a08947da80eb0ea21d8c2308273040633fa080c40f16de135c5f5841719de04041f2441789ae2fac2078b6f0836338c0e2843d1a063e741f684171fea33da21ec4d717d6103c5b781c50bce10f407c8f8f1dfa33da21ec41b19c6103c5b7806307da0fec7188cf687cb135c5f58033081e2dbc20d8ce3038a403c77f8cf70cd21f9c3a180e1087a0f94625466983fe080c67f845f24e5135e2078b6f0836338c031845d19de3ae47b48cf688bb103c5b7841b180e338a207c41b19c600ac22e8cd509ae33dc33483fd19de403c2078bea8cd3135c67b845d19aa1714015804f0836338c0e2840f17d6403c67780ed1c2e391c7608d03087610fc0ff8f7119fd103e073840e89af117466a85c5009e106c67185e307fe135c334881919fe087c88d8d0288bb00ac027841b19c6071422e8cf70b76178c3ff8f0d1f6a340c5f58f9d07da10147738cee8fff00ac3a780e11c6e3c7c96983ed094b118467f445d88363bdc671440f844a106c67181c50b8a1174969914719fe07fc252866919ee3dc42078d0319de0ff44eb4669838a178c1ff8c1301c23c7a207c41b081e338a252c43b08be391c677445d844a013c3a1874901c21c7c78681b11b86340c2ed83ed07fa33bc72d83e3205a4b4422e84a48837201c3ff866916de0fdc1f98cef08363352334c7ff100e19a466a83ef191919a63ff83ed100e17b40e2803b1d5a3c8c6838c2b054e1d0c070866917d6017404447ff900e1ffc5b78b4b191b33bc0838efc8fff32343ff8cee991b00ac40385ed00b6071471480ed1a0616842f7871d0e3638dc07092d3036233fc10f8f308fff00ac40381c5083633542e28c8d0e361d0c3c58dc325a6066480f8beb19fe07fc21d87fe991b17b402d80e1036219a410f8beb01fa024406f8c8d00ca3c72403ccf70b76409c7fe8b6f00563b9c4038cee9ffb409c5a58ffca04f33dc1fa8ffd99de33dc40383ed07e2335422d8fa5a0823b0e2a7897f89c605ba403c5ed00b607147618b6f1e3e03844038c1317d6087c07e809101ba01944bf8c4a9e3f16ec78f4ec38b7617b40e28f1f1d7703848008fb517d52d2e0e28ebb17d62d2c67b85bb200640043f84b4b838a3aec5f5805d006a400407c87430f16409c7d28cd48c1717b402d860b0e9e1e640d98b4b1d91385e07689d78b423b0c73647ff972a43d432747c78bba03b420091130fee338c0268e17189519ee0f58b6e8caf1b046624005887e18542ee83fb0b720e842358657259a3f8480f83b90f3200140188c910cf630ac8218d068caf11ac30a878b0ffe195a15bcfc31a0633140f08c910072085c67f8421084e3354677843f0d82341c8218ffd056e30ac4eb803103fe3f843e38638a27f057489dce411855396e04a844f1cb544ae86a84e5218143462a784b90a66435422a84e52545426e29d8683102e1e2222bc3cb079a115c2268ebca0f3138c8b8506f801a00240a850058072401272ac5ef1ca9415e1b391809a1b09846864dff86d637fa245c35509150eb61d583ac877f00c41df46398b6a18e25d9c3fb176539b60278e6c90a70dbc4294fe788524bfa7cfc3f525d12e0e2a892aa833b17140ce4899869e226222ac45517053bfe2088f9e9bd722ac6f54e7786ee41e2166c339059919be0ca866e9be3467c82b4d0d86ca43423eac3550fa92f5e189906e97a715ac72b81fb1f992cc62b58fcd0df123ce1ba8520906b0dd42b585218e02148441a48b98912283200fc367003d22a63838e7e90ab14ec50c4851a64615da312c6ff1ced16a62e28e46887b015c7868d031dfe33d21c3c38710e90f4e0e281dd1aa9036668681c503b62e02010c847111616a46fe802104d20dfc44a40219bfa0f4c1ab909b1bfa0d8401080e511ca122421e862510a202dc06c919687a70d841c5877d0f06374c394838111ca0d841e9918d06fe2152445c8911179))) (q (q (ReplayFast.packedGroup 6 0x32dc68180ed22263e146714203800633541fe802d0bea03a403e871d1c1e212c7a18cfe835b011427585f500d606b470d8ce2835b01ac39b8c911e4e33142fa91ef035a04440018cd5202233bc1fe802d00e60644028913f1a7200f403e84230e390116808800319aa01148108c9119de080c9548e4b20122fac024806119c611b45b783f307ae1e64707884b0479080e10182a79fce2dba101c045204232442fa820317d646ec1238f968407000c66a8cef07fa3c9c625804d00e6171401980bb01d206c465b810d03b6370c760871d03fe080c7078cff077624a421d846f1ee2340a0d8c0e9000633541fe82411a0611bc0d8823d9e5e33fa0d8c43f1fba488a022c611008a104c67140459fce2dbc66285f5008a47bc35f40459fce2dbc02883ed198a000c66a81ad008a019c7aa8bfd0e6e32dc6818c910bca0f6c40e879919de383c71b80fd0b5d01166628fe716de06b41f68425008906b60ef81e5192232dc0218ffb21f208f415a8de0808b2fac5b78051000633540168cef1a7211b4970807c8007000c0d881ad008a10845b74045800601140d8cf2319ed02162368496808b06b420c8045000633bc15384e3207e3242022c085194606b400183c3036233bc1538c91008a40740358856854f021465182a719c617840f1802b07ce2fac033840f0b1a32da0d8c419035902160d681b107860f3c0018085203a3242042c0850e3e1fd40eb85e3035a0fb482841b183ae06b400184e3080e106481f8ce319de0e446484085835a0fb403981b11922168420c8cef010a34e20d8c3cf0362000a1e7c003198a0f3c4218cb71922085470c83e4879f000c20e82a7079d10766628ca31086324482183e4879f33141e7804500d61afa1e7cce3198a0f3c68185e103d606b4648802b17fa2fac1f3841919dd01160c880030bb2407466286bf00060114088802509c6028c81f43cf83d20f3a207c003008a103c0f581e3198a402c648440f881e394c681440f854e338c1e7c051035a000c271841919de3dac2da917119fd0a9e20381ac84e707a47298cb6835b000c0d68c9109c640c20d6c2a716de0f3c65181ad07f209ca0d6c3cf194606440d6800309ce341c02284e31cba0f3484e89fd0b26165428d85450d021a1450189f113c50f3e1e782a716de000c02284e31cba0f342c9840f07f210046718cef205e0fa2207c003054e10145b7804f0bc600ac0d6800309ce341c2db8cef010a10721e7c2a716de06b400183cf19c601a427184051cba33bc69c80ad23411016271845b1cb90f3e0d6839119de040465b810908b6129a1c8c5e300560e42153c00325fe328c0458101020a32da0d6c003035a33140d88c9103c6072c5b792ff194506c62ec901c835b07ac0f081d516de3244017d0051945000e0018cc51e7a33dc1f28003198a30ac756815d16dd000e0018cb71e7a33dc01780478bc2103c671402f985600bc6518003196e06c45b781571a12312c1cb8f80805f01040238c911e7a33dc0e581ad03622dbc2dd8c2b005e341c74a82a6805f3cf467b81cb185600bc2ea84e1079e0f3422d840719de338c1c8c08507ce2faa0d8c003196e108462741ad808e32440018cb71e7a33dc0d68b6f007610f20d6c3ed1e7a33dc02783f90802338c6778041000632dc0d681ff101a116c084859320823d6472c84db205a0fa20d6c45919fe3cf467b81cb185600bc0d687e70e861d1c07087fd0362087c1c88d03046218e4202843b0b260f2a1c8c5f90cc60f8c2ca84ff08ad011e0018cb71e7a33dc615804707220fb421e8b6f07f2338c96a8e90887b0fb40448feb00c633bc1fa8ce28723011c0018cb71e7a33dc1c881d716de10847d080891fd62fac0318cef1062338a1c8c003196e011c2ec81a70352468c1c88c2b087a2dbc2108a00887b055c19982e71895107669c87f6881f178c2ee8ca31a0601bc72941bb9c46328a001c1bb1922103c210800317d601740238088812f03740bf8096881f06ec648800317d63cf467b8c2b16de00a4207843d19c610741f68401206238e467784db089a40b46ba441d99462dbc67b845d080a10742fc8d0288bb2dbc6518cf719de3b9c2da8cff04363fa221ecb6f081e328c79e8cf703d230ac01483f9087a33bc7148ee71a0616dc2da8d0719fe19b4684443d837640a4648441d809e011c40c85b519fe118c10d8b94881f3cf467b8c2b005206ec648840f19fe1074671910901da40a4677441d9e7a33dc20e8d0300062fac6158601080a105c677441d80062ff45f54405880a3bea207c00317d6103c681841b849e44d2207cf3d19ee06ec64880471856103c20bc1e900521004076911302ae338c625815d1c1a33120ddc00317d63cf467b8c2b005e04042dd81dd194606ec5b7843d19fe174420b87f31c6e1f9c15381ff1a0e01042319171172a194467787c71a05105e5b78cf703ba106c20b8ce2883704046518cf703ba180420e841b0c02093c798443d96de04046518cf703ba00bc9698e370fe6105c6718601083a41442ee8bfd1a0510761f68efa882f0fe42cc41bb8202328c67b81dd007606ec71b87f3082e338c2f092f520a233bc1f68810882f019c7fc41bb83ba1f9c96981ff19fe118c78240039e7a33dc0018c910b7607740dd841716de102c20e8ce319de3e7c787900288373cd468141bb8006) (ReplayFast.packedGroup 6 0x3cfc1949082812f33fc30a804319ee00bc5b7800319aa011470792df0b720e8450088cb03c61fb46488679012d02e60178b6f00a2010c67b800319aa00b40228e0f227a10ec2fd8bfd1ca609040de8beb0026002416f82e502063edc3cf872103de33bc0848f19017107be0018cd5005a010c67b8fe125fa06c667f816d83c644cc6484103808633dc0018cd5005e2dbc016913d087611b46778109094d01160178b6f008633dc0018cd50e9e1e640228cb702da07ac0eb81e30c0a33146518c911c46338c85e81031a0609cc0d88013212a40dc7cb41039ede11ac5f58cef047e040c0338f91201506ee027804d19463834625416d82da34220d8c04319ee087c1208c131945011e021804719ed05b63f9871d000633540218cf70b7218242f085dd19c6340c0018cd5005e2dbc016804319ee3e745f5804b25fa01f411e8cee808b1fcc3cc871d000633540178b6f005a010c67b85b903d23dec6e18d0317d63e7467180510bc2400c1ed8cef09d605ac28c402f800633540218cf70b720114651816d19c6178401781b10f321fcc8018f7b19de340c5fe8d0917d6161c02a83db09d614620d8c00319aa011465180611eee30ac018802f008633dc2dc87fb1c1e38dc1de89eb098a341c0d88cc5011a37a464841b180c2000c66a804319ee16e47448c911a1200e42eb81a71fde07fc2fd927b1a061b3c36d863719fd067e7078e37203e30048a3843b098a07fc785402f808a328c0218cf7005e32440ee82b1196d00be022802e82db06ec022c04319ee01140e88c4f196d05ae2c38d08810f010c67b800319aa16e48018ebb0fe101160438c91008a338c0218cf7000633549498c07020a03e46778cb71d722faa022c00319aa010c67b85e30b7218243f88e9901c2016c82a8fb720023aec5f58cb701820112043c04319ee178c0018cd503963eec0438ce300c6040465b800319aa00cc0218cf70396383c71b913d0fce10ec0ff816b19fe193c88683e9006a041405c809521aa05b4816416b808633dc0e5800319aa16e40198e3703361f9c7078c01227a040465b85e3031a01cc1d08fe10c6219fc67784b3051e05ac085872b01ee25720aac00319aa010c67b81cb0bc62f3a043c05b020232dc0018cd50066010c67b81cb00e62cdc59c808719de042c49381551f6e3b240cf874f20aa087c14182a72295067e2af80331c1e44f4600842f0a7a12c4927852882ab00cc0e587990f3e38dc3ab87e71fb24152043c101196e000c66a8033008633dc0e586eb008b0414493404380863d8c5b740438006335402183fd033d010e0228ca3000633540168043192204040e48cb7202233bc0438d0320262fac07d81551e8a338c2358e751e2e087c7e98cfe82ab011465185e70392000c66a85c5005a06341d085c70b9233fc683884b087e18543c5878f0f2a1c243fe87130c6a19f40cd4087808a328c0218c91202233bc0e4800319aa17bc7ed8ea719fe18442ca884b08261e2c7678ce28087021c6258043198a40841024087808a328c0aa81b11922173495f8cb71cda021a0d8c0451946207c67185ed008633140018cd5005a04042e281c9196e3ca480882cb19de0cc41f3829d17d6066c04880fb00ca497a0aac81f19c60114651800319aa1d3c3aa8e0f0e3e1e7476681551922407c2d08483033f404467741558e9e383c0218cc5000633548108c2b13d6025e0cf8d0680870114651800319aa00b459b8b3903de324410180430e9e1d54707879d02ba056c6158c4b0222207c3a58ce31a0e3b2476685c10abe0eec799842f0a7a131c68b4043808a328c0e9804f0006335401680430f161e5474c872100fa056c07282011896207c6718ec909d627fa021c1b103de32440228ca303a6013c0018cd5005a1fbc82a8f291896087c16581550f3e1c840ae807d1856039402181110e96341c2e08f33098a04bc15a8097040307bc64880451946074c02780731a720f5c2128e54812f019404b91bc82ab011465181d31e520b2c82a821f0fde312c7648ecd09d6080467f8d0f0462460c0aa42018abe000c66a802d166e2ce42de8ea1077612c43e541ef808a328c0e9804f000633540168b3716721714101815d18560e4438e871b1c1e38dc0708e99203e30048a3819b054a14f40ff829f05420f3c6778201201e338c82a8f291d923b340f782cf0962157c217824c8403341c2e481ff0006335480f843b18023a6407080451946040465b85c5031a0e8459b8b3917d60f5c79c8cff040218b40848f591c66338c2f690551d921c2411784b10ef205aa1ebcca31a0608c480b43cf8006335480f843b008a328c0808cb7005a212c67f803d1ee220fc681901317d50e460228ca3009e000c66a820302ba30ac0e98303005a01cc0ad807d18960394088881f19c60e4469c913f001e0d0c21184eb0f323b221c8c00319aa171421282a703360a9414e8d071bb2139487442a78e921e4c7d6901e8407000c1018cd4847b161c07284aa84070fcc0d8cce3103e1afa022c1b116de0114615815d02ae33147938c4a836300d40308429011106b67e18d02808b0a9c0d68c4b008a3244810815b198901160d68c4b202233bc2fa815b198a01140ed8cb71eaa2fac0d881bd05ca0b7c6848f1925950116022901119de06b4625804d000633541fe802d09d6080c5f58f5517fa)) (q (ReplayFast.packedGroup 6 0x37ba009c53b1de1001617a82f106a5000e0218cf70006335400283ff16de0fec67783f119c6018c1f6912e800b000c66a804319ee00145b7802d009a32dc0278cef008a3314009871d1c1e44f4971843b19fe342410c864f0db60f92009c043005e000c002804f08562dbc0228cc519aa33dc0ad8c4b0a0a00b40098cef25fa2fac0ae834322750116021802f00060014027842b19de013465b8cd516de00b40098cf7008e06ec04b87f30fea383c38f913d25c601f421d8cff008a34e204bc0430006013465b804719aa004c7c18cf6809f013465b800319aa00145b7802d0026013c6718051012e01f40728d09017203f466240b9800a2dbc0278ce3008633dc2f080dd0f163a6488784eb005e02e424e851502ba1b0461584e51a0d03f61cb8fd1066a3f5414340dd808633dc0028b6f00063354016913d087602e60028b6f009e338c028801300063354016809700fa03940b584a8812f010c67b804f19c617840018cd500264402027c40d005d01360278ca3002600145b7800319aa00b402687f50e3e370c5f58067005e010c04b8cef085603b430080b8812f013c6518013000a2dbc0018cd5005a01343fa871f1b862fac03387f31c6e064404b93111922024407e8ed3007e03741be88af048e0d4c08b811302034c3c0c2409799fe11fc0278ca3002600145b7800319aa00b402687f50e3e370c5f5804319ee1fcc707913d25be1fc474c802f166e2ce420d8d030bba025c29e90bd221e11d42389024809b013c6518013008633dc0018cd51ef6340c2fd825d000a2dbc01785b90c121784671840d00de33bc0768101021a010c67b800319aa00bc2068cef000a2dbc009802d009a01f438e8e0f1d1a386c2888ad6820301bc2fd824f18aa024470d90eb01c502e603e804d809a0d2c70d404f800633540028b6f005a00bc0218cf70b723b9c677804f012f1034671404f800a2dbc027804319ee178c0018cd5005a004c04b87f10fea4b5c0708e990e3e312c7da910f00fa4bc45f54097820232440028b6f00063354016804319ee16e47738cef21fa33fc04b80e717d600fc10d845f1729025e0218cf7000a2dbc0018cd5005a16e47738cef1a12161c9758797098a021e2758514800b00bc04b80b919fe055465b800519460404648818f008633dc009800319aa021c75c8ce317d60244774821b00c63c142328a0a8173010c67b80051946178c0aa8cb7002600bc0018cd50b72182494887f30fe22fac707805d200203e40488ce3082233bc7f080011ea23e52002c02f008633dc00285e1017100160028013005e000c66a804319ee16e4304870d0fe210ec74c810319de10fc67f841519c63e7c5f58f8f1e0a086c6484005808633dc0018cd5006200cc6158c91208644cc6838cff000a195a0aac013000633540218cf70b72055467f810319de10fc0b686091f7a1fc40138031006603846158c91020a08547f28d1b0576312c6628f5d1fbe328a0b6c04319ee178c2ee81ad194505560178097042e32440b68d031f86328c0aa804319ee000c66a8013005e067c6838ff7185610546718f9f0c162fac07f8f1d2259067e30c800319aa004c2e78d090db6380c32481ff087645120b6c00319aa085c6488013005e010c67b85b90bba18243f88e991f1e2fac7b780b88207109c0174013802633fc0818b6f002633fc0b68ca3008633dc030819f192207744048cb6833f004c8998cfe82db010c67b81d7039607445b78c91042e32da009c04319ee004c65b81e903a2079c5b78ca3198a001601781c11a06001405cc41519c500160178005012f109c6774005808633dc001800519a9004e017800319aa010c67b85b90026328c0eb81cb03aa2dbc6488cc50072023420a84270fae341c6718cef17d610fc7cf87991c1e085434d83bf057630aa009c02f000633540218cf7002632440f18b6f1f8610542138d0319c600146774013805e025c009803f2015025e0218cf7198a0adc33d4013808633dc009800900c22dbc0f58cc5042a068c0d382af0b26165411b81bd03fa3e5a022c00319aa010c67b85b925b620fc648803d1bae30aa017c097008633dc0178b6f000633540228e0f25be131468485870a35025e684802f16de000c66a804319ee00b40228e0f227a33bc7f08cff0206025c671843b25be16e405c8d030bba18243f887f501c21c7c97e8beb00d202440b68c91031e3ba496d8cb712164bb46158417194505b671b800319aa010c67b85b903361a1468386db033d040e021816d19ed02e60018cd5005e2dbc01680451c1e010c67b8cef1fc233fc04b8ce325be16e47ce866d17d634e4683804b12ba1b044f58685021a33146158aa5008e0aec3fb90151305025e0218cf7000633540178b6f008a383c96f84c50bc2040c65b80971946075c05c8f828207010c67b800319aa00bc5b7802d008a383c89e843b25be13142dc81e90172400c67791071a1102e62f087f11d32443c2758516812f010c67b800319aa00bc5b7802d008a383c89e843b25be131404b8cc50d82341c68480b919fe4b8c6778587021212b205cc6db1e59025e0178b6f00a2010c67b800319aa00b40228e0f0b7202e4681809719de3dac7f081b0812f02e4681804319ee17840018cd5005e2dbc01680451c1e44f421d92df098a025c0848219095a4434144864f1eb2) (ReplayFast.packedGroup 6 0x11162b784cc882f125c1d183a70ab213cc70487e10af615dc29d853902be1f3439a8787082e2384056884d091223aa20bc32502ca0e340768445083a21621c7c8f5083a217a16fc54d05bd057e1d183a70ab213cc70487e10f9a1cd43a08169082e05e41a3838f0a6a14e429d817906da0d840bb815f08ae05bc08e8161060642ec1cc889704f621320afc16f023a057c074857a899b0dcc123410186e60402265c4c509d6006428a44978032240a246c1311e39107678e90d505623c1a20dc1230995006620e88bf0032106c28b85490eda111e2bf854902de39a472d84d8880709f482e401989a23804223801908fe100c26888390a8a1db2223c4031092006423f84d10a1a15942a4816f0156162408e870511e20e841d3853d099a1f0c4138909215a220a00cc447080614341d083a7074a15240b7811d091a20f429e844300321332246ce0109a1111e46e8403088b02b4424444191c2103e056884c8807134428683a1088e1234220844511a6100c3d187c1087a23842a492b102de19dc08e840e888b110424684d10a1a0e841d2849708061e8c3d48443088a150431390b311e9125e1d083a70a7a125c3e284cd023a41c224bc441091a1e9c2014441891a111c286841b07420e9446288c90a7a1104467843d09a61f12220c53d09a20e841d383a521664ac431386770881123620d8447091a135c462448d888e123424388d0888f143422388f0887b0e841d3843c888f1514268856509b6111c23f85890e0a2422223c4db09a215140b7811d047a106c1d083a7088e1334207851d0cee4ac443588cf0d0a100c24b88a10f4209746e9905d1cfa22c2223c4d108361efc3e287b10f4e111c3828403119d111e268823d0a8a15942c490cb11d621ac2b1844689b715140b7811d016e0e841d3853f099a1f0c413924b1105135e24188c689a71eb422144d1883a22fa1c7c3a707460e3a265c685081d132686686ff2195131e34a8df689670f8c716859300120f2a14fc0a102de02c414f440387420e8c03c8402894b05bc81e84d8883b159c20e88f9082e219c1c0818508c63a0a20ec50d0706106c1d0841d0dfe39fc1928547218205bc86e889d1b09125e03c83a1074603dc20187a50e4d11062208019099511d61bf8282883b1074484441b883611c678384631e39119609c87d488c7152422fc2b102dd117619c8bd6883b1074478441b8836219a1c7c38f0f9213ca224d0ad0c6620a43d68448882f158433a873b1c12105a22dc35921fd11661928df2888f0e8c1d28f7508f110761d083a70d0214fc75790468837144c288841b0f8210742238561082e1f343a0828306c2455222bc8b3015a20da223c5110a26106c3e0841d0ac2105c3e687410cea111c29a845911ea22d42a0845711a5116629a8169074e0e943bd853d1186238422bc49d0ed9111e2b084170f9a1d040b4838f068e455220ec3a1074e23b420e88fd087b1a0429f84ca883b107428e853d11aa111c45b80ad10821bfc141864706fe21fc0a5888e8837144c28887390f92106c28e841711da14fc21e444787421c14859907120f2335a20dc5130a22106c2b1856111c5106e3e4873902d2105c476841b087b23f473e88a508470dec141441d87420e9c92684cc88370e841d383a50d921a0483b87ce882f0e9c1d1813709e5104603b831b02cd103e268851f09a50fa61f480c1017a27121f4ca87017e267a1f3c20f23090f960de818887af04b44ee820f05850f3e54a869523950efe6cc8bc103a635521d7c3191bbd0e4605f90e302ed08ce1b481af04ce08ca1c7c3a5074e1c8a1c5d0810d0e20ac29187af1a390e1e2b4820303090d2e1b282691ce5003e1ba8551001d0d0e5cb81d31a790bee050802484b70d3412d42f5815602b488690d685e303e480342e583ba066a007c00f0a410b7e00788f2859f003c41a42b7801e2cc215ac00f17a50ac60078e40854f003c72742a5801e3f32150c00f109d0a7e0078860851f003c7a54283801e1892139c00f1d2509360078e84848f003c848423d801e132211bc00f075d027e007809e8023003c0084231801e2b32117c00f1415085e00789f08423003c4e14205801e242a101c00f1209080600788e883df003c46641c1801e23020dec00f115d06ee007888c8363003c90741ad801e22220cfc00f10ed065600788708327003c4374191801e21b20c7c00f10d105b600787da82d7003c2d84025801e00920aac211034d040e7a386e281fb32540e48b5c81bb076c5c440b9839e2df2027c1cd03b22dca026c78722cd003e00783868043150c28b401da1a6005e00b8d5303922efa00bc1e303962e1a007c00f002e013c43a4017820a0082007c00f072a37f2007c04d10ea22f401085a30b3606440078193002e063c00e80ab0c1a0a04994837f13563e62026c5a30b36013443a4097888e39e2026c60d0322063c026404f8b46166c0c781910c1a011a026cc9319f2072c65240479a7e0bec68a81d71a61010e29d838e80430084483804306b2222a021c021120e09740238901112222f42a4816f023a010c05b88db0a821da444f907b11de0c949409046808722440218284808f222c01089070a76211c12e804707161e143d7838f11c9011e1c1857106ca0d9c44a920310c901161bf88448087168c2cd85ad032a0dfc32e402f8632))))) (q (q (q (ReplayFast.packedGroup 6 0x1d1e922870706591d062ae92748e573c641bf82868e331c642aa856b0e5612e40af8533016e1d02256c5710e220cbc28784ad257632fa3a0c56b0ae212a4371903d232a1c441978cbe8e571c642aa856b0e5618f405b86bf248918f631e903325451cae38c8643016e1b8c3954643a1aa049487a81f306fe378415c92a3235a190c44d88848e571cac2b880b709521cde06f873587d22f82395c41d0e31187e30f809908710cb673f832d0e230c9418987108e4f05240a080248e4315c4383832d9cfe0cb238cc0b70e311c7e2ae89b68e3315c4371870c8e2f15c4454471397fa1912388c31f15311c3638391988e17245c4aa894d12ae12047e3470992d625141c589668c8b0a44180463f8c8a18fc0b546eb8a7614dc4b746158c2a0efa267c681099d1b8e244848f16091b7e5dc8bb31756367a365c0a10d950f961be83e48717048c1c540f78af6437c07b46cb8162067a35fc01b0982417a32ec0a10cb91a1e29684c102de02c409741878ada0df40c38185027e06f233fc489091e2b6a33ed095219202a233dd13922c119c655f89628c8f12044ab45b9860e441206ec0dd1a2916c633c852320e619c42b8867912e2070432385b9095216c2338c1c10cf215c48c8854d0a2919ae0e090f521aa155429186710cf21b948b185cf1752398c198836f073a4cfc7cd8f131eb63c5487481130cd63e2418046798a461c040e0467183824224291466d802a002409745b192e216c406f8c1a806f00dc97345c98036044c81c45b98b922caa291c1c10b721bfc23a917f0a4518c631887f08cd30d5c738465d8162009231ac12302c116e64b885b90c6a2caa32dc0770636059231ac9711d4a18d232bc6430c7a05aa328c6850246495a31ac5a115e116e63288af08b2315742dc4007800e16422d8c5b1133603044e0461583d62f322f3cc090bce474a1d2c0f50e520e92305c35f0a5117e62ae8719211d179e2e68de28383070459642dd85ba05d4350873d1ba6008c3ae877d0caa179a16ec367061604d40ba873d0e76374c3ae876f0efa0b721d1c08b1a21070630a85f912e2070452b826f22ae1df46e989cf06ce196a0e0c34b0c16185431a85f914ae15a43e98f1d038204f41d141c1838225c41378383064a0cbc5f4460b8c2a17e430589708c2b17e432b897106b22c744e783670c2917462b185d08cb72c748c689ce8caf0d2c14f86348ca309c4509429f8a920a7a31ac5f90ca22a3c31a89708ca30d2c31cc3810ad247c231bc079244d18d61348b1d012e273a00cc0190e21164600c85908c63006438440078032001a312c0190e1518568c6832510c5182e586916b14ad18161b28a208c030dc40f98f530e61148e4b889cf0b62148a2fcc34b088e2bc22d8c0bd017e2a0a2d7c58719ad0d2e1a585b1087a25c21a5c9711d4a17e44b885dd165a17e44b8853b06962c7452b80430fbe1fa441187871ca203cc0f98fd70b5d0d2e4b8853b06b22c74547855b069517e62d88af088870ec422145e7a42a08d22eec26f0b4116c62d885db8ade176626685148baf0f0428c45d5863e426a2e4c48f161916c64b885b10b922bbc4e6815315660d9c8c0877d1ba6463458d45c992e22cb429d89cf0b924b1c58e45d1861646aa2e4c5b115e116e62ad89c08b6316c459545b7823a3b5a2d8c9cf12e22cb429d855d256614ec5098ad100ee15dc19387df0fc2208c284878902ca48f455a8131023a0ca47eb82910b560f5c92845af8f122ad22d6c53b20fe43b2017c683005d111e83885490ace39a47dc876d1cb6111c3388532870f15240b7803d06f20e1c0488e8284431ce439d870f0ede08822d1c1231fe5168619292a68b371c048bf4599866a0bf22c6c32510a114a683e8e0b1a39148e06f8bec87d717f41f545218d6e16aa280c54d031e1b7a1f5ce1b07d601a47e244ff89ae061a268c54d0dc5125e1bd86b10df9115e25f91da836306c4299861b0dc90e3e8c184b90ade0e3c7e2443d8e0e03ba20bc3730ada10f4825440f8ada067c0c443a786aa48921d1c0a301660092150c6e90541057e25c854f0a1e1a5454a812d08c213a20a2c4552545006624b84170a6e23c41d3841702be051400c856b21a10e3e285850f1f39006629b853911c223d4475801907060e3c1d184568033230c19288c311d6006420788a91161103e1b1840f07120d5c05b8886881f1e143d7857b0912103a20bc15f028a24241d38555059e105a224c56d20960dcc86a843d8562061220bc8bf064a105c2ad855d083a216a1d3c15f11f10e8e24480bf07461c5c1d2c7e30af505160a288f88743156c6a74145892e051429d86c9074d051624b843d10ce051429d83a1074a3c747838091033e02cc0588839089220ca0a2cf1d028a04fc11b443d892e219c1c0856b087a091c478443d887a1f043ef84d10af50e9e1d383a502d215743f544e7a15a098492e44db898204fc0928fca87470e8c1d2847b8ab611ea26bc0cf019600920c0c37d037a0602269c48d06f20604265c13d046d123606790e6882f0e9c1d28577082e1f7419f833d0ee5057e0af8137091a219a220c53b22221e2220bc3a7074a21441a283470fd50b7616682dc871f14e429d844082bf132c24b815f082e0e8c1d3855909e638243f085770a760e3a268c48911cd0e3e1c78457083a219a22bc86b1186) (q (ReplayFast.packedGroup 6 0x1f743f481830f621e1c499876304d2373451c401384c218cc0094557883a155a3e2d18114be394453247c39ca2286a026c3650a72156c02693208f7f0d643d6c325255d1eae13291248f4b09842d047a386ca098446b404d809a1fa23cec357244912b60c184ac8d0f060c34345578ae2155a356cae915c2107494286ac8ec715b48ca918b0caa1d8a356c55b0ae21c1c74093210caa1ab23cbc1af1a811ab63ee87b123fa19ea2abc4db0571139e1ab855689b73c7409f856d0702060c87587070d59067e1ac84e6830715b426d80a7013a135c0cf81828ec702ec33d46878d0e19c4343805712b6445c2d046878dc6015c3b186870f2729dc1318a408ec70e3c343c571050a465a323c647125a120449d8261125d191e3238954871f43bc1378a2485b328cc428405785721a1c02b9072813300a48844057813241ec02b40998132015c15c86870ae215ac2878762830f051c35b838e81330ae416c868680af0ae4380805701320ae4343879704ee3b4419486eb0f09026615c868704ee1e5c768832903e6015c2b8856d030e1f4c04c920d006a3cfc25486710f2624aa3cbc05705721c04384c6eb0e12156c2bb87df10461d4a3aac941218e24d2395c913218e24821a1c34303ca1d52343c68700ae1caa1cdc36f07351cae05b872a8f0b254c959891e8397072c64346878f0a402415c85710ad619f48ca86b70bf647bc87886010b56143c34347858f461e143ce850f0f2d1e1615c870100ae1bac3d28f9320960d3c2bb87dd1ba61e123d3cce71936074465647a58f461e743cb80570b7e1e4c05b86708f3b0ae43d183750ad60e5c3ce85e708520efe10a83be8f47015c495479d8c22022c8e947978c22022c191478592d224fc73d891e8ea725243c4897489bb38e4230821c80af0ae402b907309b91d260f481cf1aa9040e86b855502051cfe5de8c7702ae30d2356c6f90e921bea081c1030cad19ee2ad908489bb137439f82b8839735340e546678d7a37120e5cd37039635ca26ec2b900ae412c26e4259a16a0962300c56b0dd2142a139d32f036e09ca2f5c53b2565015e05b805685b30cc43984099816a061a02bc2b90ad602641b8827703e615c425486e300ae1adc76387310f2e43ac3b1860100063e5c769806907da311433d8c9b233a3364191880280af0ae404c8277065a1b8c2b884a903e6087c27587310f0a1e5c759879d188a1e8c00180a9049e326c02b82d90bd606d43a987d10d5a1994333829b056633b23d1c3710dd21acc8e2479d80ca389a3cbc27708963ac45a147858162061a3b1c73104ee07cc77586011cee3e5c8788f9d0c251d0e06089808b7f109c2128322813302642b8933883331adc429409985721cfc15c8099033216fc82584890e8514be295852e8e870fa48da8a868b7f0ae4825839707d20c9c5ed419983322d0c65680351fbe326c0e68cbf072607140e88c8719ce17341f381a883330e5c65f81990b7e15ac8ca80a923261acc3cb901b0f0916fe7e1879c83332d9410a8762813322e415c809909d62f840cc8b43195a0fb4803806100c610a464d8cd919ce4cb47da419987da0e5c65f8199197e0fb427583130e02143c20a842919b24a647a6927b256a326a0ccc1ff09d62d9410a82192152321c67485bf03321d0c74c815b188a14142838cd92232000a3d0c56b23291e763c290490f2f326c9348cbe8f272d9465681cf1935026615c80990e7f037c39ac3731125137e1b990eb06620e6204cc08b013215c42558b42872b305c6ae80e71739026615c8571072e0e542558485197e1cd406f873f0ada22ac0418b650132146c26f815d184d1cd62b882b90956121482587348f1f3b7c32e40f18af6437c078440f85a23d3200dc01b001a488420746159a7a35e40e58d1e89bb0fa45f643bf89ba0efc0ea923e877f32240e38c9c84630efc30a8ba703ae351204cc3730ada0614118809909f91e166738cbf03aa326a3b4c59317e91d8e0ef8c868ec301dc5358b851fe22dca3aac1cd17111d4602f90068db314ec29c8a8085530aa436c46598f36200432c474f805a2db23a5c48915d112fe3a584bf13611d2e05f80c1132d1d1e29691308e5715c4254867119e11c66134827113bd1c2e1b1836514d1085e2a882168de309a499b46ed89122aba321c201056918f632a91cc897f02f453944858912121457d44ada1d60cbc3888cc6831f063c373434f8aba156c48d432d83e63cda15cc2b90ad612e42a78533016e41ec81e919509590b164b5848112c90ae63a587190ad615c43a780b70952146c196863d0aaa435415c86b70d5e1acc27d81b10cae085c376875125450ae62aa80a1045e0f7c32180df0ad6142c25f82b922c6435c8438f7f19e22fb4672887d25ca089465242b98ad61554050822f07be142c25f82b9232a1bf41a7882504360ccc162434f8ad61bf41a7834d25361cac10e42b98c864354378870b1e62478415c92a28e17183c2fd828712563a5c899929a8c7b15c4383891f0e161c3473f813512a10cb605b856b0e8e0cb438385550c791d4671d92008e9f1d2c78e47498d5e1d2414d9201054918f631e86be8e9704c438c856b0e9602dc4b0870b0aaa141c27e903d0dfa0d84946891e8e1725842b88707123e39fc94683670e151d2e2b885071e4a107438347498b26165c2ca829b1d15) (ReplayFast.packedGroup 6 0x4af498e42df9dbe08da16dc7dd1ba639f407942cf8aba0ace29c857684b312e42a78229a07a23da0a0d07b137100be0a0802f14fd060e2aa82ce805f060c29d8535028208a40174233845215545894183805e05040c182330b7215c4254873501be26dc7d389188467060c0a0836d0b721d042fc80c712bd060e0a08a7f028200bc0c185350a7608a61678b12830700bc0a08233030609642b6837307062c4c70a822884b305040178259137d060e58281831379098e2878b088307156c2bb87df1046431c0c18aaa84670db40b8823307662c1c2b590a305be098a119c36d076643b4959928d0fbe2b0c09888230d6e08ca131c9b716062b0c29b92b2846716ac8638aa6828305042dc814109022a1c1598141005e120429c83ab164608cc4e2850f21d6060c25642339fda43b495981310fbe2b2c41186b7218e1b62114d27f0df1050615982290282137c54b41418452050402b8a24845300bc1598141098208cc13185390bf2438405d80c1209608a2119c4c100ae297429c857b0fba1f7c3f0875b0ed6208c28487150a5a0dcc2b684cd243a02ec0c290eb0262220452980f320fa1a041b4831306760ce436886c71876374411982db0c5e18a42f186310c1114b629c85f913251306260897509bf48b485644c180ae24c21e8c975215a24c2114d0c3138d05060a082b3005e08a41e8827d0af61f7c411847993aa42b44c943d186e615b482588ab1e7508a601782290306137a114c141056627542bd87df104642b40bcc0ab132505060bc81410a7219420a0c02f02f21e8432a85390aba15e43ee87b10d0e2a1c217847907a208a40a48141046d08a673f86b70f4216ac300850f0a5a13040b7866d046d05e6159802f02f209f42ae85390af21f746e98e7b0cf6293a0bcc53906da1d0434382b3005e05e42d18cad0452155a2d1c1790a7215742bc81710cfa16fa0bcc53906da1d040bc87a1017632b408682251296326a0bcc5390aba15e43ee8dd31cf60db40bc81310cf61adc2d5856b0fbe1f042d1467b8fbe208c8568b228b47143c206850b015612bc51685a3149516fe2df867a8db316ac55746ad964642b452745578176155c6564687805e15c42b586ad06ea15ac3d086fd0a3641ec34346ad8a36153c25246878a3613ec2a78edf11ee498404a86238c4610e233dc7dd1ba6261473d8a0c8ce317ec8f74557844a155a113ccad19d6089c64d466996ba30840ab8c3e8c47188c1a94651a56629b2159c02f04b315ac38083750df21abc73385f705be096479885950c421b8434e8353056642ea323c3250ca116a60e485a882ab174c0aa45bb8a724c821c7c79301ca0e3a248c4810cf5121624284908b731b8c33842e58b760b921ebc35107ad16c61b78ec6863b015c2d842f180ba0bc2162c3052591081e1ab8206830f0d9c456415f862648aa026c36506ce267a017c04d075a057c0c3802f063a0b1453d89b7160e0d942ae85738a7616e2162c15f030e00bc18e804d0ab6191c1b382c50db216e454042c5891239ec6e9877d0f4615cc1ac87a50589191e4cc9287137e0d942dc45df864a0d9c29d85de82bf061c5828187063a191c1b38a7f1cf6031c6d98dd304ca1df40af91811555191e0c3802f1379177e1ac8850830f14e40268481091e00bc18e818700ae0d3c48d8647125e0d9c33444dba5662b2a0c3c02f030d0ede1ab858c830f01342408a87009a0c741b2853909022714192855d10a20d5c0558a4e805f10741db84db009a0c740c38a7b160e257c1b2853b04d200bc3438aa6830f015c244855b1dc648240c3858c89b70edc582841d076e0c742b8855b030e060c26d8a330a1e2c2c2c64187866e0d941b18a8114ce14a40c38a7c8b730d642c643b7883a0134240848f063a0edc02b893b12d6004c49744ad81e62c8c55785b9162d0ede20e85710e0e12b21dad2b301e50ece0638db2863b013415ccae109022ba2132c5390a6e2c22116c22d0e1d001e1db83b5000d059e1ad831f0d0a048c20d86c30d8e0ab40b3831d00660ed41d985df0fed0136356804d0aba099415c86d90af21f746e9915b06ce1efc2b888a914dd0ae635682650ec60ae429d85a104d2098477187a58156292215cc6ad009a0d9c2ae85790fd21e1c93b80c704ca1eac3df8a0e84cb1e9413286ad009a0d9c3d68357057228723e2c1350a6e3f1a132c6ad0f4a16841328a048f8715748718e7c8f4b1d8c356804d0aba14e42bc87dd1ba6456c2b58a6d232a1adc1bd83670aba14e42bc87e90f0e46043ee8dd302f204c45318645203217ec3318f310c424a7a3b1c6ad009a157429c85790fd21e1c3d587a313b20ae605582b8809b01344de804d0ec6267a009c36500251d8e356804d0ec61e762ad89c48ec714e42bc870b8fd21e1c3d58984843b068410e46ad94ee01343568adb135e438c73d46ad809a14e435685790fba374c4d98e7b15d11ab62ad855d1361155e0868ceb183e326a026c04d083a1ab42ab8a810db229ec2ad85790fbe1fa441187871ca2299c0c392948aaf013420e86ad06ca1efc589404d8aae1ab420e804d0ec6287c544916b215a24ec41681830f0e43ac38587c48ec714e42ad93210fba1fa43d887870ec61e743f287c28f3b289c3ce8a6e809b155c356841d06ca01343df87a514a1013629c855b009a4c841ac83571466))) (q (q (ReplayFast.packedGroup 6 0x5646c942f38e020dd407284a918ee458c86b814f0b9e193430e861906a60bcc37b4351805e19aa187c1330a72039401781c1091e15642ba87df104611e429c848f0ab215d43ef88230fba374c8e186ac854701dc9054133805e15c485f80e5091e00bc2b884a919e214543c7823302661cc485886128267123c09942338a9e1bbc252413381ca1cda095c291025a0f3a08fd0350251040e09c8137122900661d98103005e08cc00c811f083a04ca093c11d0256049c0b0813107c904ce29c85590aee1f7c411830f09020d4208fca3d083a2b9c1d08af28033040c11982a3057226cc551853905260d1c2ac85770fba374c366813702d21f8438a85090fbe1ea445d813315d2131421780c501860c7c3f591c702ca12bc25b811d023e110c00c86770f2a1b1c96f87d886a30d4457b42a3805e040c5788233805e15c42ed8375005e15c4119897107a2155438090d72172173c0d284a90b7244343268c870b4a187430c83530dee498c35d8c771c9a3bac09b8c351b260a8c48943d18a7215642bb87df10460f42119c4910466133485b83030a7215642bb87e10a121f7c41184790d5a05a414991c7085e12041a3811d0fd605bc258854f1652137c52944cd892214e42ac85770fbe208c23c86ad03f2120454b87e5144912461ba870121ae435483a90bb05ea3cc45fd86f706a63bac8354233805e164424887df104608cc5964403895e110a081c103076700bc0b3c571217d04a650b91828207040c29c802f025214b42ac85770fc21424055894d128604e49598167122e2564101c3810ade091a094c103025202ac10183b30ade13321d9c5390f09080e13b8331263504a60818539005e15c429685590aee1f746e980ab0252166c380814f122216e425481f9076631da094c52d015614e42b885db0ab215dc3ef88230a69040e08187770252168a0fac02f1e1104a6081829106f60ca42018cd302520d4c0fa8203123e14e40fc893e8807040c017840312e1040e29c802f0aae168c1bd80ab04e625c405d85590aee1f743ef8dd310461b34081856f0b3613362668708820709dc0f9872b0e02040c33082568407080c78e45578aae168e055895a8aaf00bc29680ab0a7215642bb87df1046155c2cd87528aaf00bc29685590aee1f7c41190890a6b1cac0fc87548a5b02ac4b844438a9e110c27444c18ed62f5a256c3650b1912462dd8b1c88f73a1c28a441b9c5e04ba1dbc31f249a471a16dc13905b50ece09c8914875b28948568a96875342b452b4263a1ea098a187caeb215a28ea131cee521a908ce85690c7145d07e61b6829281e3156c38f402f861e03c41318057005e16e42d0857b0fd21e1c0fc922506ae291a0fcc94f04de28d2017c26300ae00bc119855523724a940fc8095059e491425c88f6874b0d5c1aa8a2a84c700bc1d4826287170d8c1b389a884c70c3c07880ab148e0d5c1c583ad137a15741b3858d0a6e098a1c5c3570f5a0d9c4de423384661c5a1b4c07704da0e92187c23301e22b8216fc3630ae50b6e03b830f02c908ce01782db01e20ea402b856d148e2c142ad84cd0466182c58442db81e226f407882db00ae15741198a470ad614ec1af852925662c2456384b90a9e1e8481e853285b700bc07880ab137a15741198a470a760d7c959852901e60b7c5844167860e18d2078c0f105b616e2078c0f1083a059a078c2db00ae059c017821f09d63c1c05d838b0c9e15c42548ce91c4218b43198b2301e201e41b4438b80ae15b41be8185126215ec2838a4f0fba395c2ad87b10c790da6217855b0af61f743d8847b239a03c42f28659221d0b6e0b3856d0b0a00ba0a4c55506fe15ac35b87a11fae197c12486bf0c8a052411b422994ea49120b3c16704520b6c1b4838a8757264c31989d48717123c02b89930bba26ca1b4c2db0452059c02b848f1326137c0c189d485b708a40b3891e8453059c02b8229071614e42ae848f0af21fa43c387dd0f620b6c3d0865506d2293c00f8ae8871708a40b380570a72157424785790fba1ec416d87a1214619541b48a4f0fca2c8a1b4c0bf092108a60b385b90a72059c02b83690aba24c4114895a86d3157429c857900ae1f7c41182db21460f4219dc9950f122622167c3771d8d08a61b383b682f312044e2416782f2059c19d417984521fa43c3816702f20c941c682b384d6261212cc573132908a60b382591365033606680d10049059e29c855d0aee059c2ae82da82cf0b3c01781670fba374c6e7813106ee08a414883530d6e1e8412486448453059c2ae836701561fa43c391810a720edc518416782ce09642ae82b3005e15541bb822905223afc1a981f908721adc3d0824909fa1912114c22901560394099c7e10e2a14243ef87c10ece2bb45208133154508a62aa84b904521e821a8c7e51481059e12c871682670c7c09181670266058219dc79d05650c461998311198d09d619a8cc701930c9c06442598306096405589c513260e844ea425984b214e41da425984b21574017827b06e20e64181838301ca4174055869b05be060c29c864f0ca615dc3ef87e10f821c5455c8b290d0a106c6478cb50d8e09d467e42df84f60dc416f81b7029203441288351226d096601782590aba0b6c876425984f61b3c82e87a101560964329833b21da1f7c41190ad14610cee367864f0716) (ReplayFast.packedGroup 6 0x46cc17942e385c639ea116c22d1a650d461bd8e43203219c437e43458a8e1c142c4433b8122038a187c4b1099d0b7e37d86f91eda17dc85a82df0d7506c627d81b085bf13ec87b42b38e020aca16cc41d08790b3e93691fe84e705bc0928236828315040a042658a8228da0fcc1bb0df907d62a3856708461bfc86090d70b9e193430c861b004614cc27d8a1682b30cd41678332828b3ee42b38e690a92111c3b68e5b21b105061308365146d047e1d9801281e3047c0fe401382b200bc0a0866b01e2004c0fa82730ade03cc555828d068a04e42aa855912aa19fc355857b0fba1f843d9871509ea057c2578677028a14ca0fac66b0b361c040a781f482b3004c0a08159005e19ac078855903f2099454d82df1559099619d828d068905660ac802f028219ac078801304ca0c3c989833a8283050420e82d8868b0d8c1d384c10ef90b660a0849104e7004c078802f0e220b6413983451536268c1a3c33d0a3e4aca1a2c3450716122c8c089a90efa0a342604345935e4c4c55d42d9958a26ec5548adf026a15741aa818683eb09cc626414181e200bc0a08f1d233e07d2094c1fd17e604a20facf070ade0e04078802f03ea153c151cdeb0c3e04a421c4273827204dc4d442659536268c2f58aac828303c4017814f00260e842ac830f026e07d42a780ab02de193c08e8c490b4e4b0c07940f1876603c2099cf1d0257123426540f181e2107409580f1002600bc2b881410a4607e413987070fc21fa47408f250e2a1e1c35086b10266087c10085b909520fac2d98db50a2a146426283c507da36ac1dc878b01c20d442d08d930d8a46c41768d50826709945568133150109962ac84410ae60d9453041f995421104571414181e208440fa412b82b203c615181f9002600bc078812b137a2c340a0877704ca14dc9388a4505730d5c8f34265826e15740b48577052624f43ee834706ce1ecc56e84b117fe1fac2398ada82830d146e987dd04ca4762078c2a303f2004c07882b9135e26fc1ac852902810ae600981f901e200bc15182b920f62c2c149833706ce2b8c2948adc85732c3c2ef8ade854707e419490bb002626f400981f906520a8c13987dd1ba6455419b85591fae0f5c5898529161109ce13991d88547004c0178b0c83f3004c4de802f002607e41518b0d0572435408e82d90af60d4476d867f12a90d4618f832515410ae6017801305462c3409b855905b202ac2bd82b906a20e940c34351864a0ae21a2c67514e2455216cc02f002607e41518b0d0fba374c33a8aa10fc214241db42a383f2004c2b884910b7212a44de83510af61f746e98701026e455463b836d06a21b3405d81370aaa42e438086e50b9e004c078802f05460b649528f5902990a8e53d838f127107e6009802f03f22c341c8802f00262c341a281f9874207e4139c53b162507e68ec87e10a121f7c41187dd1ba60c3c09b829303f21b3419b80bb075a09cc4b282a3140d09ce36b84410b4e09cc53043ad96261b5c22080ab0b4d0e8658789bb0b5a2aa21c8c53b250e4a142458aac871f12241c8430f861e268a1c2c2ef1e390d168ec87dd1ba626f433a8ae0867f0c94737433d86d61aac55e433b88822b22187c441137d0bce18b835507090b8e6ea84e685b309cc196844b113619ba159c37522f2124212cca892386250212bc711065e3102119c139026e269a108c48d035a134a0fbc26912e9006615989928027004c20e801882f30e3c88b4019803214e401781f70ab215dc3f487870fba374c33a8179064a0e341598dd30cea264a0bcc02f0032004c0fb85390ab215dc3ee87e90f0e1dac0bc82e301e505e600c85390ab215dc3ee8dd30cea05e42d0825d0ae20dec10881f3065a02ac3bb829709524914678823304ad084629c85590aee1f746e98675133e15642bb87dd1ba619d438541f78a7216440fb83250aee1fa43c38a5706ae43fc4e741f7870602ac2914013803214e401781f7042209642b780130ab215dc3ef87e910461e1c85687a3064a0e34137882312ea15bc2c283ac80270d5c29c81c10b0a004c58f8a910ab612b2009c01307422a0a12cc53904b215642bb87dd0fbe374c411867508f109661ab85390b2216341b389c107422742108c1f700320e0c29c802f0ae208442b782590ab215dc3ef82d90e0e289474085850b7212a45a08b3f0a2a293c2a7842f0e4640f46ee42d98a7215642bb83650fbe0c942b9858d05b2294419f833d20f610bc52a872284b3070452c8a4d06b2156c99386050b19084629c82110ab215dc3ee87df1ba61ea44118675067609644ca898d066e0d141a3852921e610bc240898f0cee1c8c0968402842329644c885910bbd07de00c8383005e15c418787071d023c942fb80ab0b7212a428a82f301620e0c2b887071d023c942fb907b0422198c0fb83251dd6364a108c56f070207cc196865f214e0a5c108430f861e006429c85590aee1f746e98675070615c40bc80ab0e190c3e01780ab03810b8e1b1845d244904ce1b291808033006420e813280330b8c00c8571091e039438642f3942e1aec85a867306590b8e09981598ade00bc2b885d882670064072813306a226cc29c848f0ab215d43ee8dd323862ba2099c48f005e15c4099830f0e020dd407284a905e6458c86b85cf0c9a187430c83530dee393450b8c3505c6)) (q (ReplayFast.packedGroup 6 0x141c6728c4d1d9217b43cc879f1c1e1d5c80f83bb036a324c01882d1230a490c61840f1853a003c063837f1e123d242b58e7f0cc21be41ce8f0909d6035c281850719ca31340f583ed19720ccc663822517da49b48dd9229194a0d0c20740c78ae2031c14487010a2a0a2406b829d001e03c40bd80fd04ba035c03b80f681e31e841208198818f035c2b88553016605bc0f781cd0e0e417406380f102ee05ec33c40f181e203f637583b503f903c613680f314a6264c71a87c4818f0a74007837f07320aec7ab905d01ae15c428a8c7f02f6146c1ef8cab018e48a472480fc818f41742b8851502f60a74007837f07320aec63f8f570606047406b8bd901e20d3c37581fd0aee1f8428481e31c4a092406f8cb302e611dc06341e3992a072492a40f181ee01cc0f180f11685073614e800f0ae2070610b851481ef03dc0d18489039a0ed20bbc55910aa07042bb87dd1ba6088c4c2813702ed031e063896a83fb07f4490417b81ae21540e0857b0fba374c4c2855d044605dc12c817b06d603ca12cc0bf02e6031c50741778aba3f1c4f680bf02ed089611281e503ce2dc42148cf8844b07044928cf101ce3b82111c9231cfa2432110c61511460f4c30a420583ca07a466041eb8ae212ac2428cf083af00e44bd41d5987a1d2492d8d78838322e44954167995a0774673414b840212ec0a540d7823e0a740078f0701ae07ba0a5c6e9052a0802085c56f2439037e6268c41072e30fa007c00f09d6059a007c00f023e037c05681c081bf02b433c810a801f075c0f5800e818f14ec94681310a42136a007c14b000a004c102800f0a760db40ea8741005f143c242400f805e15ac00782050ae2037c063850f090a484a102c221005e15ac0078204844314ec1b681d51b6508161b6855d018e05ec6e987dd1a3a2ca20fec90f123a0d3c30541d78296004c0eb81eb815a00ba0ebc0571326060c83d89d5138a0d7c2ad85291395031e06380bd12d507561f480c712d1052e099814a839b14ec29b8b1882970014009814a8347376c48f414b8a46015c0bc907b034615740e6853712da2bb40a58a52839b1574347833f12b5068e2b8852300ae05e44ce82851366264c1928d0d194e189c685413b82760cf2078d011195d00165318013000a04cc08f804b016e267c2ae857101e204b40d1834b026e073453682c70cee075429d8941071e2a220eac55d0aee0a4c3ef833710461b5454b41cd826e0d1a0d1c0f1133e068c2878a6d090a1f0a078c99f0aba15c407892b30aee29b43ee8dd303460d2c8aa8337039a14a454541cd8ae209641a541a38b622fcc3d040f18a7614dc546404ba66a2722002c133050e15c4009804b063a015c0ff80f10e0e37d465c8f09098a047c21d83c119ae0af46499279026e31340a78291041e00141a98ca506c20b9c1498cc7039a2152078c0f1098e047a078c57100ae1452025c013009615c4142817909d614544ce8695152a32d42b8801302f226743678285197213ac28a84c50a32047c1f6843b07822e0c31d8ca90b820ee43c587911d32202c344858f0cca1a8c0b580030bfa17c435a86e90bfe32ac657814f1966325402d83d90d8230fc23592a70465012e291828502f2012c65681a3127d012e01785710876037c2558bd907da109c206842508322d746558caf1952012c2f0874e802703c4567801281e342ac07880af023d033e09e80ce81e3075420e8f0701960e042b788ab01e107561c0856f11563c74017813f013d074e298854b0bae13a20dfc553082e05ba0bac30d02e904ce056811e81e304cc102856f070222ac78e906f13c23c1c83d918f01e22c520d2c26114b9033e067809e828f0e048c587a10d6e051c38941a389122a1a0bac6ab1cd5042e2b8847a820b02dc08f40ff82d204d41108175044a088c3af40f185c203c41a9401d86ce23ea00bc6830d86204c40a87b3104628fa005c0ad142a041413a827d002e416c00581490c9e2a1413d92b90bea47bc82d8149150a193c92c8d2516f6056c62b40178016052413a827d150a193c13d8a15002e06940d18593001206fc0eb801d03aa07ac5c3401d9aa6074c5df4017802e00740ef81e1177d00765d081e31b29005e6928d2f03d62dea005c14904ea09f4542864f24b2002c82d8c8a8017052413a827d04f60e5c92c8a15150a193c0058fe501fe042c1748e7f0661002e1ba8017071600740d281a30b261654005866303fa3bac37b438b9f163e5c37b86211d95005e91c801721a606940d185970b2a002c00692668713019471e914884eb0524383827483af36545d081d71a810ad6036814c854b002c89440fb81f63c1a0a4c0ab02920acc57a42a18542134431d86410d1608041534149829202b458842a1a2da134428086910cc20a9a10bc2170c76190432182a50d1a115a10bc5510dce45b410b86930cc20ad20fdc551054207ec0dd42f3864a3b6a0cbc35304920c020a4c149083a274a0a4c14906ce296c56983570ba22c820a4c19706ce10ec52d8b21156e0d5c192838923ce1df45958dd3029239ec5494197832e0d5418b836707121df46e980f323da2c820cbc2f3062e0e2c3d086b706aa0a741c18a5b16420e442b1818702620e9419a819714290e96120859887433d9418043918aaa42bc0d2438b89162caa179ca9305e6098452d42f386ce) (ReplayFast.packedGroup 6 0x2da40ae8c28814f050c0d6823d0a29027611e809d0422145204ecf070156034c053809d09ae04a416cc3731c3e0dcc2958e2f02dd0b56119848304510af6192802e841700c473d823283f70ff415e40f186ee1ae4078410584162694082800b157207ae1c082828017002c55a81050416269411e8aa303d62ac40ba8387153d07ae10589a5020a0e040f5400b820a07ec10589a521d6131400586cf020a08f43298711065e1a046cd400b8416269408287031546002c55890eb1a0a2a7a005c50d02090016002800a829300140a442d1800a397a166c00510750b1e0028314857b001489342b7800a4962159c0051509054e0028152854f00147d542a1800a384a14cc0051c210a5600284948527001447f4279800a126a13ac0050931098e0028b2a84b300142494233800a2c82114c005162108760028b268417001455b85490ace082c37f90d7043a2ad489584550451088e185813506ce09a405e82dc843b001455b81451546082c2118a9f061611d4531836722aa1cf439d8dd30eba1dbc3be84e7146202ac4a48269017a0b345eb420b800a2adc0a28aa315720d9c1928df31562001455b8ab906b2479c2868ab483f71434558406d80da017c21541f78856144c81f41e396e2055c61640218a32159c010858883a7001450a40f580d23f3a00fc0f5003d02d600280b483830e5407580ed1691068e0d18a110d0627920d1c6810d0a27a20cccf790659065e0fb8940832b065403540ef800a03ba0cac0050879047e08f924a8307150488f4179800a296a0afc005165d04ce00289d2823f35dc0fe4105800a2ada07ec00505b103d63be8dd3240d02d6077897281470014569406b800a25ca021c26906ca46948ba4031800a2a4a017c00515e9004e035932e801f0d543784005806200bc0218005001e4c9c4d2400f805e2abc2ad800f0026177c55c4043801e00bc4a48043146209bc07e85a080870c742ac802f1292004c55c853b001e03f40218578802704cc00940438fd21e1c13c89e68027004c007802f016e2524518826f0dda1682009c00f005e2aac4a48539083a26949638aae801f00bc0218aa2800b00bc0078013134a02d4051800f005e0014518832505c62aba05ac0ab005e004c01889a50aba047c051802f000a010c05b8179016a02f41928ea8816b00bc05a40a3805e010c0078aa280970454097402f805e1074025402f823e02b4025810506aa010c18f811f016e4354051811d02be06545c1802f03461eb42d080f50af60d841a0836304ba03cc3ef87e1036e07ec3b3850924ae058433b813105320c0410091ea805f0d54021848b06ce148c01787ac82bf010c86a811d023e02dc0af81a312ee16820afc355063e15741b3821d0f5a1634399853701d225b2082c043020a26ca093c2330a450416025804321aa047408f8551063e04140938523097223dc22a8c04824f15748e381370e5a14246e987b30fc21b348ec857b0a3e1d2c279846d12ad0416025804321aa04742ae92c3023e02dc2a8831f053a49141318113020a148c2b58a75086a049c079837f0d6e065c3d0412782f20a142e48ca706f60cba082c223026e25640f18ae48097012c02185710baa1a848fb804b0a76431c41587af0aee156c2d689c48097012c18f829d00861c8207ac7ad0b420d9c4c3404b823e010c056852304462ca4591811f01ea02b40258571008647dc291856f063e049c082857a824f1a842ac811f0aa615c43ee87e10f66142438a81270d8619dc0e98533095e12f427a813101660f92025c04b16462a5c1aa83650f5a0416244897481eb012c4ea848b1659012e57b8043826604141058031008603d4380818322c603f433586770332047c025857b0fba1f846e987150382057c4d041c1a206470c54e41998062010c4a440f5808602d40e08031134a28c487687e30e52279c0cc807701ea2aba021c0430417047c783855308be3c72021c29d023e082c0828259052609d4244804316450a4e02189d484eb010c52e8b23017e0da450c4259852a25d2025c7010306012c2b8827484171c040258259066242ea025c20b0566082c025811e841704cc1ba820b052600140078ab90a76252434789a485270a4c14a8043a18e20ac3d790ed0086271214ac5ad123d0a4e54b89d512ea0db48728b2281eb122405f80f484930c14124427d80be053213ac2a10a2909661ba85511cc20a84320863b21721a741538e4504764312124c3551445091e1b99052844b164c7be42238ab2347429b86851f0e379a10ec55d06ce0c64937421786ee3ea20fec53f061d07ae2b48246801f0a7400741e38ab20e3a0e6c309051a492416a41c180622ae20cfc11d1f610666136894882f71a1459441778c662bda0b9c37b0601052e2fe8f7c81fb1bb44a440d7833e294a05ac0311291015e40b926a806300c414e800f0eee15c407e80b50e0e00c408f80d7015e0c7402b814f189a04dc18840b580620a74007837f23f2047c0f9857104ee41cc05780b5110a015c37486610a2a3b540a5863f043903f6018829d001e047c2b884c7038103de1bb81b70c8903c60dc86448063047c0568030818f198435980a880a704e409b89ac806341ec21d80d7053a003c10f837f018e03c478481eb1e9215ac1f6912d0476090432f86f917da329415b80530b660f0c66b84eb0a06)))) (q (q (ReplayFast.packedGroup 6 0xc2c56a8333000b05d4082819302660014017800b00d608cc9038dd30efa415a0d2d207046506562a08016824b04940354193800a05d4082802f032605841d782110439064e20e8194830315bc0c0858500d5060600980fc82f72cec116417582a601ac005c149001502e618f8104800b02e40358149000902e607787010009002e0af8005005e0d6438382bd198e002c09988a71cfe098a005c3851e4900160af800500160e6c021c15300d6001e00980ad0266010c003400582be004c09981d3000a05ec0ba4005800a004c0998383017202b415085410f1220846e9820a800b0a741b780ef00d600141ce417d80d61a0c1ae81cd046505ee0358153020a048c2db821c82eb01ac0a98105063610440a981050d060d74396872f1ba61d9c41182ab02fa1e24145851d065a47ec01840dd8e0641d205cc27b20d202e2068c68302f502e613d80d1073e034406e907304f64c1c17681d301723f947b1822081a3037435b816102924c1c13d86e9216e0bb4309825501a202b40d682b3020a098c81d821c81bb3ee40a4817502bd02e60ea905b01ba2dd40e280b882fb002c15b82ac82eb3ee485b86cf06064c1c08280ab015a1a0c1ae82b702f20acc00b8e8f0a8220a41548759069208220b6c01713b218cc50c4147a5ee32246288c8082870ddc1d0413f8b0613f2095cd7f1b0e0fcc5ce40dd81ba34f206bcc7b1782055c61c40d583760be2042c3f70109033e20a8fbe818b083406240cb864a0c9c4fd40c786f606ec3228598818b0ccc7eb833481870dec0fc405780ae1b7c5d9885c815331245b481571851021e04e8b2480af1b7c02b83fd07de2ed202bcbad07ee3682029c09d15fd008e77c8faf0045001e131856b000e0ca435b930706a1001e0a4837503a60c9c2b5907b043a058434080170a821b24149816901e60dac09a8053072e021c05580c7056605e432786d106be015c4108829105a1a8435486a51ba602a432a8233085e158c3b9817d095e12d405d80c50186001c3928c96800f0dac0b4817104a207b43bc861705ae001c62e8d571a923c0476c408783a60524018867d035e02ac15981790c9e097c69d405383a60dd40a490b719a600c433e82b30c9e1e5a021d07b010d005e1148017028a2b8200bc22900a601ac0658b0d002e29fc1b2832508e226f433a80430e760ce41ab83590ede2f5c5238b1303262b1a00bc22906fe0a0c589835901962c342a4805300d6236419291e7137a0a7c78e8f071f46291c09880bb01aa2c14137822f0abe0e3408280170efe1e0c3c086830d461a9c41187290a121c5436386d30c6e196c2da86090c5618c2065c2290a1a032c5638325161239fc14c83af1be604141b381471379032e584805300d608a46828b13053211d48bf8a7f044626f2029c0e50452014c1928b0d0a1a2c240659047105a1e1c09f845b1379032e11480ab0a92159c58982991a320bd40d886f4813b0394029c06b013a014c0a481331d8a057a029c09d09d60e0c03580cb01e6053c029830b0d56033c06b907b020a0cbc63591af22562754776868318d1035e355830b09d6272c735818113a9033e355830b0cea374c4fc877d06724892065c09d00d60c94055854906f60a0c056816f023a0bcc4c989d5020226f48568019040d0276035809d03d6027409584eb019e2ca410880ca819f0c9404e906d0256050c0558211019e2a2c06b8b088287027427580cb9e0e032c1c085690a9202b4151409d825613ac1c1821d02920af4383907b0422057c08280f3065e1a0c04e412b870604ac0a482bd0e0e057c79286a11cd504ae0a18379025644820a1c4eb01e605d42b4906d098a0e047838f1d1156050c065906f152e0a3c2a480ab04e60694082865301f6048c3428c2e82c305240af409d8d56367434c8d9a80d7027448f8f071e3a118c035409d82c205b44ba81bf12e204dc124895b062e02720dfc06b037e05144ad41bf80d605b44ba8161075e08f20c3c135013b1a0c04e416d82c205b44ad831706ce0d54035818712da048c23a842304ee24fc4a9880f02520a3429280fe830f061c4b8850d00d5061e0b6895b02c201ac33a873b0ede27cc211895282db05b40354161849a19dc082806b028a256c1928277013a25d437f828308ea435c211834d127e254c0df873b1ba614243be816109ce0474498821b06660b0a04ec35908b6061c04e877e84ef0c941b3806b026a04dc4a98971084614344ba8df312d90936126824912b5093603590c112ea0d9c0358359064a479c6f9823d12e109260a2806a847b14344b641bf9cfa158c4b441bd88d213ca0c0d0cd0946145a09fc56907023c7409f88ab046d033e1bc8e830ad2033c0c241438a8e1bfc16f4129826a0924162877d0a4a4a0a05ac031028602d4094827702a60b1c0a982b71901050e0a18030816b09ec1cb80b4825309dc094869a828709ec035412984f6054c03541258e0203ba080c3ab1379027628e908c8027004c1b9856d030a04fc4558237013a08f403540a7a0c21b4204ec373002615b40c286cb002608f40df84490566193c07284a905aa33a2009c373013a029c0098f1d233e46da009c10103e602c416c81810cba06f40094101820200f40948125049904a60948101814e02740b781010aa637c2094c03d088a3b9478e40a79e3a029c78340d39986) (q (ReplayFast.packedGroup 6 0x9240029071023a41ec00f82f3049a2bdc12c868103fa14fc7a04259803e2bb2126c1f50009092600280ad01f602ac12481f5020109260029071023a02b417981f502ed091e6dd8183177d08f60be801b1775008e0118004846b1bfc0024007800e14ca119c17b16c905de00f80ab148205dc00b422d845a2d92078c0f101c5087666b8cf902fa33c20f5c1eb043a33340af8cda843b05f40ba8cc8840b36346bf81611b0d07ae66c8ccb02c2339a0d8c6830632206c1c6418983e60ddc3bb841a81db03b40a441818bca11ac0d840eb86ee07cc8ce40bd83d606040f5829f0455010e00281eb045607cc12e8043017a15a40c440bd8666010c10e8ea317b5010e1998233017a00140f5822b01ca0a7c0588eb3248208bc9148ea3084a14446208b5f040a010a05ec235045602f41bf81f304ba0bc491940bd81ca08d47c98f07017a0ccc75180eb182d08d67518333046903ae751833301d603b47518b5e81d703ac1788bda84670ccc03c8ea304662d7a11accbf01da2d7a0c4c37d04fe0622119c0e5011508be4d982711309087610e8ae9017e26ca10ec271141a02fc4c240bd817a09c425f4095812a0872116cce70036332a0b2c16516c22d9c0b08b6283d7039438c81ea845708ac138826d148108ae4ec826f13f508a6253805682cb08a4666816519b508a60bd801b1991087622784388437127400241b183620652109c511000906c675b81b08423161c002420d88d60302105c0e5059906fe75b81be841300241e642079f7e35d408641fb9fd244cc62941f986ae00720fac0ab099207d20f6c567000907ae4fd81d3826201aa0e6cd711a96071469641c39a8e35b40e28d2a80fb0fb403e41c187da18220dfc3ed052906ee1f6827883630fb413a41af87da0ee20d6c3ed077906961f683ba833f0fb41ed419587da0f620c9c3ed07a9063e1f6825880370ffc00d4187890e006a0c1c3fd003505f61fd801a82f70fe400d417987ee006a0bac3f5003505961f9801a82c30fc400d415f87de006a0a9c401003503a6303801a81830fd406040d586f60352042c0e90109052601681fa82830a0405582868277188c29940bd817a1d0c4bc40bd817a02fc4ed407980f2006a09ac545000904ce0e08ca6826309c4098409b8036032419a808b013504c61338a768257017c91d8e9f029903360668254801b003400a8088825319d439d8509064a0592092c61100ad03fe4d9813715e1021e0438aec81fb284c04e89fa81df32f45ed8cbf054e329a06fc5470009030612c82d10f7200048a7409b8256436c5cc83f71af901ee03d801a80af10ac02b801a80a71c0c002401b80362b6400fc1450009006e00d8a7901360e0c002805300363c8431c801e81370014029895d16020a0c37f837b07022b0411189b48133108c0024053800a026437f80531cfe2b041868afb003629e40f580ab136a0b8c52140998156006c5808a791486050404bc0ad002d007e4da809715f5006e002801b03fe03041bf809b0506007c6fd826b09422c0404c80170306041200fcafb0182006c06f801f00d5037e002837f05062c0404d80c106ce006c2508265002d026e00290cd0182006c1ab91e716020c9400280c106ce37cc04d40d1a19a0012060c9b5014711c4002401b8036028c002837f050626d4580832508b61df46e9920715f502d628680048037006c52140a3800a0a7c521409b95fe143457e4099864a0d9c83d8df313f9010e09b813513dd00c65e88c6318ce0a9c632402f8a1a0f22007c37f2149002e0688104800f026c1a94005801600140af8161024900163648007005e05e41ad80050146003c0998135060e0a340188213013100c63648007005e05e41ad80050146003c099800b060e0a3401880b506e2010c04cc00f0266001c0178179104242b400b80ad000a028c0cf817c80870dac0b4877103da4622017c0050146003c099813506d605a40058007060e0a3401783750e02057c364835d00861dc410981ed006202d48c44043800e00bc00280a300161c040af835d0d060c1c146876510420aac3c4819f032900be077801a801f004c005c00b0062003c0359327001e01ac0b08007005e00140518307030e04ca007c007005e0014051836323021df46e980fd034a04ca005c02f001e002c099400f800e0d5400280a306c60c1c146812904d203fc03586c902c1002e005802f001e09a400d400f8016003c00dc0ab00d5003e017800b008608cc1c0821f000a028c003828d053a039407780c10036003c3be877f0eb61d9c04c91830e0e1acc35792610c8e195c10e92010a9a063a04cc21f000a028c1b18007053a19547b68235053607b41a94043800e001405182630d561192005c02f000a028c0038179060e139c3be875b0efe00bc00280a3000e05e4130812902660e042b7835506c60c1c146829d001645bc777400b843e070c32a8e81065e1c1c0a48285167a05ea003c105001600140518313000e00140518131026a04e4099824704c5001e04c82630ad60dd400380df0d42010c37c400782a601ac0b0835f02f2001c8a940df82a601ac0b0906720f6087204cc15300d6058400280a309d61aac0098133029e0dac8aa856113f208ac09d80df0e721cec19c851f1046142470487150dae059427b80990d89002e082815300d6052400280a3005e) (ReplayFast.packedGroup 6 0x746e08d7b1b7237241538c1c805f01440c0400999ba00bc137810708761c747078009083e333c5fc8c8a820f0144014811d003a041c004402f99ba0144014811d003a0024017810780fa32c405480d3039e3c9c64f402f8012084c028811d003a1c6c070810d196202a40698ce91e4e060464f8cfb039e415430f8f29043e0b2c1c481c702fe06246f54009801200bc5b4817919d100260048cdc805f08446804009801218440178211178a006c0e6402f8c22002411e8246801300bc08381f3041200240fa92d518f206642718157186d002610492ad1c62002405a85ca8413041c3088dac805f333c259802f001238ac2c980b5078d07ce0838baf1dee2efa083c107175e07cc282820903e607d627c822908a507ce0cc84e103e62f0a083c15303ea0a6425981070332138c619815725aa31d214cc1530a0a08240838ce8841340ac05441f39df24b720ccce2d07c6164c1044107833207cc22681070a6613e471683e3002a4a2a0fac15303ea369a14bc2210041058604a801d02c235ca126cdb702a62eda0e1c3350c8a0cca083c1d5052d02560e182110c22025408381c319f22dc400d8cd6812b09340e1880d208216540ea8095052f07cc75e4021808a02d401040d780e61cfc0a980d684bb032412e403789ca40cc329924701be435c11090f5087200da14ac12b09ae09f209ec379027a13fa149cd6b1ada05d46b4428f96a62d440be8b5482c335bc0b08d6a851b01ac1f48bd885170fa403541c996c232640e48c82850f036c654843f19610a160dd826b9f822fe20e2c26b03b607145c34187830e01aa141c1351bf1029e00e8288800b029c00240fb81f600120fdc1fb000904ae0958004827f04fc002402f805e001206ec0dd0009088e111800483ef07dc0024281868a001213fc5af000909ee860800484f33ee4002427797aa001213acef5000909ce859800484c31db4002425b9de60012128ce69000908a62b280048443160400241f38afe00120eac5430009071e2b480048347162400241998b0600120c4c549000905de055910c81eb08840ea803921160a440aa40cf803a033c07a810c801f003c002416f97f21e340a240db803a039463f8cad19522d742d48c94816311ac2f281be81432e3c5bf805b0bda06d204dc0050a8a17bc687857d0cc501be00e8f2f04a9012e0208056806f14cc26c804a802300142a4816f006e07cc0088377038d004601b80111e7e167c0cc4037800a02ac06c866d003e00440db871106560184037801501420a7c36e8513013600dc0d140a1800a15240b7800504521434336403780f22d7a008c0050a9205dc05080ab02de00dc0388011003e07cc14f81ff043e1c4419780b103462d7c03c8513084a19b406d81892125068e002814f0a460cbc3888587020631b2058c0050156004400f832f0e2215240bb80b102de161c038850d0a22194c3368261128e366a0bbc0050a9205bc00280ab0022007c1978711034600dc038829f02ee144428985230cda0944769813284a3194c0a78947020631a20bbc011003e0cbc38881a3006e07cc05b84dd02ed068e00281a30c22144c06c866d045307cc1bf81c79c5e19720d1c005003e0044388832b006e15240d1851312fe07e20d1c01f00221c44195803700e207fc10f8189842a194c68881a31a4e2e946cb8d4300561d346094037800a02ac2a4808b0a2600dc0b740d9a0e20012038c47500090046002854902de02c405b8010808b144c0024011800a02ac00f8335053e028400880450ea204447728727056a001428984e30c2208a2022c005003e02ac19a83770a920bf417b829703120bec022825b00e2022c37486f31de501c600280710a263be2022c005003e02ac1228069008a144c2c384e3013501160228004802302840f9837704a60944008861f05fa062437984d8809f013c63f81c718f9013e06c81e5009d071e0e381df16fd09be05791be84db2fc4827887284d72dec0e78d1284cb11ac2368d6317fa302a131cd3503922e32130c0e500f210b20dfc1bf0329065e0cb8269152d08ae115806a819b0074066425f80d2015a09dcfc10349001e003813a84bb0cd40fc42599e220652126c4a1000907d61088db0839b00142c38dca8387128c00241458056076c03e41098386057c0e640a7828a07d4055801d15e2295c59680ad002e193c3198cb104d6284a00ec109064a0974084838d0efe208c12680a7003a02ac59683a9012d08ee237846b17bd0426053801d003e2bc2053c109015a08ec19380a684932d840be8b668477092400f825906661e847eb823b02810966124801f06690926002850d0a2241040028511049232fc65d817d02be33047d98cbc84930014288817683f309240fc818302fa2e7a124cd7f173a006c6c6417796be05dc65f41f99732054c6c04177830632ea08fcc73030631c207dc54904e5029e1928303003a007c0a08ea3019227dc1bb82910d6e487c3d0401d800a07d408f825d01f600740fc8005003e2bdc6f28aed0a2602b400f8af70d060c7c0bb80170a823a6c053411f823e04120fcc32503f1007607d811f003e02ac12e801d14520c940fed2170ce9007607d801f0156097418f8a4106aa007207dc09d003e03ec4d9411f800a07d407d800520f607f44e59071023a027407d801f0156262c08f8af683fb))) (q (q (ReplayFast.packedGroup 6 0x6543cd87bb031d00ee02d8055170208fc5a4403580ee0614018c0ad1d4600d4018804300d500c610d800d004a10ec5c58d5b1aba014401d80311ac500ee10d8d5d004a356c0068b8b0876084c01d841f040235642d985cd235e00b40d2804f1aca1e2c13285e91d3242f201dcb8b00a235744398d5f04ca0b4201acea30436003401281d31716356c6ae80351ac63d9c84a8ea710e500d6028843b006311ac2f28077037d003601880ad011608e40068f93042604ac7e24031818a04d40ce803b015a08840258239098609f40068f93021210847b180c5004a04d421d806b0516020c01a8fdf00da3d9c87b8261018e00c2041c053028101b621d8be300da099c0e88a8711be300a036cc15181a30441068c0e80773d8c10980c5004a012c045801d03d600ec818808900c23a5a006c00d018a0662006c00d003a022c214806d006a3f7c1df80a680db0034062813500da07b40ee406d801a0cd4199829100730ddc6f080a6801b02b4006803b01163f7c91483c304020952006c0c5026a0984056800d004a03147b18213026a10ec01c852f006a0bc480391d11fbe0954036803102861ba412d403186663a8c0188d5f1ab2356c6058d5d08da0302018c5230086040c018403985e23d8c01c8097015a012c04f833306ee0a44066808303ae173c34b86db01e90336062800d1ec600e404f833304aa025c09a806d01ee1ba4379825a813f00e412a8f6317e2174c1004097866a09b201cc0ad00c2401a006c08b001a00e4030809e8073022c0848229004a3d8c0628041022a003409a810700720224066809703f614c428586e90345025e04580dd01d6025a062c0950436022a023c1ed1bc50096012810b018a03a4053841504263e14191402581d21054074810b004a014c1098f85008d042e20980e8818b03a420980e9082a042c057802501d2086c09a82131f0a046c2978d1103aa0774062411b815e08640ea4025804a042e20380e8804b03a40f081c30216164c1ee83e12266407410d84670e8e00fc21b81a9034e009415783e70236051617381450665042e07481e10386084c7be810b1f0a0684107932f02b1042e074821b03c2070c0e6816b04263df420a90090216068634d82bb01b1042e10a80af03420cd4085828b1689073609a81cc83c3086c09a85f3081217340b581cda26615f20e1c1c301d210541098f8510e6007410a8288838703a40b9c21b033103a60f080e880f701ec5b840e981d2070c30881cd1c4605ca0e1c06320c505ce0b98ef925aa0bf475181f9042208c20b9d2d501d20cd415783331c463be40b940e98c22388c0848ef925aa07840f4808b07460ccc0e180e900f62de45c2814114d507a627c92d50452388c00e8bf106660cd48758283024603c677d806901e1078677c827883870ddc0e141cd9dee07320eec397034507360ee8e23039a260a0eec04b2061073603181cc83ab1d8403541cd88163f8a0e5c1cb172231fc0ef81e11725072e0e58b7718fe07a469141cb83962e7c0ee8b8a8397076c84b41ab8ac202fc8e18e650e7a149c84f419d83da068a0ccc13504c106263bb822a800b00143354185803a01aa010c095004105ee8b8804508c105d600e810d00ca03ea0b2c16500050496092817482f336d46db817d1b450496092817902a6336a0baccd90466339a0b6cbb102a636ba0b2c4f1187d058e0fc815b04922d9209ec379027a06120b0c4c308a505161b9814e82332fe4703819c8213012c28b40418212012c02083cd0b2e046482081ed08a5042696a81ea820f072c083810902fa05d4694411f851e047c00d815318dd012e0a2804b00d505160228611008a012c04580791d862d8405a816516ce05f41168211004504965b3817516c50476092824d023a05e45e041259b7e36d40bd8bbc823b05d412640ff9b4605d46d7409786663a8c04b8204809703fc08e80451ffe012a08ac095003a04540b04123812a007408680631ec1047602280ff03aa047426a80410796165457c8532823b0114025c04b023a18440448063012a07aa08ec045012a007405a8207008a0254092404b808a00d43088095008a007405a82070095025e1998ea3012d0456149815f02fa35c2089ca0f13ea26047628a08820f0774084410193ee04dc4be40ff812a0a5a04bc09702be05f46c440979b0205d46be400b8c22001e082831f008a084c01b8073010e09cc00586530842001c04b833106de0074029839c812f02540728d831b22004c21f8d27002e02bc34d40878192021c05180ff0a7a025a07fc105010e048c0808af101fe058c91b92188203041409181011db60012080c09d139d00de0038213012a0074086810701b200f40c88005015602b434d8045014600dc951800b02da040409b8c6103b63162083c0d9003a025408680070426011401e8191000a02ac05680a3006e4a8c0058101026e2d5a069c01d012a043405580ad219e06ac11281f6805700ac9698745028902e6613815d197d02a60e48b59002710fc1424009812a03942098008800f340400980450cda08dc0898115015a0624110805301520cbc1bd8006815302e466140138026041c19a80d28027041c109801d00a6004c05482d3029d041e04a801d082a10a40838273066a03246c78d8b1ac2365415380f91831041e022842901f21054329800b012a) (ReplayFast.packedGroup 6 0x310c0c88c228067408402a8c23028a055c621402996d210fc5b04027804e00a40198037002a02540298333197d00de01b8014806700d400a8221085202040198213003a04f401d83031ebe025400e8c45195a339c0f38325020100ee01a8213007603f404a8035197e10a404a801d02ce339c3d38c871e060234755403b806a00541108095003a0a0482e8007015602b43274039815a1da201bc0531d4500ce01a82130066020414a811101b100ce0138029812a2d92013c039012a01cc01e8027005200cc01b8056806700d41098f27006600fc7fd915107ce0e4c8064033812a01cc00e810d193617b40c680650176014401a80e5215224dc03e803b0e3a1c6c16580e11d32054482a819f032a043c2af8625086607c404787b508fa195411340298052012a013c03d005200e4020804700e6007404a810d009605fc64d8043059600cc013803f126e00ea021c01d073a0cca020c0350082107c01e802900720254023804f06660b2c02e8c6f18b6010c016803a80bb0ccc165833500e6025400e82e700ba018c01d8055126d00ee028803501ca00ea031c0552151017604a8d5080ab0f9c8df404f806a084c0398095188a025400e810d20ea0e22025c0951889011e014803d00823c9c6264043812a007462f81cf18b501060148073012a015c6268037806a01148b88037012a05d201ec029012a31140398095003a043415880b88053025443d8029012a0074656403ba09a3ca2014c0950052076c643803f006a084c04a802903b6321c0398157007900a604a803b004e42a40148073006a084c01ec035012a309c15d80d280473a6407085ed004500ee0ab8039012a309c01a804504260144072807d0e3a38dc7078095007a00ec003812f0c4e45c47748005021e2ccc59a8ccb190e13bc27685c502de062c0d6853d0c4a10c43ba403b806a025414e82bf0576321c172819b0b8a170c6de841f1b5100e604a8cd8806b184401a8095003a00ec08680571f3a094401c403b812a010478e803b0246018c17f8f9d0112003c152403b812a00d40f54039812a00d4020811f02c6042402b801d021a024412e833321d603c201ac0ad1f4900c607d8086802b02546788015085200c407c8cf904162fb2011c023036500c600a841519c9005600d8015006a00c40af83b1012a18440bc4031806a006c00a8611006203fa01ac09519e100562828014804704e40cf401b8046025400d86110439006e00d80230063005411480b504ee1a7a011c08b0037008c018801b0c2233e200dc02316e2006c13f4031880a078c62640238046180c08e803100762ef40be8bb10c06047401c85170a062f247158f1b006900ee00d81531b563be46e386bd229a371201cc0b507c500c60118603023a17f401c801b02a636ac6e380310ccd00e6301811d0bfa2ef45e4817d176200c401ac6bd178d00c62c9859f09c21a5c28b83c701be435c228902c8047008c3088bc08047008c3088dbe804718440c1816d004640ac06b4023830605b408e802303ea0472012c1ed093d008602e825e802b008428b400d849e448a005c1ed092d000e001821b001a084403d4003833200c4001800d002a0c8c018801500160cd41998213015a148c01282eb1f1a05940c481d28067071c09e4031800600340128124800702b401886111e7a00d4005833306f6011c2e3803305da000a018c611042600d4291800b066a0ccc148821b1e7a005401286a103da0dec30786fd01364784018822b1e4e059201ac1730c2100ce10d8025001a015c00a80310066074c09880af237e00d449b4033843604d42be852f004a003402b80150062026c0058335053a0ccc21d803318fe098c08c81ff01260dec37e8f5705de19a2019c5cd018500c60058333001a086c0128015066a10ec018803301ca0ddc1488de100ae46fc49b80db006b07240e280ed015100ce10d8015001a002c19a833306ee0a446f0802500ae46fc10f82cb087608ac63f826317f21e2c070804b014100c6005833306ee003410d802500ae171c023401580160ccc19a829100720502005c00b00660074025400b806600c410d800d004a10ec0058077007600540dc81b7006a3cac8118f43078621e40278c7f03be01d402a403b84360034012843b007617ec0db803500762ff47ed9023083e21e4021804f83b6079464380ed1a41010e63f8b4703be35746ad8d5904d6021201ac057208a072a00ac37710e6013c10b82530b9a17c444c400b806200340058873009e1734306859d002a0a4406a4015809e4544439400b802a00c40068025043610ec01a8f2b0b8e392c95480490086032409980550016074a02acd5b1aba02c46b1404385224a7201ac031001a009410d805703963fa45fb820f014a02bc8b4912303a60a3200ac00d004a011410d803b1ece07b41098e051d4e00540b0805680670c9c01882cb001a009410d843b173a2e6c0198ba3008617942358b8b031e2ba43db82711d3201ac04e819280672e6c5ce8035171600ec5fe8133169211b402a82a7173e107c8118b9916ee00cc2c5403b90e64124027403582820914120821f00762d245c0846d0bda09640da40318062050401a800d048609040f685e6806b00c400e8ea3001a009401a8b9b009701dc035403580623a8c00680350087050410d843b173a2e8c23585e50076)) (q (ReplayFast.packedGroup 6 0x264c2a08325052200141c6877f1046486c33b82c921420dec1f340038002001c05189cb0006003400589d5002e002422c8023052201341968992801b000405189cb000e00344d940038002001c05180031396002c006c00113aa0ebc082400b8002028c4d94003816e000405181ef01b2000c02f80610016029c6d282bb1ec63a5c4c2400b8002028c4e580070013000400440038002001c05189cb000600264ea89b31a0a03ca001c0a3016600247eb80a70052003481a800b0005003600089848013086c10885170036008409f4007800210740388007005e0022003c00113650016000803f0081000600f8015000a000409b8013001e001c006801d02e200ac01e8034801f0034019873b1c121ce409b856302d2003c7628aed096206f43bd4013802a001400680010066374c3be8137003e05c40a78c4d01e637fc0094001802a00940068171004e00f4000800d003a001c01ac21117c1009e0028137189a009c015c2111889009e0068001808a0002012c015000a007c0b8814f026e41ec12b4015802a003400e81710426000401d8be100722d9200ac47f04220052009caed1ca2004a00ac00d003a05c40038bed004e084c920801a800f003473f8275004a00143508655000d004e11a8b28801f05c42758013001e2bda009c32523ce122c0fe82b900260ce40828015213203cc04c80350eee2972009c1370251003600f8ae906ce003422c8b171d8a02d4016400d9646007c038800d000a15840b88ae90056004c543400d80e20032009c32500263aa2006cae9150e08d4006803701e5003e11a8099001d001e0d58006800300040c34041845e001a01fc0bd000d00f60008f4e807701e4003403980020b3a01bc223000d00d600081968067470c003403185b6001a017d27d000d00b6000852280570fa400340299686001a013c0011d65008e8b580068043000472c401d817e001a00ac0e7000d004e1348006801f00040a78127189900261c1827b046a01c404c83250011003611a8e7e8013000486b90d524a622746b3400780d600060518035012a00740728001001a004c0158007001201fc040801519ce33d40078cdb08d6060402d8a0d00b232740148c4724620bac0a3814d022e0ddc0aa40158012001c009800101f201ba004c007005600840068009000200d404a801d01ca04345b28b6b16ce44cc71f8b5916c611ac0c08a0d00b601640ec8b5b169e3c9c5af4007801a008c013802b0026002400e800101460254068837f1fb62d9c66d801500a603f400380cb08da33045f18335049e092c8c28e96805700340048001006a180c007802b002a01fc0298045006100ae04a817b00ad003e006800f00470254067400f802600347c2801d04aa052c0074021802600340048035003a2d7403f80211f0a3f3c07c825480430074655803500122d742148caf012a32b40728021059a2f62010c01d001203e45ae4013806a00842148021002600ac013401381f2008c00e8001002644cc0a3802b04762832015c035082a0082011c095003a00040108023001a32cc6758cf50056334407c8be7054e3ae466f8f85194100ae01a84210041008e04a8f3101a200e2010c009000200d404a801d01ca04345b2802300d201245b1818116d6343c0bd80208027004c0298009002a2dc2009c09501a2004a011c0a3012a007419d810c802700ac00680090002028c04a801d0026044c011810d012205ec071802100d23f6c74e4023866a008c01a402b866a00d401180090002028c04a801d021a2d740489133224647cc5ad40298b3e000c0bb400d842600d2004c001001202542e380d11ee61924057864a8013007404a8073021a028c048800102f6008407180350426015c0678e1d001d001e50689c515d22c8c58e83211d69000601a801d01ca00040068013000e2d74657841519560b3407c8bd8800f00340098001006a001c0048b67004701fc07d4013806a0254013841516c9002600480230b6a007404a8035000e0394210841500523324009843f190a06ec07c87b91c1e06940d78121184a0b0415d8ce10d8203ba014c035000e10542108023042603e42f082a70b6a00d404a801d01ca2f74009843f05d206ec3dc87bd1c1e1fd40d281af038204840f38bcb057603ba011c0950002003401a8ce916d233cc20a8cdd054e03e45f2400d80e6002600e8095006a000408680070426002403380fa80130074191801f01f9000601a80e50852104c20f802700120004011800d19f600bc66e4023804e00d40728cc9005e3342006c0e502910006013803501ca2da45b18b6100522dac0c085bd08d6063c000813a8013007404a8035085204340488413004e107c05180e5001a00ac0048b6916c62d845ad8b5d0b7a06ec14287b90f6e2d6470780e1034a06bc0908b4d056240845a78bef16bd002600e8095006a10a40868091014600340158413004e107c10980e5001200b46648ca9193201440e781bb0f6e03840118f291bda310a016c01d012a043404880a3001a03b482482868013007404a80350852043420f841301ca0022015c0350826009c00e80950852043420f800704260394014802b0013333c6588c9f19ba002401681cf00b630a403e82b10e36008c624402b804e00d400e80e5087e33246548c9900a2073c0158c83007e00cc65d815b02ba) (ReplayFast.packedGroup 2 0x7c0018203000226cc003800320f60004002801713aa000c08280b70032011483281b0800b00044ea8325004615044c98005020a0044341802f009a37ba002c00113aa000c00280f31ca21e0405a8509005a00c44c240058002000c09689d50046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26537 : (runProg 6 (evenMask 217) (s26537,get4 s26537 0) p26537).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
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
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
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
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h12 h16 h56 h60 h64 h70 h76 h78 h80 h84 h94 h103 h108 h120 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s26537 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3821,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1102,(R (R (R Z5378 u56 56) u84 84) u120 120),Z1102,Z1102⟩,⟨Z1837,Z7095,Z1837,Z1837⟩,(R u113 Z2617 113)⟩,⟨⟨Z180,(R (R Z4353 u56 56) u120 120),Z180,Z180⟩,⟨(R (R Z1249 u84 84) u120 120),Z5557,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z2032,(R (R Z7400 u16 16) u80 80),Z2032,Z2032⟩,(R u60 Z2958 60)⟩,⟨⟨Z386,(R (R Z4694 u56 56) u120 120),Z386,Z386⟩,⟨Z1412,(R (R Z5784 u56 56) u120 120),Z1412,Z1412⟩,⟨(R u108 Z2222 108),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u108 Z2222 108),(R u108 Z2222 108)⟩,(R u127 Z3294 127)⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R Z5200 u84 84) u103 103),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z6807,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u108 Z2467 108),Z7691,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1149,Z5425,Z1149,Z1149⟩,⟨(R u108 Z1859 108),(R (R Z7190 u16 16) u80 80),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u113 Z2720 113)⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z4463,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1318,Z5599,Z1318,Z1318⟩,⟨Z2071,(R (R Z7419 u16 16) u80 80),Z2071,Z2071⟩,Z2999⟩,⟨⟨(R u12 Z474 12),Z4782,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u12 Z1430 12),(R (R (R Z5828 u56 56) u103 103) u120 120),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 Z2299 45),Z7512,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3359⟩,⟨⟨Z927,Z5235,Z927,Z927⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6834,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2513 113),Z7735,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3652⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4027,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1181,(R (R Z5460 u56 56) u120 120),Z1181,Z1181⟩,⟨Z1945,(R (R Z7296 u16 16) u80 80),Z1945,Z1945⟩,Z2777⟩,⟨⟨Z310,(R (R Z4540 u56 56) u120 120),Z310,Z310⟩,⟨Z1353,(R (R Z5668 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u109 Z2122 109),(R (R Z7438 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u60 Z3067 60)⟩,⟨⟨Z554,Z4824,Z554,Z554⟩,⟨(R u29 Z1473 29),(R Z6627 u64 64),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2337 45),Z7583,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3467⟩,⟨⟨(R Z986 u84 84),(R Z5286 u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1749,(R Z6873 u64 64),Z1749,Z1749⟩,⟨(R u49 Z2530 49),Z7809,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4228,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1203,Z5512,Z1203,Z1203⟩,⟨(R u70 Z1968 70),Z7340,(R u70 Z1968 70),(R u70 Z1968 70)⟩,(R u127 Z2831 127)⟩,⟨⟨(R Z351 u103 103),Z4615,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1389,(R (R Z5721 u56 56) u120 120),Z1389,Z1389⟩,⟨(R u108 Z2176 108),(R (R Z7458 u16 16) u80 80),(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R (R Z3206 u94 94) u125 125)⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4869,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨Z1553,(R (R Z6783 u16 16) u80 80),Z1553,Z1553⟩,⟨(R u45 Z2395 45),Z7638,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3546⟩,⟨⟨Z1004,(R Z5341 u84 84),Z1004,Z1004⟩,⟨Z1801,(R (R Z7074 u16 16) u80 80),Z1801,Z1801⟩,(R u49 Z2578 49),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3841,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1120 u6 6),(R (R Z5391 u84 84) u103 103),(R Z1120 u6 6),(R Z1120 u6 6)⟩,⟨Z1847,Z7103,Z1847,Z1847⟩,(R Z2651 u56 56)⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4364,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z5564 u103 103),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2039,(R (R Z7405 u16 16) u80 80),Z2039,Z2039⟩,Z2971⟩,⟨⟨(R u70 Z395 70),(R (R Z4715 u56 56) u120 120),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R u60 Z1417 60),(R (R Z5798 u56 56) u120 120),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2235,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2235,Z2235⟩,Z3318⟩,⟨⟨(R Z776 u77 77),Z5209,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6817 u64 64),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R Z2485 u80 80),Z7699,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3877,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1158,Z5432,Z1158,Z1158⟩,⟨(R u108 Z1864 108),(R (R Z7197 u16 16) u80 80),(R u108 Z1864 108),(R u108 Z1864 108)⟩,Z2742⟩,⟨⟨(R u70 Z286 70),Z4494,(R u70 Z286 70),(R u70 Z286 70)⟩,⟨Z1329,Z5619,Z1329,Z1329⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z7424 u16 16) u80 80),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R u60 Z3008 60)⟩,⟨⟨(R u78 Z502 78),(R (R Z4791 u84 84) u103 103),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1440,(R (R Z5848 u56 56) u120 120),Z1440,Z1440⟩,⟨(R u45 Z2312 45),Z7522,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3395⟩,⟨⟨(R Z933 u84 84),Z5249,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6839,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2517 113),Z7745,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3672⟩⟩,⟨⟨⟨Z88,(R (R Z4035 u56 56) u120 120),Z88,Z88⟩,⟨Z1187,Z5479,Z1187,Z1187⟩,⟨(R Z1949 u6 6),(R (R Z7302 u16 16) u80 80),(R Z1949 u6 6),(R Z1949 u6 6)⟩,(R Z2781 u120 120)⟩,⟨⟨Z323,Z4563,Z323,Z323⟩,⟨(R Z1358 u94 94),Z5678,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2156,(R (R Z7444 u16 16) u80 80),Z2156,Z2156⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z558,(R (R Z4834 u56 56) u120 120),Z558,Z558⟩,⟨(R u29 Z1477 29),Z6737,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7592,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3495⟩,⟨⟨Z992,Z5293,Z992,Z992⟩,⟨Z1760,(R Z6883 u64 64),Z1760,Z1760⟩,⟨(R u113 Z2550 113),Z7834,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4240 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1209,(R Z5524 u103 103),Z1209,Z1209⟩,⟨Z1978,Z7350,Z1978,Z1978⟩,Z2916⟩,⟨⟨Z360,(R (R (R Z4636 u56 56) u103 103) u120 120),Z360,Z360⟩,⟨Z1393,(R (R (R Z5728 u56 56) u103 103) u120 120),Z1393,Z1393⟩,⟨Z2187,(R (R Z7463 u16 16) u80 80),Z2187,Z2187⟩,(R u127 Z3242 127)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4879 u56 56) u103 103) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1564 29),(R (R Z6788 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2412 109),Z7643,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3566⟩,⟨⟨Z1008,(R Z5350 u84 84),Z1008,Z1008⟩,⟨Z1815,(R (R Z7079 u16 16) u80 80),Z1815,Z1815⟩,(R u49 Z2589 49),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3856,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1128,(R Z5401 u84 84),Z1128,Z1128⟩,⟨Z1851,Z7110,Z1851,Z1851⟩,(R (R (R Z2679 u84 84) u120 120) u124 124)⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4402,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u93 Z1281 93),Z5575,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2048,(R (R Z7409 u16 16) u80 80),Z2048,Z2048⟩,Z2989⟩,⟨⟨(R u65 Z434 65),Z4770,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 Z1422 60),(R (R Z5807 u56 56) u120 120),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u108 Z2273 108),Z7495,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3327⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5216,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1637,Z6821,Z1637,Z1637⟩,⟨(R u49 Z2505 49),Z7709,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3984,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1167,(R (R Z5439 u56 56) u120 120),Z1167,Z1167⟩,⟨(R u45 Z1880 45),(R Z7247 u64 64),(R u45 Z1880 45),(R u45 Z1880 45)⟩,Z2753⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z4507,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1336,(R (R Z5634 u56 56) u120 120),Z1336,Z1336⟩,⟨(R u45 Z2084 45),(R (R Z7429 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u127 Z3038 127)⟩,⟨⟨Z512,(R (R Z4809 u56 56) u120 120),Z512,Z512⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R Z6111 u16 16) u80 80),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2322 109),(R Z7556 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3434⟩,⟨⟨Z959,(R Z5260 u103 103),Z959,Z959⟩,⟨Z1712,(R Z6847 u64 64),Z1712,Z1712⟩,⟨(R u113 Z2521 113),(R Z7762 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4194,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1195,(R Z5486 u103 103),Z1195,Z1195⟩,⟨Z1956,Z7308,Z1956,Z1956⟩,Z2785⟩,⟨⟨Z332,(R Z4591 u103 103),Z332,Z332⟩,⟨Z1368,(R (R Z5694 u56 56) u120 120),Z1368,Z1368⟩,⟨(R Z2160 u44 44),(R (R Z7449 u16 16) u80 80),(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z562 u76 76),(R Z4841 u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1493 93),Z6769,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2363 109),(R Z7611 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3501⟩,⟨⟨Z996,Z5301,Z996,Z996⟩,⟨Z1765,Z7057,Z1765,Z1765⟩,(R u113 Z2554 113),Z3735⟩⟩,⟨⟨⟨Z139,(R Z4280 u84 84),Z139,Z139⟩,⟨Z1218,Z5533,Z1218,Z1218⟩,⟨Z1989,Z7356,Z1989,Z1989⟩,(R u113 Z2933 113)⟩,⟨⟨(R (R Z375 u6 6) u16 16),(R (R Z4659 u56 56) u120 120),(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨Z1400,(R (R Z5739 u56 56) u120 120),Z1400,Z1400⟩,⟨Z2209,(R (R (R Z7467 u16 16) u64 64) u80 80),Z2209,Z2209⟩,(R u127 Z3246 127)⟩,⟨⟨Z724,(R (R Z4890 u56 56) u120 120),Z724,Z724⟩,⟨(R u93 Z1581 93),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2435,Z7654,Z2435,Z2435⟩,Z3589⟩,⟨⟨(R u29 Z1056 29),(R Z5358 u84 84),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1821,Z7083,Z1821,Z1821⟩,(R u113 Z2603 113),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u70 Z1137 70),(R (R (R Z5413 u56 56) u84 84) u120 120),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u108 Z1855 108),Z7123,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u113 Z2708 113)⟩,⟨⟨(R u65 Z233 65),Z4428,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1293 93),Z5587,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2055 u56 56),(R (R Z7413 u16 16) u80 80),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R Z2994 u124 124)⟩,⟨⟨(R u65 Z447 65),Z4775,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 Z1426 60),(R Z5821 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u124 124),Z7503,(R (R u108 (R Z2293 u76 76) 108) u124 124),(R (R u108 (R Z2293 u76 76) 108) u124 124)⟩,Z3339⟩,⟨⟨Z906,Z5226,Z906,Z906⟩,⟨(R (R Z1653 u80 80) u94 94),Z6829,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u113 Z2509 113),(R Z7722 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4015,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1177,Z5452,Z1177,Z1177⟩,⟨(R Z1920 u103 103),(R Z7282 u64 64),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R Z2757 u56 56)⟩,⟨⟨(R u70 Z296 70),Z4534,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨Z1343,(R (R Z5648 u56 56) u120 120),Z1343,Z1343⟩,⟨(R u109 Z2110 109),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3045⟩,⟨⟨(R u12 Z522 12),Z4817,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1469 29),(R (R Z6343 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2331 45),Z7572,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3462⟩,⟨⟨Z980,Z5278,Z980,Z980⟩,⟨Z1733,Z6857,Z1733,Z1733⟩,⟨(R u49 Z2525 49),Z7788,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4219,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1199,Z5497,Z1199,Z1199⟩,⟨Z1962,Z7317,Z1962,Z1962⟩,(R (R Z2809 u56 56) u63 63)⟩,⟨⟨Z347,(R (R Z4605 u56 56) u120 120),Z347,Z347⟩,⟨Z1380,(R (R Z5713 u56 56) u120 120),Z1380,Z1380⟩,⟨(R u108 Z2166 108),(R (R Z7453 u16 16) u80 80),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3183⟩,⟨⟨(R u12 Z568 12),Z4852,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1504 29),(R (R Z6779 u16 16) u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2383 45),Z7633,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3531⟩,⟨⟨Z1000,(R (R (R Z5323 u56 56) u84 84) u120 120),Z1000,Z1000⟩,⟨Z1788,(R (R Z7070 u16 16) u80 80),Z1788,Z1788⟩,(R u113 Z2558 113),Z3741⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4308 u84 84),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1230,(R (R Z5547 u56 56) u120 120),Z1230,Z1230⟩,⟨Z1998,Z7383,Z1998,Z1998⟩,(R u60 Z2949 60)⟩,⟨⟨(R u70 Z380 70),(R (R Z4679 u56 56) u120 120),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1408,(R (R Z5757 u56 56) u120 120),Z1408,Z1408⟩,⟨(R u108 Z2217 108),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R Z747 u16 16),(R Z5194 u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1591 93),Z6800,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7677 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3596⟩,⟨⟨(R u93 Z1082 93),(R Z5368 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1828,Z7089,Z1828,Z1828⟩,(R u113 Z2613 113),Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1108,(R Z5380 u84 84),Z1108,Z1108⟩,⟨(R Z1840 u44 44),Z7098,(R Z1840 u44 44),(R Z1840 u44 44)⟩,Z2628⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4355 u56 56) u120 120),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1250 u84 84) u120 120),(R Z5560 u103 103),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z2034,(R (R Z7401 u16 16) u80 80),Z2034,Z2034⟩,(R u60 Z2959 60)⟩,⟨⟨Z389,(R (R Z4695 u56 56) u120 120),Z389,Z389⟩,⟨Z1413,(R Z5789 u103 103),Z1413,Z1413⟩,⟨(R u108 Z2223 108),(R (R Z7484 u16 16) u80 80),(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u127 Z3300 127)⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z5203 u84 84),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1606,Z6810,Z1606,Z1606⟩,⟨(R u108 Z2472 108),Z7694,(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1151,Z5426,Z1151,Z1151⟩,⟨Z1860,(R (R Z7192 u16 16) u80 80),Z1860,Z1860⟩,(R u113 Z2726 113)⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z4464,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1321,(R (R Z5604 u56 56) u120 120),Z1321,Z1321⟩,⟨Z2074,(R (R Z7421 u16 16) u80 80),Z2074,Z2074⟩,(R u60 Z3002 60)⟩,⟨⟨(R u12 Z475 12),(R Z4787 u84 84),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u60 Z1431 60),(R (R (R Z5833 u56 56) u103 103) u120 120),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2302 45),Z7516,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3370⟩,⟨⟨(R Z930 u84 84),Z5238,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6835,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2514 113),(R Z7740 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4028,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1183,(R (R Z5469 u56 56) u120 120),Z1183,Z1183⟩,⟨(R Z1946 u6 6),(R (R Z7297 u16 16) u80 80),(R Z1946 u6 6),(R Z1946 u6 6)⟩,Z2778⟩,⟨⟨Z315,Z4547,Z315,Z315⟩,⟨(R Z1354 u94 94),(R Z5672 u103 103),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2133,(R (R Z7439 u16 16) u80 80),Z2133,Z2133⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨Z555,Z4827,Z555,Z555⟩,⟨(R u29 Z1474 29),(R (R Z6733 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2356 109),Z7585,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3488⟩,⟨⟨Z988,(R Z5287 u103 103),Z988,Z988⟩,⟨Z1750,Z6875,Z1750,Z1750⟩,⟨(R u49 Z2531 49),(R Z7811 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4232,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1204,(R (R Z5517 u56 56) u120 120),Z1204,Z1204⟩,⟨(R u70 Z1969 70),Z7344,(R u70 Z1969 70),(R u70 Z1969 70)⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨(R Z352 u103 103),(R Z4627 u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1390,Z5723,Z1390,Z1390⟩,⟨(R u108 Z2177 108),(R (R Z7459 u16 16) u80 80),(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R (R Z3207 u94 94) u125 125)⟩,⟨⟨(R (R u12 Z589 12) u44 44),(R (R Z4872 u56 56) u120 120),(R (R u12 Z589 12) u44 44),(R (R u12 Z589 12) u44 44)⟩,⟨(R u29 Z1554 29),(R (R Z6784 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2397 45),Z7639,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3547⟩,⟨⟨Z1005,(R Z5342 u84 84),Z1005,Z1005⟩,⟨(R Z1812 u103 103),(R (R Z7076 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u49 Z2579 49),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3847,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1122,(R (R Z5392 u84 84) u103 103),Z1122,Z1122⟩,⟨Z1848,Z7107,Z1848,Z1848⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4390 u103 103),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1254,(R (R Z5568 u56 56) u120 120),Z1254,Z1254⟩,⟨Z2041,(R (R Z7406 u16 16) u80 80),Z2041,Z2041⟩,Z2978⟩,⟨⟨Z398,(R (R Z4716 u56 56) u120 120),Z398,Z398⟩,⟨(R u12 Z1419 12),Z5800,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2241,Z7489,Z2241,Z2241⟩,Z3319⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5211,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6818,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2490 49),Z7700,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3878,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1160,Z5434,Z1160,Z1160⟩,⟨Z1867,(R (R Z7200 u16 16) u80 80),Z1867,Z1867⟩,Z2743⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z4496,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1330,(R (R Z5621 u56 56) u120 120),Z1330,Z1330⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z7425 u16 16) u80 80),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R u60 Z3009 60)⟩,⟨⟨(R u78 Z503 78),(R (R (R Z4795 u56 56) u84 84) u120 120),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z5853 u56 56) u120 120),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2313 109),Z7525,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3399⟩,⟨⟨Z934,Z5253,Z934,Z934⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6840,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2518 113),(R Z7747 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4036 u56 56) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1190,(R Z5481 u103 103),Z1190,Z1190⟩,⟨(R Z1950 u6 6),(R (R Z7305 u16 16) u80 80),(R Z1950 u6 6),(R Z1950 u6 6)⟩,(R Z2782 u120 120)⟩,⟨⟨Z328,(R (R Z4573 u56 56) u120 120),Z328,Z328⟩,⟨Z1360,(R (R (R Z5683 u56 56) u103 103) u120 120),Z1360,Z1360⟩,⟨(R Z2157 u44 44),(R (R Z7445 u16 16) u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R Z559 u76 76),Z4836,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1483 29),Z6742,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2360 109),Z7599,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3496⟩,⟨⟨Z993,(R (R Z5294 u56 56) u120 120),Z993,Z993⟩,⟨Z1761,(R (R Z7038 u16 16) u80 80),Z1761,Z1761⟩,⟨(R u113 Z2551 113),(R Z7836 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4247,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1212,Z5527,Z1212,Z1212⟩,⟨Z1983,Z7351,Z1983,Z1983⟩,(R u113 Z2921 113)⟩,⟨⟨Z363,(R Z4643 u103 103),Z363,Z363⟩,⟨Z1394,(R Z5730 u103 103),Z1394,Z1394⟩,⟨Z2189,(R (R Z7464 u16 16) u80 80),Z2189,Z2189⟩,(R u127 Z3243 127)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4881 u103 103),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1565 29),(R (R Z6789 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z7644,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3572⟩,⟨⟨Z1009,(R Z5353 u84 84),Z1009,Z1009⟩,⟨(R Z1817 u103 103),(R (R Z7080 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u49 Z2590 49),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3858,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u70 Z1131 70),(R (R (R Z5404 u56 56) u84 84) u120 120),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u108 Z1852 108),Z7112,(R u108 Z1852 108),(R u108 Z1852 108)⟩,(R (R (R Z2680 u84 84) u120 120) u124 124)⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4404,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u93 Z1286 93),(R (R Z5577 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2051 u56 56),(R (R (R Z7410 u16 16) u64 64) u80 80),(R Z2051 u56 56),(R Z2051 u56 56)⟩,Z2990⟩,⟨⟨(R u65 Z440 65),Z4771,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 (R u12 Z1423 12) 60),(R (R Z5812 u56 56) u120 120),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u108 Z2279 108),Z7496,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3328⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5218 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1639,Z6823,Z1639,Z1639⟩,⟨(R u113 Z2506 113),(R Z7711 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3991,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1169,Z5441,Z1169,Z1169⟩,⟨(R u45 Z1886 45),Z7267,(R u45 Z1886 45),(R u45 Z1886 45)⟩,Z2754⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z4519,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1337,Z5638,Z1337,Z1337⟩,⟨(R u45 Z2089 45),(R (R Z7430 u16 16) u80 80),(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R u127 Z3042 127)⟩,⟨⟨(R u12 Z517 12),Z4811,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R Z6317 u16 16) u80 80),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z7567,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3437⟩,⟨⟨Z960,(R (R Z5264 u56 56) u120 120),Z960,Z960⟩,⟨Z1723,Z6848,Z1723,Z1723⟩,⟨Z2522,Z7770,Z2522,Z2522⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4196,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1196,(R (R Z5490 u56 56) u120 120),Z1196,Z1196⟩,⟨(R u70 Z1957 70),Z7311,(R u70 Z1957 70),(R u70 Z1957 70)⟩,(R Z2786 u120 120)⟩,⟨⟨Z334,Z4595,Z334,Z334⟩,⟨Z1370,(R (R Z5698 u56 56) u120 120),Z1370,Z1370⟩,⟨(R Z2162 u44 44),(R (R Z7450 u16 16) u80 80),(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z563 u76 76),(R (R Z4845 u56 56) u120 120),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),Z6771,(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7618,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3503⟩,⟨⟨Z997,(R (R Z5303 u56 56) u120 120),Z997,Z997⟩,⟨Z1770,(R Z7067 u64 64),Z1770,Z1770⟩,(R u113 Z2555 113),Z3737⟩⟩,⟨⟨⟨Z141,(R Z4296 u84 84),Z141,Z141⟩,⟨(R Z1224 u56 56),(R Z5534 u103 103),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z1990,Z7371,Z1990,Z1990⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R Z377 u6 6) u16 16),(R (R Z4660 u56 56) u120 120),(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨Z1402,Z5741,Z1402,Z1402⟩,⟨(R Z2211 u44 44),(R (R Z7474 u16 16) u80 80),(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u127 Z3254 127)⟩,⟨⟨Z741,(R (R Z4894 u56 56) u120 120),Z741,Z741⟩,⟨(R u93 Z1582 93),Z6793,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z7661,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3591⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z5359 u56 56) u84 84) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1822,Z7084,Z1822,Z1822⟩,(R u113 Z2604 113),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3864,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u70 Z1140 70),Z5419,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1856,(R Z7151 u64 64),Z1856,Z1856⟩,(R u113 Z2713 113)⟩,⟨⟨(R u65 Z239 65),Z4444,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1304,Z5589,Z1304,Z1304⟩,⟨(R Z2056 u56 56),(R (R Z7415 u16 16) u80 80),(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R Z2995 u124 124)⟩,⟨⟨(R Z455 u77 77),(R Z4776 u103 103),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u12 Z1427 12),(R Z5823 u103 103),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u124 124),Z7506,(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R u108 (R Z2294 u76 76) 108) u124 124)⟩,Z3351⟩,⟨⟨Z907,Z5229,Z907,Z907⟩,⟨(R (R Z1655 u80 80) u94 94),Z6830,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u113 Z2510 113),(R Z7731 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4020 u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1178,(R Z5456 u103 103),Z1178,Z1178⟩,⟨Z1924,(R (R Z7293 u16 16) u80 80),Z1924,Z1924⟩,Z2768⟩,⟨⟨Z300,(R (R Z4537 u56 56) u120 120),Z300,Z300⟩,⟨Z1347,Z5654,Z1347,Z1347⟩,⟨(R u109 Z2115 109),(R (R Z7434 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z3049 u124 124)⟩,⟨⟨Z531,(R Z4818 u103 103),Z531,Z531⟩,⟨(R u29 Z1470 29),Z6449,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2332 45),Z7573,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3463⟩,⟨⟨(R Z983 u84 84),Z5279,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1735,Z6858,Z1735,Z1735⟩,⟨(R u49 Z2526 49),Z7803,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4223 u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1200,(R (R Z5499 u56 56) u120 120),Z1200,Z1200⟩,⟨(R u70 Z1963 70),Z7324,(R u70 Z1963 70),(R u70 Z1963 70)⟩,(R Z2810 u56 56)⟩,⟨⟨(R Z348 u103 103),(R (R Z4606 u56 56) u120 120),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1381,(R Z5717 u103 103),Z1381,Z1381⟩,⟨(R u108 Z2173 108),(R (R Z7455 u16 16) u80 80),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3195⟩,⟨⟨(R u12 Z573 12),(R (R Z4855 u56 56) u120 120),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1505 29),(R (R Z6780 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2384 45),Z7634,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3536⟩,⟨⟨Z1001,(R (R Z5332 u84 84) u103 103),Z1001,Z1001⟩,⟨Z1789,(R (R Z7071 u16 16) u80 80),Z1789,Z1789⟩,Z2575,Z3756⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4340 u103 103),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1235,(R Z5551 u103 103),Z1235,Z1235⟩,⟨Z1999,(R Z7387 u64 64),Z1999,Z1999⟩,Z2952⟩,⟨⟨(R u70 Z382 70),(R (R Z4680 u56 56) u120 120),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1409,(R (R (R Z5764 u56 56) u103 103) u120 120),Z1409,Z1409⟩,⟨(R u108 Z2218 108),(R (R Z7479 u16 16) u80 80),(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R Z748 u16 16),(R Z5196 u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6801,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z7679,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3613⟩,⟨⟨(R u93 Z1083 93),(R (R (R Z5369 u56 56) u84 84) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1830,Z7091,Z1830,Z1830⟩,(R u113 Z2614 113),Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3824,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1113,(R (R (R Z5386 u56 56) u84 84) u120 120),Z1113,Z1113⟩,⟨Z1845,Z7099,Z1845,Z1845⟩,(R u60 Z2637 60)⟩,⟨⟨(R Z189 u76 76),(R (R Z4356 u56 56) u120 120),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1251 u120 120),(R Z5561 u103 103),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2035,(R (R Z7402 u16 16) u80 80),Z2035,Z2035⟩,(R u60 Z2962 60)⟩,⟨⟨(R u70 Z391 70),(R (R Z4696 u56 56) u120 120),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1414,(R (R (R Z5792 u56 56) u103 103) u120 120),Z1414,Z1414⟩,⟨(R u108 Z2224 108),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3306⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R (R Z5204 u56 56) u84 84) u120 120),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R Z1627 u16 16),Z6812,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u108 Z2473 108),(R Z7696 u64 64),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1154,(R (R Z5427 u56 56) u120 120),Z1154,Z1154⟩,⟨(R u108 Z1861 108),(R (R Z7193 u16 16) u80 80),(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R Z2731 u125 125)⟩,⟨⟨(R u70 Z283 70),Z4491,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨Z1322,(R (R Z5613 u56 56) u120 120),Z1322,Z1322⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R (R Z7422 u16 16) u64 64) u80 80),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u60 Z3003 60)⟩,⟨⟨(R u78 Z491 78),(R Z4788 u84 84),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u60 (R u12 Z1432 12) 60),(R (R Z5839 u56 56) u120 120),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u45 Z2304 45),Z7517,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3385⟩,⟨⟨(R Z931 u84 84),(R (R Z5243 u56 56) u120 120),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6836,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2515 113),Z7742,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4030,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1184,Z5474,Z1184,Z1184⟩,⟨(R Z1947 u6 6),(R (R Z7299 u16 16) u80 80),(R Z1947 u6 6),(R Z1947 u6 6)⟩,Z2779⟩,⟨⟨Z318,Z4555,Z318,Z318⟩,⟨(R Z1355 u94 94),Z5674,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2136,(R (R Z7442 u16 16) u80 80),Z2136,Z2136⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨Z556,(R Z4830 u103 103),Z556,Z556⟩,⟨(R u29 Z1475 29),Z6735,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2357 109),(R Z7587 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3489⟩,⟨⟨Z990,(R (R (R Z5288 u56 56) u103 103) u120 120),Z990,Z990⟩,⟨Z1752,(R Z6877 u64 64),Z1752,Z1752⟩,⟨(R u49 Z2532 49),(R Z7816 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4238 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1206,Z5519,Z1206,Z1206⟩,⟨(R u70 Z1970 70),Z7345,(R u70 Z1970 70),(R u70 Z1970 70)⟩,Z2893⟩,⟨⟨Z353,(R (R (R Z4634 u56 56) u103 103) u120 120),Z353,Z353⟩,⟨Z1391,(R Z5725 u103 103),Z1391,Z1391⟩,⟨(R u108 Z2178 108),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R (R Z3208 u94 94) u125 125)⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4874,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u29 Z1555 29),(R (R Z6785 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2409 109),Z7641,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3563⟩,⟨⟨Z1006,(R Z5345 u84 84),Z1006,Z1006⟩,⟨(R Z1813 u103 103),(R (R Z7077 u16 16) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u49 Z2587 49),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u70 Z1124 70),(R (R (R (R Z5393 u56 56) u84 84) u103 103) u120 120),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u108 Z1849 108),Z7108,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R (R (R Z2676 u84 84) u120 120) u124 124)⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4392 u103 103),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u29 Z1255 29),Z5570,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2043,(R (R Z7407 u16 16) u80 80),Z2043,Z2043⟩,Z2979⟩,⟨⟨(R Z404 u80 80),(R Z4768 u84 84),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u60 Z1420 60),(R (R Z5803 u56 56) u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u108 Z2269 108),Z7490,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3320⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5214 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6819,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2492 49),Z7706,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1161,(R Z5435 u103 103),Z1161,Z1161⟩,⟨Z1871,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1871,Z1871⟩,Z2744⟩,⟨⟨(R u78 (R u70 Z288 70) 78),(R (R Z4498 u56 56) u120 120),(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨Z1333,Z5623,Z1333,Z1333⟩,⟨(R Z2082 u120 120),(R (R Z7426 u16 16) u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R Z3025 u63 63)⟩,⟨⟨(R u78 Z504 78),Z4804,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5858 u56 56) u120 120),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2314 109),Z7533,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3432⟩,⟨⟨Z936,(R (R Z5254 u56 56) u120 120),Z936,Z936⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6842,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2519 113),Z7754,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4043,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1192,(R Z5482 u103 103),Z1192,Z1192⟩,⟨Z1951,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1951,Z1951⟩,(R Z2783 u120 120)⟩,⟨⟨Z329,(R (R Z4576 u56 56) u120 120),Z329,Z329⟩,⟨Z1362,Z5688,Z1362,Z1362⟩,⟨(R Z2158 u44 44),(R (R Z7447 u16 16) u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R Z560 u76 76),Z4838,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1489 93),(R (R Z6749 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2361 109),Z7606,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3498⟩,⟨⟨Z994,Z5298,Z994,Z994⟩,⟨Z1762,(R (R Z7053 u16 16) u80 80),Z1762,Z1762⟩,(R u113 Z2552 113),Z3724⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4248,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1213,(R (R Z5528 u56 56) u120 120),Z1213,Z1213⟩,⟨Z1984,(R Z7352 u64 64),Z1984,Z1984⟩,(R u113 Z2927 113)⟩,⟨⟨Z372,Z4651,Z372,Z372⟩,⟨Z1395,(R (R Z5734 u56 56) u120 120),Z1395,Z1395⟩,⟨Z2204,(R (R Z7465 u16 16) u80 80),Z2204,Z2204⟩,(R u127 Z3244 127)⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R Z4885 u56 56) u120 120),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R u29 Z1567 29),(R (R Z6790 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2421 109),Z7646,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3574⟩,⟨⟨Z1042,(R (R Z5355 u84 84) u103 103),Z1042,Z1042⟩,⟨Z1818,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1818,Z1818⟩,(R u49 Z2591 49),Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3859,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u70 Z1133 70),(R (R (R Z5408 u56 56) u84 84) u120 120),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u108 Z1853 108),Z7114,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u49 Z2682 49)⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z4406 u56 56) u120 120),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u93 Z1287 93),Z5579,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2052,(R (R Z7411 u16 16) u80 80),Z2052,Z2052⟩,Z2991⟩,⟨⟨(R u65 Z441 65),Z4772,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1424,(R Z5818 u103 103),Z1424,Z1424⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),(R Z7500 u64 64),(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,Z3333⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5220,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1641,Z6824,Z1641,Z1641⟩,⟨(R u113 Z2507 113),Z7718,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3992,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1172,Z5445,Z1172,Z1172⟩,⟨(R u109 Z1905 109),(R Z7271 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2755 u56 56)⟩,⟨⟨(R u70 Z292 70),Z4527,(R u70 Z292 70),(R u70 Z292 70)⟩,⟨Z1341,(R (R Z5639 u56 56) u120 120),Z1341,Z1341⟩,⟨(R u45 Z2090 45),(R (R Z7431 u16 16) u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u127 Z3043 127)⟩,⟨⟨(R u12 Z518 12),Z4813,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R Z6319 u16 16) u80 80),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨Z2329,Z7568,Z2329,Z2329⟩,Z3439⟩,⟨⟨Z962,(R (R Z5273 u56 56) u120 120),Z962,Z962⟩,⟨Z1729,Z6850,Z1729,Z1729⟩,⟨(R u49 Z2523 49),(R Z7775 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4198,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1197,Z5492,Z1197,Z1197⟩,⟨(R u70 Z1960 70),Z7314,(R u70 Z1960 70),(R u70 Z1960 70)⟩,Z2787⟩,⟨⟨Z340,Z4599,Z340,Z340⟩,⟨Z1374,Z5700,Z1374,Z1374⟩,⟨(R u108 Z2164 108),(R (R Z7451 u16 16) u80 80),(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R Z3181 u64 64)⟩,⟨⟨Z564,Z4850,Z564,Z564⟩,⟨(R u29 Z1501 29),Z6773,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z7622 u64 64),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3505⟩,⟨⟨Z998,(R (R Z5308 u56 56) u120 120),Z998,Z998⟩,⟨Z1786,(R (R Z7068 u16 16) u80 80),Z1786,Z1786⟩,(R u113 Z2556 113),Z3738⟩⟩,⟨⟨⟨(R u12 Z149 12),(R (R (R Z4298 u56 56) u84 84) u120 120),(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R Z1227 u56 56),Z5537,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1994,Z7372,Z1994,Z1994⟩,(R Z2942 u125 125)⟩,⟨⟨(R Z378 u16 16),Z4667,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1403,(R (R Z5743 u56 56) u120 120),Z1403,Z1403⟩,⟨(R Z2212 u44 44),(R (R Z7475 u16 16) u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R Z745 u16 16),(R (R Z4899 u56 56) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6794,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R (R Z2457 u16 16) u44 44),Z7664,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3594⟩,⟨⟨(R u93 Z1076 93),(R (R Z5365 u84 84) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1824,Z7085,Z1824,Z1824⟩,(R u113 Z2605 113),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3866,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1143 u94 94),Z5422,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1857,Z7164,Z1857,Z1857⟩,(R u113 Z2714 113)⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z4450,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1307,(R Z5590 u103 103),Z1307,Z1307⟩,⟨Z2067,(R (R Z7417 u16 16) u80 80),Z2067,Z2067⟩,(R Z2996 u124 124)⟩,⟨⟨Z459,Z4777,Z459,Z459⟩,⟨(R u60 Z1428 60),(R (R (R Z5824 u56 56) u103 103) u120 120),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2297 45),Z7507,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3352⟩,⟨⟨Z908,Z5230,Z908,Z908⟩,⟨(R (R Z1656 u80 80) u94 94),Z6831,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u113 Z2511 113),(R Z7732 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4023,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1179,Z5458,Z1179,Z1179⟩,⟨Z1930,(R (R Z7294 u16 16) u80 80),Z1930,Z1930⟩,Z2769⟩,⟨⟨Z308,(R (R Z4538 u56 56) u120 120),Z308,Z308⟩,⟨Z1348,Z5658,Z1348,Z1348⟩,⟨(R u109 Z2116 109),(R (R Z7435 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u60 Z3054 60)⟩,⟨⟨Z550,Z4820,Z550,Z550⟩,⟨(R u29 Z1471 29),Z6451,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2334 45),(R Z7577 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3464⟩,⟨⟨(R Z984 u84 84),(R (R Z5281 u56 56) u120 120),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1736,(R Z6862 u64 64),Z1736,Z1736⟩,⟨(R u49 Z2528 49),Z7805,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4224 u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1201,(R (R Z5504 u56 56) u120 120),Z1201,Z1201⟩,⟨(R u70 Z1965 70),Z7327,(R u70 Z1965 70),(R u70 Z1965 70)⟩,(R (R Z2812 u56 56) u63 63)⟩,⟨⟨(R Z349 u103 103),(R (R Z4607 u56 56) u120 120),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1383,Z5718,Z1383,Z1383⟩,⟨(R u108 Z2174 108),(R (R Z7456 u16 16) u80 80),(R u108 Z2174 108),(R u108 Z2174 108)⟩,Z3198⟩,⟨⟨(R u12 Z579 12),(R (R Z4864 u56 56) u120 120),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1507 29),(R (R Z6781 u16 16) u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2386 45),Z7635,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3540⟩,⟨⟨Z1002,(R Z5335 u84 84),Z1002,Z1002⟩,⟨Z1799,(R (R Z7072 u16 16) u80 80),Z1799,Z1799⟩,(R u49 Z2576 49),Z3758⟩⟩,⟨⟨⟨Z164,Z4344,Z164,Z164⟩,⟨Z1241,Z5552,Z1241,Z1241⟩,⟨Z2001,(R (R Z7398 u16 16) u80 80),Z2001,Z2001⟩,Z2953⟩,⟨⟨(R u70 Z383 70),Z4687,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1410,(R (R Z5770 u56 56) u120 120),Z1410,Z1410⟩,⟨(R u108 Z2219 108),(R (R Z7480 u16 16) u80 80),(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z750,(R Z5197 u84 84),Z750,Z750⟩,⟨(R u93 Z1593 93),(R Z6805 u64 64),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z7688,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3614⟩,⟨⟨Z1091,(R Z5375 u84 84),Z1091,Z1091⟩,⟨Z1831,Z7093,Z1831,Z1831⟩,(R u113 Z2615 113),Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1119 u6 6),(R Z5388 u84 84),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R u108 Z1846 108),Z7101,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u60 Z2648 60)⟩,⟨⟨(R Z190 u84 84),Z4363,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1252 u84 84) u120 120),(R (R (R Z5562 u56 56) u103 103) u120 120),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z2037,(R (R Z7403 u16 16) u80 80),Z2037,Z2037⟩,Z2965⟩,⟨⟨(R u70 Z392 70),(R (R Z4714 u56 56) u120 120),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u12 Z1416 12),(R Z5794 u103 103),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u108 Z2225 108),(R (R Z7486 u16 16) u80 80),(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z5208,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R Z1628 u64 64),Z6813,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u108 Z2478 108),Z7697,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3619⟩⟩,⟨⟨⟨Z35,Z3876,Z35,Z35⟩,⟨Z1155,Z5429,Z1155,Z1155⟩,⟨(R u108 Z1862 108),(R (R Z7194 u16 16) u80 80),(R u108 Z1862 108),(R u108 Z1862 108)⟩,Z2734⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z4492,(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1327,(R Z5617 u103 103),Z1327,Z1327⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z7423 u16 16) u80 80),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,(R u60 Z3007 60)⟩,⟨⟨(R u78 Z492 78),(R Z4789 u84 84),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u60 (R u12 Z1433 12) 60),(R (R Z5843 u56 56) u120 120),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u45 Z2306 45),Z7519,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3394⟩,⟨⟨(R Z932 u84 84),Z5247,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6838 u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2516 113),Z7743,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4034 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1186,(R (R Z5477 u56 56) u120 120),Z1186,Z1186⟩,⟨(R Z1948 u6 6),(R (R Z7301 u16 16) u80 80),(R Z1948 u6 6),(R Z1948 u6 6)⟩,Z2780⟩,⟨⟨Z320,(R Z4559 u103 103),Z320,Z320⟩,⟨(R Z1356 u94 94),(R (R Z5676 u56 56) u120 120),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2144,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2144,Z2144⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨Z557,Z4831,Z557,Z557⟩,⟨(R u29 Z1476 29),Z6736,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2358 109),Z7591,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3491⟩,⟨⟨Z991,(R Z5290 u103 103),Z991,Z991⟩,⟨Z1759,(R Z6882 u64 64),Z1759,Z1759⟩,⟨(R u113 Z2549 113),(R Z7817 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4239 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1207,Z5523,Z1207,Z1207⟩,⟨Z1971,Z7347,Z1971,Z1971⟩,(R u49 Z2895 49)⟩,⟨⟨Z359,(R (R (R Z4635 u56 56) u103 103) u120 120),Z359,Z359⟩,⟨Z1392,(R Z5726 u103 103),Z1392,Z1392⟩,⟨Z2182,(R (R Z7462 u16 16) u80 80),Z2182,Z2182⟩,(R (R Z3209 u94 94) u125 125)⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R Z4876 u103 103),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u29 Z1556 29),(R (R Z6787 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z7642 u64 64),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3564⟩,⟨⟨Z1007,(R (R (R Z5348 u56 56) u84 84) u120 120),Z1007,Z1007⟩,⟨(R Z1814 u103 103),(R (R Z7078 u16 16) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u49 Z2588 49),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3855,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u70 Z1127 70),(R (R Z5395 u84 84) u103 103),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1850,Z7109,Z1850,Z1850⟩,(R (R Z2677 u84 84) u120 120)⟩,⟨⟨(R Z218 u6 6),Z4399,(R Z218 u6 6),(R Z218 u6 6)⟩,⟨(R u29 Z1261 29),(R (R Z5573 u56 56) u120 120),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2045,(R (R Z7408 u16 16) u80 80),Z2045,Z2045⟩,Z2982⟩,⟨⟨Z406,Z4769,Z406,Z406⟩,⟨(R u12 Z1421 12),Z5805,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u108 Z2270 108),Z7492,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3325⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5215,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1632 u16 16) u64 64),Z6820,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2496 49),Z7707,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1165,Z5437,Z1165,Z1165⟩,⟨(R u45 Z1873 45),Z7235,(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2751⟩,⟨⟨(R u70 Z289 70),(R (R Z4500 u56 56) u120 120),(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1335,(R (R (R Z5628 u56 56) u103 103) u120 120),Z1335,Z1335⟩,⟨Z2083,(R (R Z7428 u16 16) u80 80),Z2083,Z2083⟩,(R u127 Z3037 127)⟩,⟨⟨(R Z509 u76 76),(R Z4805 u103 103),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5864 u56 56) u120 120),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2319 109),Z7552,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3433⟩,⟨⟨Z941,Z5259,Z941,Z941⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6843,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2520 113),(R Z7758 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4044,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1193,(R (R (R Z5484 u56 56) u103 103) u120 120),Z1193,Z1193⟩,⟨(R u70 Z1954 70),Z7307,(R u70 Z1954 70),(R u70 Z1954 70)⟩,(R Z2784 u120 120)⟩,⟨⟨Z331,Z4583,Z331,Z331⟩,⟨Z1365,(R (R Z5689 u56 56) u120 120),Z1365,Z1365⟩,⟨(R Z2159 u44 44),(R (R Z7448 u16 16) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3158⟩,⟨⟨(R Z561 u76 76),Z4840,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1490 93),(R (R Z6764 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7608,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3500⟩,⟨⟨Z995,(R (R Z5299 u56 56) u120 120),Z995,Z995⟩,⟨Z1763,Z7054,Z1763,Z1763⟩,(R u113 Z2553 113),Z3733⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4256 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1215,Z5530,Z1215,Z1215⟩,⟨Z1987,Z7354,Z1987,Z1987⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R Z374 u6 6) u16 16),(R (R Z4658 u56 56) u120 120),(R (R Z374 u6 6) u16 16),(R (R Z374 u6 6) u16 16)⟩,⟨Z1396,Z5738,Z1396,Z1396⟩,⟨Z2207,(R (R Z7466 u16 16) u80 80),Z2207,Z2207⟩,(R u127 Z3245 127)⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u80 80) u94 94),Z4887,(R (R (R u78 (R Z720 u77 77) 78) u80 80) u94 94),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u94 94)⟩,⟨(R u93 Z1580 93),(R (R Z6791 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z7652,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3575⟩,⟨⟨(R u29 Z1044 29),(R Z5357 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1819,Z7082,Z1819,Z1819⟩,(R u113 Z2602 113),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3860,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1134,(R Z5410 u84 84),Z1134,Z1134⟩,⟨Z1854,Z7120,Z1854,Z1854⟩,Z2705⟩,⟨⟨(R u65 Z232 65),Z4415,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1292 93),(R (R Z5582 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2053 u56 56),(R (R Z7412 u16 16) u80 80),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R Z2993 u124 124)⟩,⟨⟨(R u65 Z446 65),Z4773,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u12 Z1425 12),(R (R (R Z5819 u56 56) u103 103) u120 120),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R (R u108 (R Z2292 u76 76) 108) u124 124),Z7501,(R (R u108 (R Z2292 u76 76) 108) u124 124),(R (R u108 (R Z2292 u76 76) 108) u124 124)⟩,Z3335⟩,⟨⟨Z894,Z5224,Z894,Z894⟩,⟨Z1650,(R Z6828 u64 64),Z1650,Z1650⟩,⟨(R u113 Z2508 113),Z7720,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4007,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1175,(R (R Z5450 u56 56) u120 120),Z1175,Z1175⟩,⟨(R u109 Z1906 109),Z7278,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z2756 u56 56)⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z4531,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1342,(R (R Z5643 u56 56) u120 120),Z1342,Z1342⟩,⟨(R u45 Z2096 45),(R (R Z7432 u16 16) u80 80),(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R u127 Z3044 127)⟩,⟨⟨(R u12 Z519 12),Z4814,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1468 29),(R (R Z6341 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2330 45),Z7570,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3460⟩,⟨⟨Z979,(R Z5277 u103 103),Z979,Z979⟩,⟨Z1730,(R Z6855 u64 64),Z1730,Z1730⟩,⟨(R u49 Z2524 49),(R Z7786 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4208,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1198,(R (R Z5495 u56 56) u120 120),Z1198,Z1198⟩,⟨Z1961,Z7315,Z1961,Z1961⟩,(R (R Z2808 u56 56) u63 63)⟩,⟨⟨Z343,Z4604,Z343,Z343⟩,⟨Z1375,(R (R Z5703 u56 56) u120 120),Z1375,Z1375⟩,⟨(R u108 Z2165 108),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u12 Z567 12),(R Z4851 u103 103),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1502 29),Z6776,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2382,Z7624,Z2382,Z2382⟩,Z3506⟩,⟨⟨Z999,(R Z5322 u84 84),Z999,Z999⟩,⟨Z1787,(R (R Z7069 u16 16) u80 80),Z1787,Z1787⟩,(R u113 Z2557 113),Z3739⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R (R Z4300 u56 56) u84 84) u120 120),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1229,(R (R Z5538 u56 56) u120 120),Z1229,Z1229⟩,⟨Z1996,(R Z7376 u64 64),Z1996,Z1996⟩,Z2946⟩,⟨⟨(R (R Z379 u6 6) u16 16),Z4668,(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨Z1407,(R (R Z5748 u56 56) u120 120),Z1407,Z1407⟩,⟨(R Z2214 u44 44),(R (R Z7477 u16 16) u80 80),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R Z746 u16 16),(R Z5193 u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1590 93),Z6795,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z7665,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3595⟩,⟨⟨(R u93 Z1077 93),(R Z5367 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1825,Z7086,Z1825,Z1825⟩,(R u113 Z2612 113),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3868,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1148,(R Z5423 u103 103),Z1148,Z1148⟩,⟨(R u108 Z1858 108),(R (R Z7188 u16 16) u80 80),(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R u113 Z2719 113)⟩,⟨⟨(R u70 Z277 70),(R (R Z4454 u56 56) u120 120),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1309,(R (R Z5594 u56 56) u120 120),Z1309,Z1309⟩,⟨Z2069,(R (R Z7418 u16 16) u80 80),Z2069,Z2069⟩,(R Z2998 u124 124)⟩,⟨⟨(R u12 Z473 12),(R (R Z4780 u56 56) u120 120),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R Z5826 u103 103),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u45 Z2298 45),(R Z7511 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3357⟩,⟨⟨Z926,(R (R Z5231 u56 56) u120 120),Z926,Z926⟩,⟨(R (R Z1658 u80 80) u94 94),Z6833,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u113 Z2512 113),Z7733,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4024,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1180,Z5459,Z1180,Z1180⟩,⟨Z1936,(R (R Z7295 u16 16) u80 80),Z1936,Z1936⟩,Z2770⟩,⟨⟨Z309,(R (R Z4539 u56 56) u120 120),Z309,Z309⟩,⟨Z1349,(R (R Z5659 u56 56) u120 120),Z1349,Z1349⟩,⟨(R u109 Z2121 109),(R (R Z7436 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u60 Z3061 60)⟩,⟨⟨Z551,(R (R Z4822 u56 56) u120 120),Z551,Z551⟩,⟨(R u29 Z1472 29),(R Z6625 u64 64),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2335 45),Z7582,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3465⟩,⟨⟨(R Z985 u84 84),Z5283,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1737,Z6869,Z1737,Z1737⟩,⟨(R u49 Z2529 49),(R Z7807 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4227,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1202,Z5509,Z1202,Z1202⟩,⟨(R u70 Z1966 70),Z7335,(R u70 Z1966 70),(R u70 Z1966 70)⟩,(R u127 Z2828 127)⟩,⟨⟨(R Z350 u103 103),(R (R Z4608 u56 56) u120 120),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1388,Z5719,Z1388,Z1388⟩,⟨(R u108 Z2175 108),(R (R Z7457 u16 16) u80 80),(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R Z3205 u125 125)⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z4868 u103 103),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u29 Z1509 29),(R (R Z6782 u16 16) u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2393 45),Z7637,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3542⟩,⟨⟨Z1003,(R (R (R Z5336 u56 56) u84 84) u120 120),Z1003,Z1003⟩,⟨Z1800,(R (R Z7073 u16 16) u80 80),Z1800,Z1800⟩,(R u49 Z2577 49),Z3759⟩⟩,⟨⟨⟨Z174,Z4347,Z174,Z174⟩,⟨(R Z1248 u84 84),(R (R Z5555 u56 56) u120 120),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2030,(R (R Z7399 u16 16) u80 80),Z2030,Z2030⟩,Z2956⟩,⟨⟨Z385,(R (R Z4693 u56 56) u120 120),Z385,Z385⟩,⟨Z1411,(R (R Z5775 u56 56) u120 120),Z1411,Z1411⟩,⟨(R u108 Z2220 108),(R (R Z7481 u16 16) u80 80),(R u108 Z2220 108),(R u108 Z2220 108)⟩,(R u127 Z3293 127)⟩,⟨⟨Z767,(R Z5198 u84 84),Z767,Z767⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6806,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u108 Z2466 108),Z7689,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3615⟩,⟨⟨Z1095,(R Z5376 u84 84),Z1095,Z1095⟩,⟨Z1834,(R Z7094 u64 64),Z1834,Z1834⟩,(R u113 Z2616 113),Z3818⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26537 ok26537)
