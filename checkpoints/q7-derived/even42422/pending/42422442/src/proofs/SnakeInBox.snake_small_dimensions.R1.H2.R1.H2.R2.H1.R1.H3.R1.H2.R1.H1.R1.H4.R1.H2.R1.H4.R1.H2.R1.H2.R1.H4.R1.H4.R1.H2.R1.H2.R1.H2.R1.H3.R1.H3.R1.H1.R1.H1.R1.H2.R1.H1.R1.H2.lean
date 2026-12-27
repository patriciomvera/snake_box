import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s36687 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473693) (lf 13154607172) (lf 57349)) (node (lf 12416393353) (lf 1144003926154002462) (lf 134150485868566) (lf 12416393353)) (node (lf 1153027620231151800) (lf 100065759117336) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925315) (lf 1080969475362652206) (lf 1925315) (lf 1925315))) (node (node (lf 1122313) (lf 3293515) (lf 1071953478740197424) (lf 1122313)) (node (lf 385067) (lf 864791188510081078) (lf 17181491270) (lf 385067)) (node (lf 15638077641) (lf 7895918118056491204636) (lf 15638077641) (lf 15638077641)) (node (lf 16040943787) (lf 131953609769014) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745222795) (lf 3391869) (lf 7674476113383164837896) (lf 11745222795)) (node (lf 92487031301390908245950482) (lf 1008923977362178134) (lf 8781713142954398154832) (lf 92487031301390908245950482)) (node (lf 14430134419) (lf 109961766567966) (lf 14430134419) (lf 14430134419)) (node (lf 7986896979) (lf 138001863180315) (lf 7986896979) (lf 7986896979))) (node (node (lf 99516339626131) (lf 1008889885857701912) (lf 91268860657676) (lf 99516339626131)) (node (lf 101717107974297) (lf 783705505100316688) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810587) (lf 16107552814) (lf 1810587) (lf 1810587)) (node (lf 25502318700) (lf 10403037198) (lf 25502318700) (lf 25502318700)))) (node (node (node (lf 1597575) (lf 3309863) (lf 16510050422) (lf 1597575)) (node (lf 990878240020267148) (lf 14362632278) (lf 9076734915458884042774) (lf 990878240020267148)) (node (lf 97926090784102505085681668) (lf 8264925054926368129048) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906709733) (lf 8265105211006091182126) (lf 15906709733) (lf 15906709733))) (node (node (lf 900799099506311300) (lf 3490135) (lf 936856480001851419) (lf 900799099506311300)) (node (lf 1351139264657915916) (lf 105558217089088) (lf 17181868148) (lf 1351139264657915916)) (node (lf 12248998395249496195084) (lf 6715398554930970476572) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1957999) (lf 1080973874617188416) (lf 1957999) (lf 1957999))) (node (node (lf 44533509398537) (lf 711647910458277904) (lf 7674521149379438624776) (lf 44533509398537)) (node (lf 64325255864341) (lf 6641512492847125954576) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470204565) (lf 810734799445983262) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662517) (lf 1130500272620437512) (lf 16443662517) (lf 16443662517))) (node (node (lf 1237015) (lf 819740898585133084) (lf 1153051256375050252) (lf 1237015)) (node (lf 1548467) (lf 7379562399781945344016) (lf 1548467) (lf 1548467)) (node (lf 6510338135) (lf 16107618358) (lf 6510338135) (lf 6510338135)) (node (lf 141304358904033) (lf 140747018035214) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 4630814725) (lf 3506487) (lf 1130534359360454692) (lf 4630814725)) (node (lf 303139) (lf 878307492130979886) (lf 129753513033766) (lf 303139)) (node (lf 15503909063) (lf 864774696439644184) (lf 15503909063) (lf 15503909063)) (node (lf 7986864231) (lf 8265006135112823734324) (lf 7986864231) (lf 7986864231))) (node (node (lf 1140957189) (lf 3228003) (lf 1044943975603830854) (lf 1140957189)) (node (lf 97318524477583) (lf 109956263641155) (lf 7674737344151785357360) (lf 97318524477583)) (node (lf 14966907023) (lf 7822239228152575868956) (lf 14966907023) (lf 14966907023)) (node (lf 17114718439) (lf 1144046259633373248) (lf 17114718439) (lf 17114718439))) (node (node (lf 936828446616682632) (lf 1008885487811190800) (lf 8707610875103090622472) (lf 936828446616682632)) (node (lf 1499191) (lf 7379400270195359711248) (lf 1499191) (lf 1499191)) (node (lf 16577650839) (lf 7896071241543333707806) (lf 16577650839) (lf 16577650839)) (node (lf 17114783927) (lf 140754333794312) (lf 17114783927) (lf 17114783927))) (node (node (lf 100615582834823) (lf 1144021518205829148) (lf 1153003977911222292) (lf 100615582834823)) (node (lf 12685058205) (lf 9371900831738748370960) (lf 12685058205) (lf 12685058205)) (node (lf 1843297) (lf 15033172044) (lf 1843297) (lf 1843297)) (node (lf 3326211) (lf 1130533258775068692) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1543626759) (lf 3547567) (lf 1071947981182058534) (lf 1543626759)) (node (lf 1368103) (lf 878307492533633076) (lf 127555697705016) (lf 1368103)) (node (lf 114912455614661) (lf 1080980469002698776) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 9371909858729212428340) (lf 1908841) (lf 1908841))) (node (node (lf 25839664226315) (lf 3482023) (lf 140754334384208) (lf 25839664226315)) (node (lf 4362477585) (lf 16106749987) (lf 1153030369411907652) (lf 4362477585)) (node (lf 15101206729) (lf 963856087936237596) (lf 15101206729) (lf 15101206729)) (node (lf 132507057856689) (lf 1008923970718318668) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 15944596496403) (lf 819744752580083736) (lf 8707754990291166740488) (lf 15944596496403)) (node (lf 135802102669479) (lf 9371657637358869921808) (lf 135802102669479) (lf 135802102669479)) (node (lf 1745097) (lf 1080980469405351966) (lf 1745097) (lf 1745097)) (node (lf 17248985321) (lf 1130511268005314572) (lf 17248985321) (lf 17248985321))) (node (node (lf 13745439023113) (lf 878307491057238046) (lf 7305793440084505690132) (lf 13745439023113)) (node (lf 12819292335) (lf 1080949682676662296) (lf 12819292335) (lf 12819292335)) (node (lf 843843) (lf 7896017207143898185774) (lf 843843) (lf 843843)) (node (lf 3440913) (lf 1130531059885998102) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 286727) (lf 3408159) (lf 16845946950) (lf 286727)) (node (lf 253979) (lf 12080930868) (lf 7674638250666331865110) (lf 253979)) (node (lf 1597507) (lf 116558433779736) (lf 1597507) (lf 1597507)) (node (lf 8929278100447367282850) (lf 7896107279136445759534) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9739988966106397196292) (lf 3457357) (lf 1130511270958104632) (lf 9739988966106397196292)) (node (lf 15772016811) (lf 954863182198366262) (lf 135253889826896) (lf 15772016811)) (node (lf 8560226109437932765320) (lf 95667980976156) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 893035) (lf 1080980471015964726) (lf 893035) (lf 893035))) (node (node (lf 11745353871) (lf 3506557) (lf 8707502788712033533960) (lf 11745353871)) (node (lf 12282388627) (lf 1144031966183538774) (lf 12282388627) (lf 12282388627)) (node (lf 1531287650685304900) (lf 123155906297886) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16443662547) (lf 1130480481410842632) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516339658901) (lf 1143997876691820568) (lf 114358605185036) (lf 99516339658901)) (node (lf 12416639129) (lf 9371729694952907980816) (lf 12416639129) (lf 12416639129)) (node (lf 1826971) (lf 109963242962996) (lf 1826971) (lf 1826971)) (node (lf 1720444884563640382) (lf 1130494775464869902) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1335443) (lf 3457325) (lf 2097403) (lf 1335443)) (node (lf 1302559) (lf 15033720928) (lf 96768029491236) (lf 1302559)) (node (lf 1026937276696404162) (lf 7379508360984463310872) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16443613413) (lf 9371954891426951331886) (lf 16443613413) (lf 16443613413))) (node (node (lf 1138699) (lf 3473755) (lf 1130531062973005892) (lf 1138699)) (node (lf 61026184060971) (lf 954870336271843392) (lf 8707655927592038826022) (lf 61026184060971)) (node (lf 14027415751) (lf 7895990175650529263644) (lf 14027415751) (lf 14027415751)) (node (lf 1648378493627318318) (lf 1008911876090331200) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 10035389090457605734408) (lf 783715955024183312) (lf 96766150443016) (lf 10035389090457605734408)) (node (lf 99517816152213) (lf 684626313297985552) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426781003799) (lf 1080962877219045406) (lf 65426781003799) (lf 65426781003799)) (node (lf 2023543) (lf 891797947497889800) (lf 2023543) (lf 2023543))) (node (node (lf 47830836387863) (lf 900827138327379996) (lf 101164599672846) (lf 47830836387863)) (node (lf 1564851) (lf 1080969473349386256) (lf 1564851) (lf 1564851)) (node (lf 6376054815) (lf 117660629778496) (lf 6376054815) (lf 6376054815)) (node (lf 17248952513) (lf 16845537300) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13221568645) (lf 3359035) (lf 140748495478820) (lf 13221568645)) (node (lf 1351843) (lf 95662612267043) (lf 101166881374256) (lf 1351843)) (node (lf 44535120453701) (lf 1080969473886257176) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798631) (lf 7896107282434980642868) (lf 7986798631) (lf 7986798631))) (node (node (lf 1946263557) (lf 3178857) (lf 1098987171132375110) (lf 1946263557)) (node (lf 131403384971407) (lf 131954817695811) (lf 9076734929752535203888) (lf 131403384971407)) (node (lf 999913480043151502) (lf 7379562406379015110684) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 132507192107241) (lf 1144024264971223112) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 936845489248239752) (lf 1144003925214478352) (lf 7305739390291907379208) (lf 936845489248239752)) (node (lf 31339772698647) (lf 1080949682139791376) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101255893) (lf 900806791993557022) (lf 15101255893) (lf 15101255893)) (node (lf 140204310323383) (lf 698140415009931276) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 118209782145171) (lf 13087522846) (lf 107762072190996) (lf 118209782145171)) (node (lf 4362592287) (lf 1144046256412147728) (lf 4362592287) (lf 4362592287)) (node (lf 193520556818512) (lf 123159530176596) (lf 193520556818512) (lf 193520556818512)) (node (lf 3547567) (lf 140754333892628) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764917767) (lf 3260741) (lf 140748628738075) (lf 4764917767)) (node (lf 10847144912193109418018) (lf 98961147322420) (lf 17181376568) (lf 10847144912193109418018)) (node (lf 14027399367) (lf 9371909843336049639448) (lf 14027399367) (lf 14027399367)) (node (lf 1621353597059760200) (lf 864791189114060854) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 25840603750407) (lf 3309941) (lf 1130537662458789992) (lf 25840603750407)) (node (lf 132504104607889) (lf 139648916504652) (lf 8707908145663846449220) (lf 132504104607889)) (node (lf 15101206673) (lf 7896161312436369653788) (lf 15101206673) (lf 15101206673)) (node (lf 141303419314385) (lf 1144037459110920268) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 15944596496389) (lf 864780748853870616) (lf 1153035862943596552) (lf 15944596496389)) (node (lf 9076653869361651925158) (lf 105562780467216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843353) (lf 9371909846634584522782) (lf 1843353) (lf 1843353)) (node (lf 2007225) (lf 1130517865075179532) (lf 2007225) (lf 2007225))) (node (node (lf 1261021641035644936) (lf 89620801486878) (lf 8560181044298291658772) (lf 1261021641035644936)) (node (lf 17114325167) (lf 6641539518842936737816) (lf 17114325167) (lf 17114325167)) (node (lf 942147) (lf 7084369475098456277038) (lf 942147) (lf 942147)) (node (lf 3195157) (lf 140754333909014) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1106053) (lf 3522847) (lf 16846225512) (lf 1106053)) (node (lf 1269907) (lf 13087801408) (lf 1153022669743390742) (lf 1269907)) (node (lf 680003) (lf 139648178307096) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 963865983540887598) (lf 7047258181) (lf 7047258181))) (node (node (lf 9740205143287027277828) (lf 3277139) (lf 1130517868027969592) (lf 9740205143287027277828)) (node (lf 7315218445) (lf 131953610481718) (lf 135255500439656) (lf 7315218445)) (node (lf 1663115) (lf 109961632350236) (lf 1663115) (lf 1663115)) (node (lf 7315693645) (lf 9371909859828724056118) (lf 7315693645) (lf 7315693645))) (node (node (lf 26939175854093) (lf 3408255) (lf 7305577260705321746440) (lf 26939175854093)) (node (lf 31339638579237) (lf 131956429316192) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704470319301) (lf 7379481342685233922078) (lf 134704470319301) (lf 134704470319301)) (node (lf 2007157) (lf 1130485978969063432) (lf 2007157) (lf 2007157))) (node (node (lf 99516339626117) (lf 711654507528044572) (lf 135249326424076) (lf 99516339626117)) (node (lf 12953526425) (lf 8264952072126085890064) (lf 12953526425) (lf 12953526425)) (node (lf 2056395) (lf 123157382692916) (lf 2056395) (lf 2056395)) (node (lf 9445881521099734106334) (lf 1130511268139532302) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 872488965) (lf 3162419) (lf 1130504672546062372) (lf 872488965)) (node (lf 10551960982613777399822) (lf 1966243) (lf 129753378816036) (lf 10551960982613777399822)) (node (lf 1026937276495052932) (lf 9371756720948718764056) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443547813) (lf 819754093328646196) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476770955) (lf 3408225) (lf 1098986071620747332) (lf 11476770955)) (node (lf 61026049810471) (lf 1008911880586788928) (lf 7674737338654227218470) (lf 61026049810471)) (node (lf 16040730823) (lf 6715425576528734748700) (lf 16040730823) (lf 16040730823)) (node (lf 140203907735783) (lf 8265096213702441074752) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 97316511015049) (lf 819734301515366416) (lf 114358336749576) (lf 97316511015049)) (node (lf 103915996881045) (lf 1080947483116503056) (lf 103915996881045) (lf 103915996881045)) (node (lf 12617996332616565440534) (lf 819741998700740638) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 69826975162423) (lf 1044920334828765192) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 47832447049751) (lf 954848888546943004) (lf 17181032462) (lf 47832447049751)) (node (lf 1466539) (lf 1080973871395962896) (lf 1466539) (lf 1466539)) (node (lf 17114603743) (lf 13422395464) (lf 17114603743) (lf 17114603743)) (node (lf 3162371) (lf 1130504671472320532) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074183301) (lf 3522875) (lf 1130511269750145062) (lf 11074183301)) (node (lf 1351717) (lf 1008901980485435427) (lf 127555160834096) (lf 1351717)) (node (lf 44535120453641) (lf 1080973871932833816) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257863) (lf 963869282075770932) (lf 15638257863) (lf 15638257863))) (node (node (lf 702640716170477700) (lf 3342697) (lf 1044949473161969744) (lf 702640716170477700)) (node (lf 8781442908838841073806) (lf 116553870311459) (lf 7674728341350577111096) (lf 8781442908838841073806)) (node (lf 1071978770662473870) (lf 8265006121918684200988) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 141303419363561) (lf 1080981571735568456) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 5570224147) (lf 878288798956634136) (lf 1153022668803866632) (lf 5570224147)) (node (lf 65424633258023) (lf 6641539514444890226704) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101255881) (lf 9371846796239801221150) (lf 15101255881) (lf 15101255881)) (node (lf 16577896681) (lf 738675560435449868) (lf 16577896681) (lf 16577896681))) (node (node (lf 118209782145159) (lf 810737553727979550) (lf 129752305074196) (lf 118209782145159)) (node (lf 8523341879) (lf 6641530511643681980440) (lf 8523341879) (lf 8523341879)) (node (lf 141302345490641) (lf 16107880534) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260681) (lf 738675561106538518) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11208302727) (lf 3211591) (lf 1130511270421233712) (lf 11208302727)) (node (lf 100617059360903) (lf 1008905279020490804) (lf 129755526299716) (lf 100617059360903)) (node (lf 13490512009) (lf 86871887822876) (lf 13490512009) (lf 13490512009)) (node (lf 132506789404873) (lf 1080969475899523126) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9731956875) (lf 3252619) (lf 1130537662727225452) (lf 9731956875)) (node (lf 1080969475564880016) (lf 1008922871206674467) (lf 8707800060372300988486) (lf 1080969475564880016)) (node (lf 1080987069898621072) (lf 8265105201110486532124) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 9445818464107210014928) (lf 9371909876321398472788) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 29139004465157) (lf 83567984271384) (lf 9003074032256896827400) (lf 29139004465157)) (node (lf 9076653868811560468630) (lf 117657408552976) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778315) (lf 98967723868206) (lf 778315) (lf 778315)) (node (lf 1908921) (lf 1071941932861472780) (lf 1908921) (lf 1908921))) (node (node (lf 84122774184073) (lf 954870333990141982) (lf 1153055654958497812) (lf 84122774184073)) (node (lf 1441187619047669808) (lf 711652309108768792) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990885) (lf 7896026214343152943150) (lf 1990885) (lf 1990885)) (node (lf 3277079) (lf 11141341222) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 15973179502) (lf 1597573)) (node (lf 156132597514260) (lf 622627) (lf 8560226081394077073430) (lf 156132597514260)) (node (lf 1728707) (lf 7379481339386699038744) (lf 1728707) (lf 1728707)) (node (lf 7315693605) (lf 7896161322331974303790) (lf 7315693605) (lf 7315693605))) (node (node (lf 110510650499205) (lf 3539285) (lf 1130537659237564472) (lf 110510650499205)) (node (lf 7315169293) (lf 1144021519950659638) (lf 17181802604) (lf 7315169293)) (node (lf 44535388872717) (lf 123155772080156) (lf 44535388872717) (lf 44535388872717)) (node (lf 131957302051044) (lf 900825483691229248) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 44533509398543) (lf 100066497421366) (lf 1153002877594271752) (lf 44533509398543)) (node (lf 64324987412517) (lf 5756068777307456864272) (lf 64324987412517) (lf 64324987412517)) (node (lf 14295802005) (lf 8264925058224903012382) (lf 14295802005) (lf 14295802005)) (node (lf 7852564565) (lf 1130493675550572552) (lf 7852564565) (lf 7852564565))) (node (node (lf 7822122132367603810436) (lf 783715955829489692) (lf 8560226075896518934540) (lf 7822122132367603810436)) (node (lf 516123) (lf 7822239221555506102288) (lf 516123) (lf 516123)) (node (lf 15101304989) (lf 12214435894) (lf 15101304989) (lf 15101304989)) (node (lf 9408965512754617893054) (lf 1130531059349127182) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1409392645) (lf 3424565) (lf 1044925283906158628) (lf 1409392645)) (node (lf 999903581552459926) (lf 17046683715) (lf 96768163708966) (lf 999903581552459926)) (node (lf 98531217821732469624815622) (lf 8264961083723387158552) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449944167) (lf 9371765743541136310324) (lf 7449944167) (lf 7449944167))) (node (node (lf 7453250302387237781643) (lf 3514795) (lf 140754334285892) (lf 7453250302387237781643)) (node (lf 91277957943850287122169870) (lf 131954483134528) (lf 9076734924254977064998) (lf 91277957943850287122169870)) (node (lf 16040730767) (lf 1080962877084827676) (lf 16040730767) (lf 16040730767)) (node (lf 140203907735727) (lf 1080981571198697536) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 114908697043081) (lf 79169938022416) (lf 17180983304) (lf 114908697043081)) (node (lf 9002857885867424759956) (lf 6420169578360718196752) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134423) (lf 9371765731446508404766) (lf 14430134423) (lf 14430134423)) (node (lf 16577880279) (lf 1130534357481406472) (lf 16577880279) (lf 16577880279))) (node (node (lf 118207768879251) (lf 1008892084880957468) (lf 1153035863346249742) (lf 118207768879251)) (node (lf 2056363) (lf 131951059632144) (lf 2056363) (lf 2056363)) (node (lf 14967038111) (lf 16107765832) (lf 14967038111) (lf 14967038111)) (node (lf 3227907) (lf 936833944576983060) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1006706695) (lf 3440961) (lf 1130517866820010022) (lf 1006706695)) (node (lf 98967120789636) (lf 1144021519413788718) (lf 135251742343216) (lf 98967120789636)) (node (lf 57729259970569) (lf 1008889885857775640) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781959) (lf 8265096207105371308084) (lf 16577781959) (lf 16577781959))) (node (node (lf 85771370446980) (lf 3260783) (lf 1130537660848177232) (lf 85771370446980)) (node (lf 1450033) (lf 117653516156995) (lf 8560226100085774745656) (lf 1450033)) (node (lf 53331750395921) (lf 7822320292945868685340) (lf 53331750395921) (lf 53331750395921)) (node (lf 141303419363505) (lf 963886874261880908) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12013723795) (lf 783715955561054232) (lf 8707745983091911983112) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 711647911062257680) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761433) (lf 131951999156254) (lf 1761433) (lf 1761433)) (node (lf 17249001657) (lf 792718755963994124) (lf 17249001657) (lf 17249001657))) (node (node (lf 7896026202252887867526) (lf 819741998096760862) (lf 7674593213570546450452) (lf 7896026202252887867526)) (node (lf 12953575607) (lf 702645109854011416) (lf 12953575607) (lf 12953575607)) (node (lf 17248821457) (lf 17047617662) (lf 17248821457) (lf 17248821457)) (node (lf 3244303) (lf 1130511268676403222) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13355835527) (lf 3342663) (lf 1130517867491098672) (lf 13355835527)) (node (lf 1035923583015338118) (lf 1144013272338382900) (lf 127556637229126) (lf 1035923583015338118)) (node (lf 114912455598217) (lf 7084261378811794538524) (lf 114912455598217) (lf 114912455598217)) (node (lf 1080992019110461640) (lf 1080973873946099766) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10671497359) (lf 3449251) (lf 140754334629998) (lf 10671497359)) (node (lf 3557187603) (lf 1144030862041055299) (lf 1153049061244076102) (lf 3557187603)) (node (lf 102158438002440724053245970) (lf 9371954881531346681884) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9445818464106941382832) (lf 1080987070233313366) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 83418980840614172431630340) (lf 954846689523949592) (lf 1152999579327774732) (lf 83418980840614172431630340)) (node (lf 35737953558553) (lf 6641611572038928285712) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827037) (lf 11677564974) (lf 1827037) (lf 1827037)) (node (lf 2056427) (lf 1107970729880502284) (lf 2056427) (lf 2056427))) (node (node (lf 10268893321) (lf 1008893184392585246) (lf 107762206408726) (lf 10268893321)) (node (lf 106115691389105) (lf 1080950782188306456) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990887) (lf 864786791067549742) (lf 1990887) (lf 1990887)) (node (lf 3473689) (lf 16845766704) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 155653) (lf 3490077) (lf 16845930564) (lf 155653)) (node (lf 828746454143238280) (lf 1144001175226966046) (lf 135249997512726) (lf 828746454143238280)) (node (lf 1153027620231151792) (lf 105563317338136) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1925283) (lf 9371810776238875213870) (lf 1925283) (lf 1925283))) (node (node (lf 13745036271623) (lf 3375437) (lf 140749299908635) (lf 13745036271623)) (node (lf 352267) (lf 878307492667850806) (lf 127557308317776) (lf 352267)) (node (lf 14027399305) (lf 8264852999531353325596) (lf 14027399305) (lf 14027399305)) (node (lf 9224444023324234301610) (lf 1144014369366573110) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96217938911367) (lf 3416479) (lf 8707493781512778776584) (lf 96217938911367)) (node (lf 12282405043) (lf 131955757334595) (lf 9003074071839315427408) (lf 12282405043)) (node (lf 8929188018558074372242) (lf 10603823134) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986896947) (lf 138004279394331) (lf 7986896947) (lf 7986896947))) (node (node (lf 117108525670547) (lf 1008913529116033048) (lf 96766418878476) (lf 117108525670547)) (node (lf 12416639157) (lf 7822203192758487072784) (lf 12416639157) (lf 12416639157)) (node (lf 1827027) (lf 139649654702126) (lf 1827027) (lf 1827027)) (node (lf 2089087) (lf 16845488142) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1204363) (lf 3326247) (lf 16846340214) (lf 1204363)) (node (lf 990895282651873428) (lf 14362001475) (lf 1153035863883120662) (lf 990895282651873428)) (node (lf 97926681079912863791333380) (lf 1080959578281459736) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 1080981569990737966) (lf 16443580645) (lf 16443580645))) (node (node (lf 900803497552822404) (lf 3359067) (lf 936856485035114564) (lf 900803497552822404)) (node (lf 1351139265060569100) (lf 107215269232704) (lf 17181884534) (lf 1351139265060569100)) (node (lf 12249124497688531386380) (lf 7084333436405832597532) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 69826438324271) (lf 9371846814931498893376) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10035244958226898321416) (lf 878288798419763216) (lf 8559964864919107715080) (lf 10035244958226898321416)) (node (lf 64324987297813) (lf 6715299469142098378768) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002017000365523092) (lf 7822230222052832739358) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443547829) (lf 1130504670667014152) (lf 16443547829) (lf 16443547829))) (node (node (lf 17044108140563) (lf 864780749122306076) (lf 82472901722126) (lf 17044108140563)) (node (lf 1548459) (lf 864770298393133072) (lf 1548459) (lf 1548459)) (node (lf 8523620447) (lf 109964048269376) (lf 8523620447) (lf 8523620447)) (node (lf 141304358904001) (lf 140754333843470) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 9463472261) (lf 3178809) (lf 1098968479434702884) (lf 9463472261)) (node (lf 319523) (lf 900815587817930787) (lf 130853024677926) (lf 319523)) (node (lf 14430036103) (lf 7822284261949826400280) (lf 14430036103) (lf 14430036103)) (node (lf 7449927751) (lf 1080969475765305396) (lf 7449927751) (lf 7449927751))) (node (node (lf 1946296333) (lf 3260771) (lf 1130531063107223622) (lf 1946296333)) (node (lf 131403519221927) (lf 109964249628744) (lf 8560226095687728234544) (lf 131403519221927)) (node (lf 16040648847) (lf 7896026204447548293148) (lf 16040648847) (lf 16040648847)) (node (lf 16040911023) (lf 954873077803089992) (lf 16040911023) (lf 16040911023))) (node (node (lf 7674638247921714299016) (lf 1008913528579162128) (lf 8707655911099364409352) (lf 7674638247921714299016)) (node (lf 31339772796967) (lf 702640711807500304) (lf 31339772796967) (lf 31339772796967)) (node (lf 118211661586583) (lf 8265006123018195828766) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781943) (lf 698136016963354636) (lf 16577781943) (lf 16577781943))) (node (node (lf 118209782161559) (lf 10603487262) (lf 90169885884436) (lf 118209782161559)) (node (lf 1564735) (lf 1080981567977472016) (lf 1564735) (lf 1564735)) (node (lf 193520556818512) (lf 1966156) (lf 193520556818512) (lf 193520556818512)) (node (lf 3416479) (lf 1071941933398343700) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2617368583) (lf 3178821) (lf 1098969578946330662) (lf 2617368583)) (node (lf 30239724199943) (lf 900818886352986164) (lf 129754720993336) (lf 30239724199943)) (node (lf 13490512069) (lf 9371900836136794882072) (lf 13490512069) (lf 13490512069)) (node (lf 1621353597059760200) (lf 1080987067951611956) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 25839664226311) (lf 3539315) (lf 1130533264412213352) (lf 25839664226311)) (node (lf 106114751783057) (lf 16107462732) (lf 8560226106682844512324) (lf 106114751783057)) (node (lf 16174948553) (lf 1008892084881031196) (lf 16174948553) (lf 16174948553)) (node (lf 141303419347153) (lf 131955757334604) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 46730922074131) (lf 819738699561877528) (lf 1153030365385375752) (lf 46730922074131)) (node (lf 135802102669463) (lf 95667175669776) (lf 135802102669463) (lf 135802102669463)) (node (lf 1745049) (lf 9371900839435329765406) (lf 1745049) (lf 1745049)) (node (lf 2105589) (lf 891797947766325260) (lf 2105589) (lf 2105589))) (node (node (lf 31337759301653) (lf 900806791725080606) (lf 7674728321559367811092) (lf 31337759301653)) (node (lf 12819292319) (lf 9371648634557661675544) (lf 12819292319) (lf 12819292319)) (node (lf 843811) (lf 8264952088618760306734) (lf 843811) (lf 843811)) (node (lf 3457297) (lf 1130533258909286422) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 548871) (lf 3440927) (lf 13959913552) (lf 548871)) (node (lf 221203) (lf 12215148598) (lf 1153018271696814102) (lf 221203)) (node (lf 565315) (lf 117657945423896) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 1080973873409228846) (lf 1876069) (lf 1876069))) (node (node (lf 9740205138888510980100) (lf 3490125) (lf 891813891691561016) (lf 9740205138888510980100)) (node (lf 1053937981793255562) (lf 963870381587324982) (lf 17181573200) (lf 1053937981793255562)) (node (lf 1663051) (lf 98966515908636) (lf 1663051) (lf 1663051)) (node (lf 7315742797) (lf 9371900852629469298742) (lf 7315742797) (lf 7315742797))) (node (node (lf 6420178585566483398790) (lf 3539325) (lf 1152999579059339272) (lf 6420178585566483398790)) (node (lf 16308953267) (lf 131956428505123) (lf 16308953267) (lf 16308953267)) (node (lf 1531270608053633044) (lf 16107421726) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16577880275) (lf 698136016694919176) (lf 16577880275) (lf 16577880275))) (node (node (lf 117108525703317) (lf 1144003925751349272) (lf 127552744914956) (lf 117108525703317)) (node (lf 106115288703129) (lf 6715425569931664982032) (lf 106115288703129) (lf 106115288703129)) (node (lf 1728715) (lf 12080218164) (lf 1728715) (lf 1728715)) (node (lf 1720444884563509310) (lf 792718756098211854) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 1597587) (lf 3506477) (lf 747687708499165220) (lf 1597587)) (node (lf 10551816850382935736334) (lf 15033172035) (lf 107763145932836) (lf 10551816850382935736334)) (node (lf 954873085387358340) (lf 810731500911099928) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906676933) (lf 1144046258425413678) (lf 15906676933) (lf 15906676933))) (node (node (lf 1006739467) (lf 3539291) (lf 1130533261996294212) (lf 1006739467)) (node (lf 26941189316623) (lf 963875879145439267) (lf 1153018272770555942) (lf 26941189316623)) (node (lf 16040730827) (lf 8264925057125391384604) (lf 16040730827) (lf 16040730827)) (node (lf 140203907735787) (lf 131954280857664) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 79724190736521) (lf 878297594512916496) (lf 101164197019656) (lf 79724190736521)) (node (lf 103916265447589) (lf 7822104113566684741648) (lf 103916265447589) (lf 103916265447589)) (node (lf 65427317907527) (lf 9371756724247253647390) (lf 65427317907527) (lf 65427317907527)) (node (lf 69826975260759) (lf 1130512367248523272) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 47832447000599) (lf 85767007526940) (lf 108861181181966) (lf 47832447000599)) (node (lf 1564843) (lf 9371810759746200797200) (lf 1564843) (lf 1564843)) (node (lf 8523603999) (lf 123158187999296) (lf 8523603999) (lf 8523603999)) (node (lf 17248821441) (lf 738675560972320788) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10000375941) (lf 3391803) (lf 792724804284579878) (lf 10000375941)) (node (lf 1368227) (lf 95662612439086) (lf 107763951239216) (lf 1368227)) (node (lf 57729259987013) (lf 9371810764144247308312) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 8265042163909842763828) (lf 6912794663) (lf 6912794663))) (node (node (lf 5167620109) (lf 3211625) (lf 1130537660177088582) (lf 5167620109)) (node (lf 131403384938639) (lf 131954818703432) (lf 1153035865627951152) (lf 131403384938639)) (node (lf 1071971074081079438) (lf 864776895462899740) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 141303419363565) (lf 7896161336625625464904) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1543675923) (lf 1143993478645571600) (lf 7674674271766769500168) (lf 1543675923)) (node (lf 65424767508519) (lf 9371648630159615164432) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430150857) (lf 7822320294045380313118) (lf 14430150857) (lf 14430150857)) (node (lf 140204310192311) (lf 1130485979237498892) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 100615985488007) (lf 783713199668355102) (lf 108861583835156) (lf 100615985488007)) (node (lf 8523358271) (lf 5829873772398985314328) (lf 8523358271) (lf 8523358271)) (node (lf 23623114832) (lf 16107864148) (lf 23623114832) (lf 23623114832)) (node (lf 3178761) (lf 10066550806) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4765048839) (lf 3293509) (lf 140748629696550) (lf 4765048839)) (node (lf 10847144907794593103878) (lf 954862087988478004) (lf 108864805060676) (lf 10847144907794593103878)) (node (lf 128107132035271) (lf 1080987066072563736) (lf 128107132035271) (lf 128107132035271)) (node (lf 197919140266056) (lf 7822284278442500816950) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 81604190059559036492267526) (lf 3162487) (lf 1130538761970434152) (lf 81604190059559036492267526)) (node (lf 105564995960976) (lf 139646433067075) (lf 1153051260133146692) (lf 105564995960976)) (node (lf 16174948497) (lf 8265096193911231774748) (lf 16174948497) (lf 16174948497)) (node (lf 141303419314353) (lf 139654083887180) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 29139004497941) (lf 864774695835664408) (lf 8707908112678497615880) (lf 29139004497941)) (node (lf 9076653869361651925142) (lf 109960827043856) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1646745) (lf 1080987066475216926) (lf 1646745) (lf 1646745)) (node (lf 2105577) (lf 1044920335097200652) (lf 2105577) (lf 2105577))) (node (node (lf 1261038683667218452) (lf 86866519416862) (lf 8560226080294565445652) (lf 1261038683667218452)) (node (lf 17114325151) (lf 6715326495137909162008) (lf 17114325151) (lf 17114325151)) (node (lf 106994141370981130044981282) (lf 7379517380278345973806) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277077) (lf 11006148635) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138821) (lf 3178789) (lf 15838576667) (lf 1138821)) (node (lf 1269899) (lf 13423108168) (lf 7674728322658879438870) (lf 1269899)) (node (lf 1614019) (lf 6641611576436974796824) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 1008901980485681198) (lf 7047258149) (lf 7047258149))) (node (node (lf 84122371432583) (lf 3375445) (lf 1130531062167699512) (lf 84122371432583)) (node (lf 3288637453) (lf 131954483052598) (lf 17181769832) (lf 3288637453)) (node (lf 44535388921925) (lf 10469605404) (lf 44535388921925) (lf 44535388921925)) (node (lf 893005) (lf 1080987068085829686) (lf 893005) (lf 893005))) (node (node (lf 44531361898509) (lf 3441023) (lf 7674512142180183867400) (lf 44531361898509)) (node (lf 31339638579221) (lf 1144037459110920259) (lf 31339638579221) (lf 31339638579221)) (node (lf 117112149942421) (lf 783713201681711134) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852679253) (lf 10402988040) (lf 7852679253) (lf 7852679253))) (node (node (lf 117108525670533) (lf 10940022812) (lf 17181016076) (lf 117108525670533)) (node (lf 864792845495992472) (lf 9371756716550672252944) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1663131) (lf 16107601972) (lf 1663131) (lf 1663131)) (node (lf 9445881521099734106302) (lf 891797947900542990) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1409359877) (lf 3195187) (lf 882795697320525860) (lf 1409359877)) (node (lf 86441664369572064459407374) (lf 1966275) (lf 134151425392676) (lf 86441664369572064459407374)) (node (lf 1630279) (lf 7084369463003828371480) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 7896026217641687826484) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624254603) (lf 3440993) (lf 1130537660042870852) (lf 13624254603)) (node (lf 61026049777679) (lf 1008911876090257472) (lf 8560226090190170095654) (lf 61026049777679)) (node (lf 14027382927) (lf 7379508363183486566428) (lf 14027382927) (lf 14027382927)) (node (lf 16175194343) (lf 1080980471687053376) (lf 16175194343) (lf 16175194343))) (node (node (lf 114908697059465) (lf 900799095143686160) (lf 127552476479496) (lf 114908697059465)) (node (lf 134702322458773) (lf 9371630615761105649680) (lf 134702322458773) (lf 134702322458773)) (node (lf 12618104422856248672278) (lf 7896026205547059920926) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 69826975031351) (lf 1130531058946473992) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 84023517546404981246148614) (lf 954848888547205148) (lf 7674593210272011567118) (lf 84023517546404981246148614)) (node (lf 1466523) (lf 9371846788543219826704) (lf 1466523) (lf 1466523)) (node (lf 15101321375) (lf 116561655005256) (lf 15101321375) (lf 15101321375)) (node (lf 3187075) (lf 882790749048438804) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 891803996086911014) (lf 13221666949)) (node (lf 6778429477) (lf 1008901980485607470) (lf 129754184122416) (lf 6778429477)) (node (lf 57729259986953) (lf 9371846792941266337816) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 1008905279020564532) (lf 15638257831) (lf 15638257831))) (node (node (lf 702640716170477700) (lf 3162479) (lf 1130531063778312272) (lf 702640716170477700)) (node (lf 8781505959783715651726) (lf 116559171977292) (lf 8560172056890246201400) (lf 8781505959783715651726)) (node (lf 1712209) (lf 1080969474154692636) (lf 1712209) (lf 1712209)) (node (lf 132507192074449) (lf 1080987069293789256) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 82814444134824463330082835) (lf 10939990040) (lf 7305793433487435923464) (lf 82814444134824463330082835)) (node (lf 65424633258007) (lf 6715326490739862650896) (lf 65424633258007) (lf 65424633258007)) (node (lf 1843415) (lf 954849988058906654) (lf 1843415) (lf 1843415)) (node (lf 2023669) (lf 1130493675819008012) (lf 2023669) (lf 2023669))) (node (node (lf 6715326495144419672198) (lf 810734798842003486) (lf 134150351650836) (lf 6715326495144419672198)) (node (lf 4228243487) (lf 6715317487938654404632) (lf 4228243487) (lf 4228243487)) (node (lf 15101305041) (lf 139652339056726) (lf 15101305041) (lf 15101305041)) (node (lf 3293449) (lf 747682760361295894) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355786375) (lf 3227975) (lf 891809493645049904) (lf 13355786375)) (node (lf 127005875364007) (lf 1008913530995081268) (lf 135253084520516) (lf 127005875364007)) (node (lf 128106595147913) (lf 6420178592157042720796) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257865) (lf 9371810780636921724982) (lf 15638257865) (lf 15638257865))) (node (node (lf 87420906365063) (lf 3277175) (lf 140754334613612) (lf 87420906365063)) (node (lf 131954281685136) (lf 1008922871206674499) (lf 9076734941847163109446) (lf 131954281685136)) (node (lf 5839167571) (lf 1080981568782778396) (lf 5839167571) (lf 5839167571)) (node (lf 9445818464107210014896) (lf 1080987070099095636) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 46731190509573) (lf 89620398833688) (lf 1153051256106614792) (lf 46731190509573)) (node (lf 1515577) (lf 123154966773776) (lf 1515577) (lf 1515577)) (node (lf 778267) (lf 100067235512366) (lf 778267) (lf 778267)) (node (lf 1153056760913526968) (lf 1130534357749841932) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 101715094462613) (lf 963857187447529502) (lf 90170020102166) (lf 101715094462613)) (node (lf 175926223028280) (lf 7822131139562495524888) (lf 175926223028280) (lf 175926223028280)) (node (lf 1876163) (lf 8264961095818015064110) (lf 1876163) (lf 1876163)) (node (lf 3326231) (lf 16845684774) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 16846274670) (lf 1138823)) (node (lf 156132597514252) (lf 1335372) (lf 8707800033984021921814) (lf 156132597514252)) (node (lf 1613893) (lf 783709903146827800) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 8265096203806836424750) (lf 7852564549) (lf 7852564549))) (node (node (lf 110511187435657) (lf 3359063) (lf 891820483057057819) (lf 110511187435657)) (node (lf 1351106279309082636) (lf 900825489529700416) (lf 135255903092846) (lf 1351106279309082636)) (node (lf 59928820162573) (lf 16107405340) (lf 59928820162573) (lf 59928820162573)) (node (lf 16108069098) (lf 7822320312737077985344) (lf 16108069098) (lf 16108069098))) (node (node (lf 26939175837705) (lf 10939367491) (lf 82472499068936) (lf 26939175837705)) (node (lf 64324987412501) (lf 5829855753602429288464) (lf 64324987412501) (lf 64324987412501)) (node (lf 16443416725) (lf 1080959578684112926) (lf 16443416725) (lf 16443416725)) (node (lf 7852564533) (lf 747682759421771784) (lf 7852564533) (lf 7852564533))) (node (node (lf 7822230220957885309074) (lf 810733698323603484) (lf 8707800028486463782924) (lf 7822230220957885309074)) (node (lf 417835) (lf 8264961079325340647440) (lf 417835) (lf 417835)) (node (lf 14832803997) (lf 116560447045686) (lf 14832803997) (lf 14832803997)) (node (lf 17249067249) (lf 1130533258372415502) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 4630618117) (lf 3522869) (lf 1130531060825522212) (lf 4630618117)) (node (lf 999903581552459918) (lf 17047249022) (lf 107763280150566) (lf 999903581552459918)) (node (lf 14430052551) (lf 1080963976328036376) (lf 14430052551) (lf 14430052551)) (node (lf 7986815079) (lf 7379562419573154644020) (lf 7986815079) (lf 7986815079))) (node (node (lf 1155085) (lf 3539297) (lf 936857579513495579) (lf 1155085)) (node (lf 97318524510375) (lf 1144019866924638272) (lf 1153035864956862502) (lf 97318524510375)) (node (lf 16040681671) (lf 9371756723147742019612) (lf 16040681671) (lf 16040681671)) (node (lf 16175194287) (lf 9371909865326282195008) (lf 16175194287) (lf 16175194287))) (node (node (lf 114910844559501) (lf 107212048007184) (lf 8707601867903835865096) (lf 114910844559501)) (node (lf 9002839869819446395028) (lf 6641530507245635469328) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967038151) (lf 7379562407478526738462) (lf 14967038151) (lf 14967038151)) (node (lf 16577880247) (lf 1130537656016338952) (lf 16577880247) (lf 16577880247))) (node (node (lf 87421443301511) (lf 131951864864796) (lf 8707908115977032499214) (lf 87421443301511)) (node (lf 9224227824150015983770) (lf 1143993478645645328) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2089183) (lf 139651399532616) (lf 2089183) (lf 2089183)) (node (lf 3260675) (lf 1130517865612050452) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1543577607) (lf 3473729) (lf 1044926383417786406) (lf 1543577607)) (node (lf 125356406513826) (lf 819754099167117364) (lf 17181311024) (lf 125356406513826)) (node (lf 57729796874249) (lf 131951596503064) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 1080980470881746996) (lf 16577781927) (lf 16577781927))) (node (node (lf 85771571798148) (lf 3285391) (lf 1107999867945271376) (lf 85771571798148)) (node (lf 4362477615) (lf 123156241842252) (lf 8707800052675719594040) (lf 4362477615)) (node (lf 53331750363153) (lf 1080973872201269276) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507191877809) (lf 1008922871206674508) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14161207443) (lf 810737553325326360) (lf 1153029265873731592) (lf 14161207443)) (node (lf 93696104730988573316399126) (lf 7822131135164449013776) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101239497) (lf 1144001175227039774) (lf 15101239497) (lf 15101239497)) (node (lf 2023657) (lf 1130500272888872972) (lf 2023657) (lf 2023657))) (node (node (lf 7896026205551489900678) (lf 878301993499017246) (lf 8707655917696434176020) (lf 7896026205551489900678)) (node (lf 12953575599) (lf 7822122132363240767512) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564942032) (lf 6715425586424339398702) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3293455) (lf 891797948437413910) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11208417415) (lf 3375433) (lf 1044931880975925296) (lf 11208417415)) (node (lf 1035927981061849222) (lf 1144013269854871604) (lf 129755660517446) (lf 1035927981061849222)) (node (lf 15638012101) (lf 7379409283991684235292) (lf 15638012101) (lf 15638012101)) (node (lf 7449976939) (lf 954863182198439990) (lf 7449976939) (lf 7449976939))) (node (node (lf 11745239183) (lf 3187075) (lf 1130538762775740532) (lf 11745239183)) (node (lf 7717953587) (lf 1144030866671910996) (lf 8707908152260916215888) (lf 7717953587)) (node (lf 14430150867) (lf 1144046257217454108) (lf 14430150867) (lf 14430150867)) (node (lf 9445818463007429755056) (lf 9371954913417183887446) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 86321931657363) (lf 963853888912908312) (lf 81373255860236) (lf 86321931657363)) (node (lf 35737953542169) (lf 6715398548333900709904) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810643) (lf 116559910174766) (lf 1810643) (lf 1810643)) (node (lf 25502318700) (lf 140754333827084) (lf 25502318700) (lf 25502318700))) (node (node (lf 12416393367) (lf 131952335372318) (lf 114359276273686) (lf 12416393367)) (node (lf 141300197695665) (lf 9371657641756916432920) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892547) (lf 7822284274044454305838) (lf 1892547) (lf 1892547)) (node (lf 3375389) (lf 12349300792) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 286725) (lf 3522845) (lf 13288128539) (lf 286725)) (node (lf 1269787) (lf 1144021518340046878) (lf 17181098006) (lf 1269787)) (node (lf 1153027620231119024) (lf 109961363914776) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1990851) (lf 900815588086579246) (lf 1990851) (lf 1990851))) (node (node (lf 40133315338247) (lf 3391821) (lf 140754334122032) (lf 40133315338247)) (node (lf 876587) (lf 900819985864613942) (lf 129756331606096) (lf 876587)) (node (lf 128107132035209) (lf 1080950782456741916) (lf 128107132035209) (lf 128107132035209)) (node (lf 1941613) (lf 7896161326730020814902) (lf 1941613) (lf 1941613))) (node (node (lf 10671480967) (lf 3441021) (lf 1152998479547695112) (lf 10671480967)) (node (lf 12148170899) (lf 131955758227542) (lf 8781713156148537688168) (lf 12148170899)) (node (lf 1744981) (lf 116558836432926) (lf 1744981) (lf 1744981)) (node (lf 13651122103080490516530) (lf 138004547862555) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 117110136283283) (lf 131951596429336) (lf 101164465455116) (lf 117110136283283)) (node (lf 106115288719513) (lf 8264925050528321617936) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827019) (lf 100067638165556) (lf 1827019) (lf 1827019)) (node (lf 69826975227999) (lf 738675560569667598) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 1335435) (lf 3375405) (lf 2097179) (lf 1335435)) (node (lf 990895282651873420) (lf 14362894422) (lf 8707908120375079010326) (lf 990895282651873420)) (node (lf 97926681115941660810297348) (lf 9371729699350954491928) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 9371909855430677545006) (lf 15638241477) (lf 15638241477))) (node (node (lf 900803498022609030) (lf 3391835) (lf 1130517868833275972) (lf 900803498022609030)) (node (lf 1433647) (lf 954868685058244672) (lf 1153012775078117412) (lf 1433647)) (node (lf 12249124496039062568972) (lf 783712102170083356) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 69826438291503) (lf 954868679756578880) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10035389090457605750796) (lf 10939924496) (lf 1153003977105915912) (lf 10035389090457605750796)) (node (lf 11363716797751741530132) (lf 7084234350616960499728) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1761367) (lf 7896017198347805163550) (lf 1761367) (lf 1761367)) (node (lf 16443416757) (lf 882790748243132424) (lf 16443416757) (lf 16443416757))) (node (node (lf 30238247673875) (lf 864776894858919964) (lf 91268994875406) (lf 30238247673875)) (node (lf 1548443) (lf 7822284257551779889168) (lf 1548443) (lf 1548443)) (node (lf 6510338079) (lf 12885524544) (lf 6510338079) (lf 6510338079)) (node (lf 141304358772929) (lf 698140415546802196) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 10000343173) (lf 3211577) (lf 1130537657895387172) (lf 10000343173)) (node (lf 352291) (lf 900815593925050414) (lf 135251071254566) (lf 352291)) (node (lf 8486466154191170060422) (lf 7896071238244798824472) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927719) (lf 9371810779537410097204) (lf 7449927719) (lf 7449927719))) (node (node (lf 42333143965709) (lf 3309923) (lf 1130533262130511942) (lf 42333143965709)) (node (lf 105015240155279) (lf 954873077803057219) (lf 8707800048277673082928) (lf 105015240155279)) (node (lf 16040845455) (lf 8264961085922410414108) (lf 16040845455) (lf 16040845455)) (node (lf 17114718383) (lf 963880277192048712) (lf 17114718383) (lf 17114718383))) (node (node (lf 936845489248256140) (lf 131951059558416) (lf 1153018270757289992) (lf 936845489248256140)) (node (lf 31339772796951) (lf 7822122127965194256400) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804116066455) (lf 1080969474288910366) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577650871) (lf 698139315498287116) (lf 16577650871) (lf 16577650871))) (node (node (lf 100615985488019) (lf 10940039198) (lf 96766955749396) (lf 100615985488019)) (node (lf 4362592311) (lf 1080987065535692816) (lf 4362592311) (lf 4362592311)) (node (lf 193520556818512) (lf 17046683724) (lf 193520556818512) (lf 193520556818512)) (node (lf 3449251) (lf 1130534358286712852) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764852231) (lf 3195205) (lf 1130537658029604902) (lf 4764852231)) (node (lf 56628540203047) (lf 900827139937992756) (lf 130854232637496) (lf 56628540203047)) (node (lf 128106595147973) (lf 8265105198911463276568) (lf 128106595147973) (lf 128106595147973)) (node (lf 197919140266084) (lf 9371954894725486215220) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 25840603766799) (lf 3178869) (lf 1071984265065775208) (lf 25840603766799)) (node (lf 132504104607919) (lf 16106750019) (lf 8707800059272789360708) (lf 132504104607919)) (node (lf 14027399313) (lf 131951864938524) (lf 14027399313) (lf 14027399313)) (node (lf 141303419347121) (lf 1144031961552699468) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 29139004465171) (lf 878301993096364056) (lf 8560226073697495678984) (lf 29139004465171)) (node (lf 135801968320663) (lf 98965710602256) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843401) (lf 8265105202209998159902) (lf 1843401) (lf 1843401)) (node (lf 2007273) (lf 1130512367516958732) (lf 2007273) (lf 2007273))) (node (node (lf 31337759301641) (lf 900827138461597726) (lf 8560172037099036901396) (lf 31337759301641)) (node (lf 17114325175) (lf 86871619387416) (lf 17114325175) (lf 17114325175)) (node (lf 942187) (lf 1080962878292787246) (lf 942187) (lf 942187)) (node (lf 3522833) (lf 1071941933532561430) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 286739) (lf 3473695) (lf 16846028880) (lf 286739)) (node (lf 1286299) (lf 13087719478) (lf 7305739397988488773654) (lf 1286299)) (node (lf 581699) (lf 123155503644696) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 9371846805035894243374) (lf 7315726437) (lf 7315726437))) (node (node (lf 9740205143286557491204) (lf 3244369) (lf 1130512370469748792) (lf 9740205143286557491204)) (node (lf 7315267627) (lf 963877534855512118) (lf 129757942218856) (lf 7315267627)) (node (lf 12175328511995280900106) (lf 100066027552796) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7315693645) (lf 8265105215404137693238) (lf 7315693645) (lf 7315693645))) (node (node (lf 1187857) (lf 3359103) (lf 81372987424776) (lf 1187857)) (node (lf 8929043885775664726162) (lf 131956429054048) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1531287650685304852) (lf 139648580960286) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16577880243) (lf 1130481580922486792) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516071190661) (lf 1143997876692082712) (lf 129751768203276) (lf 99516071190661)) (node (lf 12953526453) (lf 7084360451406527102992) (lf 12953526453) (lf 12953526453)) (node (lf 2056403) (lf 116560312827956) (lf 2056403) (lf 2056403)) (node (lf 1720444884026638398) (lf 828747553117241358) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 7158066364012550996100) (lf 3359023) (lf 1130500274499485732) (lf 7158066364012550996100)) (node (lf 10551960965571011592206) (lf 15033983072) (lf 114360215797796) (lf 10551960965571011592206)) (node (lf 1026930679425286276) (lf 8264952076524132401176) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676901) (lf 7084369478396991160372) (lf 15906676901) (lf 15906676901))) (node (node (lf 5033287691) (lf 3318163) (lf 1071964473856475204) (lf 5033287691)) (node (lf 61026184060967) (lf 963875884313002048) (lf 7674674288259443916838) (lf 61026184060967)) (node (lf 14027415695) (lf 1080959578549895196) (lf 14027415695) (lf 14027415695)) (node (lf 16175194347) (lf 1144019866924712000) (lf 16175194347) (lf 16175194347))) (node (node (lf 97316511015053) (lf 810727102260609040) (lf 107761266884616) (lf 97316511015053)) (node (lf 103916265447573) (lf 7895891089861657165840) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426780905495) (lf 7084369466302363254814) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975260727) (lf 936833943771676680) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 30238650327059) (lf 85767007789084) (lf 114358739402766) (lf 30238650327059)) (node (lf 1564827) (lf 900799095412162576) (lf 1564827) (lf 1564827)) (node (lf 15101321431) (lf 16107700288) (lf 15101321431) (lf 15101321431)) (node (lf 141303419248833) (lf 1130493676355878932) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 11074117765) (lf 3473723) (lf 1130504672680280102) (lf 11074117765)) (node (lf 1400995) (lf 107214061273134) (lf 108863462883376) (lf 1400995)) (node (lf 40136939708425) (lf 900803493458673688) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 1080973873811882036) (lf 16040927463) (lf 16040927463))) (node (node (lf 86321394720907) (lf 3260777) (lf 1130538759688732742) (lf 86321394720907)) (node (lf 7010555477762724118670) (lf 1144024264971190339) (lf 9003074054247129382960) (lf 7010555477762724118670)) (node (lf 1071978771065159822) (lf 7822284264148849655836) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 132507192107217) (lf 8265096218100487585864) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3422724115) (lf 702645109250031640) (lf 8560117987306438590472) (lf 3422724115)) (node (lf 65424767508503) (lf 86871082516496) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761493) (lf 7896107270340352737310) (lf 1761493) (lf 1761493)) (node (lf 9372058511608756486326) (lf 10403020812) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118208171532423) (lf 783715955963707422) (lf 114359142055956) (lf 118208171532423)) (node (lf 4228309039) (lf 85772107743256) (lf 4228309039) (lf 4228309039)) (node (lf 15101321425) (lf 139652204838996) (lf 15101321425) (lf 15101321425)) (node (lf 3211529) (lf 10403102742) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9597689991) (lf 3342661) (lf 140754334040102) (lf 9597689991)) (node (lf 10847144912192639614982) (lf 954862082686738484) (lf 114362363281476) (lf 10847144912192639614982)) (node (lf 114912455614601) (lf 9371954879332323426328) (lf 114912455614601) (lf 114912455614601)) (node (lf 197919140249672) (lf 7896071254737473241142) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 9961448974183116652550) (lf 3211639) (lf 140754334580840) (lf 9961448974183116652550)) (node (lf 131954281685166) (lf 139651063988300) (lf 1153055658179723332) (lf 131954281685166)) (node (lf 132505178546321) (lf 1080980469271134236) (lf 132505178546321) (lf 132505178546321)) (node (lf 132506789224625) (lf 8265105231896812109908) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 46731190542357) (lf 878307490654584856) (lf 1153049057083326472) (lf 46731190542357)) (node (lf 9076626847213796245654) (lf 9664299024) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008923978503880856) (lf 9371954882630858309662) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 17248886969) (lf 1130531059214909452) (lf 17248886969) (lf 17248886969))) (node (node (lf 1261038683667218440) (lf 107212987531294) (lf 8707800032884510294036) (lf 1261038683667218440)) (node (lf 1581121) (lf 7084261376612771282968) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 819750794793762862) (lf 1892581) (lf 1892581)) (node (lf 3162391) (lf 11007123492) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 15838961772) (lf 1204357)) (node (lf 1286173) (lf 13422362691) (lf 8560172038198548529174) (lf 1286173)) (node (lf 1630403) (lf 6715398552731947221016) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 131953072898094) (lf 7852630117) (lf 7852630117))) (node (node (lf 110510650499207) (lf 3391829) (lf 1130533261190987832) (lf 110510650499207)) (node (lf 7315267621) (lf 1144014371850010678) (lf 134156257230956) (lf 7315267621)) (node (lf 59928551710789) (lf 116558702215196) (lf 59928551710789) (lf 59928551710789)) (node (lf 131957302051044) (lf 9371954895824997842998) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 26939175854089) (lf 3506559) (lf 8559955857719852957704) (lf 26939175854089)) (node (lf 64325255864371) (lf 139654083887171) (lf 64325255864371) (lf 64325255864371)) (node (lf 14832804037) (lf 7822203200455068467230) (lf 14832804037) (lf 14832804037)) (node (lf 7852679221) (lf 16845438984) (lf 7852679221) (lf 7852679221))) (node (node (lf 117110136348821) (lf 10469531676) (lf 1153018271025725452) (lf 117110136348821)) (node (lf 516147) (lf 7084369458605781860368) (lf 516147) (lf 516147)) (node (lf 9224371956932425629850) (lf 105565330604086) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445881521099733975230) (lf 936833944174329870) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2483101701) (lf 3277107) (lf 891802896575283236) (lf 2483101701)) (node (lf 855771350710796430) (lf 17046683683) (lf 135250937036836) (lf 855771350710796430)) (node (lf 12027736550504451858498) (lf 819738700165857304) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 9003074085041038983332) (lf 8264961099116549947444) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11476787339) (lf 3473761) (lf 1130538759554515012) (lf 11476787339)) (node (lf 91276186993368266130636814) (lf 1008913531800387648) (lf 8707800042780114944038) (lf 91276186993368266130636814)) (node (lf 16040845521) (lf 810733699934355484) (lf 16040845521) (lf 16040845521)) (node (lf 132507192058031) (lf 9371900858127027437632) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 114910844559503) (lf 900827137522073616) (lf 129751499767816) (lf 114910844559503)) (node (lf 6936804533563976614036) (lf 5829873768000938803216) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12618104419007622332438) (lf 8264961087021922041886) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 13798700558169410289718) (lf 1130533257969762312) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 87421443301523) (lf 954870333855924252) (lf 1153018271159943182) (lf 87421443301523)) (node (lf 2056371) (lf 954842291477512208) (lf 2056371) (lf 2056371)) (node (lf 1827031) (lf 117661166649416) (lf 1827031) (lf 1827031)) (node (lf 3195139) (lf 891797948303196180) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221798021) (lf 3375425) (lf 1130512369261789222) (lf 13221798021)) (node (lf 10773348927598900822020) (lf 131953073610798) (lf 130853695766576) (lf 10773348927598900822020)) (node (lf 57729796874309) (lf 954846689524023320) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 131953475551284) (lf 16040911047) (lf 16040911047))) (node (node (lf 79174300680324) (lf 3211631) (lf 1130533262801600592) (lf 79174300680324)) (node (lf 8781505959783715618958) (lf 116553870311491) (lf 8707746009480191049784) (lf 8781505959783715618958)) (node (lf 53331750395977) (lf 9371810766343270563868) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192074417) (lf 9371954905720602493000) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10134659219) (lf 10201096216) (lf 7674728314962298044424) (lf 10134659219)) (node (lf 65424633159703) (lf 7084261372214724771856) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101255833) (lf 963857187447865374) (lf 15101255833) (lf 15101255833)) (node (lf 16577896633) (lf 747682759690207244) (lf 16577896633) (lf 16577896633))) (node (node (lf 7895918115861830975622) (lf 878300893987373086) (lf 135249863294996) (lf 7895918115861830975622)) (node (lf 8523341871) (lf 7084252369413516525592) (lf 8523341871) (lf 8523341871)) (node (lf 17248821469) (lf 16107962464) (lf 17248821469) (lf 17248821469)) (node (lf 3326217) (lf 1130504671606538262) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10134610055) (lf 3260743) (lf 1130512369932877872) (lf 10134610055)) (node (lf 819750800901554310) (lf 131953476263988) (lf 17181474884) (lf 819750800901554310)) (node (lf 14027399365) (lf 6641539521041959993372) (lf 14027399365) (lf 14027399365)) (node (lf 16175145189) (lf 900819986133090358) (lf 16175145189) (lf 16175145189))) (node (node (lf 9731956871) (lf 3309943) (lf 1099009161364930670) (lf 9731956871)) (node (lf 1466419) (lf 1008922877850550356) (lf 1153035867104346182) (lf 1466419)) (node (lf 7718215763) (lf 9371909845535072895004) (lf 7718215763) (lf 7718215763)) (node (lf 8892402629997261095088) (lf 9371954912317672259668) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 46732801187861) (lf 83567984533528) (lf 78074720927756) (lf 46732801187861)) (node (lf 35737953558581) (lf 16107307024) (lf 35737953558581) (lf 35737953558581)) (node (lf 680011) (lf 105564793733166) (lf 680011) (lf 680011)) (node (lf 2089211) (lf 1098963530625744908) (lf 2089211) (lf 2089211))) (node (node (lf 10268893333) (lf 963857187447791646) (lf 96767089967126) (lf 10268893333)) (node (lf 175926223028272) (lf 7895918115857467949080) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876131) (lf 1080963977804431406) (lf 1876131) (lf 1876131)) (node (lf 3408153) (lf 11811553307) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204359) (lf 3211559) (lf 16846323828) (lf 1204359)) (node (lf 103914386137229) (lf 1597516) (lf 8781587010278994346006) (lf 103914386137229)) (node (lf 46734412161093) (lf 7822203197156533583896) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 1080980470479093806) (lf 7852564517) (lf 7852564517))) (node (node (lf 684626317392527492) (lf 3408215) (lf 891820488761327684) (lf 684626317392527492)) (node (lf 1351139265060618276) (lf 900827140743299136) (lf 17181818990) (lf 1351139265060618276)) (node (lf 59928551661581) (lf 139648446742556) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906717924) (lf 7896107289032050409536) (lf 15906717924) (lf 15906717924))) (node (node (lf 44531361882121) (lf 684626312694005776) (lf 7231799291609604079624) (lf 44531361882121)) (node (lf 31339638464533) (lf 83572547584016) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007206597) (lf 9371729702649489375262) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852433461) (lf 1130494775062216712) (lf 7852433461) (lf 7852433461))) (node (node (lf 7822230218758660702340) (lf 810733699330375708) (lf 1153035863212032012) (lf 7822230218758660702340)) (node (lf 1414164371210584090) (lf 1080963975791165456) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 123160135106716) (lf 117659958689846) (lf 123160135106716) (lf 123160135106716)) (node (lf 17249067233) (lf 1071941932995690510) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 2483200005) (lf 3359031) (lf 1130533259848810532) (lf 2483200005)) (node (lf 8191210140077751713934) (lf 819750800632234030) (lf 108862791794726) (lf 8191210140077751713934)) (node (lf 15503794375) (lf 9371765728147973521432) (lf 15503794375) (lf 15503794375)) (node (lf 7047274567) (lf 864790089602433076) (lf 7047274567) (lf 7047274567))) (node (node (lf 1140957195) (lf 3162467) (lf 936857584546742342) (lf 1140957195)) (node (lf 97318524510351) (lf 1144021520621748288) (lf 8707908129171172032550) (lf 97318524510351)) (node (lf 13624729743) (lf 7084369465202851627036) (lf 13624729743) (lf 13624729743)) (node (lf 17114718443) (lf 1080987068756918336) (lf 17114718443) (lf 17114718443))) (node (node (lf 114910844559497) (lf 954842291477438480) (lf 1153011673687425032) (lf 114910844559497)) (node (lf 9002857884217955877012) (lf 6715317483540607893520) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16577650887) (lf 864777994974527518) (lf 16577650887) (lf 16577650887)) (node (lf 17114783975) (lf 1130538755527983112) (lf 17114783975) (lf 17114783975))) (node (node (lf 100615985504407) (lf 131954482839580) (lf 82473304375316) (lf 100615985504407)) (node (lf 12953559221) (lf 8265096187314162008080) (lf 12953559221) (lf 12953559221)) (node (lf 1826975) (lf 14227767372) (lf 1826975) (lf 1826975)) (node (lf 3293443) (lf 1044920335634071572) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3506497) (lf 1130531060959739942) (lf 2617319431)) (node (lf 125355399856260) (lf 878301994975412276) (lf 107764488110136) (lf 125355399856260)) (node (lf 12101532530700077023300) (lf 1143997876692156440) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15503777959) (lf 8265105214304626065460) (lf 15503777959) (lf 15503777959))) (node (node (lf 1171471) (lf 3309935) (lf 1130538760359821392) (lf 1171471)) (node (lf 3288719377) (lf 123151745384515) (lf 7674737355146901635140) (lf 3288719377)) (node (lf 1513254010118275088) (lf 9371846795140289593372) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 141303419347177) (lf 131955623100492) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7748434236364146507923) (lf 810731500307120152) (lf 7674737322161552801800) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 8264852992934283558928) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843413) (lf 7896161313535881281566) (lf 1843413) (lf 1843413)) (node (lf 16577798329) (lf 828747552983023628) (lf 16577798329) (lf 16577798329))) (node (node (lf 7896026205551422750854) (lf 864780749256523806) (lf 7674674278363839266836) (lf 7896026205551422750854)) (node (lf 12953575583) (lf 7895909108658213191704) (lf 12953575583) (lf 12953575583)) (node (lf 843877) (lf 7084360467899201519662) (lf 843877) (lf 843877)) (node (lf 3326223) (lf 936833944711200790) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13355901063) (lf 3457353) (lf 1130531061630828592) (lf 13355901063)) (node (lf 8486322024707295297670) (lf 1144021519816441908) (lf 134153707094086) (lf 8486322024707295297670)) (node (lf 13490495625) (lf 711654508132024348) (lf 13490495625) (lf 13490495625)) (node (lf 7449960523) (lf 963870381587398710) (lf 7449960523) (lf 7449960523))) (node (node (lf 96217938911371) (lf 3219847) (lf 140754334679156) (lf 96217938911371)) (node (lf 3691405331) (lf 1008923970718318627) (lf 9076843033735778336848) (lf 3691405331)) (node (lf 14295916691) (lf 95668115193886) (lf 14295916691) (lf 14295916691)) (node (lf 7986913395) (lf 1144046261780856928) (lf 7986913395) (lf 7986913395))) (node (node (lf 99516071190675) (lf 963877532842246168) (lf 82472767504396) (lf 99516071190675)) (node (lf 1405154423445291032) (lf 7084333429808762830864) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1810635) (lf 117659421818926) (lf 1810635) (lf 1810635)) (node (lf 3113076) (lf 698140415144149006) (lf 3113076) (lf 3113076))) (node (node (lf 10268876937) (lf 131951999082526) (lf 127553416003606) (lf 10268876937)) (node (lf 869299194305118384) (lf 95667712540696) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892515) (lf 7896071250339426730030) (lf 1892515) (lf 1892515)) (node (lf 3391773) (lf 16845832248) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 548869) (lf 3359007) (lf 13288824902) (lf 548869)) (node (lf 237595) (lf 11678277678) (lf 7674593214670058078230) (lf 237595)) (node (lf 1153027620096901296) (lf 10201169944) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1990819) (lf 7822320302841473335342) (lf 1990819) (lf 1990819))) (node (node (lf 40133852274697) (lf 3440973) (lf 882806692436803640) (lf 40133852274697)) (node (lf 11745452171) (lf 100066497495094) (lf 130855843250256) (lf 11745452171)) (node (lf 15638012041) (lf 9371657643955939688476) (lf 15638012041) (lf 15638012041)) (node (lf 7315742797) (lf 8265096208204882935862) (lf 7315742797) (lf 7315742797))) (node (node (lf 11745222791) (lf 3473789) (lf 78074452492296) (lf 11745222791)) (node (lf 16308936883) (lf 1144031961552699459) (lf 9003074085033454960744) (lf 16308936883)) (node (lf 64327135043605) (lf 117658348077086) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 698134917183275016) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321931657349) (lf 131954482806808) (lf 107761535320076) (lf 86321931657349)) (node (lf 12953526455) (lf 1080959577744588816) (lf 12953526455) (lf 12953526455)) (node (lf 2056415) (lf 105565196386356) (lf 2056415) (lf 2056415)) (node (lf 69826975227967) (lf 747682759824424974) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 1597579) (lf 3391789) (lf 2097307) (lf 1597579)) (node (lf 8117414155484147122316) (lf 15033172003) (lf 1153049058022850582) (lf 8117414155484147122316)) (node (lf 97926681115943859833552900) (lf 7084360455804573614104) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241445) (lf 1080987067548958766) (lf 15638241445) (lf 15638241445))) (node (node (lf 900803498022609028) (lf 3440987) (lf 1044942876092203076) (lf 900803498022609028)) (node (lf 26941189349391) (lf 954868679756505152) (lf 8707908128071660404772) (lf 26941189349391)) (node (lf 12249124497688531337228) (lf 7822203199355556839452) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1648386740300103782) (lf 963875879145537600) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 10035389090457605750792) (lf 13087408144) (lf 90169080578056) (lf 10035389090457605750792)) (node (lf 101716973740181) (lf 7379382255796850196496) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426781003847) (lf 8264952079822667284510) (lf 65426781003847) (lf 65426781003847)) (node (lf 1103514964915290292) (lf 1130511267736879112) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 30238650343447) (lf 900805692213452828) (lf 96766553096206) (lf 30238650343447)) (node (lf 2056381) (lf 8265006115321614434320) (lf 2056381) (lf 2056381)) (node (lf 8523604055) (lf 116561118134336) (lf 8523604055) (lf 8523604055)) (node (lf 17248952545) (lf 9932333076) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11074084997) (lf 3277113) (lf 1107975678689460260) (lf 11074084997)) (node (lf 417827) (lf 900815587818102830) (lf 17181229094) (lf 417827)) (node (lf 1646665) (lf 8265006119719660945432) (lf 1646665) (lf 1646665)) (node (lf 7986798663) (lf 7822320306140008218676) (lf 7986798663) (lf 7986798663))) (node (node (lf 5167521805) (lf 3342691) (lf 1071965573368102982) (lf 5167521805)) (node (lf 131403519221903) (lf 963880277192015939) (lf 9002947953457562779696) (lf 131403519221903)) (node (lf 1071978771065159878) (lf 9371765730346996776988) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 9372026984762366017710) (lf 131954817728584) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 936845489248256136) (lf 131954482741264) (lf 7231952413996934955016) (lf 936845489248256136)) (node (lf 65424767508531) (lf 8264843985735028801552) (lf 65424767508531) (lf 65424767508531)) (node (lf 9076798001593970114710) (lf 9371810767442782191646) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310421687) (lf 1130484879725854732) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 118208171532435) (lf 10603749406) (lf 101165002326036) (lf 118208171532435)) (node (lf 4362592303) (lf 9371954874934276915216) (lf 4362592303) (lf 4362592303)) (node (lf 23623114846) (lf 117661971955796) (lf 23623114846) (lf 23623114846)) (node (lf 3514795) (lf 1130537656821645332) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617434119) (lf 3227973) (lf 1107976778201088038) (lf 2617434119)) (node (lf 10846928735012479320070) (lf 98966985867316) (lf 135252279214136) (lf 10846928735012479320070)) (node (lf 110514274869385) (lf 1080981568514342936) (lf 110514274869385) (lf 110514274869385)) (node (lf 1621353597059760200) (lf 1144046258828066868) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 25840603750411) (lf 3277173) (lf 1130534363923857512) (lf 25840603750411)) (node (lf 132503030849681) (lf 16107724876) (lf 1153035866970128452) (lf 132503030849681)) (node (lf 16175079633) (lf 1144000075715411996) (lf 16175079633) (lf 16175079633)) (node (lf 132507057660081) (lf 131956428505164) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 46731190509587) (lf 864774695634100248) (lf 8707800026287440527368) (lf 46731190509587)) (node (lf 7010591510958326464662) (lf 100065222246416) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101141145) (lf 1080981568916996126) (lf 15101141145) (lf 15101141145)) (node (lf 16443580601) (lf 936833944040112140) (lf 16443580601) (lf 16443580601))) (node (node (lf 31337759285257) (lf 86866519154718) (lf 7674737328758622568468) (lf 31337759285257)) (node (lf 12819226783) (lf 6420178589958019465240) (lf 12819226783) (lf 12819226783)) (node (lf 876611) (lf 9371756733043346669614) (lf 876611) (lf 876611)) (node (lf 3391763) (lf 1107970730551590934) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490079) (lf 15570526312) (lf 77978150488493595035746308)) (node (lf 1302683) (lf 12886237248) (lf 7674674279463350894614) (lf 1302683)) (node (lf 614467) (lf 16107372568) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 954858784151928878) (lf 7852597349) (lf 7852597349))) (node (node (lf 9740205143287027277830) (lf 3195219) (lf 936849887965347896) (lf 9740205143287027277830)) (node (lf 2885984269) (lf 1008906378532118582) (lf 130857453863016) (lf 2885984269)) (node (lf 1925323) (lf 105563585773596) (lf 1925323) (lf 1925323)) (node (lf 893029) (lf 1080981570527608886) (lf 893029) (lf 893029))) (node (node (lf 9346855575561) (lf 3383707) (lf 7231790284410349322248) (lf 9346855575561)) (node (lf 1482805) (lf 131956428505155) (lf 1482805) (lf 1482805)) (node (lf 14295916741) (lf 7084333437505344225310) (lf 14295916741) (lf 14295916741)) (node (lf 9224480056519836713138) (lf 1130484879457419272) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117110136316053) (lf 1144021517937393688) (lf 134149814779916) (lf 117110136316053)) (node (lf 12416622745) (lf 810727102864588816) (lf 12416622745) (lf 12416622745)) (node (lf 1728667) (lf 117659824472116) (lf 1728667) (lf 1728667)) (node (lf 14093884494345342271550) (lf 882790748645785614) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1089541) (lf 3457327) (lf 828752501791981604) (lf 1089541)) (node (lf 10551960982613777399830) (lf 1966115) (lf 127554355527716) (lf 10551960982613777399830)) (node (lf 8412670170696942895236) (lf 1080962876816392216) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 7379517383576880857140) (lf 16443547845) (lf 16443547845))) (node (node (lf 9597722763) (lf 3375457) (lf 1130534361507938372) (lf 9597722763)) (node (lf 61026184060943) (lf 963875879145463872) (lf 7674728331454972461094) (lf 61026184060943)) (node (lf 14966988999) (lf 9371729701549977747484) (lf 14966988999) (lf 14966988999)) (node (lf 132507192090799) (lf 7896161332227578953792) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 114908697059469) (lf 819744752043212816) (lf 108860778528776) (lf 114908697059469)) (node (lf 101716973625493) (lf 8264825971336519286800) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248672326) (lf 7379517371482252951582) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 69826975162455) (lf 1130517864806744072) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 47830836371475) (lf 107212853313564) (lf 135249460641806) (lf 47830836371475)) (node (lf 2056383) (lf 7822320286348798918672) (lf 2056383) (lf 2056383)) (node (lf 1843423) (lf 139650862661696) (lf 1843423) (lf 1843423)) (node (lf 1157564758318907584) (lf 747682760227078164) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 13221601413) (lf 3506491) (lf 882796796832153638) (lf 13221601413)) (node (lf 1466531) (lf 963865983540813870) (lf 114361021104176) (lf 1466531)) (node (lf 57729796874311) (lf 7822320290746845429784) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577798375) (lf 954862082686812212) (lf 16577798375) (lf 16577798375))) (node (node (lf 86321394720901) (lf 3309929) (lf 140754334302278) (lf 86321394720901)) (node (lf 8781505959783715651750) (lf 1144024269602144328) (lf 1153051258790969392) (lf 8781505959783715651750)) (node (lf 1071978771065127054) (lf 7896071240443822080028) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 132507192107185) (lf 1080980472223924296) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3422740499) (lf 711652308504789016) (lf 8707691939896383438856) (lf 3422740499)) (node (lf 30239992635415) (lf 6420178585559972954128) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430150809) (lf 1080973872335487006) (lf 14430150809) (lf 14430150809)) (node (lf 17249001717) (lf 16845471756) (lf 17249001717) (lf 17249001717))) (node (node (lf 118209782210711) (lf 878297595452440606) (lf 127553281785876) (lf 118209782210711)) (node (lf 4228309023) (lf 6420169582758764707864) (lf 4228309023) (lf 4228309023)) (node (lf 17248821471) (lf 123159664394326) (lf 17248821471) (lf 17248821471)) (node (lf 3227913) (lf 16845553686) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10134560903) (lf 3162439) (lf 882802294390292528) (lf 10134560903)) (node (lf 88859811120685952352403462) (lf 963869282075697204) (lf 127556503011396) (lf 88859811120685952352403462)) (node (lf 15638012103) (lf 1144046256949018648) (lf 15638012103) (lf 15638012103)) (node (lf 16175145191) (lf 8265006136212335362102) (lf 16175145191) (lf 16175145191))) (node (node (lf 87420906365067) (lf 3228023) (lf 1130534364192292972) (lf 87420906365067)) (node (lf 131953275027600) (lf 963886874261880899) (lf 8560226107782356140102) (lf 131953275027600)) (node (lf 132506252353681) (lf 9371900838335818137628) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419117745) (lf 1080981572540874836) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 46732801155093) (lf 900803493190197272) (lf 8781713103371979554824) (lf 46732801155093)) (node (lf 9076653869361651826838) (lf 116557896908816) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778323) (lf 1144046257351671838) (lf 778323) (lf 778323)) (node (lf 2105529) (lf 1130533258238197772) (lf 2105529) (lf 2105529))) (node (node (lf 1261038683667202056) (lf 954849988058832926) (lf 8707908119275567382548) (lf 1261038683667202056)) (node (lf 1441187619047669808) (lf 7379409281792660979736) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925349) (lf 7822239238048180518958) (lf 1925349) (lf 1925349)) (node (lf 3211543) (lf 16845668388) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1335429) (lf 3260709) (lf 16846258284) (lf 1335429)) (node (lf 1279038238836817932) (lf 13423370312) (lf 8707745990788493377558) (lf 1279038238836817932)) (node (lf 1663171) (lf 7084333434206809341976) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 1144009971320061998) (lf 7315693637) (lf 7315693637))) (node (node (lf 84122371432581) (lf 3424597) (lf 1071957876786708536) (lf 84122371432581)) (node (lf 7315267597) (lf 1144014369366499382) (lf 135255768875116) (lf 7315267597)) (node (lf 59928820162629) (lf 117658213859356) (lf 59928820162629) (lf 59928820162629)) (node (lf 131957302051044) (lf 1144046258962284598) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 44531361898505) (lf 3539327) (lf 8707529810309797806088) (lf 44531361898505)) (node (lf 29140480991253) (lf 139654084452478) (lf 29140480991253) (lf 29140480991253)) (node (lf 16443416773) (lf 7895990176750040891422) (lf 16443416773) (lf 16443416773)) (node (lf 64329148440629) (lf 738675560167014408) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 6641530511650192507012) (lf 13087506460) (lf 7674737324360576057356) (lf 6641530511650192507012)) (node (lf 516139) (lf 819734302119346192) (lf 516139) (lf 516139)) (node (lf 15101305045) (lf 109963377180726) (lf 15101305045) (lf 15101305045)) (node (lf 9445881521099197104318) (lf 1044920335231418382) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4630585349) (lf 3326259) (lf 1130512369127571492) (lf 4630585349)) (node (lf 999886538786652302) (lf 17046986878) (lf 17181212708) (lf 999886538786652302)) (node (lf 12027736542807803314182) (lf 7896026202248525037592) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892455) (lf 1080963978207084596) (lf 1892455) (lf 1892455))) (node (node (lf 13624270987) (lf 3490145) (lf 140750642962500) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 131954280783936) (lf 9002947947960004640806) (lf 91277957943850287122169894)) (node (lf 14966988943) (lf 8264952078723155656732) (lf 14966988943) (lf 14966988943)) (node (lf 17114734831) (lf 8265105220901695832128) (lf 17114734831) (lf 17114734831))) (node (node (lf 97316510998665) (lf 79169937760272) (lf 135249057988616) (lf 97316510998665)) (node (lf 9002857885867424759972) (lf 85771570872336) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134471) (lf 1080963976730689566) (lf 14430134471) (lf 14430134471)) (node (lf 17114783987) (lf 1071941932593037320) (lf 17114783987) (lf 17114783987))) (node (node (lf 100615582834835) (lf 963856087936163868) (lf 8707800029585975410702) (lf 100615582834835)) (node (lf 1400987) (lf 1008885487811264528) (lf 1400987) (lf 1400987)) (node (lf 17114587351) (lf 123158724870216) (lf 17114587351) (lf 17114587351)) (node (lf 3219847) (lf 1130512368053829652) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 3408193) (lf 936839992360697894) (lf 1105927)) (node (lf 125906229436549) (lf 1144009973803499566) (lf 134152230699056) (lf 125906229436549)) (node (lf 44535120437257) (lf 963853888912982040) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 1144013269854945332) (lf 16040911015) (lf 16040911015))) (node (node (lf 85771571798154) (lf 3244399) (lf 1071971070926241872) (lf 85771571798154)) (node (lf 8781505959233624260750) (lf 116561319460940) (lf 7674737348549831868472) (lf 8781505959233624260750)) (node (lf 44535388905489) (lf 900805692481929244) (lf 44535388905489) (lf 44535388905489)) (node (lf 141303419363537) (lf 1144046260170244168) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14161191059) (lf 13087473688) (lf 8560172030501967134728) (lf 14161191059)) (node (lf 93694038668630720082395158) (lf 7379409277394614468624) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1761481) (lf 1008893184392658974) (lf 1761481) (lf 1761481)) (node (lf 2105591) (lf 1130494775330652172) (lf 2105591) (lf 2105591))) (node (node (lf 7896026205551489900690) (lf 819744752982736926) (lf 17181081620) (lf 7896026205551489900690)) (node (lf 8523341855) (lf 7379400274593406222360) (lf 8523341855) (lf 8523341855)) (node (lf 141302345474257) (lf 139653010145376) (lf 141302345474257) (lf 141302345474257)) (node (lf 3162383) (lf 882790749182656534) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11208351879) (lf 3293511) (lf 936845489918836784) (lf 11208351879)) (node (lf 1035927981531652258) (lf 131953475477556) (lf 114362497499206) (lf 1035927981531652258)) (node (lf 128107132035269) (lf 6715326497336932417564) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175145161) (lf 7896107283534492270646) (lf 16175145161) (lf 16175145161))) (node (node (lf 96217938927759) (lf 3342711) (lf 1130538762373087342) (lf 96217938927759)) (node (lf 3691421747) (lf 131955623100483) (lf 8707908146763358076998) (lf 3691421747)) (node (lf 5704933395) (lf 1080987066340999196) (lf 5704933395) (lf 5704933395)) (node (lf 9445818464107209818288) (lf 1144046260975550548) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 83417800140907063963435012) (lf 107212584878104) (lf 7674485122781442850828) (lf 83417800140907063963435012)) (node (lf 31339772813337) (lf 139647641436176) (lf 31339772813337) (lf 31339772813337)) (node (lf 1558297153620230170) (lf 109962840309806) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 2056435) (lf 1130537656284774412) (lf 2056435) (lf 2056435))) (node (node (lf 101715094462601) (lf 963877533244899358) (lf 101165136543766) (lf 101715094462601)) (node (lf 175926222979120) (lf 8264852997332330070040) (lf 175926222979120) (lf 175926222979120)) (node (lf 1925351) (lf 9371765740242601426990) (lf 1925351) (lf 1925351)) (node (lf 3424537) (lf 11812429872) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335431) (lf 3227943) (lf 16509747227) (lf 1335431)) (node (lf 846763051944411276) (lf 14228676692) (lf 9002947939163911618582) (lf 846763051944411276)) (node (lf 97926681115943860034904130) (lf 7895990173451506008088) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6778560549) (lf 9371900848231422787630) (lf 6778560549) (lf 6778560549))) (node (node (lf 7379382255801213173892) (lf 3424599) (lf 1130512371275055172) (lf 7379382255801213173892)) (node (lf 1351139265060618252) (lf 105558217064483) (lf 135256305746036) (lf 1351139265060618252)) (node (lf 12249124497688531386436) (lf 6641611578635998052380) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16108069092) (lf 8265042170506912530496) (lf 16108069092) (lf 16108069092))) (node (node (lf 44533509398541) (lf 702640711203520528) (lf 7305586267904576503816) (lf 44533509398541)) (node (lf 64325255864357) (lf 6420151563962208682000) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510330671253) (lf 6715425577628246376478) (lf 121510330671253) (lf 121510330671253)) (node (lf 13724904574675183108148) (lf 792718755695558664) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7822230220957885309060) (lf 878300893853155356) (lf 8707908114877520871436) (lf 7822230220957885309060)) (node (lf 1564861) (lf 9371765723749927010320) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 123157516910646) (lf 1826911) (lf 1826911)) (node (lf 17249067201) (lf 1130534357884059662) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 4630683653) (lf 3424567) (lf 1071946881670430756) (lf 4630683653)) (node (lf 1335331) (lf 878301994572759086) (lf 114360350015526) (lf 1335331)) (node (lf 13490512007) (lf 7379562404179991855128) (lf 13490512007) (lf 13490512007)) (node (lf 7047274535) (lf 7896071253637961613364) (lf 7047274535) (lf 7047274535))) (node (node (lf 1946263563) (lf 3195235) (lf 1130517868967493702) (lf 1946263563)) (node (lf 105015240155303) (lf 109956263641123) (lf 8707691961886615994416) (lf 105015240155303)) (node (lf 16040681615) (lf 819740899189112860) (lf 16040681615) (lf 16040681615)) (node (lf 16040943791) (lf 9371954901322555981888) (lf 16040943791) (lf 16040943791))) (node (node (lf 792713258540826760) (lf 963849490866397200) (lf 7674593206973476683784) (lf 792713258540826760)) (node (lf 9002857885867424645268) (lf 7084252365015470014480) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430036119) (lf 7822284265248361283614) (lf 14430036119) (lf 14430036119)) (node (lf 17114783959) (lf 140747891343368) (lf 17114783959) (lf 17114783959))) (node (node (lf 118208171548823) (lf 1144000075715338268) (lf 7674521155976508391444) (lf 118208171548823)) (node (lf 12953559197) (lf 1080980468465827856) (lf 12953559197) (lf 12953559197)) (node (lf 17114587295) (lf 14362001484) (lf 17114587295) (lf 17114587295)) (node (lf 3318163) (lf 1130531059751780372) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764803079) (lf 3522881) (lf 1130533259983028262) (lf 4764803079)) (node (lf 1026919682161262724) (lf 864790088998453300) (lf 114361557975096) (lf 1026919682161262724)) (node (lf 12101424440460528091144) (lf 8265096191712208519192) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 9076870068535266164902) (lf 1080981570393391156) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 17043571204107) (lf 3342703) (lf 140751448268880) (lf 17043571204107)) (node (lf 35737416622097) (lf 123158389325900) (lf 8560181070686570725444) (lf 35737416622097)) (node (lf 1513262256791027728) (lf 954848888547278876) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 132507057856721) (lf 1144030862041055308) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1220629) (lf 819738698689306648) (lf 8560181037701221892104) (lf 1220629)) (node (lf 101717107859607) (lf 1080950781651435536) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101239449) (lf 8265096195010743402526) (lf 15101239449) (lf 15101239449)) (node (lf 2023609) (lf 882790748511567884) (lf 2023609) (lf 2023609))) (node (node (lf 1253401) (lf 864777994370547742) (lf 1153022669609173012) (lf 1253401)) (node (lf 17114341567) (lf 8264843990133075312664) (lf 17114341567) (lf 17114341567)) (node (lf 827459) (lf 810743595539005486) (lf 827459) (lf 827459)) (node (lf 3408145) (lf 1130517865746268182) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13356032135) (lf 3244363) (lf 1130533260654116912) (lf 13356032135)) (node (lf 1400875) (lf 864791188308672547) (lf 135253218738246) (lf 1400875)) (node (lf 128106595131529) (lf 7822131141761518780444) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 1008906378532192310) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671480971) (lf 3375485) (lf 76974940848136) (lf 10671480971)) (node (lf 7717969971) (lf 1008923970718318659) (lf 1153049061915164752) (lf 7717969971)) (node (lf 16309215443) (lf 105563719991326) (lf 16309215443) (lf 16309215443)) (node (lf 7852679219) (lf 137997836312584) (lf 7852679219) (lf 7852679219))) (node (node (lf 117108257235091) (lf 1008889885857439768) (lf 90169349013516) (lf 117108257235091)) (node (lf 106115288719541) (lf 7379481334988652527632) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056413) (lf 123156980039726) (lf 2056413) (lf 2056413)) (node (lf 3113068) (lf 1130485979371716622) (lf 3113068) (lf 3113068))) (node (node (lf 12416393365) (lf 131954482855966) (lf 129752439291926) (lf 12416393365)) (node (lf 9445602264933595545776) (lf 98966247473176) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1990891) (lf 8265006131814288850990) (lf 1990891) (lf 1990891)) (node (lf 3440925) (lf 13153894427) (lf 3440925) (lf 3440925)))))))
set_option maxRecDepth 524288 in
private def p36687 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9ea9c5c40b006e10920f9c1f3271511ee209847aa8a7192c9e9545181f6051aa27c7fd10114f6e14483ba90cb4f6c432447b80a611eaa26c2430c9609b223dc47b085d4f8e12181e506924f8c047544b855609aaa24c2010149511e1f585bf047121d643a8822a8470d24190881b2845511628c8198a88722b441054418bfe1b1aa1fc60d0cd150f6334943ba77e2322a1cc2ad04d54f1620a846727891fc62058069089614b4a1a87f1036550de3178517278d4cae209932a91a30d54a11487590a6234433247f18fe221d2a1ac6470a5a10e2a19d41500be233c04687d3915a1f4aa18c1f9285f01bc051436f8cb201cc222436d86da0ea41b7542d808604ac9fe48438482210aa11c243284550ae0ec81d7002a03e404f481f903e1f6647887d8a85318142fc9394a84f005400881d2a84b00440ea54238c7e019c13647f191b61fc2a10c48701490cfe39f874103ad0cee19f83a106754d8603f9360a83f139ca0ec5af0bb5506e2dd86b70f214da61f4936883b7006c06a41d783b600740eb53578e824d5a34fc249009a096234dc3c90b4a4e9a2f7c69f0bde1a6aa0cc0c727561a4c14f9417920e20a64708828a82b18f433454138a26165211dc3a5073e16cc11d541181fe00b2a07c0c7233550361f08366a81705540ea540990a62342a03c6690f671ecc46454058c7a18fc9585403832a0ce2a00c0af02154ffe2da8594a7fb02bc06a533d841e4cf42ca53fb8af215f42634851873a218442853f986b2244c41fc8f9107d10c6209862f0862166c290930ca6d70f9c9b54225841a08929fbc0af01a54fd6109820d01a54f4e02f93d2a7e70d2c13653f181ea051a437c7cb0f671ecc4378436a7df007c30453ed8c9610de2068436a7d7205c473c8db11cd4fa60fc93a4a7cf014c0cc53e58496195c30453e384da4f8699387ca8a73056c29c8502a7bf16bc26453dd8cae01c413c4815902a4f6e47e87cca7b3199c9ebc26b27ab4c9c46453d3881a10dc045886f11f61f2a9e8c45b089e3caa9e7d099063a3f1a9e6c06d09914f2e28493c9920a225e47c8896a78f104c23e93c5809210ba9e1c00f102623ec3d84901878e0fc23e1c9010f864f0645885c68847102c21153bf91f621ba9dec34b1b2d4eee036807309912cb65968b2303622c6a384c7770e114ee6205861108aa108a384c7090b29210e18e8613007a095240dc37d103623ec42153b782aa06629dac1bf0b7208f206dc5bf07d61e5a06bc0d70026036a9d9c4d902494cb61f1932ca74f4e9c2e353b18eea16dc3a58794a75f08241e781a7045d4eb61e383f4a7571a4c3bf53a98b924e9e1fa8533916e22e442e4239841e08e2203c5b10eea1e941ef8796880b14cc0cfc7c51015066e0cd8015033d029e203839f08090296053801101494e9603780a48f6f014c21547b5801e1edc3da53a3816603529d0c7750e6e1e542c1870ea73f17249cec78d2737243445747f791f21fda926c3e90f3148f63128428a35718e433551a580ba017c02c810d023a046c8d292772356493491e82c105de1bbc9405399849609e28d2c11d00b601648d291fb0966468a9c9c24b27254dee20a937aa34b046c08e805d00b2015c8d2924f235a48fc16093978496197413c51a580ba01648d2841500ae19749bd53958a7e11129c9c35f04f54d5e1f287928a3b14f422245118a2214742ca400b801600049ab539186060da29c7c05303394e369bf8844a71705540ec47998eea1e62423c8db108d09d61258274a34b12cc8d25389882610c29c3c4130492015401653858c5610a2474c62b0861234e9c186688fd323f43f447bf91f6234a2a1c7bf11d112be25484af0a8616527cfcf9f1f3a16529c1d37f11954e06319805508594dfe47e8814a6fb0dd45ff537b8a7e11a42225379805a02e610980b885770afc15d83baa6af184433493510849201e9ab8806a6ef12cc25882d2a6e34dc440353758d420b4a13ec77504fa195c32d8798a6e7092c13e5371921e22ba9b7c193030600b2111c59b04454db692791a7096649329b5c5bd041e042411d53698eea16ec3628796a6cf092c32e827ca6cb0efc201535587223042434c20d26a920ee0bc88690fd7236c3f547c98f9220ea9b1c8fd10c94d8632e827aa6bf22bc44dc90f11354d763fe88b0904f240c413535ba63e22c29acc89b26af243c47f48a1917222823e2c7c5113d210645088b910814d561df82248f271dd43c953538cd24d4643288fd11954d3e33f8696907320e447c8904a69b1f1c484534b921a23fa9a4c38b262d4d1e07e8155020600b29a2c37107620b5a9a1c24d049e0eea9a0d33707e54cfe42b87fd92061ff299ec15b04714cee20b84190b294ce62798532a66f4c7c42b5335878206249865333844a08841e0819ca6630f1c1e28deaa65f0ae41cd8358a65b083c0de8238a65718bc217532990264c9e47d881aa64b245c1f8885f8f92217a45ec7b3117a17aa417c8e1105d20b6487882ca64705540165321841e08ea98fc90312014c7642a931b921e201a98cc915101f22e4407490d921e243298bc3bd07f94c562f588c911f622f2989c90d121e2152988c3c7040e0b6c1fa80c310ba086c3e3c7c710054c3e09287df8ffa240c3ef4223841a062c111530d841a088a10cc20704314c2e10485a5079208ba984c48f098d) (ReplayFast.packedGroup 6 0x146421754f1a9e2199a3dcc7b901d953ee02493dca9f31aec26554f78b0a176a40fc2ab103d53d61df930ca9e70f7411a54f18c1610b2a77c3e3046953b6182815ca9d7010c05054e980e202829eec62508591f6624c8db08f731f643dc537985864f72336c2370b064de2335c66d0bba19aaa73c5b3046d53964648662a657148499554e380e6231a9bcc235046e0ea41d5858502ba4de2a70c5bf0479537e81a90370b294d161f09344a9bb16f411b54db8c4253663648678a9af4f54a6854d5a9a2184401f88cb26c61092a4cc0632931534e31f826aa9a3184433354cf8caa1112a66c49927714f5e03293d6a6674ccc9f654cb8c5610b2a64c15511e1531e2c1858b09915316248802ca987033401654a78f56029aa21c7ad014d50d62d99320a86716641e08224a857126401d861126a64ee29ecc5990441207e076881f04d54f5e9f6864b05564cce43c882304d5243e16189038cae4e6247ec7a9014d23ee2de83eb264123ce3f5800e91e307540ec83e311c716f499048e191ae1aa246dc65d0889231e3288444918b01d4a1548c388a650ca460c20d266522e631f93d8916f18fc9eb48ad8c7e529a13ec24b04f922ae02c9498899f017426748a980ba512a453c06b288521862069434845708241154231841208c212ac24104a9086e103821a842f081c10b441f8816107a210c40b0841109e205842684670824119422f841208ba116c209045909be121826e84cf090c1334439881a10e2135c24304d509a6121826890232184408480590c220123f2c8610fc9222e45c88b690a722e444547e790a61f9a3e0c8530f811f7642987dc8fab214c3ea4837915a20da3dec8ad0f7921de45688768fb722b43ed488991c2222243ec8e110f91f8e47087e2909b240c4264833920620ca0a9c90302a522164818884909f243c427483d921e20f2425c8db10951eee46d87ba914b236c479448d91e21232446c8f1111913e647e84f8860323f4180483191f620c23d8c8fb0f611c1647187048bd7231c2f548a3918a17aa448c8c30bd5223e46085ea8aef22ac2bb4881914e15da43fc8a90aed213e4518576909b22942bb44f9911e13e2425c89109f1123643f848c906f2204246439d909e0e7241ac84d073920ce425839c860320cc180483190620c023f3c83706011eee41a830082a71f9c0a9400f8f76003a3dcc7b9001d1ec63d8800e8f7b1ef400747c18f82003aa33c20d28cd518e0329462a85301f4a145421840250829eec24b27b914e620c8538a8371dd4a0d53ed80d64fb29dac20f27691ede20987b6a70b104c9c248e9882623a291ec41324794e4e03d9392a6f701f49bd415d84220572387c7770e1d0a2e126828a8f231dd43c847958eea1e523cbc7750f2d09de1258276843f083410f4221841a0882113c20d044d097e124825e84b7092412d425d84920972215c41308551a0e3bc8682888b1054222430d849e0c32281c4190a0509661248258846f083c11b423d841e08f211ac20f046910b6209842c8853104c214548d8b765232a43c659290d4ec61f293b081b71dd406d536780fe4d9a9c0c413270153061d883ab06d109e601685fb04f110d631e840d287a10d29d2c131274952fe0da802c84db18fc12194a504d952f6038824b058209e2a5dc57d099952e635d86f4a96f04c4a2454b58d761be2a59c197004603421b7c471082a14f41b754b18af215f426454af8c5623d2a56c0490145200e401839d1172213a411c853104552ae0fe804529514f5e12191ab055a4f5a9ecc243055a4f62a2dc04908fa50c2926c5b724991ece31e87b28fe71cd4a2d87f2a95301c405154a7812252969ea86688fe30d343f8435d8b16151a15dc34d0a5a39da13dc24b04f609e41ae82ba86c3092c1b054a3916222564818894a8274cfc1f7451f8a3e504aa50c243056609aa212c40b0849527e121826c90df18f4437549d821e022aa4dc63d086d4d861259360a873040401648f9848650e244fc52f0aee227c47c88a6a6c30d7c9b054998c7e512aa4bc0b30b29525630894938c72199a1b0c65b06c152469a89414a8131f54a048666a91f50243ea548d8d8a4932a45d3e101114e5603e9394a91313042ca5487882a01f42a28444917f1aa42f588d511fa22fa9cfc8f311b6236247bc3cb1037168c9cf400d8c8219ec39a88ed11ee23f442988bf0fe617ac00681b2899f079c190881a8997132c2c284cea90b186c283871e90370d2c40d80908faf23ec3eb48d791e2235aa35c1fd28d5520e35494819046214c46f447b8c4a11eaa3fc7a10b62176aa3ec0fb014911ee28c847a9093243c424839ca8f70f7c3d18402a897090ca2554798c4251de33f94758d921a62a39c1fd008a027aa38c24b26c151be3a2836ca8db07c4051546b808a028a217c413085d51a621b887381da1f6443954678b3608823f6c8fb0fd923d6209804f08590cb643b88f50e690c9e1968327077502461218090a8cb052c0d953958ca210542379394a89b17ec2fe802ca88710341aa9435289a510c43b451d882a193c237851ca8c7190c21b546180be10daa2fc7370c1151762328678a8b7214c47b545991fa22fc2f548f5915a23d2435c24b04f5150e2a1886aa8af1cd447288eb91f623aaa2ac02301b14fce121805d012319249f9408f811e0004048436186c2)) (q (ReplayFast.packedGroup 6 0xd7426856b98186086a971c5a30b4a351a8b2d2e322ca113497756b78d9a4d3ab5ac0f50886132ab59c69d0de95ac638e878127925aba98ad3150ccd5abe279850cad5b1d041f296ab8b761e52b54c18906755a9e2bc857d2c855a5616d9694ad4b15d4249850aad4716d422184d085ab1cfc2db879485a30b541d582d0ad43062ca335673878259cab4fc0fb0d760b9c169569d8f361cfca0d569b8e7e5232b4cc07908895a5eb0793aaad2b0a0414f56938f425a4635c9690a9835304167569187d21e5ab47c59926695a36489878aad174c4c3c55689905a0ad2b43c65b04ed5a1614082dd28315a0e1c89658acdb16ac1eb87332cd95a061de838b080159fe03b8274acfb51c42655641a90e236c1b44905ac822412b3dc3d70b561e32b3cc311109159de24880b8aceb0f6c17183fcace7062410f56718c5a0972b0dc15f2c35594e1ed9652acdf57b438e880512165942a20c5f928811c2e3858502acdb06c43c7931904654dd606e9374acd71664b0a5669871a1002b33c07b04e959963a08794acc70ef4aeb56618f52580ab2fc599283d597617488fcacb71e7c9b45659877e1002b2bc82b0f8e085ab2ac3db05ca100ab29c2e3269159463498780ac9f1664b1c564d89d6051ab25c71d10710fc61f8964990ae591e98f93aaac8713acb2156458f361ae49ab4325872a0c92b21c6bb01f61332b20c8970a1958ce2489632ac7f09c4a06563d8f7a228ab1dc3cb0f1558e63d3941eaa730f64a9c56098f525822b1bc71d0ef958d635b86f6ac6703c405c563186060ce2b17d3370ef958b639481a106d958ae1f89629a66e1dfa41cc8390ef9589e41f880aac4b195c13b56238b324c3227ec4fd02b958864028898ac3f062419c561d88821822b0dc711067158663d496178722029ab0ac4e92839584e0af833aac0b1664b0256118f52100ab07c9092c1b222c2e1560b8f5658261c680a6ac0f1e7c20156058f5a507a14ed4170539580e1ec8387080157ae1f395eaac030f5c3c595ffa63208c2afec16b043120e641c8324abf7065498655f9912e1422afbc2e307b6100aafac59929e957ce399878aabe30bdc42455ef86320a82af6c0cb02ea085aaf5c0f7286957a610b88891001579e02380a29143228448a55e5920e222425155e380a6532aaf0c3d906fe4c5aaefc05104b157760d0872906d5096e313825aabb7166443455d98b320892aebc3d9070a10029d9c0c701ca0b7411893b30fc62032aeac1f12815538e23994e2a71b560418f938caba7016408a8088aba3079cab78815011d4c8e03a9322ab9f192c135554180ee5502ae6c613006a1f343e5937f264e0954a6982812b99469604691a5011d573631f805d29a6527c17b8835879a0ae44178834ab9718fcaa44e778a0e39daae4c63308ea23d2a9fc0772a7d571e3e988cf2b8b18fc33455c38156099cae0c0eb2b7f06b43da55bd9092209414f46d38da619e2addc04d04b91dee42488ff0ef556e63268678a8bb1894a2e55978c66565aadbc61d0646022440a8254ab0f0144ac355b58b724c82ad9c14701ad56c6319805504b90cce02886310666097a44fc5a109e6227aad7c89d0a5d56b6027842aa9fb118ca7e55ab822a4f4aad4c03303ce230aad3c63300aa4e22ad2c08b2ab71f4caad55a38c7a114c01a95a18c2614ea340c6810515567e01b808cab3b16540ab8502a93b00c402c949cab370554197819cab3314fc23188daab2f01542175595806218e408e853ba812022a29bc53b0a6e1652ac9c2b329a5564623088f4ab1f14643db558d8c72501aac5c62508ee23d2995c0532655522625e948891f3191447c558989ba22343e755878c4e5616197825eab030c7cac055758c8a00c40879574ab07242c3c055818c3a0952abfc31d1b1155f63218031023a4f4aabdc30306d54e369c6837caaf3191413555778c8a017408b95758566558e04593e104d50cae09d86ed05e509ee195956304f50cae1958258aae711942165571889e199aab7c03f063a0952ab6c0670692527aab5c1f9013955a644b8880aabb0104225955d04a9559eaa788caaa3f547c050556586060f841b555638bda09720dcc1b902b955861558d76aabf189c12e555da6fe232ca0a555b919e19aa9ffc4fb27fd55660f8809caaaf01bc05055558c66097a242c4850dda19e20fbc06f03ee0272aa9c04704b1554602480a0aa9f4dfc12a554d8b7a08e2aa5c46d014155263098668aa8f18fca6854d78c7e535aaa2c64b00d60ab499954918c225244a6655438af2131aa78c63d089e10dc9df88c929e15506165865726e554fe1658902aa7b00b40e2810aaa770f8c1b55539870a0ff2a9bc3d907fd54d62e39533909a22c2439c06528c60abc439553182aa4e3aa97c303066954b632d9398aa571cd445288ccaa530a2430445838b06162c2665527a6a219aaa92c8cb0cc5548e2c485930991548615786a8aa3f15ac04e45218a424e22a8ec5f70d29546e37285eeaa330f742015517892e4ee2a8ad5092771544e2cb8b6eaa230f941dd550f8ffa0862a86c3a30449542ea6684992a13219c44684dca9af535ca4c5507919254169df93eca87b18f421b86112879540e9f68611277e2324a0a55018c1e19a2a66c03b299939de30d84249a5f34bc6a681a71ced34be0d581a91a5d53fe9a8841ea9fb) (q (ReplayFast.packedGroup 6 0x3c5c3ec4fab8292042a78bc45b17873d9c249c29324590d7e10284471fee5c1c2498bc308b2114c1af8f511ebe3d8c01a862b2bc610a42598f450a2e5ca47a18f7500b256dc0ef81e12e6d0d7eb9e835f1e170a4c81f435f86be292e149903286bf0e941d9862b2e32014c2148517067a0d7c1498faa86bf0edc1d684b305a6046c018820d05263e140558059055e336c0658ddf149605ac1af4cdb967213ac6564a4b819605945248a4b0f692f0e2498ff70fb33c1c26fc2931e2d124e1028ff7076e08441d68213270e124c7838f371e4a112c79484b31e160b4c08882af09be3602249c21304224e1c7fb83b7075a11642298f5f215a427408d84b305a63e3c24982af09bf13ac5b14493a15a0edc1d682d31f1e0abc6c0435f8f9a0222102cff71e26081426f84930062046c3ec8bc32dca0d7a5e1c7d91e263fdc10284df0926084c1089387049246ac20a802d00a2046c1db83ad09664ddc5e187cb0fa64c9c3f688cf08d23f447ce80591156418432e88db26f6149466d4fd1a92a382c1578f8e99b73e747e18fe51156052c0f0906103660d049b94bc380624694a4e808b03be016cb8f8f7c86bf046c018821304224e1c10790c7213a525430888cb119e4d8c3e98425234a022c28281df00ba016cb9090531fb63ed40e981e706bd1f667898ff7040a137c249811b0fb212e42588f9301560164a4e87cb264e1f5c45580ed20a60a9448147d99e263fdc10284df0926046cb994493842608449c38ff71ebe124c3ec8f708927084c10893871ebe00dc3088639292a124c4648f63277e51823ecc03709623d8c3ec96e4913f18acb5b47d9ae065ca226fc20523563fdc78984df0062046c3ec973d041a11a466d80cb1d8d1f6631e805f2b46022c3e988cf0cce5344305860f2066410c3e7c4750a2e10a226fcf510c2600d42498f630c7a017ca0344939fee12c47b8972b0c720434333948f2dbd08168d58ff71e265c1c102972f0fb23d9cb98973508663d4430980352dbe1f343e787d326c6223446786670c7218ec7b890470a7a533c23184c31ebe137c26e8143084a124c44f8bc28fb33fdc78997390fb25ce4b83862d23564d3c7fb8f132e5e3f44b9c5741ae3e3f5ab9ccff72e5b0a4c7f651ab9fee3c4cb83972d2e5e5ce401891ab0fb25b94b9ec5930b1216042c794deae774274ad190328fb300c4b9786610422084c9c384890fb25b9484e47d980621f6485e863d00be5be28d5d7071fee3c4cb96973905263fb4b9697071fee3c4cb9c973b2e5e3f4614984150422084c1249387005a0144b9e90ad1f663f448d5573f8bfe1a727e8c0311196233c9b187d3234a5c340ef971f1fa15cf620a80312e7e232c46793630fa65cf4a6691a52e1a077cb8f8fdcae7f5254a8590d6ae775cbcaad973aae7b08441098249270e00b40288fb9299a3eca7e8c21104263f447ee9387299a3f5ab9dc031234a527404581df00b65c7c2618f7cae735cbcb9897351ea200d4aad96dfadbe022c0ef805b2e6d5cd6b9884150422084c124862d270e00b47af802f00a23d14b9a96df2e1a077cb9bd71f1e915cd63e687d326c6233c73b949529a23dd47b8863b0c7e19fc7bc8f550e0e4f92b98c21104263d8cb98863d00be4e1c7af80372df35be4a68572f8242046c7b3572d9e263fdcb96972f02363d32b97cff70b2616242c0858f2e5e5cc4b9994df8526537ab99c0312dc95cc67a88f632b47017cad1572fae0e1b341088213270e5cbc7af8f711ec600dca4a805f2df15cbe1098211270e5cc485690c70c7a5cbab98c031042608449c386392e5e4f4c84e572f8062534446787d30116017c803572d9e2613acb95c4b308d23fdc5b59729822a046c7a157278b261624263572580d622e2439c0ab022221cab91c4b121395b7eb6f9722a08f3de41499046ae47023c8d281211ecd10e602f8438ae430844106805103315c7e108820f0a7e0752b8ec63b0cd15c6e04587d3119e5402b8cc62b08ea10b2240c6df0c42120433c544d8422084ca2657178bee1a72b8ac6530cf15c4e36f8678ae230c741a58d84ae1f08441d683b3041e07540ee81fb06d15c1e7fb970720295c3602d81e101115c2e803844b201d5c262259414ae0f0a5c7a657058eca3dd2b81c12109723d9ab80c05f0c1a114c31e853a86bf0d7c84556ff88b6130c86056fd808e3fb2a13c35f284d5bee25990d6a05f084410781df03ce07848178fd106be074ab7cd48f01155bde2d296beadeb017447c54658a4a0d0402d81e128c95b9e109820f2dcd5bce29e836aa907520c1354279849609e2b78c41509a15bbeb7782af05564182b77c5930b1216042c78f87055a3e7ab75c21104265baab76d3e101155bae12e82490be600b2b74c3c907e55b9e099810aadcb18f49e956e3a6fe232c33256e18be60972b6fc08d2ba6017c7a184b31ec55b760d4822cadb7032c10d56d9a6821dfaa7cc4e308760424a7c56d7849a092c16640b78b3602dc0578595074e0892b6ac1c7039a00b2348c28705a51a2e348868b26295b4e1f185b9039e08e2b68c5a10b463aeab67c3e3037a08d2b66c5b9037e08dab65c5b9037e08e2b64c3e3039608d2b63d6b92d8b4d742e356c3ad724d742e441258b960494b60c7e511755afe11896bda6e2171ab5dc90d26360f5cb3d82310d420374268435d8b6a) (ReplayFast.packedGroup 6 0x105485e844b0422083410789971392249c50b809b12ae124c50f854b03aa28940d48fdc892714140b697211f710d8604c8f6709263fda04cc2050fb6092c7e183611252026422784552139026649483610fb6108432b9399054a3fdc04c811f0d4208141258fc304c2227c84e8abf0c7a01943ec489f842608443ed824b113e00b47fb84212a7e026408f8499028a24ea44fcff706c21f6c102824b1f86026408f950b113d24a67fb87db040a092c04c82110426105401680472e59227e0238a4a86c35c1c3ed820504961084a3c953f1fee026410882132a4610540168047113d02662109707013251e47b540999fee1f6c210953f040a092c2c982110b12084c04c804706c102661258fc31ebe11547a181190b2608442c4821301320d860168415099102661258fc31ebe01147a2809906c23de431d94d50a0e1da47ba4099808a3d147a883a507663d7419a831d1b1202645b24421925208143ed84211fed137e20a84c68843137c5e1824b1f86292c21084551af3227c7b5442184963f0c5258211042610847cb8415005a00bc0228d79023e0a4c24c9515207135e61068f511ed63dc47a2861f0c725354a4a88cb26fe11c412a8175192124a62c982050fb60edc2c483ad0ca64e6443582d31252131a525ca4b1ebd24a61d683b329c611cca3e81c38712070ca2e48a982de5ac23edc3b7075a3cc43ed82cf041a32246bc80cb1e991f6e3ed88a912513e5e2c985890b02163ca6f8f629e631f6c4548f311fee24a47cb829320560ab481f4f979eaa0ab47b849999fe20ab480c49298986401a3edcf311fee24a43ed829313313c2e7cb82ab20b5266681582ab1f091f6e8058ff71252047c1d683b7059a3cc4b838593041a162478585f50c06266414980bf20563e1403184cd01da1f6c41094752056526481c4f0ba0163fdc4948f31040a5c1c7e18f0b20920a4c8198455207141262c9858920913f0e1088213082601240164f0ba0163fdc494811f075a0edc16688a9040a084410682131e163f0c0165049a8f213327e1cfc31aed24a6454900b040a3fdcb838593042216241098f631eaa3d0c20a84cd125200b40248f5f209251e4a6b8f6a9253402c1d683b7059a3fdc7aa8f4302320aac0a28928a0933d7ca3c84551ed522a6798900b1fee5c1cb9688a8975b2eb40658b409f8702647decb3701962db2454c4330b2616247aa8f511f7a22a47b54fbd889e3cfea8395ca9e63402c1028f4d042608441248047005a4e1c800849914393c2e20a90069e0f0edc1d68213041e042c26182ce89bf011cb75442188665c9a102d7071fee0814b9484df08421884a3b9726957f42b47c7953f209d22a6a3c84c68bbb40fc84b95871f851086108820d04263dac79890d1218200c4b978451081a017c2ee8293207209249c38489214e335c55f8ac3017e00b40288fbd08421f340454421a6c61ed40b384208bbb084410984991151137e102900f2e0e51e43b58f0b09be5ca479f90b708ae437a26fc46f2e523c2cb8384df1e0e3cb479284990bba3b1a26fd7290b12164c26684df1fee5cbc824545d8e8a0daa824d39701f62daa785cff72e525c1c26f821304224e1c785972f082a092c0168053005e41247a88f45272a3d2402d81e12b6e5c1287ac3ad076614749ca836aa093084c108938705261dac8244f0b8cba51742eec6dd1e7d137e2ee865109be11bc87a44df9e163c6cb948f071fee0edc10883ad04260b3c79b82ad2e624e1c26f57319e5a3c1c79284991af13eae31083b30b1e19fc30487670eba1c3a785cff72e525cbc2ee97070c423c2c7aa805d1f565cc4b6f808b0f964c9c47c94771ee15cc67d58f0b1eaa01747fb97292e5e084410993872e62410c7b8973581164f8447c4fab9e163d54b948f671fee5cbc2ee82110426115c7af93872e6211ec9ca90431ee23d147a481e129153c2e78585dd0ca23eaab98c5dd0ca25cc4b834fab888e5ca42c983b70b120eb4109820f21ea0b3c7d584ccae67415c22b904ea9170174a4588f8ab13435c22b90aca1eb536cb834f0b9fee5ca4b9785dd2e0e1884b9994770062105410882131e16092401680512b12017404587cd0f964d8c99388f9215a3f0c73b876521e95626785821304221054124802d00a200c482b904f1f5e1264ac4970d272a3f4a785d7370062017404587cb264e3c2ab99cff72e525cbc2ee97070422084c9c397332e6a0174b9b5735842608449c397352e6f0a4c81557358062022c3e59327042608449c38f0b91f23c2ab99c6512e631b24a2e45ddae5208147fb821104263dac79890d120b61774454d0a7270e227e14990388bbb5cc4872805d023600c424c845701161f343e59363264e108c2ee88a9113d5cc602e811b0062084410988f910421f4c045829308ae40e49c390a6ae5704fc5b15729840a4d3c80748739eaa418482988731f0d5c0e310951d0cf15b7e01880371ebd5ade800844d200d578e2c9858909a151a65c382db1751518632193d2a69f5c1c8d5c6df0bdd411e1c18338a08700d40188f50913f130c7cb47d9815651a21afc62d0d290816b83820506be1f6444f8fd189623f4422c84532e453f46794844b1e491f66b83835f0cfe081478b862b0d390d7e102821104260d7c3ec93871e2f3c5c22c845b21453c5e79684551e491f661af82051fee)))) (q (q (ReplayFast.packedGroup 6 0x1f343e5904f26fe1fb432e88db26ce09549bd8525068205940d98fd68e0f077c0f097408c53403c366820d04261d543148f0b0d9a1c1c52588ab082a10cc9cb804f2e46428a525c6cd1e1618a4383841514964e5c027804b009a428c8378f6b022a3c1e2598f8e94971b3478586290e0e3d6480a82110426292c9c38f75245a435c83b90570c263c1a525d04f149601748378f8f022a3d440454f758c5656427a8d06f2dde3d427acc20d0426255a383c6cd041a084c383895780220362383c7070c523c2c4ab88ab8962415c02e8f590962130c7ca81152dda22aa4abc7070c22106c3148f0b0d9a0edc1d682cf12ae412c83b908108d212ccaba8d7692af292cb77895700b23d447b3c11501153d463e587d3264e233ca698f6692af3e1c4ab8f0780ba22e2525c08101ba3c1c4ab810d025e18e482b805d1fcd1c1e3668a4b1e1610549cb86cd0096013430887070c5202041068f51098612c4ad94f59896241da7a8c3b7075a3d441698f309ea30374a4a89578b2616242c0858f2df63e7a314cf0b0d9a255c7a8804f009601343148a4b1eb2130c7b586110cd61c1e00888cb119e4d8c9bf87d3084a022c047805b03be1c1cb8f8fa48e0f1c1c8174f6b841e40cc7d98613215a18e433388cb119e4dfc3e98843011e5c3484381df284e3f5a7acc4d301020834ad9470782de0952314cf5100223c2c314810d0242045c7838f8a8c533d4400889571e1618a4045808f00ba016c0ef971f1fa518a63668f51009a012c027801712ae3c2c3e988cf1eb218a402e90de8c531f4c46787cd26c6105480a904f1ece3ebc33f86551cee5344831863b0c52419c38386089eb340ccaa3902a9ea3229c366495792ae1b32785c6cd12ae229c026804b009e083410780d7021a3c2c3e6808b011e017c02e805b03be42747da903520a63f6c30895d1284e422a785d73b26c61844b728fb5206a574473b908b0ed24322525c10d28b9255e01788a7841a084c06c4755805e0362366d01501320814008805712ae292c03b86cd1e161d547aa905320c200c4abe808b20ae1f4c46797191ecd1d5604c8a4b00ee1b3480a89571e163d4403a8057040a18fc7b580311eb23d8c7a488a71ee25c949f1860f1eba1d547ba4f6b8c7e026402b820501161f2c99394d31ed60ab49e990729ed718fc10293d3218d3d4604c8057040a41ec7b5905b21ca00c4b9a4f0b813200447a88f791e1643027bcc453207d1b3652584b90132292c03b8957040a3de436690c11ed6416c01894528d9b255c52586cd1ef2405433f82051f2e18f49e996df0c561a527cbc9570132015c10290429ef340e486884532179229e7b58f491eaa3de422988a68d9b1b340188f4c8d9b081404c805712ae292c03b90150d9a410c0088f971e16514c82d5043a1823d8c85e803108b6569281fc44708b24e0484e4f978c7a114c10293d29f0b18442114f51813200447a88f9708a63c2e785845121a13c2e229844d2e32429a525c9571496578a6bccf8528c640fa525c9572a4640543668205010204fc5ba4957840a0264040901500f2292c0a1892912ae2dd2525c09900fe3c2c03c8011202a12c42308a4b2056412c1498f5488c31184a654a4b9496420481f82931ee1292e821809900ae0814b5888210fa6022cb6b8a4b08b235e2b6bd07b08b241bab58c64511f209acabac2b31f153d9e82d9061292a413a075cf951fba3d9c82b9575006202ac15580eaaaeb52747a64f0b813201e410280811e1641ecaba90771252116cb6b55759eb2026403c8f8b00fe412c02b96b12aea12c484056b1888e11649c0906eab974d6c3bf4f0b813201e403f82050102572c78596ef2d625b5e03c843f0962050c5b556b1adde116c25895d3a0ae0aac7ca55cb875a026403c83b700fe0b3410280812e555686223938090e721cc825559587060e3c0eb5485809a59c24cbc053132d150e2a19484ab0f0b042685515825604c404c550b808e59c2a83c1990679124e1088213092553ae10882130c02180c01654df80da548a9ddc5930b124eec04c54d98ee20ce2075c0eb0f95099e15581e50692574c9f08266a8fb2054421545d841a035aa22c44d086d50ae09c94eaa72f0844109824b00fe00b284bc1e5011d3ef684b8fbca69f19140d6c455285503ae12187d7264e09ac13380eb0bc206b43d850df88b618fcad050b785562e0284bc0c3192541262d58230a0731144b7f4fe79e2e5be48514fc383621ccc7f34f5fa63a0fca7a8d07b08a641ca798c07f272d2f0e42b83ee957f116c3099594939320a442d499784220834a2249578d96409a494c5930b121332479c4512af9227e36f84c6903f1934a6c47db91e605e23ecc849115d0d863108678840b02647fb8f4d0222046c7c0806d1e250266b838205013210841b044938be617d4016442d80c6207a210c62b009211e42164361813208147fb83b7075a0d8412584210526124cb7384b9059d124e1258f55075a5b5c7a182ab140d1086106899304923d440658a1a86c308141b08ff72dfa0a4c7a643618422084c016841506c20264b838421124e124c50b854bae164002249c6010be613b434a44218132081408680a109c628ca1b0d34f01335c1c210809906c251e48684361840a1f6c1258fc30132428c7b384211fee0844109953f1f2a04441b08047005a) (ReplayFast.packedGroup 6 0x15cc1a88848908f0f0411147db815600e43ed481f8b5206a4117481581f205023ebc5bd0fa303e499047cf8b8e1ed69cd878a8eab16fc1f587948e6f14cc2e446df837a0f8c1b346438d6e036a314c6c10e7a1e422f1c80512161dfa2eec73f0f21164e062821a8b1f136474c458987d21ae43c945818e7a517a290c3eb29c114761e282db05020fbc1ce834386860ad2249c0350c26230a23bc05d29a511ae236942a8843014c29043b78082187c212437180de05540f881d884ef0c8c12a42138c561f3a102c07d0a7e5c3a075d4a504d5026603a81dc8113111c33c4085a7ea0262017c02f040a0d840398471289a11140428559013d0216102802f00e611c420a8361272e084c108802d01324054a578277010a53ac24985930b1204ac2669475201d021604c8361014204ac80083ad076e0b345098a0708aa0222017c02f1e260d8404280eb06e202642c98589099203ec9fa4371841e164c2c482130992545408540eba9be02161b080eb010a40541db83ad084209dc04c807100da0b3423583711fed11ae0368f8086e301c42a595611fe103ae102848301d60d860088043013103ae9dd80eb27e9050e03588aa81d7164c2c4812b09910226ae99076810b00bc04284871e25021680a862101125c5404490150c4256e40449015005e0edc2c483ad0766163c1678143010a0814036806f2dde0d8432787710f320da42a380ea84ef04e49fa4205805e3c4a042c02f202a050c04c94af040a010c8d58084840b4054044862129d61a520a1c5930b123c7c40a85930b1201b426840eb841e33f46c18d7d1f8635ca044d0150d92164c2c4889e810b3ca47968f371e4a3c6c2249544805f405404480eb088e188440f81432e4e405401780eb0286022404296b6828700bc04490150b260edc2c483ad082a4e5c13b809900f20b340a1820484ef03ac2239015295e105401793971fee0edc10883ad042609dc259807909865cccac4802d059e0ab45034277a02a10540179397011219441db8589075a0b3413b867f0d92050c363876b0a3a1e5213bc5930b12081626680eb088e405404486510ea903ae7fb802f202a02241db8211041a0eb410980eb0bba09dc20a939708d612cc16684b12dde2914016805700fa03641d683b7059a5bbc5218a470766081404587cd0f964c9c3eb83712d623d547c38fd320d611dc3b683671bd50dc62c985890b02163c7b890611f3e570c7f2427784ee401a075c0eb005e229a0a1c01f0ca21054310837081d703ac7fb82770132081402b9015011218847b1803101161f2c993952300ee414c47c9477218d03ae0178ff704ee026410280eb00ae008480a80890c4202041db83ad0ca24e5c03e80792ae60b340a196df01161f3436f85e31eaa3d247a182671eb9178e1d983ad06ce083c2f1904f1fa63e1c2058499015624dc5ac95bf172d178e32185e31fae18a47be46df8132007c01090151f5624a2321d0871f1a18a624c90b68bc70eb41d983730692099c1b38f8f09322e5a075c057004242f49cb807d00f203aa1b8c67f0d921b1c1b8860884ef02242f18277006200cc7a2847b2dbd178e13b80351fda521480a45dd841a084c04280d92dbd09de017820d0426036413b448180424fba13bd015011251e413b44778156570213bc05f040a022c3e888470f964efc99387cd013210347fb802f202a02243108593076e16241d685810b1e11dc16984810ca601ec9e985e30c863dc47cf8fe5052602ac6bc87b504be052c13b830f0bba0d040f2837c890310cc43996ef2b9d11de02f820501161f2c993809900ee406447c8ff086e316241d683b30b1e1cdc3ca87610e1d021623b94ca805f3fdc80a8089010a00bc1b885930b12131c329848086e34054a3c8088805f18a40429015011251e40088099009e413c829844d005e41841b886432b563e1a314c085202a022431494790dbd22ae32593328dbf0984017801106e21b7c7c995451f391b7e02e811501161f2c99393bf11f24fb486346298022026402784470c521b7cb81481586e21342314c629089a115c85e4629a13a11448514371876e0eb416780990426083cb93812f021502160088099009e022480a83b7075a194404282610e0e14749ca846f29b60b3c1b8900b08ae40021b8c3b3075a09841b8899920423f341aa8dea810b022432890150c523fc4042808900220264026804b0176405432880110b260e942c483ad076614749ca846f29b61dc43cc84cd066a43d406e936701f620540908fb9245a436c7ee908f063a0d347174815841e08345d98b4116ae16ac1eb823110121ff410d47078ca218a636f846b06c102160448011013201340258629010a022400884470ca20264026804b005e405438387558dbe0d82383c4571f7248b49ca87710c3e3f74847970d102a55ba042c457088e231c80a810d0e0e02147dc47078dbe154c2784085810a021c22b8447118e1494916851d272a187c86d8fdd02961dc4847956f069a1b3640987ed036518a600880990096013c7d987070c52048408a8f07214518a60088099009a013c819804b1f66022401793951fae016cadb8765216102260409015076e08341d686cd0c52111ca5796d7201e114c22c8f17213a229c008802f009601347e88fb3206642b425982d30c263e3c02c8115055e336c38380892916)) (q (ReplayFast.packedGroup 6 0x6eca6e5725a07e36aab91c01900560662b90c3dd08015c7e32b86c6aae716ac1eb830306d25c3c39481a12ae55c36b86880aae3b06a488d473989fe1ce439090d0ae2b1a0c304557187ae16acab8967aa2bb112c8ae570f86060d9ab86c7f703d95c2e11c807526415c1e04e96ff008a087ab82c8ff2e0724345ab56ff80860272b7ec5790afa1342b7dc43b0b6a131ab7cc043013d5bc64888b56addf01b404e801302155bb63cf8400add7140c2ca56e78b520f5c5ab81b12ae15b9619483ba8dbf06f4b7286deab2716f411c959326415b961b5865b273201dc11a56df8f1635e448856dd86061d041b456d78d421e5ab58c0871d3d5a1e03781d8ac4b0f7c2004793ac4a5a1c3c956a9802a0762435c07110d54c6698c967a834b1d043aa4163814a44a20a9c1a502c6054ab44c745039e0daab0fc1a706b1586e0d08238a033166c80c56018d6e51daafdc5b507ca1d2cadb55f38b564ebaaf1c49b0efd4c5639687312629577603d835cabab021c6db55d3878a0de41f9474982be1d22ae8c60d0cc9570eae181d8ab9f30341bc8d9ea7d74fac38f55c3860a055419a55c1860a0cdaadfc4e301494cbe2df80db0eaa08e499086a10e52068406e932eab731d2c3cc55b78d6e1e62ad9c829101953be41584d729dd56961d48305020a4c828cad195021e46d2accd44f20ad564e0da810485130a2434149c993925a52ac8d4130b255636394941aa8971adca2555898876132aabec4d7083a129aabac2510e225aa2ab9ce2f2ae34c64117556f9c5e577411755618ffa0b84a9d555d84a20ceaaa2d6b919e154ee42b83f4aa53093c85b55238d72036aa6dc3cb29b54dd6b3d9375209154560df823ca9fb4d3410d54fbac5e0fd21a7c209263620b41a78848a9df107442984a6a9d71a8426650578b56415aa70c6a10de9537e1cf8338a9b723fc48594d7948e3f9aa5fc1bb297d534e03680a0a9235ae467b54778f364d5aa3acfdb1aad517eb5c8c82a8bb5ae46555411836a13f2082c105282151366bf80e51a11512e2dd8796a88b0bd4424543d87a608c2a1cc28128323aa2872c10728710e6ea11821886b70ad41cd835a8207040c872542784a20cd27f2c0e507a63f92a11d34d0ef9500e4148800a8035ae466253f5a80200449fe53ef9af220229f1c5bf26594eee1e393ad05025a2442a53b38b3a16529d0c181032200b2863c3e5060619dc3cd90c726ae1d0485893b10d561ac43aa836906d615ac24093e5005607529cdd33f07e94e5e0de823ca70f4c741fa533d8782500a999d31d04614936b6a8238a34b195c87ac07b2731319663281b117ed439607e802ca1bf05f401650db882e5bc286bc239267a0762746cc391d1a06a469a50d1860e1c3a2a1c5431ced432619b833900a20972586cb0d16221822863c3070e424e82860c7110ef942f639f924c8d07123c34150b7860a00b2858c7230ee50d3e15a834f045542b633b86f0a14f178cb5c50a390ae42763fe96b88e931c4419e47478e921d1a835cdd71baa3fdc35b84e305d641aa843c2cf210e0b4a840d30d21020892847d3432a520eea845c3c9078a34d2831c3c720c5421e03b886aa103012c06a507b844a4c3402593fca0ef3704839c2e11fb541be27186b720d719dc3cd86f8a0cf1e6c3215063878a37ca830c11d2305416e18383baa0af03941185053836208aa26fc41709bd09f603d827ca09f3d7c9d746a78cf623243df86a6a0974c741f75047809e4e22821c02303b140fe16f8d7ea073044c8ca503585e2496a819c0b5051540be2df83eb0f3140ae38f88e7112140660ca8226a01f0b7c9d647478e8e182278bc59b1e2d3f463498fd09fef1e6c9b44ff18e8252327f6c3c526813f9e42f83f29fcb16a41184fdd81ca069c1154fdba7565064485839710be0fd27ebc8292d293d261e08f488e8706c42d4822e84e718243a1827306d13f4e38994588e871cec3a186089fa3031c14f4fc390a620aa356c6ad0d6618227dcc3032a753ed61e0930c8d6b16d426646af8d5e1ad43044fb387a64eca7d7c4490f65099e02e82669f5718fca1f40b7841a02da7d2c44f2b193e7e30f955c9f3b113ca484f978c7a55c27cac45529ad3e4e225943c9e171c947854f8f8c5e10a27c6c5a126713e2e307971c84ef187413b4f8780be51127bec5a92db93de6019970c9eeb16acb004f718782587a7b5c03123493d8e02e95929ebb018ca25484b8822212a27cc41109f120c6123883082a7082c0a947e7848e1f9a3ddc2470f750c061238300891b103c2464837881e20da7acc1e3284538be2d58e2e96af0f445ab46298b7618a2235c07308d53d5603e971e9cef00fc73b4f5180de57527a4c59b2bf53d1602994fc9e8701f4acc486180d2218279bc3dd28693cb633d86a89e530efc111423d8b7a08f2210c62f084111fe23f94fa91b701fc46d4f2587ba5b2a78fd4132db53c6e1f9933f2db53c5e9868225015e4dba785c303032a411a783c5ab11fe242c98d890d10be08c4b3d82af275938be1eb878a9af31ff498f82192c361df266dc16d04312d5e2d395f2968316c41f2879494970b841f74a478b564c6c486822f069a1e2a11ec3e7021208f2522c5a30b8d26660d3930a92531d041b548c38b42171a455c6b9114f1e6c06d489f839e53ba202c405045d21ce486878d0f12) (q (ReplayFast.packedGroup 6 0x513415e924904ca0a9415e92690db21b94375926524c6498434486392ba223243df86a8857b573c6d540b384ca0ef41ed83fd05ca35ac1de826507b60ff41728e9304ca0ef41ed83fd05ca3bf41de826507b61004b73944d07fa52441728c6b0d4255d40c881810166093c0c0819104ca043415e8b1121c90af61d882bd044a15e42be82d6857b0ec49d182d70b6a373a059c265041a0b6408680b3057a04041dd857f210102ce106810d016608942bc857d099a0b5c26884f104fe0a1c21f941915b502ce06a828701660eec2c382d6aaeb0994086821f1f6a15e42be962507620b5c9fe95458ec640fa16bd72905ad52461de826507b60ff4172810d1ad63a4c77e83d701ae5cec8c28a470ff65242a26d5452e9e41dc75f8d430b5639bc1e790771d5259cc0c4810d2e8e5d2c0d0822f1012209c98f944d2aea5942ba7d5452ce606241e0826507b60ff41728efd1ad60434ba581a107ae16ac1178809101e4c7c48a85592e9e2d5c9d58e7eae9f4eac770574b840615ac0edc04303b60282aa2d54520ee39bc6a18ebf19a20f3cba55545ae9e09949a482e51ad63a4c77e85ab2a8a2d5c2ac8ef8aa8b0f3c48889150ffa203c11781b10ab25512ba7c26507860f6c83b8e6f1a863afc668974b8b565ae43fd931b045e06c42ac8eb685ff5d2c17f574d85864d5a773c6931dcd584e3889612ae970b8475e574785c236aaba1c1ab034e3592b3ed67d05a158fe0e5963eae7b064412b833aae730a1cb3b4691a1ca1a4280cc3c120320654b1255ffacf60f5c2d595fea6330cd4acc825c98d73a4c77e8c6b1ad64c64af9478f8e661e3a9edc3030e461c8413946c38ef24f6a35fc6bf0d861822b9bd5d527ed5cce0e581c500591a46168869104e200b2a22c3cf28890d4e1e885ab1c5e0d4c117505b8eee416aaeac04b009a0ceaa1cc57d09224202835c10d20d657546064681a302462c87f917f2312463401a861304aa116c9bf88cb1f5502d605a868084cb50e41c68264939327241fa420b84160bf44245439a0ee36aa132c26528720b7414094191dcd5cbe40596898fee07aab32c249049e0cdab0ec4cd0996123cb0e563d87c65a2256dcadb15be00b2b12d5992b760cd2a1cce2704cb41dc1329725287237faab7c5ab07ae4c6c486956e84cb1ea413255a587ca5992accc3350c620ce2ac9c5ef24a555763948546a8bb0f8c1b454178b7a569281fc3c103220cec026821e9fbb01f40ec4619853e505c3c0426584ca5c940868618956b4c6c7be426584ca0f04b128ab4873b203c1ce4c59866e18b48644ab5956a09941e097211a112ad613283c1080235fc13283c12e425ccc55a903f2e5e31641d483d9066e3f741288809104e3704a26c0c70d260a8a62ccc2118da2fdc140973320ae20244138fd118b140fe7b883a92d013f7682b8fdd1d292ad605382d91afe1c4414097451b812ac614097448a3b500c14f42658a3a09946688cab05ba3f6c67147c784c20da230cc2eb24b514761de8ab104ca14741de8cab021a5cf41ee903e8a3b0ef4a2e8265156a32aa132d07704c90ae61e583f484cb081c30c830f0f8e564c6ff80c305ba0a04b5c955d289a56641cf826501ba03944718d4284cb0b7440087e3021a0ae4091906b0a39098e13282632c795b5e03a81d2aabb1fec41282172aba0a6aaccc337067209440af9598ad630f7cb9c55939afe0ef430c959306060cdc19c825102be0b74b5855939afe564c1de86190502030c16e82072d721fec4008829053609447498337079a5112ac9cd7f077a18643d48ab507ba0ffc16c959306060cdc19c825102be5ac606182812b335cdc10b55938f520ef46bf8ab507ba0ffc16c8619040e030c14096b90ff62004414829b04a20cdc17a884928965d0aaaec15f2ab92ad63d483bd08020f7cacc4ab187be5bb23e3c2070c321f1c6ff96b901860b7414087fb100220a414d825106760634a268337073e0a0416e96b91d7a1fec5588ab52d62564c6a156b1a63603941e990571d7e1e6cb6b544d85ea0c0c42483cd1cdd1f1e3e390c187be42c63cf96808f8f04343e38e272e7a0f741de903f85de0ff23e3c7c707be1e8cb4047c7877a18643d495d708020ea419b90c90be217b431390b10ab21d3230cd747289a334481f8cab078e33441fa8857263e430228ed6b1188d0bfe3d7925a85730f5414082dd0ff620043fe87c7105a21243f1882910ae0ae415a824702460a7c14d86a50d46017430c803504aa204c993949f05fe147455988bcae930f74990544da89a33dcba3c71128455d16b2894171fa14c5e1ee9316ae870f341ea8e94ae8316f499656d787a64c6c41682310572167cb6b573dae6635ac67b96b90ff64c6c82b8efca847508cb5c5737a8060a6a1a1c809101a20cc4178342ab072014ac1544d877a5134a2ec3dd2e795136a2e83bd289a0f64ba0545d8e225174accd7331932375c68495992d715cce1e983d51ad951361de944d07be5d02a26d72f289a5d0cb9b83cd1932342414097332d715176a2e88051216594470957439be638a41e88e291a325174a279048ae831e8c200573d8f521002b9dc0c319315ce63d1944aae6f500474a8d352e6b1fec1ea931b20ad5cce1a787faae63080c2ac81dcae5f0b746bf572d912a1432b95d33f07e5101627985a908095ca6a3884d0ae4f) (ReplayFast.packedGroup 6 0x5f9ea0080d8afcb1694b7b97a507a6171c6fe8c17156a22ba4e4c6931aa915ce4e483950ae65e94bd4c3d31ae915cebd38cff0ae633f24e4d6f72f5233fc4e48cfc83730c140dc57178bda5c5abf1c5a52d7a08b2beed1a7022a04648985255969a1a6c5b45239a49e48a4928923924aa460cbee91288027004c008810aa4a75e8491492530532460abf0cb69275a2d8a092c1251f7b031c7de57df96d635dc16f8da2afb716ec81783eb2fb55f7602e8abeafb7521c11c57d987520e7c17f57d7adb632f286fc04b21bd4eee9dd97a52dee0f4c6fc53bb9a2634f416d93baa08f18ac82357d5808a437c05157a7af4e33fabd4d6f72f515f4608a811121fd5f3e34d8b4f16b22cd41e3978ca4cb4994be797d123115f4e0d897caafa3043c89857cf8226045c87f57cd80e6011c0505265a35a45d408e9106a34f469c932924eaf971694b5e822eaa231dd41819510831b06340be8104af93136c26a8b6c8c93496491c924f2496460c928864903595f1ebe39189023644c2be3c11f024243fa830d24f20c244a2bded7af2f795f1616d8b80af631354b4b4b6796ce1d0c5b857a1af425ec285bc3c1041a4d0c85b83baaf735ee46875243855e0aac92157b1af6235d2be1c3f72f430b84bd057c1969a33fc16f8cfcaf535ea467f57bf8d260de4b6c537185b60b845a7505b8b4a0f24819c5c926e208c22ffc3c1041a17fc819905a9fb7340c7ed8b4caf7b2da46d28cff09b25eee2d29696af732d54b428d3c8ae70f1c14083f50ae64e9abdbc3d32ded5ed69d589ec8ae721542b988489c0b136c26c8e04af6713646d857b185ba2da2b5fcd951b525afc67f57afaf4a5eb61708b4cad7f16a41e796beaf5715ec0ae57a9af4a5e9e16d8cfcaf4b16941e496beaf470de45b357a185b62d8abcfc08709b6117abcec2eb0de95e6e9d58ea6af33168429750438036410abcbcc17164a5e56b428c40af274eac6205791ab06513c3a1578f81f25b32bc6d39b2db55e2e1f187d6af130f2c1e48d6caf0f03e447d5785873e1e52bc1c3d3103d5d961c380a68fa316f41ee87d0a32b0bdcbb751458d3e577c10f4e8da32a4512632cc651d191f1e1e787c6ae87166c1124481aeca120430456d78e1a5b5a632d74318c95e066cf8d9106ea36aabbfc187043d0d8e1f581a505aa0762186c755077e5c841f585bf04720d8c47d80db041a1dd418680b507755df68c19129021e469a386c023003a042a240c481004e042a186c1590e1a0c3241ac281106951d617b83cf28e94c969928b56aef70dd4b1b9779a66e2402b0dc5bd2c3505c60d88170a49b16e4926577787525892115c1a70455415e1ee954c8f1f0f443c74ceb87aa415a3bdc16b19d50c461f09626851f0a3c18f83110ef55d561ec9754aeeb073c11e47898c8a19243c457739bc60dd46f95727820a5c9c016577182de5aba3e3c80b107e1f1abb7c2811065587e1df95188f8f0bdc1bb961e856b20244068833105e0bd43e382b4aedb0dd4825576ba63a5552bb4c4b911f55d9ea278fe4aecb009400f810aaebf0f942dd975f0d7a1e621acc37706b15d8e3cf9602abe30f34af85761abfa0f3417b8802aebf16ec30487470d821e6216bc3d705ad52ee2bc94baaebb11b404f575ba30a497c08f9248a6eb4c6c486937490731c740b788388f1f169c3c7559185be5642675c16f19d54d36ac1934d2c6d5d661bd972b2bf93f9eaf08fe6aeaf12e411a5755870e0ffaba9c3c507963a52ba8c74b29195d3e0ba917a858f036c16388faab730f94adc574b8ca21822ba3c3a106d55cee1cf9320862f0c5c14d57298f3e1e52115c3cf107a4c6c1ab822b04c2037416656ab87ca1d043cf96aaad135a243ff56ed8f360692b54c3751d2952ce02594b285930b1c17840b5859202d20b8c3d10e664fe45ab416582ca05c43e0564b87920fd2b13d31b121a55bc1d89374abc31ff498f95cf84320c843be558382ea086275ecebd2d7155d60ba964aaaab0f141f9537587ae4dd23a1c3cf0e85524602a9554a8eb06c42d483592c4e08baa2fc2e507b60ffaa26d58304355006026804b0669499608b9128a1cb110432f50a382da4432845cefd2d520352835c0110331412619c8051066d3bf600d801101a931ae2d583d7045d291e1eb8a469623010ca74426587ae4122059c26526d602ca525c3c10e6125fe9fe87632ba90bfe98c8047066902ce13280b31fe225fc52582fe92ff02cc1c182650166591452580b32e8e25fc6eb974704ca0f84181956f10aa0ae46d54a4b81660994af0898185ca3752398c1892c4a59ca059c0b31ba90bfe08682f305fd02ce63580b31cde0b847ed8e7e816709947fb80b318d62c4477e97470e6225fea3a8d428e633d241b98265054a0f3c6d58a4b10aa215c42c931b121a4c7c3fb8731034e57cc83581ec8e6325fc4c08c5f18da1dfc3be8e2f2cf61a3c34487130e6222fa77ec38f01652c4663580b306e62c44737940121163af699f8a4a962302cc635838f06e60994ba38ff7162235b46a1945f267e0ae2588cebd079e2c44af98cf91d7e3c7c7744ebd988e2f7c63690a3057131ae1c680b29623202498d87fd10aa5ae45ef8cd106f2292a059cb11016641dc75e8ff704c92c4613280b307d20ef4b7642d787e64c74af940b3816651340869747057a492417980b32e8e))))) (q (q (q (ReplayFast.packedGroup 6 0x4944894924b23061a4447455dda7562e8a67fccfd275a33faa62c8db099550f6072943ca7eb105435a844329894db62c385910999469e03e8444a2eb197430451078b4a1fec3fe931b116208c408c85c88d235df4be89107023645d2144c415273251c414483e130324f6c8248690831f0b440c7501987ae206a7eec6b5088906568d397dd220e04848d6418fafbe35dc6dd8da3078e04920c2d43b1f0d04962d193a8821f041c092818f021e1b5c35d86d90f521c943b781852962531c92981950a325f120c2c54d0b7a533c03e8236821f063c09285bd020e1ea4392854d0ede3f7426884cb27ea134c3778195030a537403d810e9fbb1dbc092854d0ac61c943d481070b7a063c46d936d27ea133426986ef021e0f0480c8f0b30220ea47ee8234a7eb162c2be9252a6db061403e94dca4a75fac2914fdb8bda11120c7c561024906160c7818511e25372092c5bd020e049437186cb099a123c3b787630d3a18b47ed4125820e16f4092974921cb4dac17547b5ac1a2452368c7b50b910c1e18385a3148a0f2c9ce430785c23ef2092c7a90b7a041c18384d30dae1b4499094dd07c6043c9b59666821f035c16897a10b9622ec42f97e1024a460c08791288da30c1c271876f0dd21b5c2de81070b821d5c3b190e50ada4dac44f86d126ce577413a50e59ee20ea499046d1878216f487294dd28724dec26843078f521dbc08392530da20c1ca5c97e8860f16f4b9d83068da3494c3b785bd020e17041e087632642537481f83a9175a1cc486482490ada17ccb6a853f09221322183c6750ec21b4486490db060e5c52929c7a90ede16f4083867729725e842b59321234e49241f18b1d23135e8c5b44fdba6422eb61d4839f066d23a622c8bac8f9f008c00a80d4898312748c44107820e1b6435d86d70da203743cd876f11d23f6c3d48f4901ae13043e74fdba62e1584bd997c891d3041c36c86bb0dae1b44365879b0f5223a47ed925326d93f6e9fa84c101ba60149b685572fca5f047ed8b54ad7f1d8cbf748e98f521dbc08386d90d761b5c36886cb11d2494cbdc97c4a4a7130c24495a724a523a63d4876f020e1b6435d86d12f4223a4bd99800a6db131426184bf01ba5e84c0397b326d923a61e087a9020e130c35d86d70da21e6c24485570ec6569c47481910675494e06b9252896f1054162c5870b22131a083d81701ba1e6c08384d3096e12cc25687a9301d041ec0b876f020e03743d497f92e6e0b6416282c1300e1d5c2a697a527225afabfcc7a92ff15cde3b78107302e1e6c3d487251e925cdc26080dd0f9d5f16bd097c4b0330ec41819086b02f041c3d48109302e134c27186ef0dd25f267a480dd2f425f22c0bc7a902125fe6c0b82eb2ff15fa6bd097e8aff31ea4bfc58178ac2041ac0ac3cb2f19604e26c84db19ad604600a8305030a4c62c07d36d2f5a601ac06c08703d9602e5a1970f16952c9e5948b33164e60262d197b0813306247b8820306060c1404c493b9276135449a57adaf5a33fac03cfdb19fd60161c7897f92fe59cac01c62d0d395fee3b586f4af7b229439a536d8b4a416c2e488af11625aec98f93ab1d592ece5dd84d51765041e3d4810701ba1dbcbdc97fb09a61bbc37498012f7a4db2c00d7b901ba0424bd0936da252492c928936d2fff017c7c957fb820e1dbcbdc87a901ba5fec3b597b3226249b494184591b46416c68057fdabaa4ff2bfdc1070f52042417597f9af425ecc92757158cde19d43b086dd2192093c1d89714af8f4a1c898918924da4a0c9428031093a116431c94d126a23e123e7c7cf0b46171c45788b126361ff4be341b98a0206e2bfbcbbb0d022e8abfac2e105ba328abf9d6db2fe3201448593aaaf93035c8c1912924a24db4092845317595f1e59a826517765b6c5a557c581ae13048c1924b249e44a422b8bacaf675f24bd98b6aaf734e0421487b70c5e0cea311c6230c4e0cdabd7c5a30e6d5cfebe28ba2ae1f168cb4b56eb8b3a10aa91cc3cb29f53ef65c482db175523a620980dd2b4e4e2419b85f506060c1408290612d7e1a062d1846f87964e9a083c46f09c619dc24484130ec61dbc3d4830f2b620cec02988e905b21b941758109020e040416097ef27ee49547de8680a0c3360cbdb8d0c956b0b8450747cf96c25e945d5446f956a1ea423782d9087601e420a80dd0f360bac0848101058a0b04a94856b0ede1d5c1b487ce956b00543d4846f05b210ec03c80dd0f360bac08482c5058215ac3b781d52e1e1f3eb5f8ab51fb519262d187ce8b3b0f040c8804f043d11be2b5846e89835f1c830446f8f5211bc21d843d098212f420a84e301ba170433b86f50d0a00bc2ce876f0eae1d8c91c8c59073e59c49fb8649067651c49db836aa473093c1d483b10606505c84397b891d323a437a464981ba48e4be397a116d20424bd7459d887600543b787630c9241241d3859d0b2a140c2f8973e8c9300542ce83b5060e5baa237c56b087601e420a84e301ba1e6cbf6846308de1ea43b787570ec65fbc01180af01fe04040ea8f310c920db455a97c0afdf0f04a948339066e09249d057ed8ede551255ac5a52dee171c1eb83cf115e3a4455a8c3caf9f0684be557b981ae5f94bdc97c12306493c894811d2f9d5fae9c0833a966b2cd4b6d8b58afd3035c9289183249e44a422d811d1759) (ReplayFast.packedGroup 6 0x1d32b8ac45308b2427ab84d709089e115484f5709a17e112c85256dd88e214fc0fc88c4ad7f430c854844d1e655aee308860f21655a8e03182ab01d55a2e2e98536ad131ea41c6945eacff1844b844437877e087a000c449092e185c21b80010845150e190854281d718fc0755667948a14ccaaa566582da5a2466d534787ce08e49a39320ac9b0f242d293a8ac832174b06c88b0b8d42c61f590b0abbb05b410c95d5a6ba230aae5c3df2e5154f62d983dd04715486241942a82ef078c0a5803f02ed537e026825d0bda43d2a36c06f008a51b2a40c2af0c8a09aca409520a9b701b404f54c9806a022aa2ac05d011550e61e585a72d160ae2a08c5a30f6a58ea9fac2e3014d4eee1df9742a73b1a4c5dc5255a4aa2ec426a8bb8a4ab136c26c8ec6a4a7534c26846d18b461b42835c01d20d549361ee924ca4970f641c383fca487069c1e797caa1a30864a27822ea18f14cc2e54905ac6e1c74482423387ae08ca7eecfdd099541861ea8648a0a723b439a4f0b87065b72783c383218d33fe1e79052962304dc5884b35877e5c820bfc17f28212c9e1e08f0a84ef00f413b410182025ce2439c3d110e51a0e2d596ba898b01d4a9e44bf80fa590221fc4d50b9510f61e88de881331dbc04c439781f2051a182c3d5139d041e1e38f068133026436c86bb020e13ac3cd87a9028e037407c84bf098613141cb422d8b464e742e340f18a7e469a04cc305020e10fc09680f101ea03e4174879b05ce1bac16c809909d608b421e83c12fda08942bc84df2d7d10f65938f3108761d8c3ab843d0d06502c18194df27212c9e24487630eae155cad88bad06761a0ca05957a845b041c21f80f901ba0c14174879b05ce0b641168cff08de418221fc10709d6132c593843f08760c141738f3105d21e6c16c8099166a041c27584cb087e10540a080cd019e5afa59ac141166a5e2c3eb94dd07520e7c82197e6966b1d8c21e95d528aa0752593c10709d60504a5d85c101322c9c1e08f49019e3ed40c09242964f041c2758141060a0b9c17482d901321e6c59385bd0fae13341d4839f09225f9a593c4cb082a160ca5d830721a22c9c2da87390d6a5874248872316692c9e79885c10ada1c9492994c9087b0a8c3ab85c706da22bc458931b121a4c7c21e8d2d274d10f621e9793275e2c9cbc18e6ca487132c3b1856d2cca4fd2868c9931436283cc0a8a369a5b0f2c1e383c51bed33fe6d78da33012369259ad5d501b12c9e9d78de916ce37c24abc5f30c021a722b9c33726560cd21cbc22d20c2171c45788bb2d76217cbd38cfe845b168c2d28d0c821f0e7c1b540998ede08b408781070db213ac07c80f10ab21d8c0a495d501320362116c10f0db20e5a087c107060a15cc096967301ea03e417386eb0dca0b641c787a909d61e6c3b187570ac615ac2ac97b9021e1a0c181836d272207d4a6f410f8546037413093992cfe17b418190c9073e55ec0d081f5067609442e397c7277622bc45884d526364c7c1168d3b2bc6043a348d4db27551a0e15186828ae7041c275830505ce0b643d487630eae52ec99a855909963cc41c781410176575406c801b09220ca426685ed0b3e16f412e833b175a057c9c885c7115e22c498d87fd263e085c2b98c708d07171c45788b111764c6c48687fd263e217c2b9843d275a33f22b9c69b0ae61d0cbcd4573afae39a221ecd411a5a2d5c6a34397ac9a041a194c56b0ab21112182c7a9020e13ac18286850292051c05d80dd01f203ec2b943078036255a182c10709d65fea0dcd72b043505f60be81b88547168c2d285a11ad1043e45d885f1162209c14d839707e9041e083818f0db21bbc2c185c10dca132c3d483050eae1d8c868876f082a4db4a5d86eb05b2043c10683c11e9208947da903f2cca02ec0c093f50ada10f423180d5287202c426686830b3e18242e38635116222ec1288329104e217c1dd83c307ea0a8c3498da4821f041c0c786ef0f52043c16c8306860b1ea4083818f0db21bbc16c810f060a0c1e06b926524a90c16a5d9334831f1e6c083818f0dae1ea4087819503ba1aec35085c711624c7caee83070efe1a4cbfb428981ca5eda0eec5a30b4a2d820c7c30507821dac083818f0dea1a14a1c84cd0b3e23a20c7c7630ede0c141e0903f1e921ea40ee8757020e1e6c2e084d309c6172c2b688b1117616d498f885f21b6063c11286910afa5bf4b51853f2fde577459397392cee0eacabd97a32f85063e08385c103ba0c147a484e30ada16d437184d30ec61dbc1e096650f521d5c3b5879b28723bf43e7818f09a214fc220828906d9063e2da8f492f720f04a1c84d128e20b440c797a124a244a422c924a860b041c182810f032a1dac37a868524862d64bf88b34a4871694474d5cb0b8d0c1608787a903ba1e6c26984e3060a23a25b3c3c9103d2d3603d940a91d3172c45d885f11624c7c3fe88af26362c9cc058b352bba5ba498581e304310c16083830483bb1ea408781070ad615640ee84cb11b60b440ca8b6916c62d3492a83c924865bda0eec5590ad6158c3b787630f521dac08781070f36134cbdc81dd0b9622bc45887fd16ce0c0c7b888e9166a0f84ab78b7696cf0c0c7b8830581ae1a420eecb67266a06247b896fd04060c1403e81dc96cf172c45888af26361ff406b869116ce2cd2474d7a101ae)) (q (ReplayFast.packedGroup 6 0x3efa15dc61b04de39dc9c58fbf0a0a566a0c2d01104de191c308866311924efc4308fce826b416415d80090c8e09bca6888c9277e218409a8fd504663e1c791413584de1dd409a84e31b7504d6814864704de534446787d311924efc4308611115a10e43c2852b09a6103437185d9030a04d2295c2331f9d04d613794d1119618443ba8eff1e6a04d43b18f3a830b191c0c294d0887310e436b901a887309bc87c8fe920da1b6c119953f210a3d047d18a2f006e3d9a15dd0b927a242a478080090c8e134c206826f0eea1b8c36b85d9215642bc306943f119623249df88611fb208cc79384390a5604d43b190b2826b19ec37e9459048a091c51a8a270f0e1f62004c64704de002409a82bb0cbe42bc3b1876f2d763c34a9f8ed28cbf04d43b782bb1e0a04d4004826f074e0ebc3ba8f03203617643d783fd0cbe3f848268f232e7659fa7f0c611115a3fca781c729075e0ed4119836b1ffa09bc1198d97069a3f3a15dcf05026a002439493d1086609bc2c383af076a163485490e70ede424c78182331fc2151c1b582ba9e07424c3238729075e0ed479980371e0641747bfc36927793c0e7818f329da719a446493bf1da53c368289089115b01ac4564f05826a17643b7856b0aae158439483a70b0e0ebc2bf8775076a09245198dd91baa303c6e88dcb2bba1ccc64d8da1261a08941b4836b00a2537c03d934728153c0ea9f865f1f3256ac83e4a2f80be01a45174ed384de2184a4d805f145f019478682331efd197e3bc877505865c7a119c047090650c209ac0090c8e4f4413790ed21f242e4308866311924efc25c949b00ca3e8a004d3d1001217b482c81350c8e1ca413782332d761dcc33188cb26c6149c87e90b92f6e3f22293c0512b0908ce21993d1001217b482c81350e521a8432f864704de1de419990b91f92184401f8663119623249b193bf084621847f4869500f643cc24e8f7b2a425ffc7a04135a0b2191c269826f0b0e1dd42ec87630f5e1dbcb5d8f0321d6198c46493bf10c2518c2938ed31dae1e142e188af263608cc6a79749026a13c2293c6472d76198c46484d30aae191c20687751bb237545178dd10f0a170c293872b115e22f433d867d1e0a213a875c3a7075e0ff282cd3d120213c0e1d383af20b1002600482490eee1de4a414b0baefa405a438c13d014900269e886310c5a17cc305864704de0e9c2bf82490012438c85590f10cc6232c4649363277e5edc43094631f823f8c7cd805103ea055403a802d015e3dbc01d84250a0a08949db400984de00242ab8db8801319ec31885f30c16191c39493d109a61034137824900123c0c87486fd29221e143c390ed0bb21dbc84990eb00a254ac4389459048a091c58587d98fb2170aa95c729075e0ed443094631fc23e6403a81f502aa502c0ec810327320da2a48c7751bb1002633d8647081a1dd433188c9277e002445e86fd29221cac6ec54919da210e42418f3a8013191c33188c9277e0024a4d53d1a7a219ce31387790eee092433b8673290728cc30453d184de36e4313826f0ef21ddc1248a170cde1822568c6730c1109be9e8826f2922111cacb847b290509be568826f29b3402478a844d20051b4e32686d2a9070e9c1da872529b14f469e890109e575c54795844b1e4d4f461378ad1217f40242298f14a0b35df41fe4f2fa7a23cbc22990be95a309bc8048ad1089656c48014ad184de2b4403680210b0e1de42c887770492404431390590c1142962c3859109a1416632684d09fbf430c854844921a52b46023844701460804a3583a7076a0bfc12c48efa86251ac0ae426f84de568480148e18e6a19ec47088ee8a7b4e048528ad121663f7c828947111b60d0425885250a7a42bc85a86390cca1bf4a954fdf8c7e12c4857866511924c9c7b184b31f212b463b190b884df09243bb8779082a09bc30486550c6e45d4be8845508b2184420d8f2f1e3a3ce42598f0d0566018c5688f2110ea5262568d77d1e6a19eca4148239e723c741dc83af059e5ca4790441b808e0972137d7d108aa116422383af076a18c40b28f2f21b2011c03980a3286251ac1008fdf1f765bcc8488f5920b10596318862d0c22102c1d783b50966059402b807d00fe01cc7888f1d1e6a3cec786863f09623ce433d82b304de3cf43af83670cb109be12186fd06aa17ac12bc82304dd05962f684b30c6218b4308840b08360e9c2bf858d088a12c4bea804700a2013412b8f351e763c3479c8f0f0a46089c78480f10a7a18e433d8507093a02ac7888f3d19be393c56880610dfa05942f557d58bda12cc2228f1502fb10541dc8591049211ac05180b9005a05f412c57d1af8e4042be4c3b90b220ed42c68133027202e401697d528620572be3c2490c4e5d2ab94c2ad1ae519663bb87750cb25ca2b79d4712de6236abe2c05b03ca567abe1d3511ced43ae87490a921d63efc37e8542af8300dca8b51758ef21ddc20a9174a12f425494b866b119e1f4c84b8fe306cb15041b2465b8d0e0014a2c43658eee1dd432d83650e99566e028959aaf6f112c73b57a78c2211649c5548f8cce523ca2a574b8ef21ddc20a974aaf470134bcdc12d27f95df6373835ea7e721d49f9574380620474045573b88a601743d957398ef21dd43639737854a050ab95c49d08450d7e3bc835eab3f1164acf57298a7a) (q (ReplayFast.packedGroup 6 0x4044026c04d02fa4032236c06f2ab105f600090090962406a0b2c05d01d50136806817d0cb611b431c804d0c1a09bc0b2864726c611a429e80370d263e12323c6390c1a09bca924165809a183413795251e4e0134306826f26c6025478481652b7511b6000846d20ea04f424180470d4216442c3925288db089c7fc417da01a196c323804700e611b4be6813302fa3f6c12e4647a01a196c16c8639009a183413783b9075e197c793866711924c9c331864720a1198e156847682cb11a40b2465fa01a013413782970cb6525446487bf0cbe198c15282ad1e623d5a331c6391e5a013232fc26f292a23243df900d0cb618e4026867b0cbe1aa415282ad1e623c7232fc26f201a0134a4a80370d42196c46787d30cc619bc08a88c90f7e18e433d82d907720ebc35484b326ee0ab432f466f96ea138c5b5466385b20ee41d7810d025e515404582d300b2197e7988f888cb70004804404d80020134862835f0dc6433a197c86528a9013613787790eee092420a97c7009a42a487194850c5a5df47b691750c1241f401d905d0c6e195487382ad065e3ccc023807308da5f34be4825e865f046c02e9562809b12c4585804c844f11b409e97cc809b196c026803f21dd013613794951196233c9b187d3007e013401b803b1e6a11ac7b7404d807e18441378425009a097412c85ed0c6243c473b8fc1065e11a49bd909502ca0146be28fe2809b09bc1d3857f008e01440268f351f82089c7b784691ed605b4648465b84de0ee41d78249215642bc838862d22ea414416782ad116e35dc02e846d1e4d191e9bb8f3088731a243498a191179061633b8ac2807f1de4c01400b80ca526a000c001200500263ab86fa800309bc3bc87770492002c00086270012125c3c28db08013000400486628003002c000803f02be0024137857f0b1a10e431885230c8e18f40c290d90a0e53520c2d51726a20612323d0d321d2125c2838dbc8a57125c6e144398016000401f800904de14acadd84388a57002c004843304de434c24b8db10836122221cc6170c7a199c46593632a2e02547b4400b8002002413787790492002c86a862d0d2a10e4869863d29aa141c86c876321c110e63bc87770cde19dc09aca170c11002e000826f001604d421c852b0fb2141c6d98a1f0c8e197c87146478ef21ddc12494850c5a3db430486710d2914ae0af83a70afe02ec24c82271b7a324c283817502da43a46c58c07071e14aa21cc001026a09bc7ce967f2f861f6209ac7630eca43b47ce90f3290a3dea005c00102be00242bf858d0a46161c2c88433098e09243bb826f0c62158450b86ad1b71000613780010cb6002c24c87868017196c09a800104de1ecc00541858c7a5342005c4390a0a09bc0c294851eda18f40058646830b061487147d9a1e252147bb443980a21f6431395bb08711f6613787b3892e1e1e2b08db08f0b287456846638ed64382000c0010cb70024806409580765caa000c1350002196c04a465f8c4e56ec7b7465b80a2557a21cd6711edd025624c8497012a10e432d8f6d1e12017c7d7967e887351b432f4095892e126421c8051001210cc24481fd2bbe02549db865f8cb63d2c0348646812b126424b8051012a027402b86470cb7521480b46479f263db204ac33300a25b8404a4001826a36f40008439865e577a000c135001228741378db10666014421987790eee0924000871d1b16155c2b2856b1b7e370460395dd1926191c21c84888c8f28742c88587012a4f34a8f4095874e15fc04a97ef019a0892000c13504de0ccc29590e90c7a00048789485035a3dda000c6110c7a199c46588c926c64efc000452ba13228743bc8777075e0ed412486270c12194c327836920ca43ec1a58d988873189c5684135887204d43b78fc8887300247dd857f0b1a141429187651f7e18f421c81ad1e8d10e6308826f290a3f0424b94ff287d04d60048fbb087204d43b18fc8826b00247dd843304de1de43bb83a7076a09247e38339026a097c00c8047009a182478784891e8e23cc3268fc488730e9c2bf83b50b1a18b431895991f823f1c29184971b7a1c746c541858c7a002c7c94009830a4164307863d04de19a446493bf00120aee02f949a80130aec00484831e81002615d848320b200243ab90b52ffe3cf2119c8c9277e08ca15dc00909a609bc3ba90290bb236ec6db85a30b8622bc486963b1b461ea46dc4185830a4072119c63d1f0d0616004818483ff017c01981e7011906163a99022826b36cc38e8d888013002409a864727a210341378769090606141198f331e76184433188cb11924d8c9df97b710c23c3c788852703fe566c2828438846704d40c293d104661dbc876423380be191c13786110f661e120c2c76f2171002609a800920061da432393d104de061411981fb0576184429585052b36196c79d878511924efc32f478584de198a32fc6471f0d196e30886470a0e198c46493bf1f0e3c3a295c2bb27a2061411987690c8e1034137857f0b1a10e429385231b6510e6308826f0bda18b49c984391e7643c4832938b26a23eaa21cc6110dfa198c46593632f4e109420f865b1e690aee9e8818503f608cc3b48647081a09bc2bf858d21d23ccc30d86fd0576218c21c8db30a46149c2f6862d2726438c82e8243117a19ec87386d721d910e628285072b36) (ReplayFast.packedGroup 6 0x1b7630085f3093a1a5694686e30d2919ce01080190269185e20d8447082a19c42049279250211648978415004200643b1927d014651ac2b191cb0a0e287a204c4470bf617cc20a840924ee185c94044098ce6111c2fd85f30812008400c844d0ed64a2c89c875b0eca1dc495192a124d2186c37e86d32e2602840519431253a4a6409981df240a46c4030834d0a5a0032339c4470bf617cc20992750c2e49b2338c41b0cbe1dac337c415082619bc935844f24dd19be224845524f1197e20a841324ea1124940465b80c65202323c45922b9185e37486788b1b09141238832883f0ef4b44441b8b1a106c30b841f142e0854323865b239a15acb91465b95ea05b42b589828c8f106c30b858d15ea4d3430584e5142d185e20f85d78846402c8068653251516362b08a168837163420d85d711621ff498f821b093a1dfa2ebc41f0b951746272864e8b1b107c2e5841b142e22c421c86468837107c50b841b0cb6138c272861715ce251c2c980c510021ff444488b1094215c42e4441b8b1a106c20985d10bae400c800933a8cb7107c2c6c41324d9107e50b841f0b1a155c2b2856b0ac22c044c18af50cb313cc31846538baa173c99d464f882a105c2de864e8c63336c0b687ff112e142a2c6c6310a7a1632327c0f9099118c6318858d9162155c2c646318ffa18c4323464d877a100a318ccdb0ad625da20fca17083e18c4323c56115ad18c620f8a17087222c42b2855715be16362c685c68c4f0f2c1f946178c0217ec2f986051619182e4a180b314e5179624d92708b1b168c2d0859f09a6105420b8b09098e1adc582453d8ffa4c7caf1821a8a57248c26c89ec883f126424b841e89bb1adc26344398ffa4c7c10c85070ef910963ba85b12675108e2ec90270bb217342e990292675107ea7e877e8837104c93a435fa99a11549a9432f82de05ac64a42d39b1a322c0b68bfe84df016408b845b011506161df965482cb0efc78b40958c2e0252026c14b278500fe020842480133cf41a58822800b119c9c04001800200142b095a6800b4e04000c04d09a6196c01f8f3100fe107c124865b007e45d430580052f8e0004026826f001242a483e8037092e108c090950880130014000804d04de0024801403f800a196cbe38001009a09bc01f81650c1a061483890512d4601747c888b9098642ba0c2c04d000a09bc000865b2f8e00fc0b297c126c6232c7d58ff282cb42a483e905d006e185c24b812100a30cbc211403f800a196cbe38001009a09bc01f90a9006e185c24b842310ce223426e865b2f8e00040268117023a3e64bd18f6c807f0014000804d04de1de43ba860d007e414431f805d1f56059446482a5264e527c028849b1ec256ecbd185ed1f223d8c85786c70db242e2028c3410cb609bc3ba8db11b8a196485a87330aae36fa01fc26f000200140268009aa4e5f02002c65b2f8e1054000804d04de1de43bb8249000a00fc85590e3006e12643088f6f001243bc32a86090c6243c4028905f0c7e01740be907f2f463e6c08b971a82fb18fc090948e80a300fc12487770ef2196c20a800921de1954304863121e2000485580372f8e438c026826f00fe243ca9f907f1f36048402c808b0fa6233c7c592970ebe425a004c03f0cb65f1c000804d09a60ee41d786a10012417c798805120fe1bd4169812101f62dd2028c03f009a196c004905f1e621a84269841a801300fc0268005215612647b7865b2f8e438c3088001006e09bc02e957711723e6cbd1907e800b14ac32d97c70012000401b865b009a09bc30893b910da4d8c3ea88cb000a524c29e40058c2209bc00295c520bd001632d800104de09248ba863121e23e2c94b875f06ca014484a4001809a134c000826f0492001431397c7213e05f48628497058a1de43bb864d0c120614573417d80025f1c1af86dd219d00160009009009a001421c817d1e6a3c9ca42853d1e1218e40d6453d882a01343bc87770492521431686090c6e19540d68f7282fb05f4295c03f215505f6023804d04de0ebc1da847106de05f4295943128e212647e78e751fe60d54811452ba02e52147a74439800a002601f90e2800b00140049002883f243c20dc2c126d905f6039847106de028ca18820106d50026026826f001104d610080a28013125c2388db0800b04d43428415009a134c13787790eee09247998f391e4e183432a840b092e18243188f3b001250fc46588c926c6545c20f80051fa6179421c40099e6618fc31d8f1d1e7a01fc48780091b8504d6026826f026a3ccc793863902fa3c8420d8f090a7a533220dc04d0d42134cbd1936c82fb013409a8f27092e1a8434284d305b21bd46e14135809a1a8434284d304de0924023817d026a0b6437a852b05b2183403986a1082a0ee41d383af0afe106c2c682d31f223cc4b5190508b1b04ac05793f7013a00b40bd930c88370a5c7b04135809a1a84269826f083617b409a847100e61644be6844502621ad229ed3630a7904d6350868509a641c437a8497026914f6465943e82fb1a1402690a9092e05f483e8073008e10541dc83b50b1a092423888ef2f9a00b409b963282fb1a8402684d304de0b6437a813588e23b1a026c04d000205f486181350eda433a09ac0010ce6189c13787790eee092409a908d075e0ed43278653219a3dfc82a417daf8e)))) (q (q (ReplayFast.packedGroup 6 0x125c8c6442580ca10942eb44858f3a176a21ac785253109a63c2928483d719c40f54143ad2e2872044c75f0801021693684c1250901962fd86010d8e021420a841700ca16bc26480fb0112008400c85690aca027c4a38acb145e135c57340898bf617cc04485651595019604285fb0c021b1c35080650ed628b40a189c12515050e5088415082e03ec264859f04d21dc49fa4065945a01940a189c085970f5c1164269890a28b212bc41b1119050e0428417082a18042fd86c701f613242cf8a2d14221a843ea85c680cb185c30085fb0d8e021450882a5082a01943ab87630ede0b2c0a192b325fa4bbc96c864b00d64fb41a5825710f1050e1528415082650140a192dd25e64b5c9588611069657149ea8268859717ec30086c7145a021450886a1082a105c16584c90b3e1f542e14143ae6e104c95c92ad255e4adc30886fd0a8647647c9843500be01a4292913f1ea2481a032c2a5082a104c97392f525fe184403281432575019631e82cb23720194a034617945a02142a5861715261d5c3b78085145e111c0108019286251ac3f84a93882a104c97392f508964bfa2a5c4d515cd12162e388af121a2c5c116967b15b5021625a8ab9152613842e985fb0be610542098acb010a4cec242867915e9121601080190ad2027a042c5fb0be6105420980850a96121450cc4150826286257acf2b2d7d2a4e2fd86010d8e4dac51684d30d422a4a56dc3cb13c12ae62fd86010d8e1a849b584e909a628b4549c7d50b952a0e14b821a93e32bec80c89f08fab22bc3ea88b09423105420b85bd021213224a8c9512cf6263a4e0c94709b22b9a4bec3bf07f910fe51683638056008456d897d0b7e0fac21f879f06c5261e07b88fa887f25f42df8adb0216105420c89871572270439f85570a8e2b2c0e78a932ba62174445843f15cd27060858b050b42171c458931f0f0a1dfa4becadb021600ac010897d1422074c5418af50b4a261c55c8a9313820de4bb54a1194225ab2546cb67263a5ba2508cff115b600ac0108a1103aa1d042fd876f27320db2508c419082a1d042db85470ed6155c4be81a1151a134c2e588af11624c6c98f97b526162842546c415082e132433780dd2fc62792337c66f082a104c936927708964a0a541c415083216dc39f85468ce319c454681a913b527069d78b0b07922a0a4bec02115b600ac3cf83df05aa0754b55897d12a2276c338920492fb1e7c9b496ab07be0b5456d897d161a0f3c4e0497d92fa259473ac1b124092c362d2879f07be0b54b5e8b0ba75e207c5464b018b4a03941e9903295eb042c4ff4adf86064c62204c413081249d256dc10b0ad615645828acb15ce1684bd84a3587be28d256bc0db0eae40ba517c415082628bc8b2844b15a3114c8aa4a738ed61d6c3aa4a358f3e5a0a085c79b021528be20a841325ba191c977410b8b76042a513d5330b890d8e1b182388fe31054209927723f6497c941926d251247340a581e30fe1287e44488b482175a4420a8021082e009c08544dd8a660fca085c6b709a21374321810a94335adc78949f787d60b524f6c8af26361d0a26ec4eb09b927061e98a3e937b17149ae95fc935306acb3244dd882a105c2dd84dc93070354b3941bd87c606f4abd450dab065884286494385d25822494c37f2a6d22b61de88ac92470facb6548ef86060f9449448dfa66e58da45bd33f043122b6181837f067122364d786010be60064209802701b21a749d5869312124bac8d0888b0932172a1b3c30306fe0f641b3486d87ba59a2204c41525021024225929290cf4d742e5486587aa08b2431d029204e4cea41dc41b1381208e458931f2c6d20161f28f0a8fbb13642e447d98b4658ea3eac90d263e1efcb3d97b4810b008400c8084884b08342cc84248f7f4eac57647b3800240f47b7829320fd1e1e20d89a88f0b1a4c573476d87ba56d236ec2e92c3103b646f87dd01d91a5631c95d08ce7528c2854671834e06ac4fb46538b76572a30bc4470be617ec33c45d7883626f221cc3e72641108e20d84270bae108c21c86170aca109c4d485990ce2105480486528ce3109c21286010bf6105420b84190b5e165416284c90d8e0b2cb9c8ff28c2f109c2eb8417083240a42b289a90b32185a21cc427083658e42cc843889bf16bc26f46178b5e16522ebc20d087315944d44427882a10e220dc4150836109c21cc4390ce2185c80384490bad19c620a90090896112420490108c2f194c32f85d68873104c80192752002194a213c41b088e17ec2f984150032104c3388409084e49ac9378453225a10e451685cb11621ff498f82190efa00e430581df040207e492e91f91eb248ec12e886b24560d049c6460b804200640514439884e104c20a926b083619c4204926f08a644b493684470042006410d91870ffa201409c88b1121651cc04f85cb0efa4724100860b06424972213c41b0ce2102422380210c2e11342259283226619cc9308427017604e410d94730ffa20148e788b11216172c3be83210c15109e20d8617089619c4204844725061134899867324c24a4c01580210032009c8c5803b0dba1a54a399557013e473c8fe81df02961db421c95e11076109a34ac41b0ce2102430b844b231611348999293250618042f9813d24a20a5c34a476d9162172c56d4427a63e10e43be861b084d) (q (ReplayFast.packedGroup 6 0x19dc24481310de90c9e30085f30d3a00643d7843483ef174456584eb0c9d07ae32f840880430f64010414386fe4e42085d24525360acc8d7402780ca1054013402b8b461f72013c4eb0995006600c85d7084628b4085801903ee134c41d85a308361724458931f275626ba010c37f2af5006600c89091116108c51681f709a6172a00cca330f52019430085f30d3a006417484b70de5006651987a90846042c010814303ee006401380d500565ed43df8a2d09a616942e488af082a105c27181eb0d0500ae1df802b003221b40ce843683d716d42b64021877e08341ff859b26760c9ca7a8f4903ee21a4363813b003217cc12f815f084628b42cf814303ee134c01580210fa216d447885c9115e22cc98d87f70a3610fc92581ea887f5a5c4bb43278b360efc013908084f30f5c40f41eb8faa19c40f59201063e47ca0a1c143087e3c9401580210032009c9b585bd04f24cb42fd86050e9a1054209832724fe49cc922806b1f264a4412ec76b2545050e25a81f7084628b412e87a92c2e0b942fd86010c0a17cc24084d300ca105420b84d10b3e050a12ec5d7146607dc25a80190be6097479486050a861c9c1c884d30f5215ac2959237081249a418f8a648a87006401389828a5700642f9825d254248cc37786e324ae0a5494a443f884610fa276c0fb05a112d625a81f709a6108c51687d109da242444585c90b4a27fa276c1f708461f4451684d32f6a16940a144b589d607da243c3db05ca0ff2134c3bf2a7107de30085f30d3a108c516826903ee121c2a180650f5214aa243c54b159507de13480650bf617cc20a80210032104c0fb84b512ae4bc497286790f5214ac0508487089a459a25bc771014d12d630085f30d3a07dc13492fb082a4bc420992e50896285a243cac30032009c06a940f126909a630085f3096a1a642438268896b019430085f30d3a1ea4856448780ca105420b8413098e4fec26585bd090e21a4a168489096a19dc4ff44b5882a019426580dd082e131c2dd859f084613b45164487882a019426580dd082e131c2de85bb0b3e5bec2118a2d0032009c06c848713fe15ac2e396f7115e0f5c98d84b4890f173c17484b7090e052225ac4b5131d173e20a80650996105c26385bd084628b430085fb0be618144e0848105ca19dc25b44edadee171c1eb88b1263e1efa25bc0650c0217ccb5943ff8b9e12dc30085f3082a0064209869d0c161b1c36a83ff09da138ca6986e889db1054209813309da1ba657a869315850ffe1d383af0dd21bb43b883fe8dab1ecc37790f28d8f0064013812f01a9182e30085f30d3a000420a84130f0a431481e90ab21e61dac3b7876321c64254878831f1f3d173e2c3806521b5137e000922d052a41e225bc065096d108e0328415082e108c2e785d9098d108e0328415082e137c211452b85d21bda26fc5d32a851326227845b22a512d65028f7d1611108e25a85cd0ad2159430584230f0e105420994d914324cea25ac06509bd108eb0a95db0032009c06a4327947628943998a0c860b1e9c2ed406580ca0b2e2118a2c851713cc0b7890484af0f8c11c41f78d2628720c7c4f302da5a94427406580ca132429585a30969019603286bb0d4214ac0c784c90b460c14ba081f6831f1b5400c802701aa063a0fbc5c3115e24343c683d507a228fa0c7c2570c0201943f882cb07ba083c36a802b0032009c21b88690afe166c0ce818f166a0a2c193418f87ba16f411c86d9031e07dc4be42578daa14ac12b80650032104c01380d325161b2c04286c68fe31aec03247d593aa4ebc52e46db8f52061225ac4b50b911b5612b86d4860b14ac26485a30d421ed4b3d83050f1914ae12b852b0dab193c165c4c900ca1a8435d82cb10ca273a165c4c90d420b2a295c4c900ca1a8429586bb10ca24aa295c4c90b46019435084d90d7629341ea878d122e217c2958aa305be0fd2295c4d90992019435d8a4d0d42168c1ea878d122a203c675852b0b7a150c12b86db077e0f7411c961100ca1054010801908261b54ab584888db71364363c41b135d150e49d84d909b62b0a291d04b16cd1326032810b1475095e032810b09a61b5c12b84e308122b3a25ac0650d4222bc486854284af095c03284d30d4223dc264881a84af095c03286d70db6134c08586a1077a12d440d83c3080512d629184b51409148e1de9518896b1694114841915321724457931b121a4ebc4a8838b014d10661de892884af019436d86d709a6095c20c84092c2e15ac54e441984ae019436b810b0be61814209841915da29f42b58563159e1c9c57d841d0e3a4bb220cc4d30d4223da12bc06509a6042c350825708320194269810b0d4223dc53e837b218e0fcc1e386bb14b1106647b898e84af019436d86d709a6042c350825712da263c2d187b50f1a0f44bb2896484af106c12b899f0832298212bc0650dae042c01580190d8e095c0cb859b096a218a20cc0650db61b5c269810b0d42587c1df97550b9622bc4868419248628141e8881a88332a64b3d89da84af095c26984130832166c291854d0e2253d4b68960f0ef91b1e03286db0dae134c08586a10be600ac00c86050e4e067436389b51552587c4f846c782de1c748f8461781ba57fa21cc0f70871150e3c683cb09930f5435d8a40884b02ec0a2406580ca109421f44c18932) (ReplayFast.packedGroup 6 0x623d9d3210f0b0e7c11242738bee0e0c18185f90bda09ca3bcc74116811dde33f869c8e8f00f433394d5119605bcaa7471780b23d9a08bd289235e045c89b46f382461f7c10d46e9829e0d1418087ef03651b8e10c87db04351b5e27985a10a610cb6430852d0659186e30d840b04aa1c5c345412f825e4ff200cc0192645059600c81648d97006492646bf80325fba357c0192a51063600c818c8d5b006485b46978032437a337c019274119b600c97328cc30064b934635803252fa304c0192ebd180600c93da8bf7006435f45dd803258722e8c0190d59173e00c9416820b006408241038032040a2c8c019211d161e00c87468b03006478b454b80321602139c01904e5150e00c86ae89bf0064b6a44c580324dba249c01909890ff600c866c87730064304402d803200b21dac63f00ba184c01a83b5293e0ee404683772ace57121dcc61328110ed631f83658c2652921a5c05d2b9a193a190c5b70bb904ce09994d2858b045c9e9409187064e4201fc51903ea54c2004d0290eae024416285d10d2e00fc8148001074e0ebc1da836906420d2c7f9800900da51ac19a8fa91fde3ff4b889022801318fc0008f2f0986002422d9091245a437430993f280130ed41d7836900123c8a1a5c03f1fe640a42ec85d1007e1a5c162809106420ed41d7836907720e9c3ba8ffd1ff20ff4811834b0f5e1b5c37182cf0a950c861da83af06d200041d38763066e0c843778ff31fde3ff4811866f069638da190cff30ec60ed41d783691ffa407426f900d00f2116c78a81312dba51cc7e78f591f5102462e88697007e40a43b186010eae3fcc7fe8f83204618fc031887501210b162e8803f20523fcc7fe85430eae408a15dc5a311d109d60968224807f00fc16285d10f0a0ebc1da82bb00e24de413a90a503f24e9215dc5d10926161c81486970f0a1d8c190859106ca0aea2c8c001076a0e9c19a82031f9e30a478a81e11f510aee00082bb211a40dc86590cd1f6e1ba47c542bb8c020004a0a88cb11924dfc9df82bb1e323c8c4218f0e892740a42e88001074e0ed4a5584930ec60cda249d0290ba21a5c16284930ec61e1400090091fde400c3378f9e89271e141d783b500a6146421785ed09264e3c00e815526e61d5c1b544938002077c8048fef09263c522c3c2c50ba21a5c3c286610b0e42fc1d783b500e209d40fc945b10e217ea2c3c58700e240a42e886970f0a19842c885d90ad252b42fd4591874e17441d783fd0b0e01c416285d10d2e1e1433083af076a16442fd945b04e9164681487750f5e1b8c03895210b9d161e81485d10d2e1e143308001074e0ed431a8af489bf4024227900c858b17443c285910b0e00fc1619586807f006481487630ba21a5c3c287790eee0e9c1d7877507fa0b1436587af007e4f9426f8ff88d9700041da83a70ba240a43b183370d2e17642b485530aba3cbc6028db51b660a2c6c4465789e6241201fc69720521d5c37985d1074e1d8c3008001076a0cdc33288cb26c6195c7958d89203a400c38e97a7007e3c6232bd0290ba20e9c00083b50c6b1d8c19b86352b1e0c8231ac697217e3622162c3af0ba20e9c1fe8001076a40a43b183370d2e19843bc87770b0e1dd4038946b064218d432b807120521b2c37182c48d971a5c33086f52856173a32bc5ef0d32405a31ac0190ec61d5c9f286572a7e21ac990836b03f2516ca18863508461b2c2a987ae89bf198400086cb0dae137c31a42c58ba21e141624787809210aa3c2c3b5075e197407896f28de718ec31c90f684eb54b41b582748dd34e0c42146d5adc6210a363c3752aa919be3378ffc8d331a4c72a4697a0221dac81442d786f20b5a338c04500de05540ec8549033919be18f901c864300043379031208a0c847d6466fa79e0c7c1918fb08b9f00042e7902d1eb60a6483f465fa69a352a327c05d299103ae159806301d5182e09b94488c0b5dbc42b46018002184c30790448bf75c247ef45f38c7a552226fc0010ef2137c31594af0d2e1b2c2f9922d1e3240dc7a988f3208117ce1498f6d1ed23c247b285d78242568a26fc2d90002137c2eb81210be640f487195a3218917ce2eb85cf009e000414a903b206e017ca7845d780023c6414a8f3489bf137c86a45cf8002175c2e7903c8baf0a541498f6e8ba31dbc81445cf852e3d4a2a5cd73055a0004820829521dd00fe020936326fe00fc38e82548a8b04e4b7c4543875e0ed43948f7e8a570e7c98645218a421514265451b8792086c3fe91072a7513461bd8a8c896b403c98e8cea887f11041ae44398032033ca614435a3ee44ac0f091c6865f0cbc1694423802a509220bd2710a0e4a5220ac57926690d8e1c0956485970b841fa406586022122013c897110d0066165802700320194458931f27562a8a013c02706c628ea013c027124e0b84340406580ca105420b8422884f291429986268847171c2e5859f09a6131a20dd50f1161104e39b83f288130dec1f943ff90be0f84b7483732c4d0c9ebd2869b055e08b20f5c5b90871009e1938a2d06c6009c00c81eb0ed619bc27587ae864f109c013c027059507de2d88790804f00640138a9d0ba200641b18abd13c20f5c032841509ca132c06e96f6804f0c9c56581f7064e279401380dd2f490c9e1b185c100ca18042f9841508261394265869d064e))) (q (ReplayFast.packedGroup 6 0x23ba005c44f00151de63ce877892c30f34997428f85320a3a131c24304c50d0e1e68342869f0f341a74953ae16435a1adc3cd06b52526821908a8c030f8430045dd8b6a177213dc00104f5173e7a496ea849f093c2e7430b86161c3a497c31110a9185e1e482ca85ab0f7c3cf82d489bb13742e343bb87925ea2126c24d049e1dd41ef83ba859f021c26b9168859b092c12682cf059a1a8430b48d184ca0abcb3d417185ee05c2033c06711f24a6c468928e90c70f24bb687428ea71ca4502411387921694b2683f502264cca2f1c24b049a178a092c3cb02491d2628785388bc70fa42f142538aa6094a20bc2d907e9094e3a484170f3a16c42b487532f0a094a3a9c017005209242b4855d03321d4a129c253002e00a412782490aba1da4a8347538ebe1d4c19d450d89e614323a4ca370796105c3a483730ad2264c124886312a622dc16d8925140e57ac1bc89c5125e282a431d23905721c4442b8863067524be2d583cb0496093cab9892f073e1ca4b6f492f8496093c124892e8e9315a43a4492f86da0da40d0839f045e0cd443188088e93105c4c985fd0c0e1d243a68383125e25240658ae8925f105c4c98249125d252600b802501b24612497c3cb13151d2620b8029003e25cc0ec8993144224bc3a48a25146e0fcc42a890d16ae258454689d6925f25241e583f310aa24345ab88b7125d252654a8949078a3af23a4c5b3082e264caf582391a5a0e7c51b824f0492200c3a488649317200cb09886492e7092c1c18a3306d9256e277947e92b316c4b49491991aa1aa241cc3751fda1df21cac26d072a20e248ac2f71071203e2d293ae900758bc1f94727834214c22f1c6b9059d03de125824d07ce03da201c5a30f190e9e3af8754805f00bc1c685e3014d074e486884905521e32017c02f07b6281c1d3802f07ba27140e98a08874f00bc1ec8a0a83a7074c104802f07860bdc140885112161df20e9c3a7005e0f6c1ec83df0786100c39382090b4a074c53c8a9514ae0a0417b88331012585c9d7898a86ab1694a1e41d38e4e100c01783552c2e0f641ed8a3d07ba007c01481d312b2069c9024355874e1c9c2d28403005e0f641ee83c3047e007c01488030f1659ec37e86410d46203c38d961703a60d544b08919112226d4bde435584960bdc48a92ab06aa482a48ac2090496092415682a9254a214448582950efd203e3938403074e00bc1ec8a5b2c2e490c4ad48038e4e100c01783d9122a203c4018a5b2c2e57cc4ad480392224c7c01783d910064eac54348039222082401783c323291c9e20183a7005e0f6c1ec83df07ba0f0c12589d11402275c4e685a305ee0a0439388ff275627a2393c90d10921e3484182ad20d1100e01783dd0f5227ec3d48a750f5200bc1ec8a91041200bc3d483db14aa0bdc1e18281109223fc51643a7882e28a20cbc8032bd900be01783a7080500be01785e308060efc1de96170052005c0cb8249132628244a9816b238a0a548e144038806178e3d48a30805f00bc2f1934281ef03dc16645e3877e264c2f196db1435105e2b486030bea005c01486070492105c2ae8727033a1a7450b8a3b0d2625cc0b78ad2947748c41919294942f47448e98693142d105e2b4855d0c0617d400b80290c0e1c9c0ce8a6b14ce4e2434e8693082e4742519c24b003e00a412781d528ba0762517c7a72cd528b69d58ae286b31ccc1ac4a2587920f2c5004a1d85ee55d250cc3cb04db09b4b1b47f18b5206a43f84a13942628648f3845723c12866226845123c5284e888910f0892444a0f7c08703dd28464198bc284db242c42f840884a7005c014824f04920cdc19a87250331020e50c824d049e09240418a1d1e9e45fc7a6918504da283c1ec82530776264c1de8a09063e508a136ca19010628748c2810d0496093c1f682e123060bac1f0836904da264cb5c87fd10ae0ae43a08a3684db09248bf8f4f0bea005c126801f0c0e00943568a0906f60c7c4a9918f2d421c9a129c20d1421020e1c1824b143228748c0824922fe043400b801f0682282412983870712283c04e895305c243fc8c1808701060bcc509826d0cee462a50ec10d002e009406a4a19818e286a50bca670e3a2b4a508c3d9077e4d0a506c0c313250d6617b8358940b0dd4a3a49ff93fe448490781e7237d27fe4ff911303ca47724ffc1e303c2452a4f8c1272d8217224f2c0b316e525967af822e8037006c008896493c30c0c1c0833893b703140dc49d5878e0b6cbc649cf87920b7c9c3943c930f0f2c1e38e97130e37d24e0c4db0b9526d60d497ca935f03e4a6e499f87ce03dc11a498f8d42132a4c1c3c912ef1a4c474496d89b25932242c5b10909240616d890092cb16cc31a80f3046d255eb60812692a31a4c15d49478bde1a4c94c4927877e1664aec8927261924ee2de8935a6425c2c2c0492b8b424f02494c023003a1afa493d53d0f7e3cda475c0c30a3a5ae2474d62907e922de0619561043522362d188798f8658da360d6af0d82207a3cac5b10f4a0f7c3ca40ed81da1aa2432c8b70c4d218e0af950e8f2316dc3c8486187965d6241dc5b3286a006411c47f187925cbc11747df87961922286c1750a191f760d484048d83225c40546bd8d821af41dc47dbab021bf440988eb0e691f56308805d2b8e567a028c03708ae01423dfc0af0096) (q (ReplayFast.packedGroup 6 0xcc026927f007a499c12e929123aa50dc28b91372b2e114c0ff947d246900ce026927f007a499c12e929123aa111c23e913700be00ca02ac05500af097494886130c1e48d423c929e80ab013493f803d24ce097494891d52b52516c89b404d88c60b14026803d24ce097494891d50c261b52026c03d24ce001492c825d2522475431e863f0c7249fc922929b08c656c47a188db26f20b0c91a92030a4a44dc9b3884300b607840a583410d9900f6002925904ba4a4401e80398c7a00e493f403d807a56c491a403d807a1da494f403d800a496401e924504ba4a448ea827710261fb40268055088e114c93f936128e2236ca329202809b475413b937f11960974aa49290807b475412195b1246a01fc01e913700ba013402791910ed24a7c13b881310321f4cba1949d251246bca8282aa809b56c491a825d252201fc30991d5009a4a7c4698276809b18bc28b9388807b475401e800524b2012423e9437296e0804a2d80a30c16285494f91af2406015c8c882770156013203fd5b1246a001492c825d252201fc02ad1370092015203fc44704ba4a44130805d08a6116c93f9289023a013c2589191025e204c993807f04d504be8ea827705324a7c1099296823b001492c90212046118494b8299232223d409d85ed2b5a3bf49d185150a6e111203fc4b3021501562238201014621c40399289089e49fa01cc63f0c72491494d807f121d00ce43781fe800b001493f8033025e48d402a842d235e0974948847d02664a24227825d252200cca1b929f0c1e001493f863d0cce04bc91a863300664f1c282847d085a46bc036805523aa232c3f4825f01460284a2d830f03be04ac9019191029600e40bc4005806604bc0029234806704bc91a842d235e09748ea9021204644dc019811d052a49fc1b284472b2e1454287948886cb12cc89b924500ba4a44944812101161f2c993866306c90a5689b811d248a097494891d50066114c14a8a5525110a5612e929123aa00cc0979235052a4a5cb80811b08c90a5602a9718823b097494891d5006604bc91a811d252e0a5493f97010242046c9448465ab92464214ac25d2522119494d8639023a4a5c306842d235e475423b84b30cce4a2446787d305291196216953f235d047621691af023a0974948812f246a11943e988cf08e511e628b959688e74e04223866a88cb0974948812f246a01548ea82952e324a2214ac03308b60484a308f79011e49fc90181e726c2499a097c42d235e097494891d5007a01443099245147644dc14a92970c561194465937f0526210c8c89267009e04bc3bb92890a764a6a232d137252211cc232927e88e744dc9488477098611ca23bc45b09664a22232c4530be510b612e92912b6248d4309842d08ca44dc233847924fe4a24005943b1f2d119621684472b6248d412e929123aa00f438b84650fa64a5c467862b0eee11ce94d86392a911196ad88295246910b6ad8842d24690d2e258927e858b4e0491a426788a20b1208ed53f253501ae035919100a24964096804f27f901ae06e8051203e01ac89b805d08b6047455f834a80d7014492c806d026211f4aa8405180a244dc035927f04ce49cc233842d85264644a578295252d099e13391af00a228ec89b436589864a6a155c4b324fd099e035927f00a244dc03982932322010c133810d0232552c944426784ce4a247ca929105560a5423242ab80d649fc028913708e601cc32880dd1fba123c14a92970c421a72133c051226e0a4c8c8804300d649fc25881392536191406a80a908590146035927f04ce49cc0288457251212cc15591ae80a30d94948826724e6187c035927f055646bc259928902422894028929b092e1196a3c929685570454155436584ce49cc30f803500ba01ac93f8459117205f423f929a84cf0174035927f04ce4a4431f836511f2526494d84c3235d0d969938a4105260a542239191295e4a5a133c06b24fe1194312865100ba099c8d784b309864a2494d812111f220847a280f10fa647547bc920284cf01ac93f84650ca200d4078920304ce1dc493342ab85560a5494b8365252251e4325929b2512115c51043658c7e11641b284768c9701ac383927e88ff12c494441db89624a6a035c1db147a111c0359137006a1144226928924e6562c312847b2322475408d8771226e499c0f386d329164a6a035ca3d03b6192c035847f24e601042249289145a50849338a4d103a4dfcac08764949b23e47ae929b097246ba23fc47f03b528f65268a3d226d293652b8a4d2511295e01a8a558242514a526c1db052a46ac94b41dba5223cfc948844f25120a4c94891911e7e111c2299137145a076a520c61329c928fea4c91ae947b4f5c8d78a3b852650b48c84a2d82720a4c8c847658eca4a7a512c1211443193c9f096f48a7718e4090845b28c214ec93f805b142f4d84901427b80e2011c13d4a098f7e4752502c011002a12cc47894e68f0b08dc11a85790f09280600a801103b127ee02394a893d358dc63f49d798222746aea95fc939b046415c498b9316158c603498b879216944c585c724865f2c45888bb1b321ff442f84091b160c0c26e837303c64cf410c8c9293171c443928d8b2c5e1022300c3830c0121b61de886c8c8f115432349738b4a3eca236c04508d924a600a892882870f640a148ef8706) (ReplayFast.packedGroup 6 0x199201dc92514621e6c37582d909b2136c0418ae907960ae491c88e910aa185448687d90d12005c11f8249004a2a1c06a891b262a48bc14c918a80531fdc42c83f6803f007c129964f1461007e2b48925007627744b48017003e00a42b28553013e2a6c55681d5010e5c7201dc03d0b3228c42d9803b060900f62b48925134625a400b801f0052159404f8a9b0aba021c0cc90a3154900ee2738a30807308341df824c806f0684aae40358186464a019d31b121a31ac005d62d1c5d001612e9291000a49cc00584552512112c93f80550c2221d412e9291000a49cc0058459226e1154944844b24fe00cc91a822724b2011c2588073088e00d429f920300ce491432e886b1e62028c1b19552806b0974948800524e6002c22a9289089649fc22388db248a12cc51f40338066499c0058447000a49cc12e929108aa4a24225927f00aa116489b840b0482010401a81f903fa480c8ea814b10860c744098817264e1facab68177248a085401d84b324b246bc149806123221ec402181390152034a01ac03324ce002c223800524e6097494884552512112c93f805508b244dc039854523220a4c92c803b027a4914a39809f23aa00544218813264e55b4901853f096623c2019c25d25220014939800b08b244dc22a9289089649fc0398447040221c42a292592322579c149923480170014939825d2522002c89b803524b2013494480330f9a4d8cbe092972a364a8a019c03924ce0974002800b006601342449289006a49649399137006e4a4413797c5235e480c01e805d248a197416090f4807b097401980050016013424491370072499c93992912f8a480c29f8037251209bc8d7808d2e86077c0f391911466282201cc25d00660014005804d09124a2401a925924e644dc01b92910072014401e88cb119e4d8c3e994cd011646440388116809b00cc234800524e6002c89b825d00d64a4201ac00524e6002c89b803704ba4a4401e88c9119e4efc3e98717235e00d425c84b3253649fc31c8f86806b002c89b800524e600dc01e88cf0fa61c5c8d788cb26c600d4922824b0066097494886112512122409094cd0986022c04791912536016c29d920324ce1efc02c403d84ba19ac9484035800a49cc0059137006e0974948861100ba05f445c9289253601341a5400b80660974948800b0c7a015a005c033000a49cc12e92910c22199c46493bf006a4a240d6919108e249fc005803c80af11c493f4035890600ce12e92910cd601a493f8033000a49cc01a9137006e09749488611119e1f4c02b919100be4a2413791af09864a6c31c807124b205f429d924480e30014939825d2522184402897a32f36567c91a804b0e8e475202fcdb900be496437792a280bf233c3e9806924fe001402f927280af0974948800524e600d489b88cb26c6233c3e9806924fe5334a4e8057251101a60029273006a44dc12e97ff252100ce01a913704ba4a44002927300d200cc035d7ff24fd01a612e955b252100ce019928924ce00149398035226e00dc12e92910c2209bcbe291af2406130c94d863906be464401a913704ba4a4400292730a7e03c446d85fd248a1efc3ea805983ce4752019d267000a49cc01a913704ba4a4403488c9119e08cc993927f0fa65f1490184b1096646bc02c80330a7e236a034c00524e609749488611282a19a402a927e80bf00d489b80370e2e015e25991ae80ab0974948863903b5014602e805b142e491201cc25d00724a4201ac035248a01c4a3591d500a249fc12e9291000a49ccb3f88cb26c639dc94f87632545014601a924511b614fca388f3100a248d402389fb06c60962028c035248a01c4a3591d51e6251c446d853f00a249641499191008604d493395652afd014601a924500772c447988101057e0a94a3883410cba52f48d788db0a4a01c4125825d252252ac29f91d52406052c030803b24ce5bcc0f18309036600b43f7804726fe210c91a403b96224644055800524e600ec205902104f6512491a810d04821ee201ac035246a0144a85929680a300d491a825d252218fc00292730c22199c4659363012a4644026927f04ba4a4400292732f9a11ac09b812b251249647ca91ae809b0014939825d2a064a4201ac25d252201344658034809b013402885ef252d0146026825d25220014939861100824dfc12a9363076e3e1402892590c7e090c040840b2a2e1a2c24e861b251213d417d8705027a1f940948bb0809b0974948800524e601049b18f85009a1a4c94b404d80a2496412e9291000a49cc30886cf0dce4a6c944934f01d6464401ed42d235d00d6002954724e500ce922929b021655e2002c03d000a11f489b4005800a00cc23d9290806700f423a8005251200cc28c95a7246900ce0199245009a49fc31e803504ce46bc03b80550bae4962019c057007a111c0408033246a193c23a928900d6045a019c05f0066001202fc63f007a111c0029267076a48d4199929f2a0223249df844727da118c93f40578c7e00f422380050fa610844679501253d015602a890f25350156026927f00be00f4002851908ea4a247d288f30c1a46448239296809b118c01ed58f000900ce3198526800b013493f803300aa480c0348057007a499c002925904ba4a448ea807f253e56a47ac9137248a01249bc94e9253604f47d2928880ff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x95e208840f0b4e213a12ac267081610441fe8255113a225428542558aa6067c55783f91576169c208840d04aa14c44ef81a1035616cc12b43f987fa099c2a9819f155e102c208840d07f2277c1f594470342142c449889b0a6a1ca41298ab687fb1664133819f02be05bc7da8a5e87f3154c0cf826f155d099e0cf83f90aba099a160c411081a0b02133c56912f2154c2b28ac504ce2be41fe89b30f4a101c1038aef0ef22a240d582950b5227bc79b953d10da0d0c46284b9140229b40cd842b02d6284a1fec267077e157457c87950f4a0f7c0444267833e0fe41fe8267023a15744d9426788420ff421687ab0822103413389ef13223d241df8f2913a6580c4a789d903560f441ac88410a61099e2b4826688731664a0e426787ae10841fe842d04ce15744bc44218aa61082216c5530b4e16ac4db811d13e910862ae8aee87fb15a41fe82070aa6157457789790b4e10844f7953d03420a52210c5a7082f0f5c133c267103d0ff60cf83f98aba2a9a12bc25715010ee63e8893e876f169c14a43b58fa227aa1b2c4a1004e142a1b1c40b081e0314250435f89ae2b921a7c20704120d2e48f89a50fa2264214ac411081a0a521a1c8fb09865f6a014c02930190b36bc38944833f067c16687a70ad215744ba8ad504f6597c4d643338a62078c1f94309879623a2166c19f15c90afe42f862684d7102c20896370e3a4f2a0cfc19f057e157458a85650aa61e9c166419f8ad20ccc2a9855d033e2bbc4bd827b136d067e2ae879d0b6256941848333033e190c13542c1846656ba135c9910582253a0cfc3c90b52067c13581b112c50c2619985690aba0c22199c79d066616642d887750aa62c0cad28569130a067c4fe8ad707d609cc255895286671e84b2f4309861226ea182c1a1135d0afe2b4855d057d0b36205840d250249d4162c42b085200447ed42bf879615942058411081e154c15f898516062bdc18485a704da26ec53b85991f6a173c0af8fff2ad2142a15fc553059a0f2c2b2840b0822103420787a706660afc18282c513c6253c4fa80870b4e117c43d9025109d0b162b2840b081a4a2c94082c524e90afe2b2840b123a24f415f826d123e0d0c49643338aca102c27783328687173c93a4333a51649d49c295ad2532126c8c94309930a09ec57b43058aca134c26b89e312de2b14139827b134d0b362d582090796159420584110bce1034207855d059a0c14427823310aa224c47f8911101259ec13283090a12142c388815f066615549ec95ad24d60fd432d88db24750cce0af855312f65b9cb1b96e912c625741b983c12c610c262b48978860b0b342d582090822103c42787fb0ad25b6c4a642cd8aba154c0cf85ab04120f2c2058411081e2bbc13d884f04d626dc42a8893034e1024284850b151629bc388815f07820e0cb18419f8b5209540cf8b66858b281421542c386f6504cafe42c184f627ba15fc40b082224f4318891c85571a14378429d860658f214ac233113a14c2149d3ab0d26241c44484a484f7102c208863084e716cc2cc85da84df16a4130c2090822103c426826084d70824208840f0aee2044117426790161f1412a4261913a095212fc43b136d0976afc888084ab104420681a90a61094e2dd95b6849b0f2c1408a10849727a463a4249a63624344684241805608fe9ae85928467103c208884c844f58dc48289090ade5832109c079118d013608b950d01710106020804c840305ec08b41ff8b66034c11c41f78b4616946b141dba736086a0d6c59912b506364338cda82fb0b7c9d441798f3a07da0bbc17702f22f5c0ba8c4e82f305ac0b78cd882ef32cc614816d1c8d05969f58254825704acb7f4017802e24ea00dc017003504e600b86bc826b005c41d4133802e09ca097c0171269047600b8926822f005c21c4019802e0062085c01702c9041600b86ca8207005cba54101802e063207bc0170d2d03ae00b866e81a7005c33640d1802e1982054c0170c69025600b8608811f005c300408d802e17ea045c0170bb9020e00b85d080ff005c0824071802e040a035c0170b0d01a600b858080cf005c2a5405f802e150a02ec01709bd016e00b84c480b3005c2494057802e0ff202ac017077100b600b802c80a3087c110839f007b15e411c402f8d6e1be200bc02f141e005c492803d078a015a01ec02f141e005c49282e10079005e0178a0f00aa005c07b8a07078e014401ec03d07e900be00b802e80ab271400b8055005e283a02aca3100aa260c50d40578106282a02ac01705b6281c2f18a37059a0f845058691143501465078017156a0b6c49280f7140d01362609186802f005c5184041810a13042f24017802e00f642b931f2756286a00bc01705d2283c1738a07078e105a01cd3ab0d260a72012d105053245ca00fc5a5139d002e486931b0b56002c11740179462007c3d48a31003e0b9449286030bfa17d4303801709020b9450389c504120a0407282d901063e047c18a0b069e1fecb5c8993077e00e49a18a3707f233ac1a191a8802f007c1ee820f124a005c012902926860efc01e403bac1e58da00fca0f003e00ec518892505b2286c26c896d024a28dc32189c4807b03445069192803f007c514403b803e28a45078a310dde1b9436c86eb05b2092c124803b25064a14943923f245a049431f86130d4e) (ReplayFast.packedGroup 6 0x5b3c133838581de00b21b2c41113de24144e942c18822103c170953507324e9a038c3e700e208d212ec40b0822103c38e825c804f009c4aa426f877e5d8a026c26707c6166c11a9321038a161408b804d0685099e07996c884af1044207819d841254d201ec5a108221034bcc82c10f8a0e64b46402784de06a40138991035626841f1961a804f149412b85a104de009c0d481ab007a06742058411081e54d403b82671ffe078c28c8fa6833b06844ef8a8107c65532085c37b00ef104420784dd073254d201ec3bf0352068401e930d0b360c344f7403d834206a403b83bf0326012c4f7822507ba00f203bc1a1035206ac03b94f3138d01de0d080770216415c4f740778342007403c807706ca06741b38a8886cb102c206851924d50d8e34984a484df095c20684110b4214c43e288b30b8d095e013819f13722bcc12b8b1306c609bc4fc4363833e419c587434380b6519a12bc5a7033e095c20b89f884af067c56e834304ae25021a1c19f1e9229c42d3869306862acc1e5837b26824eaa1a1c59b08161044206840f10d253d41ee80bb019a129402d888301e6226c393823484af16f40cf812f046741cc559412f877e0f740974027833e09bc1198343137227e41b1802706ca2502013c19f15ba009c2bc857f04ae0cf61358a7084af1414ad3840b08220f042ce843104ae224c285815f067a087c1d483b1019a5c2c35642578a4a099c12b4027833e102c208840f0d2622a453883c11f6a08940af80bb0a16009c25243658a0a14940cf840b0822099c059825714e2224c0b7850a86c70d8c2928505033e102c206926b225a11c42b643638466141429282670b4e102c2088257052a224c1b1434384660d0c282852504cd0d8e0f0850a86bf01cc7ed93c4869f01cca674267833e102c206900504ce3ffa1a1c257115e230a199c7a910d90c361ee803d29e90986436830c846709bc1198a03033e2c4c2d08411081a09ac13088c314f61ca4457889b0a6206840d58a9707c60e0cabd4233833e1044206823313f2168413588c313a622bc44d8531034206ac47789d884cf118c2b6425585d24d92119c2330eaa1ca4135825504c31044206979926be230a119c79f04d6102c20882330a16225445888c304ab067c12a8a70846709ac0cf8411081a103c1198a5f14e216842e39535115e22ec1cc889b10be0cca119c2550b4208cc2e34255833e02ccbc3894084671044206840f115e22ec44d884f10be14c41cc81a10356078c1f988ef1501067e1a18233033e09541338261137e1664aed94f50176057c575840b0822103c1b2426184c209543ca83df069e1d7cb2c434f84aa0d0cb5889ba86870d0c2a9825504660ff21a1c233068616a41af8363069e06a44c6434f84aa08cc1a1835f0b520d8c0d88a9707b206841038261070a575c1d0834f06d50d8e103829486bf16a41038255069e1e521a1c23304aa0d0c50196b113f90d0e1198261033e095413383dd06860d7c3e8968115d6252c1b18a7a8687095479b8565080e0d0c25c819f081a49da1afc26704f62632119c25504ce102c20883b50b4e10841038257112608cc1db82c10a1614240d0873302be05d4388953d13b222b44e94233876a169c1338421040e08cc40482570ff6098412a856507ae207c1af896f0e86560c542966314c50d7e21083d7076a169c13382070466202440f8257112621ec10a819f04aa102c208840d08be0edc160850b010206840d8872902be0d7c1c8820288430ed42d3826104aa10b44d68599023a10844f5826f12e910b61da85a704aa099c2058411088e08242168883110e226c44b84610b3253d40af850a88c30954208840d13221c9ca9e442d833e102c207842c888f0ed40cf840b081e095c441842d8d26127a1dac2550aa60ed44db842d0aa6095408e89f50412576c05d819f08161044207887f1112128456c43b5876a081c207841110fe22240cf855308162b6406584a0876b154c1338261033e09542d589f50fa221b449f8a6f15b20d8e06281752bd20d8a130c7ab04a9067e12a87ab09a6154c2b2819f158e111c56682610aa6159456385a70b32269c2b483b4888f15940cf82552d622b220cfc4d3033e5072210c25504ce102c208840d29ea0efc0af95d7084109862ed85b30b3e0954133840b082210342b483b504c253d41df815f2c06108628588931136095c29782090e662762130c99104c225321dac25504ce081c1da82c1052a0f641c396030e520ee60d09746876b102c208840f040e220416088970e66142c0b68962833f0ee40cf435f84aa099c4a6896302ea00844ae434f8e520b020cfc421033e16641a78255088e2bac3ca96b10e520d7c16089390b520ed2223c421033e16641a784d704aa111c4a587d1140609bc2b4898c888f09543ca83df2d621ca44a287d713fa16a4160442184aa154c1fecb072d622c0a1dcc19f0b320d3c12a855307fa169c2d58ad913ea135c1dc43fd84aa099c2a9840b0822103c44088970a160ff40d0953d084226dc4c8856903522532210c2670822102c2078881112e1424388850b02be09540b6817508420b04399856912ba22b44b144218aa615a44bd43fd84ce154c1db89b70ad205b44bd434f840e26b426b834e87f30f44399852f0f8a5a3212ac19f04aa15a44b54255833e09544d2827b04cd)) (q (ReplayFast.packedGroup 6 0x1c74ba243f999d657cc6f842b5877e067a130c3d7041233ac07282811eea1ca415a41ff8f3e0982025c5992bb24c3402580af87c607fc057943487cf1e7cb0b43b78f8e4eba1ccc0150a050d963ce936886c70b6c9d6435387ae082498d890d06a621221a6c3db0f524d921a5c7fb11fe2a0c3bf43238f5a0612186c3a32ea909ee3d4925a84d720244888e2f18d61ca40d08020837f1eacb01419f8f525d520bfc1172efd001e13d8a3902fe09ac00389f70f362bdc0bf800713ee1e6c0df898502fe248c003c17f033e0c34003426b82fe419c2a6819f000e16845814007800e09ac0cf43218ff622bc47f821b2bc61722186c5a1069505fe4e3817f033d09ee0cf85a3000e09ae208840f040e54d212bc725115906fe13d800683070a1c069410b870e23f2082c71113c101de0d885a912c901462d283c90b920fd408c8230807b1c7441c40278b7213ec2cd820d046e4c843d9805d075e525a003c027007a095c0cf8a23000e01442ac891d0b460a544ba405180ee01444ba85a308161044206840f27561a4cb4b88ff120e134c26a884f111225bc10484a50876041405d909b01f211f40a0405180a205fc082c95113d501460df96cb2d9a01441d4839f01e64c34bd5811680ef168c0af810b00a6060c082826b06420824186818902f601dc4e9430d92ba253c11185b9070a08dc99081cd00ba0eac08b96768307166c0c1818b0619042e0af810b020a166c2a7818303260c360bf894f0b720e1411b830d0f65042e205840d0642082484d853f0ab226bc4a7410592f205fc0c3817b13de01de1c296cc800f288c2d1840b08221034207817f000e54d42e388b1263e1df47ff900508c6173c9c08feb2b1e04147d3832313a5001e085826b0a0a168c208840f2a6a0d340af800714be0f04205840d1ffe401410f84632b59001e208840b0b46171c45888950a1222ec42f840f2a6a0e643248505000e178403b95d30fb63ffcad38fea82170aec08586931541042e208840f0b4654d42e388b1263e1df445d885f073219242f485e10bbe042cae994570e3d0d3620584110ce6171a19ed39f0e69067e0cf8a2a8643104420795690816104428541058b72102c206876d07ba10dc0578239020a013c29f926a861b033402e42cd878a1372160c3df0f46095212bc03d004e067c12b82c1059a2bfc16a8ab2859b0b34557879f02fe09844fa42cd85aa5a7455b42c1833e0b04166830d15fd0b360bf834d0e7e0c843aa879b05990c86b4e89fc85830b04190817f067a0d364fa834ba0ce2c0a19ec73f067a1d543cd8ae4867b05fc4f54321833e2b72160c19f05822bfc581817f09b21e6c2e589f51176548c42f900f149d0b060cf82c1061b5a7458742c189b20a4e2e5825fac8e22c212bc027007a2c1c575819f1626095c4a584d90816103c349849f1112241c3bf4257833e2c4c2058411081e095c55d87d1140608242d2887f1102222444b825f10d210dc2cd815f0a162be212fc40b081e02ec1b14257833e2c4c0bf8a0303d65b4c6968a970ab25efc4c64233a7560b6cbbc42238a02071c0c094ec833b1ac4190403d833e26e401e85a30822103c111823304ae06744c8425784520d2a119c223134a067c4dc803d0b46009c4db840b0822103420795350b8e082445a899110fa3c944a6979f134e26ec12f84e3217613644d64223833e26e401e85a304ae264401389b70822103c3ef953500ee0dcc111894d02160de44ce829d1341088e2dc81bf265a3f2c1a689a082ff169412b403d937e009c4db969d1375009e4ca8027007a05fc11985a10526095c49089452e8224c4111906712950a4e2d0829315420a5626c969685271684160423382fe067c4a0823315b9088e2d38411081a0fe20bfc223033e102c2078437017605fc56e8363033e3ca4579840b0822220c443890d112e1424388871d146a29c458988ad16ae2a3a0bfc223086e02ec205840f0b4205fc49c829309aa15ac499417f867a05fc26d856b158105fe2d08411081e0a540bf89ea852b53d42bc84370816103418683dd26425c2c0d081b5015e0a54016804f214212cc84d433d8b4210dc05d840b081e1364149c4a1110a22c42e142238312062c0cf82230316061c2058411081a103c2d095351ffe0edc8024223867a2bca0bfc209144d00f6013803d04465a841d0839f019e03340bf80bb033e102c208840f05262b744fc82090b521a4c427888309490a4e2d08257052509760db81c1022d05fe0bf8385015208d201ec02704ba0f9c0bd818702be102c208803d0a16224c44d82930312067c19e818902f6061c0af840d0dae06841b283b5870a1e1201ec19f15e627bc1c283b511f62a2457c873300790f9e0cf8411081a0f9c57989ef15aa16841498051034214c49ac93aa87cf067c1fe8add13f2105c06780cd080e0f9c5594417833e102c208967314e21c7428493c92ca1101e0cf840b081e02ec06780cd0152267c3498a53094a3f0cb4a43fd8b42104420682932ce60ff444e85310342014413589d287fb102c2088895263e142438e93ab14d10a4e05d80cf019a0a4c05489ae8527102c207829313d50f9e054830c84bb097401343b788c610aa12ec5a90412067c2058411081e0974b3980bb109e220c12b836315b909762d4820904ae067c579825d14e10e160798384876b) (q (ReplayFast.packedGroup 6 0x4a22ebd6371d65163e26d858e817315f405c44ff89fe1c3a028c8ff1212242c98d888b10be01422e8c4d91dbd1716320877d0efe1bf4470459d80e65d722c3c90d1c5e4c6c985877d0efe5ba437e8615148e00322c2cea52c6e38f219ec6410efe1df4ae986870e260cf22c0c37b09b9027e04f955700da08da2bfc71d1aa515de26a85c28adf1ae485e454b86ee24522a1c1e123bd14ee13893448927124c46444f5883a171450f84a688fb069c73e4317904e0f1c14083172edd118667a95831de1105e143963f0d7d0b3e1c1956485570b3c15584171ba2111e16c9618882f0aac5b882e11b510afe45888bb2bc20afa208c3dd081f1ea4b4142ab855615a416742ab85560a94208841715fa103c6b284471df6140477044479fee3be220bc41105560a945b8840f082e0a8c27a93a911d253ec1fa84d910aa3b9448686150fb21e3437e86410cf61aa446a88d9094a229412289f306a61cd220bc40f08222dc41558ff7082d103e9b582aa867b0cf435442ab881e10441558b70881f10441678b7108c2111c04283f510aa4c6c42e888b081e14ea223cb7120ce11f442e888b088e00ac09284db0ad63b12216c3cb0859118623084108a7735541aa8e108a4f349438e8d5c882f105cb268d6688eb4d2cb1b4411859e11d4293841105ca586229bc7a32d21121e1c884868823104477c4535906e12aa298c483095510469b582cf08222dc420b936b2cb60a8c2e488b10ffa5ae4679441196e2105c51a82a30821149e75b847516e23a9c26c8eb90a4e5eec6a0452791563aec28dc25f005511d6167851b08ea36a228ac57920f511d65b885270a2a11d47108ee119e214beb5c940308fd11d6b5884751c2233846aa8355289e5ae223ac4d90a5e00ac6b48cf51c4a031407284748a5f22bc458931b0ffa164c6548355190114563d483911e520efc51a968307521cc428a8e211dc23974776871d1561145615185150a5e13646df452f8b9222bc98d83551af9149e3d4839116e22cd406b87a92326031c0618ce08a373b8c5b896851c45145668b96851aa9142613985b307d65da43cb42cf859e302a280c5ab079223a4a7d83f50d1a1a1c42a890d2c7659ec32086fd09f71aa446b84b889ef1c7c4738496859f09846e887a716e2139c2b28db5014a0b3c6df44f587960f246b444df8e6a229424b4431879210c2003c0070dc513160038fd284c7001c131400f800e003a260c0070f810036003800c8973001c44744ab800e228a252c00728b1127600385ea892f001c4484493800e22f2241c0070f7902161e483c71a2d0106020808489031c743c0447f85ba0a047e8447982da434223ad30f043511ce08f917888d756b43db93d8880f0f04025426184c2373a155d0731dc10986155826116e2101c235847309b211e417084750d023b9223ac78308e911e6833847888fb403c15c8e2488f32dc417084db09b2134c7088ee51d8a0f1c80785a311d22154342890d08ef1e3433b86a12f3911ce2398b7088eb1aec4538ee488e70b84092907320ce3b92235c40708c32dc48398ee2885b0f1c7124407855636a20a9c0070dfa1c6444888a3114a1ef439a84f702a50c6617081248557373c155936b04c10aae15596b11ba10aae1308b7108c20f741558407077e10b420b8318885b3894b428ee48633168c2e48e5f11624c7cb1b80171ddd0aae5b884610f5210b41df9603228a374c2d19025246e11ac26984db1afa0f5414085c7115e22c41558849263e19dc3be83191c9111ae81285a30b9222c46be8d8f1b3a11a61ea9194885b2dc46e985a3085a1364b638ce088c7001c48682dd07aa0a04424878d0f160a6c12387030d4a0c64815442d8b462dc42e488b10ffa5ae45b8842d19510aae45788b1121a4c7c3c6877f0d420aaa230c3331ba110b6b428ce084f71ea4b0f42619b9e098413d842d08c2169423183c91fee319c7f88e8f08cb0de4827446384c209ec2168ff71d7111869b4879b1acd10c61e28d32885b2dc4683842d054610c4223d0731dc910c621885c7115e22ec98d885f139a0992218c2e12c9910b65b8826104f6341c1518ebb054a2aac21084d91d4d108600383d70b92206c45788b1121a4c7c717877d0efe1bf432086150d1222fa13dc42116e209ec00f90731c2109ee13d8dfc88432dc46a08d17201e21744458d55081f13642e541138a36044c088811f20b509ee4b98ea684c3373c130965b16e20984207827b0b4a104420bc4d91dc510462e488b1263e4eac771440799e65fcc771427b880e31a413d86db17b909ee1eb82e52d72441c13d44078db60b942d2840719ea5ae43fd931b275e042c748440785ca101a207cb7104c2359c3d48185081d09861308dd0881b0f7c3cf966887f30c0c6bc4261ad622dc46838261183e31a4675931b115e00ac62b426196e2341c1308e2512e63b92130cd0704c20efc3d4960303ae0fe49028809034e4c7c9d58e7c84c3103c130840c88175cd4b5c42618816103c16c8dd30f5209840eb83f9240a20240d387fd2d72330a130c7a907b20e1cb0183a1077a55bc13087fb195257f46f0440f99022724853440b9a0e102c206cbdd183e31a467588090ffa164c62b440b9a0e101c7128cf506aa20243fe95fd2c123982203c3d70f525824053925b070e441c0eb9205034e330cafe8e3287fb) (ReplayFast.packedGroup 6 0x1740ce92e32d2e34f20a8c05d033a4b8cb4b8eac81d313ac79892ba80630174018852505922f92018c19d00ba4b8c620896718962fb41ea881b0da208242e486071602312435086a30d4a22bc45888b501ba03a40738b2509d6045498d888510fa132c35a8c3f045e10cc245884d02a21c042a68c43083a127c250845f08ba00c43068530833b071c15485a507920a9c2e488af11764c6c42f822f034206744cc84091ae64ec4477879b1bc906762d285c91176217c458931f0efa5ba4388837318461cfc2a6879b033a4ec43c887730d7a1aac33a873900a90a9e0e382a9065a5a742d285c91176217c1e488af2636266411781a10e7e416c1048da107ca5934b7482a710a20dcc17a836a865b1494164c3c90b4a1724457931b045e22ec42f88b1263e416c07482092c9a1df4b7482a710a21bfc18a86e885530174b4e8d0a853b0f1c36541c78b6e01740e38c171a1e16942e488af26364ebc6f495b90d6e38020e7c1a111dd0736b4b8ba2838f01740e381cd07a616942e488af263608bc0d0854d11de16942e488b1263e57ec2eb8e42839b57ec6a241c7838e16942e488af2636097c62093af1cd1071eb4e805d1a89045627295888157071c0e6811680bb149408a805d039e0aa40558341053a0abc2d188f7282217249ad85c4855f41cc70b429d97025c3c5c440ab815618e45c485a30825073eb6981cf00ba0454055836310ae217498f888b0efe17242d186931775073e02e81150b720fac1578341039e227c9d895b90e9657ecbab80dd0592130c14e82db0bde29cc3b192090bd64b2496192c5258e4b042f4863b0d321c54229832c855f04541e3805d013202ac32182db055b4e7447442a980ba02644fb405d822a03e444f805d2f0e34b415482ad2fe61a4cb4b82af2db2168c11185de855b385c1568dec855f1a5cbd78cae855b168c39b95d28553306cb878c2480bb03e444f81152f0e017415484eb055a0abc11185df0726497a157c0f9113e0aa427582ad055e27546e242af99ce331c1bc823285530abc2d1813f8b9214cc1b1405daf0e03e444f8115055213ac156805d027d094e1f580f904a50abe3588e9685530f1c2e087af18de30ec2d188f7282204942e482a9055e22bc45d8fa110be21241a383f2822b04546fc843d16fa19e4241d69727561a4c2b895e4887b5e1cb878e0284a71adc275852104a5045608a83b50be6168c2e488b1263e1534b4b877d17463a9438e80ab053a38f208ac0f9113e5e1c24186d509d6063411187d7135e009c8d683c3039a10f408a881b056648fa0c6c54d0da6168c2e488b10ffa0634b4b8cca831b063436cd6db1d491b562e087af128e3aaa369ccd5031a3ad22f9c5f31755104e0558b7b163e0de4209413f827e3172156c8f7024a1a8415682af09964d9c8d946cd87aa065e14081968d970b6c4bb46bd983a304c01e8c148d4f574c6d04697aba63282339d6db179d04fe4ea8be280bb5b4c07c87d7135e088c013839f0756071c0e681172cee087c02e8045027e050416c84eb18c230bcbbd8da0887b10f47394483876a312c2d180f90906088c0138c270076310a241cc41182e5b4c61983b5189603e42d183cd0b6a2f5462484eb2756032c34988ff120e2434444878d09461a8424584cc876b27dcbc38098804f166c2dc8027019e1eca111c5b904460ed406780cd070a017411b43b58b72088c0c883b500ba0e1405c4197840e0bdc0cb443d9d6a152c722435785620d5a0c8c3c10322087a055d7a10d4e5a7435e85f3087a168c33986d11036155c34b96970b46172445a87e311624c7c39686410a4a2a7c6fc8e990d461df43bf854d010e185475289f1025212ac05580e30182120c17e81528d7b0b84353969d20e604947418c5d0d63431cae946a781321a9c34590348d4f026417090348d2f3104b428c168d170b747004679818e37e2339ce692d0a37a2337c2dd1c0519b63328bac81734c841d580b90f65199639c872300a917ce70184f1ad0a3ab208ad36726e61acc26540998aae045404c82eb09e104562ab82eb022a13c62e084f124aa5e84927411b9d36089c71d4115ad3a1534bd080a5022a44a42f98087023517ae2f79469273a4b122a1c543242111ce1ee866682230444adf85eb0cca11cc8da466b98ba356c9218e828cd33b7c72b822718b9199e2da8239038e01fa332c5eb2371198e0f2910c8cc3168c2d28d6e8cbb17b4a8e465b8be217e433c46518eba1bea08dcd891b7622346d9411597fe30244468c1082233a34088910b023645e2088ce8d022a0444882464f8a7e52c2325c27103a251ba31fc4d91c2918f62e3935d19b518e61e283c716f5026605280988c6b29146ad463387960f1469c462f85be3602313d5e1116118863cd89f68c3f0374132460f8c1e2f0230dd00f1c09184e02494ca8c1f2d2c9a68b928c170dd450e42d39b960b4c19781751799182659495d3172d181e2d290328a8f531c2a3460389b23aaa300c3cb115e535c45d429d87060a722fec375173117ee5d29637171917d61e584088be72ddc3408b688bd717ac08c8111233917ae81c92ca8bd3255c2e545e78ec61dbc19c45e58e9e1d6419c400180025b922f1d1650c8e2b4496e443d87aa10f22efc5df187a0dd461845e189b6136476445df86f20dec71c422782de089a2eec5cb2d82)))) (q (q (ReplayFast.packedGroup 6 0x155c2f085ca81c3073c1da835113560b7414083d50b46149483085c7045a0aec45788b1116a1a8c352868f263e1f8c2ab877d19ae604c37e8087024e127424b812901c6038445280c10982082c39a43518b46081cb5c9423214e030c31e8350876b168c0e78293168618f42a68bb486a31fec40086150d1220a42314293839e0d441498e1486a300c416a83510526073c775435180621f4414981cf1ab20a4c0e78c5b00620a4c0e783d50b46171c92188af00163a02149c1cf00625ac43e883511836385c1498d1286a300c43e896b105d2073c1a88d5b07a61ea46ad866b2f960f641c397550e8a0ee21a8c0310f520f5427582e9045a1a8419ec4b70df10a4e14992431bd90a4e3d482e907b200dc20c82550ff6377cafe8ca4839f00c414984d309b20cf41da9255273a2e1c2f793ab0b6a10ecbf9828111fe24245a4888b077e073c5af83dd2e9241ec11c96d320264fec6d09541079a49042a0884906a200121dac33d052600c44a896b10aae0f4219ec33d006225443e893ab1212222c16a81cf1add0cf6018829309aa2544b5887d10aae07346a842a98f864eaa0e7c5a50b8d002e1c3800a806f0f641c39755074255ba005c00b1e6200da0cec32f23ad00de486931b0b6a1a0c6358e2f0b1600da0a8c4d91791046e06380cb1671026626c8b308063046c0a882a90062073c0ce80990a4a29141168649116222ec320931f10be1a043be877f2ba6185437e867b0e6a23b425282db1491026670b8d5b007b0b6c34d40318062054404c82a90aae0cf401e811b033a291445d885f0812186cb6986090446574c718433d87a203e411180270cd100f604c8031023605442ab8c4d09b62ca4bc580f9044630d40138c2b007a3152154c11b02a20cf41da82a92d3a356422e843f06f65f2c0d088ef1ca9117621f83791d0110fe6ac82a9087d0cf60a8969d18b5026608d8151039e02640ce833d08ba117c52288b10ffa119c652832718f9119e10c81e32f96340a22fcce71ab61694be585c70837078c20d445d87e621744458a451ab610fe2d284dc867b046c0a881cf2da60cf41a3c3791b310cf608d8099084e05446e241cf82a2301a04cd69d0236054404c82a9039e38541a38eea839f046c0a88099055210fc67297591caa35642d284652f96073c7404099887e046c0a88099113e23ec19e8eea887f054462d43d18bc22eca03bc3cf00ed05fe00a817e872b0dec1ca43318c5e1a2a000c33100010d5e1e88356887b0f24319435f88ce0d7a206c3bd081904ae036812a82670f84099441387d625821aec61509890d661e4896483e307c4338435783560d62197c1df065d0d1e1938d58867b3a041bc96668133054408d80f905e209b404c925a865b0f1c1e28dec85530f1c1e48d1284db0b84b9f41518a9a00c408d8557065a09b415483470b461354b4e82c90a4a05446888e07038e171c98f822d0fbe22ec42f833c82a3291445d885f11624c7c11686a30d4a1f7c292832702a10d1eb4e8356855309b4b4e84d5059230645f7832718a509b626a8c510552353c705826d064e3b5a136c4d504da1534767426d8b4a119473c826d2f96073c726432d8aae00c426c84d502360cb4833834706ae104c1e5835c88270a745bf435da0ce0d5c26a80f9113e168c1ae97bf1bd50d7616d93a686af135414e8e0c868f135414e8c18865b155c01884d50236314492a80f9113e39e41bc97872cce3b5a164c3c707960f2468e42a9878e0f2468d42a7878a261a0cec3c70796385a08dc03109a6155c2c7811b0b6a0a9c6fc8c411a7a2e8c1e98eab2d3a3ab4830822d038e5bdcbe592430e521a843fe931f01ba068473496b5099a10fc0ce848f092215346658585078203ac1c186652c610a9e08d80310aae135469d81cdac8e071e2d293c0823700c42ab858f023631045d18eab04a63ab407c85a30b8e22c43fe931f033a332c11180270b09067666d854d1d49046e018855709aa30fc26a858f174203e40ce8cc90446009c08d419d89aa163c5d08ea104a63a8c2d1853d278106361e982092be6069c17b83771012202cab88833107e0d5a09fc16b21a103a629e88b080bb16d42a3403180ba14940ce803101d204fc67e8d83282223dc32085a50b9222bc98d93af11624c7c292854d031a2924707877f0efa19ec38c86fd098a414a0c6d41111ee19041e485a50b9222bc98d822f034622ec42f8409275e22c498f82090a4a1dfc3be86870d1a1bf439a88ed060212941228848827f30945f383cb0b4623dc82d85c9115e22c445d931b263e217c11780610b0d03a6018819d00ba4b8cb4b8df8806303a4018805d027e168c47b85c90d461a94457818d049204920c6c5a30b9222ec42f88b1263e5044292854d02a3340c68289c30efe1df4ae987130d1a137a09fc0e9033a017468685a5027d03a602e819d25c600c429285c9115e22c445a931b110a4c7c43e815107aa206c36886a10d4a1ca40e382090c0e2c0463593af01ba06840d182a7039a03a42ab835d09d610cc35a848b0a9a21342c2811b0e021cd447688a509f2233420e845d0d2a127a074c05d033a4b8c0e38b01039a0a9c0a885c9115e4c6c63581a107aa206c30382b301ba1b4439486a100621ce41ae844309d603a435a808b0ec61dbc248818d2e7a1afa153c05d033a4b8cb4b8eaa838f) (q (ReplayFast.packedGroup 6 0xef41fc8b571a6111f646188af263609e40168ead083e385a1dac3b504f2395a20ccce7039e31f201bc00b054604547728ce11d4e002c08a8d5506ba1ea417480371ca210641de838d0c9a39f41d493ef101d00de1eb95fd02d61fec868803708f913961bd83ee89bf226c99c418f8ff6063c3ff44cba6ae20148d288ee898b0ef4b0144c18d260a0405e427587be1d04b0183872e8d019ea25839f283613ac35b85bb09964c249fd80670cea09d437c441985d21062077c0f909d626bca5d84cb20863ed403e80ea80d30f0482489290d7e045c1c282250af202e202dc1ab0e664ce2026c267009a03bc034834300b60e84067811701a613f21d8c841267108d61df83dd0b364eec83d89490469063e44b8207031d0d3638e9770822b592400583b1069a131408a83630982388a262c79b28963fdcb5683c32c920454ae983f505b637c2260cff10d4d0cc61989468891f0f1c26e434d891e0d3225bd3690eae5232250c75f0ca50d361d8800b094212dc1a683b1001604546a085a527565a5c47f84d51d724c6c74e93af1e0e39b225bc4b7069b0ec4005834d09430454bc38b70869b04541a684a10762002c6a085a5275623fc75c931b275e580473644a1876202261df83df0b761e7c04495ca869b002c1a6811516e10d361d8978700160d3408a97f3199d0d3600583b12d620d342d085c711624c7c3fe84a1005a1304b2d8cac898357f434c877e896f10341d844a18b42171c45887fd190a57f4694448f8016043415584d90b425a5a233c3631bed118e1bc84dc8763254400581151ba50ce61d883a30671117e3dd849688bb0de46ce43f987060fe221fc3bf2495106e1df966087a30b94085423f847e171a1aec00b05550d36bf98cf286971a84a5d423d8d661be20f5c2e70699073e1eb89b482a71cbc27b412985d2042a08ac25f118500b61e989b4805321541a583f48017054c603800b2d36054c1e8802d03d604a401481150b463baa014c15302520f4401681eb0016073c11e94f9034204542d18e8306f200a208ac115274d07ae1e583c51d05073e0a9812907a200b402a841b0b461a0408ac4dd06f21022016c00b2eea0f442a6815300160454016835d0cd104a6005969b02a604541e8800b03d604a421f8055039e0de46d041cf87e6215498d81cf1ab110fe775802d03d60d7602a835d08770dec6c5435d8b461372094c12906b9106e02a8d5b1d06089e2d2846483930dec113412980160b9c0a983d1022a07ac02a802d0a9a19a42d18581025101561e583c91ab500b63a283e1041a0f041c1813306061ce4167864b0d8601540e4808f2b325cf40168337050e0002094c1eb1a4204a4522440985c22e5a014cbbb1d920b8401441cf8b4a073a1ffc3c5079234c21e8c0e102a636921dcd2431cd104561dc811502a60f445a1800b07fe4dac63e43ff8b4a590430b43d182a604541dc800b06a24dac5ac88b707960f146ad97511a610ee6070811502a6002c5d18ccb2d721ff49b581c71a790d462d283c90b8e137420d97ca822b054c08a8dc2861b57f471e422786f238c2094c8af07fe22ea070c0e102a6370a08fc7a905ca0f6cb4f830d0415038607086db001503863d4800b01c20b940a9835101ae464c92d811f16d9038600583db0f520b949b2800b083e03840a9812918ba2f6461585a30b9222c43fe95830a9a3152094c7a9083e038417283b903d604a417280e1083e1ea41dc81eb0b46172445887fd079a5b0c65a82270a9a337a1e6cb432bfa2e3a1dcc3b91ab6339c72b85a513790ee62d185c9115e22c498d87fd076a00dc9d78e312bfa32fa1dacc7d2bfa348213dc2e504f5054e005936b02a50d4600587a906a107760cd917a82a7054cb4d800a82a7054c12f85cb09b207742e3435185ce16d435d84eb2c86073637c86f7091e19d434e41538016073412f969b02a60d421aec00b04171aec17380fb0415054e2e584d5148a054a1a8ca451add0bf6b4d92e2822b04540054293adb6335208ac2e701f61aec2758147028a0454b5a80430145045607d8114841713acb3e41cfa75e36820a9cd5101f61aec08a413f91fe4eaa071c1a7079e04fa070c5b70a6d03065e58be92cde2fca041c4eb01061bda05ed6db01961472018c6932db6032c3fd8801289a212441495ee8017073c05e8e15039e02f4018800b2d62385a005c1cf017a306c01880c10b6a002c689812f1c1e0ccc1138dde8017168c1eb85c7248622bc0058dec818300c43d481cf052602f45c080d7006a329205ec1cf180e073c01880bd01820b5477540c1818202f414981cf0062168c2da85c711622ee42a6931f05123b743be8d59044e1c441ee97491caa199c1c6903e818302f414981cf00620b547758bb906a2339205ec5b50526073c01896b101c202f45dd82891ab604bc1998668817b038414981cf0062082c2d187a90b6a14942e388b30a9a1fdc2ab80bd07ba2cd411c8373034260346d840bd8b46171c458931f07aa08b435286a3051241844f38d531a920b743be87130576136c043861506ba12742ee89f111da02f406080e30e6a054c17e84c084171ea449b83d50b46149483085c7045a0aec45788b10d461a942a6931b263e2ed43be82270e260d745c788ed071a1cd459a95f316b1038601896b10526073c07081299776339cb5c87fd1162) (ReplayFast.packedGroup 6 0x30446008bff179a1b3460440bd850202f458e41c9839250f212dd6b1184a2ccc2978be2817b0b7405e425798622f8cb378c62846b4df46004055981a303c11a8c07180601544ac825720e62ccc1e5897684af0b8458e405584ae31042a9895918ba57ac5f8820900aa0b9c62b96e7186a0f845178bd900520c449ba8373070609fc401886518560c6c4244257945e5fcc5e6422587823ed40c08117044908d66068c0f046a095c6208c1b1652593c9888bd884af095c60b9073163d095e14e9796846b303460782351882306c16d93ad10ae1ff498f87a70aba59ac62a8bd9043608643bf877d0532141c91b824dab6249d211acc0f181a1e9c11a97f32cd62f3a11ac29d1805089e67581c9ab6611fa0e2c3c706ea0bdc302890083233cc406e898e831b0b6c1ba82f7049901ae0358798830713a407c814481a7031c0658b18812b4dac5f840078296001a016c11500e205842e0800b04c200b446188bb10be3664ae98da480e302540168025022a002c0b0807101a602d61e0877507d616fca23970b11f6410c50086af0d5a03ac05a80db0bca40ba069c0d30b4206341ff8463136a34c2069ce7d1d4e3554218822680e3034c0b0802d022a230c45788bb2636217c0c18191118622ec42f8025022a574c0384191822a00b46cc4183831a072c98595d31a61034e0b08025022a002c670978701a5058604a840d004902560058183055616840168025022a07140b080951c62064471e4095855616840e481ab06ee025436381eb90ba222c4614095855602545d188c311661fdcc0685611d31072673481c909ba3a04455832c838b07ac01281ff0016060c155802d004a04540eb81cb038a1e7c11a83770942484211acd31172e0a24b2d8dec83d704540c1800b0b8209846c589d1192506460e482cc83070584bc3802482c300b400581d7004a04540c181cb02c206341ff81c90321072e0d581a91a61071671892431a4106462d084dc831b0ee469e41839cfa355472881a706ee16941ac8ea702c31e7c90240959d4e38f41458ea480e3419c7554069a88e099c47d81c5022e06441c2402d805a009408a96ed1b8500b6016830300d20f04012800b0e8223bc402838300f60754a0589292b321c8404a402d801604540128069005a3b8c13788c3115e4c6c0b0402d804a045400580710306168446188af26361d043cd8589005a34846898d3d06f6123a0c1cea71aaa39441e485a50b01034e75383511aa901c6b58802480d304546e180252dda002c08a802500d201c446188af2636034c0b0cd5916ce3aaa069d601004900b65b3802d1bf101c67538ce106a235548338ee280d35aac012c11500020094775400181a60454012800b1dc6230c457890d16ae05840008da1022a230c458931f1176217c2d18eab07964e9c3ef84dd0efa17d439483730e2201a472a4001801604540128ee3118622bc4868b571b4205840698115004a002c77183dd077e230c458931f041e2b840c68e551e920dfc1818edd0efa0aec38887190e261a24456903f066e24a40af800104b638540c18070831b0f741df828b002e3b720b0c115004a0584755812919c905860058115004a3b8c46188af121a2d5c7408115004a002c77188c311621ff42d18ce50c7a57f410c8edd1caa057c12b40d3804a045406981cf1ab1034e08a800b1dc50096012820d022a002c0b080d31dca230c45788b111764c6c98f885f16ce1df4ae98d5b0e223a0c1f1818d07820e0c181963120920cdc0008363082e385a0c6c1152ba63a0c0128e570cd20dec02683f705c22eea069c161004a0454005818d03d636fc46187df11621ccc98f87df0e520f2c2d181150d021df426e871106e63664034c3c107da08341f183031f7258c482483370396034c0008069050e09b20f5c18d022a002c0f581cf1a0507ae1e585a31aaa119473e83830b8e1a6c19388af05b20c44708418d879604540c688c31176217c21d83f2831b002c08a83cb0b4616047284161822a058475681eb1cae0ccc0c641eb80160454772828b1dbe009400587a9031a0f7420d8255046906363d48025077e002c08a8ee51ab619ac016838728be385a0b0c02502c20454005818d1186073c45788b1121a4c7c5ab81eb0666369212dc4f3118622c444a850b11661fdc457889b20c21ca4397957b0956068443b86d71f0e07a20f5c00b1a7a34c420f8d1320c21df439487110042050c5a688ac831b0aac4a18ea682c304540058161118622bc4868b571b32106c6d2416185563a9c72882e9077e07ac3d4819f1c22587c73e818d1aa90096012811519263714094c3cb0b464e9c52282bb11621ff4541403789be1fea012c3b5118622c498f87fd115e243445d8037022a00941878333153e3ab46658b57040e086410d877f0efa39a40b0861507c60fe41d196b905221a245d181112d3e37e2088c3d520c22144395872f08bd00961da88c311624c7c3fe88af121a00dc08a830d0f5210646738cb516ae223465f8cdf05761df409483870d0a1c441e680d7004a1ca48308ca505ca0424088402581ae1dcc2b0825b19ae0294043802522791066afe8e5716ae38c409496b907990c361868cca876b00dc08a800b1dca3a9c005811519c2168cb6295fd0666394201bc037022a230c20c88af11624c6c48687fd2bfa0ed423e8d3d1ab6))) (q (ReplayFast.packedGroup 6 0x32d214dc0ef00d20b7414094191c790766077806903b200b461396b1185d076607781d905350abe2a181e703ca470214dc025185d07ce1ee897c83b301a40778001055e0e1c14d83dd0b7a5c2c11c80e103e607643e78436855f01a407780010f522cd414dc02518562c84618824117a10496892915103c64462000ce450002309a077c0ef024a42c4034829b1b5904e609c8ad68537419c077412581de103407780690203419c0168c4881df01a409281010fa2094476082510ab25b441c780ef01e6083c2e0856301f216f43eb89af07520e7c1d781b50536134c182940101b2124426694410a064eca14dceb90f6a2d5c7384251871e1f5c27589af07520e7c18281f52c49040609284df024a01a40808ec1055e05fc5d4410180d2049427682af175619bc14096b901862004414829b04a22eacb5c87fd11620e3c46182ab28461c4419d8bad02024ed2276c069024a0abc03484ed0ab20aac2de8ba3275623fc996890d16ae2e52276c3d50b460a04b5c96c305ba13b447587fb09a619dc342890d05d6538420144ed8b46163cb6142af855e137e19983dd05de4d22255c3dd2d020e2c99a857912fe5d2224bc28105ba5d14127c711049d0abe1578b3f2d0a332a157c2af09e22eaa157c5592da2156415581891f6a15e4996848f055e170a247c8af1162243498f8b5707ef4eac734412580d204941fb87d1004a2f546208223188a312c9d588ff2f1624341d543f7824a01a41fb802d2f2d0fde1c6802d07ee03841ee897d077a16f4ba482392e1603fc07584372f4654bcae143f786662f82092c12500d200943e88c0287572d5c6194125804a04940bf81bbafe62ca20bfc5a32d8d0496012800b1666317463484d90b425b0a088c4970972212c246953481a30f541408207118608b483082bb115e22c445d86a30e661a3c42487fd0b1a04440a68218816b379c0008c1280d301a406880b5024a05fc05c8c9e82ff01a406897f31bbd045e0168c1281a301a41d58d92817303e42de87d7135e0e7c0da81bb022e05fc05c80d0875702d40348125075626bc27581b503760c1408b8c8a8757049405a84eb060a02ec10d87fd10ae0d8a182c7d7075626bc40a963307ed02d605a9787024902d6034802517fd01a605a8125093601a407980ef0ac65e1c2478ca91942329c657873316ae244c3e283051f19123e255838f0fae0ea41cf848f1c4512ae6be892b0ffa08640af821b01760e3c3eb84eb2fb22052034c49b09be12ac034802d179d12ae0128c1b183e30949d588ff121a5e2c25544df893600b460d8c1f042a230c45887fd0ce512ae5ab8c148937156400540ef87c60c0c1c086de816b0494bc380ee80d301a405a42b3805a30420edc1db11d2126c9d440ef824a03bc15980f3a66a59cc06780cd01e50ace09282b301dd123e2d08d7927810ace3eb839f07520d8c42e888b148a0acc14e8ce685670d8c42b838f1af103be09283ed0b82123c25586a1044603e4bc589af01de1ebc8d882b3248e4d9c03d96fd044912ae01683c706c621544868403053a3172247c48f005a0a745ec448f85b62754016868118b91066296928087ff1ccc5ab88a11f190abe2b597b2849f3dc481f824e855b0f2c45b41bd92461062092c3ff055a35c40928b8720e63852092c12520ce0e3c5c4855905560abc3ec8b570e5206f45bd42af92224c7c9d58b80824b419c15783cb05c2168ca7d88e90572049430a885509b624343c687d90cf6190437e86a90ad6235452184a488cb136472a42ad88ca0f1c1f6848f06620ab2250cbc116ae2e62247c3c707da123c31082ab0b425e849d3448f87da5e841e383f510ba222c14e8a45177511f6bfe967288cb0ffc16f83c70ab20aac2d093a688c7168c16f843b878e4e9a218c90d16ae39ea20cc5a105550ffe1ff802d181d026604c8c5a87ff419c1ff8417805a2ff21ffc02d18220b6c34043bb805a30ba1b8c3c90a4500e66ea82e905ce00e41b8978b2f0100e617382e905b236446e08d091afe0eec1b893ab041200e21b8cdab1b8208cc6bf42d180fa07520aec15527cd03de1b889ae811b03ec04682d081e702a42bd8579047208dc1d480f3070a03dc0ae43f7812e02a202dc5a700b5080e17f820287e70b9c35d84ec87630e2436f43578b4e0d5c39981ab07610f3616d8d7e847b13ac11e43b99b220bdc6cf43b588d224421d1c3d703621ccc9fc878e86ff24bc1f9433789d60e5a196c381050d0c8e1ba962a861b0f2c99242cd825a04eca5d42878606292a01cc281007109beb548e6484db032c6684245848a091c424400f8f76003a133c7a704e5096e349825b27550986b8293aa84b73f5c4834039807259e447f4257908a0df20e6c6b90b121cf484341c98f365692060c1d7241502f62a982aa80ab01546068c0f180e1eb405e82e50646107c0e68bcd2db61fec98d936b0aba072430f80c0839b02f420f832312b231742ae8256839316bc27386bb039a133205ec261017a306c594960501ae2f64b5880c3213a31744048ceb17e20ccc2ae819b18565d3c62a40bd84c25814069825b039202f45e78be70d260ccca26855d18261c7460e40bd8d2602f45e641c981a607243398b1f0d262004444855d183a55f42b28c18839316ac0e48b190d2602f2130c2e92c12510c2ae875f070e1e54b028c0717fa) (q (ReplayFast.packedGroup 6 0x3e2d285c7116222bc10497cb2dee16344248061001d0cee2d285c711621ff498f877f15061a6c457931b04a21d0c2ac8eba839b0fa43cd9645039909362d285c711621ff498f877f15061a6c10d82910efa1c4410c815f0a4222bc10484f9061e0a6c1c7841f06762e940b38507049a14a45d5424d8f360932290c5a50b8e22c498f88af2636082427c830f0536077c3be877f0a422d2467696530e26334c077c3c90d365e9426e930b00ca0a3403080ee8a4316942e388b10ffa4c7c3bf8a830d3608640af821b05221df438893ab115e0a6c29096531d5514a61eb8649045a094422f452184122ea41c783bd115a35e4a228b9c89f313e42d285c71176217c458931f2d8e185c290841f2756332a290c52109f216942e388bb10be185cb6388af26360a6c086838f0a460aac669874307b63684181956f19f5148e2ac829a8a4313e42d285c71176217c30b96c7115e4c6c0868521083e15bcb228cbd0e860aaa290c3e909f216942e388bb10be185cb6388af26360434b4d82ab19a61d0c1de879f2c0e3684ba6880489f3043427c451d852a34f221ec2e1087a0fd227cd36b09f2321420f8c7905c21a047fb8c8689f30a6cb6385a109e3156415544b98d8a52ea1acc1b106b10e2e0fc944685270a4c756437d83ae481214dc4f1061e09ac7fb838b09e200b425c84f9164e13f4187826b083e14141be829a89fb2fc4bf98bca89bf137c5fd970517d513e6016800b07160a8c1be85c717f631a44f68c3c897313c4187826b1fee13c4016800b07160c3c135841f06fa12e45fd437d89e20c3c135841f00160e2c151802d0b8e22bc458890d263e137c1eb97cb1c5e068439482cf06fa180427644b998c6312c0328c68891b08242e388af263622c41eb822d0c920994635858d0cf619043958529097254d4056848c8537312c4c48be307920a6a22fc641263e1df437e931f0efe1df42c688490c2a19ec22f44f5990e5ae45b044f187160c3c01684f104ba316c5fc8c4927565fcc03288ff17c2318498d8b270e863682278c02d07160c3c13583bd071a316c5fc85a52cea0264b4b4305805a002c18282c886fb0df462244eda75630d226fd3ab17e10976005825c899b002c16496db17b90e9e3b783a689231d643284483805a5a5c62e42af8e421642047c6c3011d0496157812488cb188c86443f983c6198a1d5c3ab18950e2e187936b04d700b41c582ef00520004206826b12861ea41de960307f1105e2f885ed0e990fe646188af263624341fc8beb16ae2fea135c00100520bbc1c5802d081a105c5fc8c6f18b6591c135441797f20f4cbe581b118750fe63a1835516450e2e014838b007a00b41d8c00117c90e2e0168c0286fb30ccb738c4a86972fb43a18c32860b30d4b738c5c85df0c14177849b12860aaa177c02900020c1424d8d6707a608241de834b06fa0e2c14097f319e60624b3980bb05dd0df608a8c668697126c77142efa7561a4c17741c7a63e071a199c5a316be5b1c64243058052126c6d4829d093636fa177c8ff120e212441482f5284e0a8205ad67301761a4c05a856b1d390b260168c5685371694b7b97cb0b8e4d74003425d805a319a077c6e9109102c69ce959280d300b462240299ae2003620b8001001a00a407780d500d2097436e83bd071e02c212ec5a501aa1b7459c8295194901a636e8069169e31ccb6184db0ad63442077cd1b01de5fcc70a40ef995a4cd40c48437017638ac1eb80ef09a65bdc11680dd069503be2418e1481ab0ef41c78189081e5ddc21b4029881a003620b856301de105c00080d51aea0f242d2838f053615640068e1f1c325b9c6f783030406329c014956f073e0fe49e0420386060f040c4967304ba080a006c41703be01940068e2480cb0f242d2820911861a6c26e97cb115e22c40d881af263e0df43be877f108a1c4c1468064853703bc6ba97a10d3500361e485a50b8e5e94be582bb0fbe08b4458860100c21a3c98f800d0e261df2128c5a50576171c45788b106a61ff4148821a83b3169414a83d7041213cc15d86492dee54d434786890e561cbc06f853481df000420b80d51a1e347416485a30002272c20b81df0ab2345c15d87df09ba1a3c344872b0e5e1ccc252825681ab035407783c90ab207641e48d7d11865f2c45881b1263e4eac6f641d9af9e23ba077ce010f3615646fe88c3115e4c6c3a184cb1bd103562ac8d17118622c498f93ab1a2502d626a84f48163169410485c72d8e22c43fe931f1af2086c3bf82f506060a445bd83cf106501a62d196b11a39001e0308007043100d6a0080b101a900060348001006a03bc05a87d104a23802077c069000200d40778ddd1e4a37841ee8b7903b2327cb5c87fb121a0e446f287a92e420e841d88ddb16ae5ac46f341d9800201a401a80ef1bba045e1ee840f05dd03be26f80ef1c06168c5be82951bf103be8338e00816b1f446ee40358002045c01a8001016a009461140b5881a00d400080691c0100d68338001006a0ccc05a4035800201a40128c1680030004bc38034800300d43e8800101de01a472280ef00d200d471e978f1c7e1f5c1f182611c59000601a87d101de01a40004035806a03bc5b2403583b20a6c79280ef0556168401a82ef19721194b6142ef87220bbc0f9403583b20a6c1ee80ef081e1ea406b80352d0a) (ReplayFast.packedGroup 6 0x2d5a050c0d1014206f405080d1029e4dac000817f01aa5b1c0a78c9481ab2d145d2820727c603545cc417fa6d6053c06880a102fe063498890671c3906368338cec82ff419c5df414f829e248c068414fa6d6000405080db81ce0aaa068c0db029e0344792936b031a05fc0cb8eb4831b053c9b5800101a23c9410380db01422e0c5e08ba507aa0d8c140818d10ae20cc5cc82f507c6070a068c14f01b6028406881af05565d0412096b908621fea0d7cef10b421744b6140d1a6d600040a7820701b602845c180d116e1065e9888e1e829f325406dc0db26d64d3400040db81b64dac000814f1e4a223466a414fa6d600044468cf501cf208c46140db8b7a4cb49b5800101ce0fb405080db2fea04ce46f83f481b7039c5a585a301b5039e1e383cb195d036e1f693a709ba5fd41ba8b3c81435e1cbc5813326d6036c3e8978f040e00040508ef11d0a38640c68eae8143081c07380a11d69039e073814b1bde275473d414b96ae4c4c3634133a6d6000406d8cef2f163304099978f19d104ce5ab891710be1b1c09940e79d163b7c1e283751e35036e9b5800101b6560c3fe88571162039c4618001029e052c996859f0b8d053eb6980010d8e2914233414b8d8e0d8c6f840db8fa24dacbc7978b01b6333c654829d19c102869b5978b1bf639ac05096f082671f44666410585b603be1ba830c81cf1f4400380e701de4dac3eb978f2f160f0c7538dfd032e39b2077c0012a2a38fa073c2070b4213cc073802102ea5e2c4d781a107fe39a4af687fb0ffe1ff4427889711625a942e140e7800e3ab4b378e4481b700844d781a101b60ffc64640db8b42339c6638cd5195e0dd4480885d111615dc2b58cdc81ab0bdc9f18b9911f603743cf961701b60b6416386a1106a2e0a068d74117822e641da84a0816b5b4c15540a188d239aa047c8af1162243498f8b5709d901c603884de80434dac000400d83620ffa003c021000e0c3c04782ef0b42000400685c7116222ec98f885f06c64eac69e4021800e0c3c04782ef0b421494000800d0536008436e840d0b8e02840a5825e814332140688d6e80431034003830f011e0bbc2d080010536171c458931f004203541014021861e023c17785a10b8e22c43fe88af121a0ef4003829b0002003427a833316ae1ea406895d718ed001e003802101cd001e010830f0536001c0c483c1011e00341e982ef0b42149414497cb0b8e06c445888bb263e217c1b180a1108e052c05a40a1972a04143be4021861e0a6c003808f001a0e3c17780d5050e0282003c021000e039e187808f001a0f4c17785a12f96171c0d081b1116222ec477931f10be0d8c1fb402185364304003c30f011e0034177829b03be008407783410b42171c45888bb263e217c1b1800719aa4eac064c2bb0d1e1232003c5a10b8e22c498f87fd115e0f4cbe581af2dee039c140821b000e03243be8713001d03be187808f05de003401083d30b425f2c2e381b11176217c1b18e7301a232f2010c08f01de0ef4187800d07a60a6cbe581a100421d5caeb40ef861e023c00683d305de0a6c14497cb036203bc36e8b3d01a22e7a077c30f011e0bbc00680a187a6053a003d31b041208c41228006811f0a6c2b1936b053603bc099808f266a15642bc80a104ae0a8c2e3825f915e22c4486931f275634c46aa8b571ab502869b58133053603bc0508559266a097c14685cb09a603ec25c428d8546171a050d36b02660a6c07780a1051a148c15588c3011e3fdc45d885f115e243421e8b6116ae2d4a146c0a126d604cc14d80ef011e148c15588c31176217c14683c51a6d0a361658b5e81434dac099829b01de028406a8b55051a35042d0851c851b04cc9b5829b01de035417e851c84bf22c498f8203a7563562050d36b02660a6c07780a11a8902d62d280b50406093473942578f365a4205ac29b1d4e02d47574133853603bc12b81332d4e4cd212bc257053603bc047852305560a3412f425781de04cc14d80d5011e148c15582570f361054b48425f8b4a171c34d825f08110a361e497d284af09347358a7f172a0764739424d879e5f4a101c48f118504ce14d80ef0266148c0478dd10792053ebe581b11b41023e0c483c1041a0c0c1f0808f13c104ce14d81332ca636b2099c29b01de053c51a8559055604cc2d285c7115e22c498d931f0e860fda099c3e90eea0e3c0c483c1041a0c0c09989e12b320aba0a7c29b01de4dac1c785230556028417988c3115e4c6c3a18ec106223682050c38f031210dc77e87cf050e5cc4021856b0141052e1c08202825316942e388af26365f2c63583cf1d1503be9b580ef18e203bc9b597f3029604a431a97f326d622c43fe931f04361dfc14b86811ab504a6094829b2ca65fcc077936b1a79052e7fb814a8253052c07784f926d6107c5aa8ff702522d820a5c0ef26d65fcc6ac40ef861e0a6c0ef82090b4a171c45788b126364c7c0a5877d0efe4eac077965319960f2434d84dd26160a3442486ff029e0d141808256839b1ae43cd86f681df16942e388b1263e13e4290814b0efe1df4457931b04120c3c14d81df168a107c38980ef167d052e29085a50b8e22c498f87fd115e4c6c104830f0536086c10c96db02be1df43bf871115060a4434d824d2ca60b9c1c78339039a0cec75683d70c9208b4635814b08bd))))) (q (q (q (ReplayFast.packedGroup 6 0xb460f8c45026610b461b869305b60c8a019d31b121a00cc13281912cf505ce103817302ca06363fd88ff2b9d05ce1898315073500ee01d8dfa82cf22c47f388ba82cb0f540e940f381e612aa034c00b00d105861f094c080cf1e6c033409981320152099c00b059104a627483968137077c0b0407f8052378a032c30f04d500960ef8024805b077c016403d85b60c5a007c61d02c900362b1800f007a001c1c88065077e28d403f800d0f52580c9349145246e37346c6831f0efa366c52388fe801b0034010800f007a019451a81f7052a3b7203fc00f00423412006c00f001a2dba032c00f001a00f4010800700ca01fc2d2809b2d86136c26c856b1d85026e04d81292d6233ba094c9b10266136c2b58cd881371694b638cec80ff348c63f8d612d721ff4b5888b10ad607dc2e484db032d01965ad8559177e2d14bf982ab00ca5ac430740658b4a0322007c56b007a00340108007001e0efc032840f0f52121c1ec914500fe13c41c884f30136230c934923711620c7c18e972c813728d401488c3051222bc69597031a3d01fe5b280e709e101962ac800d001e00f451a8021000e0aac07382a3055634a472697b10192399a007c00d09e200340328021000e168446188af11624c6c3fe931f00fe5b1cac182192db6086c5a8816702e6032405f87430efe1df4389860f17160a44b22800f07a600a203fc8c311624c7c0068021000e092c07388c3115e4c6c3a18b3b133632c414481d90052591465d4065807a008403f806505aa198443c406580fe036c006c559007a1b7403285a505520032032c021000e026c6b3400d807a1b7400680651dc6001c72a8edd007a28d427985a5041200f409482691dd60f5cb1b8657007623fc0af84d3121a213ca7a84370806122c2bc812d29d504a61268da080cb00846ac400d807a1b7401e839100ca06d400683d903661694094934d0b8e22c498f877d0efe3bdc777871b091904a60c68cde801b169401e8391001a1e7cb0b82e30252171c3139268825308246d083cf19da0bdcb1b88ff10920a04644400d8b4a00349a685c702523a2445881b104a21ff4230400d9b4233ec676800d19e506d6032803d0722001c0da83df0f3e585c20083a1037a1d049ab827506d2070448741bd8f3e585c171802907a60f7c1c8879324d25f2c92383491c6d06d603285a5000e171c458931f0efa1dfc72f8e67091a1c6472d41b38e821e7c9ab961704ea575c0e083a1121e0da2032c021000e019469441978cbe31ea032cc851ace3584030c1750cad00f6032803d004206cc2a780611a7e1694b4b84d50ad63a6a030c1b30a9e019401e8021000e4eac34989071212222444580610ad6065c69d41b3807a01949d589091116230c6d441af8b4216946a041338b4a2c042104065807a3692030c4d5083a15dc2b8849e807b15642b18061007a019409981af053a35f20d7cff71ba104ce0d78133053a35ea0d7c1331fee372a099c1df026503565df89cf1c39019603083c9007a001c0328ed91ca23b8c38e883929f639f416d96451c21019610481df000e01940998edd0f3606bc70781c501a906be3cd96450b121d4c73d406580ca393a030c021007a001c0308d070042001c04d81af053a039c7fb8d14835f3fdc056c29d0051026e6b080e71a5101860d98d54807b158c01e810d05560084003806103d6185a030c2a300c20b842374061821a34ac06d8d62807b00f4030809b16ee25444c5409b80422d645b083cb0d265eb44744061807a0aac01082a303be018404d895102662f0204dc133176901860108b6107965eb49d3403d8ac6008415181df000e026c1e4803d1b7e374c14e93ab11fe4c6c985823100c2363a01ec03d12a202b20bfc3c9064d02b60ef81331b9900f60ef81af1b7a0f2410488c309e622bc427803d2f4a08b43ef80ad0c8205fa0d7c1331dbd026e01082a3000e06bc2e484d3118635546b485270aee0a7491c8d4d1a2e0b6404d9450836734840738d52835f22c498f93ab0efa15fc69041979d3638ec0c6c1c72c6d05fe33e86a9106e23720a8c677297104ce0738064822f1c7491c40ed85ee0e743a140d5ad5a39ea050c37506b10186486806104121e343c5864101aa2124050835305f61fca06ac283050a03b2050c20906a6212417c81b280ff001c6c940218ac60082018c281040e00c2010c0a1022e248c9f1807f01aa0aac010936b0b4207fc83381511dba04ccb428b9882675a140998ba482a306345c1413386ea08ca03fd36b0002028408b892303fe035415585a100fe419c19881330876180c01d41338c7e00ea03fc0a1022e03540ff944727c616fc1f5936b04fa06d447d906700fe0cc417885ef273a061c95492cf23b60e2c1d387570ec6450c95f9297099e4b3208bd36b01aa028408b815102664dac0bf85a3031a118cb428ea4831b0a54707417f9dbe5a1470f4151a6d6000409980d501422ed45c18bbf08222e9411997410bf904ce099936b111a0002099c0d50266054479295150be5054609980d501420aac2d0936b00020544000803b09b23bac2088eac82a316845d58bbb00760f742078150826703540c682ab2d965454b6983c3000205fc170813282ff0fb40bf418d81aa4dac2d083ed00025d04696814f02ff2e247de977b173d053e17093a681ab02e405040d188ea) (ReplayFast.packedGroup 6 0x400f8305012900ee07685a3001a005c08685c906ba22bc4868029032e03b40068001054a007c5ab83ab04f62fac1eb814e805303b4006801700520c6426c8133002e00340768029063213641e585a300020a944b882e1059648e4474943910aa1c6c38a86890e5e243425289190f1900a60cb800d002e000401d84d90052310201dc0ed0b461724458931f032e0034000979300530b9415a4021a6d6000200bc00b001a2c72000c01f004a005c01480010936008460f400180ca005c000803b001a035201dc0010b4200ea000c0510b42023c000803b00ca005c2b180d48077019400b803a800300a40058065002e000400f8b7d16722e241e581671185023e0328017005200040108bcf269a3072032c01f004a00a4006800b0b7a005c58f8065183a04bc60b907318350196014800b0002019407080da80cb005c014800b001a2c7c00f8c250002305c170811680a300a43e88b63002f007c012800d00a205f400b8241180d005e006801700a205f428d8bd880a3014400b80290fa200340dd8b1880a305f40288463002e0144006817d17aa09046204051802e05f40148001001a0f542d1801f015a2ca458c8b250642076c103817302ca219418d8802802f0194086802900a2038415583bf07ba05f4000800d002e039c62a8c610056106c0474051801a0194086817d07aa168c04c9795201e0b7c028885511d2134c26d84d9121a1a1423b8c4c813304340be85a3189202640284065832200a400583bf07ba003400b80648323002c0068b25001a002c14e8b2881c33c94070417d803e0642087c01f015a126c15585a11dbe183c11f8cee81db003400f80ad09363174599810f09b2120a028c3c702f900a6005801f00520144006802517cd028600f80a080a300a4028800d005a5a145f840a1804a2fea04dc67b0925014601480a08077007c657823f1c2d00a601d809b0ac60694028802901d906962b1801f004a2c7a014c3d7005200b460d802b029f169410488af11622434122931f0f1a1e2c15d877d0e5e1cac080c67b0e3613ea076c01f1b05026e01d809b06aa4c6c45789c112e6003401685611899026e006802d01362544594403b81da00b424d82ab051200a4006803a81db0034032c49b055600b40328b2b01ce2c8206ac02d183609045e7409b805a007c62e8c2512e62cca01dc0e71839007e01d809b000222ac00f409b8016026c7fb801e813700ec014802d01d9007e25b800b005a00ec00f800d0761007e01d80290136007c5ba409b801600ec000809b036900ee005803a80a3126c155403b8076419c0d9403b8076014406a800d005a040206ac051014300340168b1a80a300340a7879b01aa00ec2d281a5035e0144b4e82ab01425ab427641af801a2ca414e8ff7163d053e0a7803a834b13440b8c54d0555053e006802d01320694b268b5f020341cc5f840d58936035401d879b0556512ca0d96ad0786003419f9205001a1684016814f1659035615585a10076039c6b080a11d123fc406a403b8016026c01d800d020100ee24d809b035e00ec2b181bd291a3fdc7f88729189205c46a241bd813600b46208bed164a25cc60b41b5975235147008603160100ee01d849b11860aaa01dc5bb0136126c0d782ab061e22c498f85850bf613640da82570076039c5808d3e836b026c2eb41a585c22cc20bfc00d2d8e2f5204dd65b013505c61db8da081db001c0068c2b17d225cc590409b813603b40ff800d2d62308c0768001001a5ac45f081710fa22cc20b8c20705025ac4b5c87fb2be21e7c0d28c3a81db1e7cb5682d5001a001cb588171185e0034b588bf9001a0f4cb58828101d905c60068c2281db319c0768c3a827f0a6c590411f86f6217c3e4832509c9043e2d085a318d103b610480ec81d31a7caef822081930e8408740718d760fcc07d94c480d316842e388bb10be27440e785f518f1002e006802d001601a40648c6680d30324056806900e208a4006800b005a1e7cb5681d71cea30ea064c0ad2d6201a2056c00d015a002c0168c0a815b06cc034811f00d20ba4006829b00e200b406483bf0f52067c05680a6819300b400680c918ba5fcc5f140c980e2169406480690f520ba403880e907b2067c1c383a12ade04fa074c0712dce01a4174800d005a16945e98c15064213ac12485c701d24b2a056cbff06e64d540b88c0080d300b400680ad1892003401680ad00d205fc03882290d6e51dc1a588072f2502b6006829b02fe02b40da8ff7077506d603885a5001a06d412e80a1005a30ec0568ff102fd06d60bf8ff7015b06cc006800b005a02b460f829d026502b6006802d00e20a6c0bf85a5015a30ac0509601186902b6056800d005a01c40bf85a5014216ec0e4829d182905fe0bf8191801a0aca0bfc00d005a0644006802d180e05fc0d9c02d032f0034607417f801a00b40058c0b001a00b40bf80710b4a065c04785c6832f01c4173813f06220dcc213417f801a00b40bf8c5d184a0a74625417f801a00b40bf819192a231020bfc00d005a01c44a8817f183501c6006802d032e2fe40c881b305d201c20d9c00d032e00b427e41978fa20646006819726d65e1c0c84197805a2f92038c00d005a1f445fc800d0fa200b40058bf5077e0b040cf80708323003401683b12f1606446008bfd1822041460141918016)) (q (ReplayFast.packedGroup 6 0x6440d48064855f04e414e8188855313acb1a42a38462182c0e4426f8b5206a423c4001800209ba14dc0010ef50a5e00083b8852b00041e64039800200e202ac00100a909b6000826c85230004632428d80025e02144c0012f110a1e0008ee6850b0004ba9428380020af213ec00120c509ee0008bf684eb00045cd426b80023462134c001184109860008bb684bf0004578425d800237ca12bc001198909460008e34849f000473f424d800239ba125c0011d2909260008ecc848300045de423f80023b6a118c0011abd08b60008c5e84430004743420380023ac20ffc0011c3507de0008ef483d7000477041db80023ada0ecc0011905074e0008d56839f000469a41c98002349a0e3c0011a8507160008b5c8387000462341c180023aa20dec0011d3d06ee0008b90836b000461641b3800239620d8c0011c8106be0008e64834b000461c41a3800231b20cbc00117bd06460008c0c831700046e74189800233420bfc00119f105f60008ce282e7000465b416780022d1a0b2c0011b91053e0008b2e827f00047094139800232aa09ac0011bfd04ce0008cf6822f0004749411580023afa089c0011ad904460008ee8821f0004714410780023b52082c0011c9504061e581b881e716b44d780f90c9e176a05bc5b3286a02dc09a40eda826336a073c00119f23a54732860b1de90386039844481bf16647da40db8ac600042b4808f01aa4d346e440d580023262069c0011b8103460008e52806700cc42a403b80420aacb66803b2d9502d60008db6815b02b4059c0012e4902b60008ba705b62e12050c02109e1026600080e514a2384c2808e28804315a4010402d8e760c2a010c021005a28d404ac0011b3e375c1308dc0804300840168001130209a2016c051002e000483b40218ad20004016802100fe2e1401ac00101650086000802d004200d404a80f30822398a04ac001146a023c059800116ba2e6cb738bc6811f00046c84035804200d4047838f2ce602ec05080ad016a093c16f8099012a5c143be40b58002125c75440ad80022e9c12d8bb681430e3c47d83eb0bfe11f43918138811f00040168b912d0a394a01ac001004200b44f280011722349c7209781004900860168021077e580c3d4832d011d0086ba08001005a00841e0818913c21c4401a80b300022d745d38bc7020e1df201ac3c107120c0c1069511006a59ca010c0011722349c0108e40811f0004731402d8ad200b201ed4e7047200ee1cf907a805b0004016803b1bfe00f4831830f2ee62e1417083f11c2500ee000802d1e52386c51a8e29007a03446f9402d8076023c016803d015a0b7c05080010ac63bd2056c03d005a00ec047871d05be0264050c0ef012902660008ab11dd100b600690670059025600096851cfd023e000803b001a00b48338bc72e8204145cd403b800200340168411007500f6ba0802c80773aa4b428ba6805b00ecb278001005a342201dc02d00760fb4047809526e20bc468d818b27b202ec5af900f1fea471401e8856812b00046b5408f805a33f401d808f005a403c42b931f2c6e3582047c02d16bd01960008d08805b158c016964f007601940108d80805b000401d806507da023c70d871d005a38a4b929238805b000401d808f1c36000438e802d0f3620e4b568df2811f00ec01080658ad2005a01dc0652c9e00ea032c001007601441df8f290f52586451a960305b2002c68480170002023c38e8e1b1d0e0394032408f803e0004072806505025d1473f40698002367a032c3d3041206c417b873319fe59b4404880d101620cc417883f05620d6a028c0011b5500ee2b4800c805b0004713402b80023bca014c0011789009616f83c720963f92010c5a9139d007e0008d7e802f00045b9400d80023752005c0011bad001e1cf82388003001c005801f004a00a400b8021048200340008c2a804300340104029801a000400f80251861005e00680168043000400f8025027d005e0008017003e00945e84001801600ec00085630052168c01085c7115e22c448687fd2bfa00ac5ab96b91645008601485a30b8e22c43fe802b0076000401485a30b8e22bc4868563002e2d5c5e981cf004231da014c03b0ac600a42b18017003e00b45f14001801a000402885a30b8e22c4b6387fd2bfa086c00b80d31651014600680010053023c1ae400180520034016801700020f445f0402980a2168c06a80290b8e0afc2d185c711621ff4afe801702fe2c92014c0d500a2019402880d50132005c2d1803b0a0a2f5415d85c711624c7c3be871b0e2a01a415580292da631e2028c0ad01aa025405a82ab00a25b4c08980a0816b007c4eb4095803e2ccc5d5809513a202d206ac563007502b600b801f193901a600b800126d601a204cc01700ca2cfa04ac01f16660d445b0408f803e16844e896c71665019600b842706f62f32028c017003e33545d596c70002007c9b592e28077126c155803b001a126c155802d002e039c5ed8b2b0482315201dc01701ce043a015c02d002e00342664017803e009400b40298b46171c457890d2636077c08a820907ae0994635967b1c5e091406f81a30c8219ec0884017801a0a6c5ff80ed007600a40068017021a0004152849b0556052c4af8c3509b200ac47b941111621cbc395931f0efa04043bf403b805200ec00b84d9001a) (q (ReplayFast.packedGroup 6 0x2d43bc93311b2e1e742b481ad19225a7402a826506f203b41f78e071d9621541b8882d107a104c6a54187830e36ec05a8db90ad209940d687790aba32446cb82db1832381c12085531c11099613183650169098e6dd8187830e41cc76382631922593c05a4263855a061a130c7dd055509661c9912a84af15746a54229845221520c3cb6b030e063e2a980b4830f36e412481871b6a01542d380b50aba1e9c2778d011b6609cc6d88c912516063c66d418784a6061c6da4253849201520c3c0b50aba0f2c6d9826f057e061c64842498ad202d20bbc15f2bea05da0c3cdb5151a061c6c4424183560de4b324187830e0de46cb8241048f1de46dd42419b620dcc1e4869327560a7434888e911fe365c16c83111aed05d6171817523c6116c8f2417588b2115c8f54173886a0fe408e410f9e620db41b4807d02b20752083c08f01aa14340b2409980a20dec04740398056065c0da8175045900ae14d802b02e5009601a808f004a3fdc086800b14321344155854d02c900961f680b3004a0dec08683c909ca0dc442a82ab26365a7401c810f0132099201cc10d06f60dc415583c909ca216c3f18855263603946758557020e021c09384d7022100961f68035007201fc12080e5006a0f24086802507de0aac42a969d263609940d74241806a0de41289601096a06ba115c79d0a1215a43bc85531a5e0df210cc21502ee0862114c90d16ae13c210fc26d038107be0e381b103125e4410141cb804e0aaa0dec063264e04da0ddc2e100a1051606b8145230505f63d4800c82d30f3c104884904fe08aa0b3c16b01864714a599182829f0bdc1469574829b0b2c0e58e7c808f096434f80470291051606282610196059a09bc645294103466c9816b026d02fe2cb93fe8157139c9fd941e804f4dac013402986f20dec1284027801a156402a90670aae02ac00c80270052153406880be820b051409a83d50229034608280d1028b0f2c1e3810e81a3051403f81b305fa03420a2c105021a02b4272837b10ae0534413816f0289053608283ef10b21fdc0f7414583fe11fc11f4117822e02d209cca1900a9041609a820305fa070205fc105037a092450c810681575b4c05580bf0452087a05fd7f3017e153411f40bf8ab202fc9a681970a96095a099c269058e07fa08bc087032102fe014808e8157009c014855926d65b4c0558173036a01fc12881b100720f1c1bc83ef10ae1ff42c980d08157156402a96d326d60354055827d2eb102ae014854d056500e603f82df036100ae0b681b2804f00a405f8039004e02ac01584eb1b8502ae01380ab017e1f4402880290ab2034402a975902f902ae05f87d100a203e444f82a704a60a12013c0bf0fa2014407c889f0052156402a802704a60a1405597bf04a102ae2ac8055017e1f4402880f9113e00a40138253050a5d641bd803909d600ac9b58233027100ae07c89af01560512013c89f1b26045c153854b2eb200ac0138132817f5b4c13a8559029e00a40dd854b0a9a0902014c0bf20ce00a4bc380bf860a03e444f87d10ab20a0c18280f9113e1f440288285017e0a1cb6c40bf817e0c1407c889f0fa201441428223041604e409f82952f1902fe152830504461f4402880f9113e0a141878559061a0adc140824700aa0a943e8836310aa215c48688490ffa4c7c3c482af0486086410d877f0efa05340b486150dfe02fc3f38689093902fe43986a3017e098a15bc28502fe068c125837905b63c7c08842478ab2015418287d100a2088c07c889f054a0c34185836310ae4c7c3be877f0c2a0abc37f836310ae1ff442a882d048e0a141878cdb056e1a9435184f6856f0b6c15b430d8fa2081c157c2af02f90c2e142884910aa0d8a182c035002d0176221805c8603164c10c80d102ea08fa159c1b105660622062c0d5018a034a17ec0c70d2653bc23f415d8a320572035c3e500d50bee211943083fb07f42f1864709910be60208dc285e347fc89a81e123a10bbe8fe81e1239d0b8e887911308aa445216ac13129620d3ca5d42cb8396069c6aa4201868e36920fec5e303fa115c224915e83fb455c22892de837f15f4a7b4187ad1e015209bcd9302de33b204bc3bf037d015e049809703f207f409b813100ad006e00d85b30b3208040c383850f6503ce27480f285931eac436422f8b560f5cb86822e857f0dec0b787f0857b007c172800c853f00d4047421f81aa07ce00c8064825f595c14f4029806a00a208dc11b0186329208ec4352236079c8de41098d263baa07fc6931ab103ae0d481ab1a6d006600c811d0fa2005a00cc0190eda03ac15a847281d7087c00c8f2500aa16e41ee970b0eda5b4c08e83bf03e60af409782bf050e17bc15d80ff01d60424163c25d0a9601fa15fc2e5003d0af61fd800d2caa007a097c0190b7204bc08e936b03fd07ce0f980191e4a01542dc812f2da604741c6808f00d2152c0b242b5808a010c21b421f843e0b7414080190b7204bc08e80d302ca0ff4047421f90da087c1c681f2843f00643b683dd0cce0fecaa240198fa20aac01082b520ae410c15e83bf0b7a252400c821e857b0ad43e882ab00420f741df8a0129e6145411c42bba4c644d40f391d0856b0f741df838708021ea408e800c812b02540c5401987ba5d2400c823885674d3410141c5838a00d49a681c88563) (ReplayFast.packedGroup 6 0x71e043913882834dac08697a08233159404340b3823202cc2708119016604de271800c8233041c16c8141050604dc92f8119038d05062b280b2826f0434000813682335d6c08c812b235102ce0a0827d016505061708da48167041c0a080b300aa021c8984137860a0e4a059c13709ce041c02a808701660504086830504b1071e92f8121225502ce08380550402021c0e3818d01660dcc0a0855d2f72369c0bb912c838f041c02a80b30282021c1bc8da10f4e44e20c6c1d9031308c40ec8d9506ee361a0a0c10d020e0292059c001050501de16e801e8003003422380b3000201dc0068ff700160e24086830504ae050416c8065011e03541298311031901de0068257031205040e3800107120b647fb811506221fec2c981c0800304342ac82ab0002050412681c72dce04547fb800c800304342ac82ab02820c140068ff7053e00040a58068800300040898077049507be0e4874304a1008601082aa82cb4a0c02d926c8237046c8969133032e44ba083c569021a0c1412b85590ac60aac08381650e3a023a083c10d060a041a0eec10d026e2564bd0419983de09320bfd1fb0232468a072c36f01c905062b4800d05b258649b580b2826f0b846d64111850a05fc088800113b5046e08d926f03ea49e208dc26d00b649aa072c8db06d903462ac82c4818f032c13f404185d20a6c27485530f5615740df85690aca59acb0a81371b8617bc02a80e5018e4f7c096811b01a20e34bdc80408237039414d84e90f5606fc2b285532cd6585409b80c727be04b4174855d0bde370c17c87b722f6032c64d40e585d20a6c3d5855d09d2154cb0a85ef1b8615949fd82cd058a0102063c65509861114183814081570ba400980170aca0ba400980172c0a5ac417282d901562ddc5b18b3716da0a041ea820701961a4c30c812f2b7a1c4418d82f516ca0ef41c6846481570ba400980172c0a035c27396b105ca0b645bb8b63166e2db414083d5040e032c05586930c32467c097919b2b7a0c6c0af817b05ea2d9488183bd071a0bfa055c01305d22db400b9605166e032c1728b6305021eb416c86850d9e02ac097805502da544ca0f40ab85d2004c00b84e70f5a507c05594bb2e2e1554b4c40c383ae108ca058ade802707cc17480d70186031c00980e5057a046c13e83dd0d2611fc412882b1136214c25184a70ae215d40cc919b0dc25c5c8cc805b032e0acc88081fd232d066637386ed233e16f4013819704721c9c155411b8ac21ea40728013018607cc06382e901ae21b42b5803903b9039600980c303e60ba406b80e509ce06642b2811a8333031c880856504f90396174953d03f215940524013ad6207cc07284e70025039615e80d500ca102c005401381ca030c0f980c705d2035c009827d2202046e04382ac802707cc17480d70ab649943d680c303e6031c17480d705ca004c386811b0aa2159c02a819922f60cbc0f084c503ae45f208dc2e9018607cc06380d721fd039606181f3018e0b941748081054e0adc07285672ddd03960f980c305b2089c08d80e5098231c208dc1f302350ade0f980c3018e020415382e90ad20292113c1f30186031c04082a705d2035c8bb822704f90a9e16c82bd01aa0a9c03242278f5a089a159c0a504fa4402113c1bf08e24f7a0f9d605057a030c0f996b1044e002a0f9d60503e5030e06180d2855f00842aa82aa854f039437940c3ac0a0abc15682e901ae159406182a6855f5814649411b857a046c156c56900a9046e172811b05d2035c15e8565054f077c052808721fd00ce0198362853b19548d3429b854e0a6c028829d01a50a9e00682e7003d0a96bc5828285370ba40064287afe60442119c01f0466034a13fc16d025d016e22c805a84fb135c02d427988ae016a13ac45500b509b6229805a84d3114402d4265889e016a0fac44d00b5065e225805a8327112402d417b88b6016a09ec303032d046e086811a826f04f416a40b7832602da00dc17b003501c6275807080c7018c09b415d83ea0572079c0f3004d095e08680a084a70f5c1bf4235896a1402118c37b06f236120ecc235180501162cc93d9008a23020e2c1cf004a06920c7c1d9038a08c2014c029031d0926b4e85530019091e27594b8848315742e985cd2b3908ae00c8553012e075a043c08700b5007600a801d01450866a4481468127024c9f8417580b605d44638a1281ef5e2c07b812883fb01cc1944197870615ca080c1c3034604040cb418f834a0dd40da4187891207f402d4177883a016a05ad067001900de01b8cda80b7061c6d180b500b605dc124822b19220b240c7405b80b609a20c7c55d0431016e02d840d1b75016e05a82490f56015412980b500b60ba4b05405b848e13146cb95f310161f14120818f1da2016c6d94253848205dc1158c9104a6336c5d785931d85091e0bb80b5049208ac6488bef19b6095a0bbc253016a1eac124822b02ee02d43fd931b04ca091c05a82c91a0109a605a87ab049208ac0bbc55d02ee098a132c18f1b69091e3a18279048d098e0cd91d6848f091c6cb42418aba02d20bec7ab02f908ae11580b5030e593c750422b816a58146dc4187830e099405a82630ef2365c998822b1922092402a83790aba154c1558241175e381cac88ec28457098c05a8569045601520c3c0b50aba061c1318db904ca)))) (q (q (ReplayFast.packedGroup 6 0xf7c05587a30c9a51ec1df83e70072098a017c029002e092401780010ad900be124856d005e02ac1f3402f849200a42b6802101aa419c18282ab03ba00bc03380610095019e10181b310c60882025d06700520c1412482ab002e07bc40487fd060100be6828061039100ae8338029060a0924155801700aa009468281c90e3a5dc40b7811f113100a6014801d0f36506ca25802f05520ea41cf875d0ea23162014c02b0052092400e879b0ad613ac03380930c521112014d60100560b040149067049200f60eb8291072647da015c24920ce036c02a81dd0522075c015402f803a13ac017402b833600ac8de403b840609344d481da806f02aca21401b91b6050a003c037007a16cc2cc803b00364f6498680cf019a02a4003403d806e095c05c8016806f006401b803d060a0074074804b054a4922025c373007a04ec9b58232807b00dc06f804b006e101c1e095d9007a154c4a4404b803a088c07b403780aa01d401b816d0232043403785b30032050405d9129016e0f8c02580af286a08e41d0821d05e6013c06e81a102461f843fb81ed06e6020203ac03700aa006403a80b1003a03f404c816a81fb033c00e8019015e0e4c0c49248816301d400c80172c9e02c2040d6d30b3214ac00c85650f4e12fc139811b065644a40f391c480eb00640a2807501020b6409480e9a6d603f203ac03700aa01d49b580e901fb0a5409d40e9819e00642cc80af025602de1c98189225501d600c8144806f006401b814500ea05b401b8019016202dc269826681630bcc05840b7816e139c92740b78032439203ac16d27b257641cf8037007a055405b85b30b321ecc06e80750342057c074806f00aa00640a08119225243fc893912d05d603f41a181e90fea1fe498f87e3024e126414c8dbd0902362a0b6c01900aa02649b5823300a100de02a8019003a4dac01b809902760a540b5d2492f160e4a095c12b0476539c0f8930c828b4dacbd0403d8b3216cc01e40b7a71e144c05b406f828a01bc23696ff27b105162d994e7047201b41cf970682770064028413182d60352096c01d029103b637a800c819709f46e140c7828a4b9a042c087225101062ec8196806f060c00ec29b0aba00dc0b68041003a03b475c401d848a0074063829b003a0214a19812d0276032c1e481310b3205b401b804105b20bb424283f510aa215c98d890d263e08c463595f32cf638bc0d086a10e5214ec747423182121dfa042c0ed1b2604c41ca808481db0a6c517801c810b05b401b8dc6803b00740b680371ba1007601b816d192e0a6c118801d02da00dc173808502620b646e380ed19b611743fe877910ae0ae46e9424582da00dc00e8d06846300dc0b680411b51089689682752265085e88a8265222106b68e691cf02f644320c0c1ad030209e413a914c835b4b448a5805b25b106068a3817b25a505b62a9829a825f4a0c17782690a7e49e2079d21904f24852065c599044900de01b8131003a0a6c16c81ad0aba098468284f3019618c42b281771a05032e1308c70818f28bc14d40378196091406380f305ce04c4020829b145e06a42d4803707a65e0c40487fd05261e84a0d8729080a04ba01bcca31c0637ec01b87a12b1904be36c8ccc819706b40208c8f0262031c0d48c6b10121ff41eb8245008209bc36c40c7803a0a6c063855d1a09031e00e8041018e351c2d380f305ce343c140813105b213cc69e81ad18f2081c0b680cb025e060410b41ad853628bc07941818ff61ffc4278897092a142a063c01d008203cc1738d0f05020a6c27787a1035a31e414d85b1003a010409882d90bb6165c69e8d050d26031a079c23104e20a6c2b2855d04b217bc09882530352149400e80f303be47fc2119595276e0aea079c13103be007414d80df0b9e06048ff82d101e509c614d85650bde04c412981a90a4a077c00e823105f647fa12cc2d90262094c130824504b109865b3931b10aa592a12ccd9304b201047594259851604c2129c01d1a1509162ae829a832709140c9826922b509168b1827925c107d61f088db097e5032098c2ad0535015e02b92da81e744d493881f524f5036689c927503ea4a0202bd14f04f24b5200ec245003a1e9c14d401d85360ab414d85b3003a04b499083e329ce13bc13981df01e6410c50080d8803b007414d84ef1029007614d85b304a604c402b94e7264200741f185532d0d094e2b2829a848b01049b582ec84631a4c6e1416582ca44c2113d2f101e2486a0f9d2752516064c940414386ce521c0a14197832e07cc937819324f107ce13a826524d507ae14a805082a707cc1fa88570ffa336c1038855048a53ec30a97f30d120a040f5884928721bfc0a941fdaf16005a0f9d78d027d0776b00800c82d705ac14f405f8eba1d9c33a84ff00bd0766384877283770034061c0ab021500a601480c30385065e93b926d032e4a0a0a2d16903ea4bd2083c051004a019206bc017018a035c0a286ef2325030e014824d06ee06c205ec37700d1024604882e1020e300a048c141021a5eb40dd81dd05c236bc1eb80b301220e0c6c380c31b4e05bc38e86c10179030e2ae81ba812306ec0a0810d2f5a07741708daf07ae5e84059855d021a369c04887290e8a0982048cda7021a154c0ef83e10556207c1378809191e22541a68d8707820b3c04882710185) (q (ReplayFast.packedGroup 6 0x7c019800a804300b4013802503d6004c00b8003003a00a43cd82490996158c010402d804a009c028800300ca004c1048039011e007c0f5801709d6007402380d3046648a4147825a804f5ac43d48013002e007401384eb0679009e3508027018600b41b9838d00060194034800b052e0e8c0c5402d8026597400b4027804a004c00b801d004e0f640cf83870e8a0e84064836903a2240a013c02d0cfe1ea40098017003a009c1c6864d0d3a5c5c316866c804f004c00b86dd00aa00b4364867f0f5213ac34e80270c56007405385570ebe00ec0c382b5006900ee00e84430986051c15a80a2806b155ca1880a301ea0172016c013002e1b7402a802d004e1ea4009801709d6007437d867504aa0ea405384910ece13fc041402d8026250c00b402780760352012c0350026005c00e84eb004a073401e8019009619d435d80fb0b06009c016808a8097004c00b801d004a091a01ec035004a004c00b84eb003a1ea437d86f7014e57dc1d0805e8077000c03280690016019c04740358026005c01284eb003a054403840278026005c275801d0dee1d8407640258026005c10580252c8a1a14005877f000623fc0328013002e007418840258ee21dbc009801709d60074a5a401980320644001806500d2014416b800a80430a440604011918e00449ee40198ab20252001c013002e1f4400c802500061dac3b88026803300643b78020803300642b08013002e0034275801d0df64a4c945817b04ea44e43099274804f0a0c93440198026005c0068019003a0cdc0fc89ae80330064013856c8033004c00b801d00320034b0484eb0aae15ac01d800701aa00d407c84248077000c14140358006085405a936b020a04040dc803a80570074024804e804b00841c7801880430084013818a8043004c00b80030032008405a936b00d20144005873303d650e2010c01d262d006600380db011e000c00380d5040e4dac034801f03220a04bb04013802600649b580768027003401280132c32008200cc00d004a004cb0c801901aa00d402a829f001a0094009802100ee0f6cafe87fb0f525d9405e806500d20a5c0b440218032015401a829f01aa00340128013021a059a00cc00d004a004cb0c810d007a013403f803d001a00943d4818500260064bb280550042012c03281a70aae00ac127404d8aae0292025c10d032a5b5c88d403d801a009408680130f520064bb280210522075c88d91f5056a029404e806d09c605fa015c10d014a09f4898402580a20034086802b007a0094025403d809a00d401e80810226001c088408181020134059800d007200d414683ef10ae1ff408680850556052c0e780072d720352042c00d021a15340154081809a02cc0068039006a0a341f78855121a00f4086802b035e09445ab8170809b0434040804d00190206001800d020e015201ec00d2c0200348338035051a0924086808101aa028401e4081801a043412482ab016600e401a828d07de215498d802b01021d0c42b87fd0b26074a040c00d0ac6071201cc08107920f1c1e28039115659140e740818512000c14240218102021400c8091021a0084049843f03ad024e04991f501020434048802100aa024c0908087026e47ea049c081021a024401082ab00320ac2048c5570102156408b408581560032040c10d02320abc02a407f8002003203ac0cb16e901be0c980c680cf16ac071404f809e0522030cb6d02ee2dba026c56300550006273800109d6139c00b804d00c2004c175406189d6139c00b804d00ee138c052808500a9013627584e7002e01540268131060a138c04380a5221a52cc06290fe809b1b6c27384eb002e01542718087009a1bbc4389138809b02440b1400189d6005c000825701ad012e2b18054807309ac001825c806306a4117400f803a029a001c1dd037600e4001936b001e02b402680d505b65fcc09f400fa6d604140258055000600e42a6800f002e013406a82c3050e054c474400f8006012c02a936b020a001c06a82c3053d000e01c85050682001c018936b020a04d414080d5040e087c0e0821b0d261fec400944d109220a437f82a10c3a003c38f800310622392018c0d503824dac08280310269012e2b18039801a07f4086802b0026042a017c3d704dd00ae00b829f0056012c017800704060354b698061055500ae01c802f00ce08b401581f710c2001c06a4067807200ac09c83950345012e015802f060a00e4025936b00ce092c1108a190349019e00b86c70266215416f977b121a07dc5ab81ca809700e4017802b0406045412681c306ae072a01cc039002e0004182802b009606bc0d8825104520ae2025c305002e095c01c80d50096080c0a7824c809700e4182801704ae0354000802b01ce4d3411080ef09e100e60258305002e095c06a8067007206c4988807e80cf0354101931103fd00e600b82570071012e9cb802f860a005c017818f01aa00ac025825f03ee080c0d98861045a000411a823e80970a7c01cd34d01a900be017801704ae041c0e1402f802e095c01781c9004a06d2017c02b005e341413d8a19022500be00b802500a900ae833802904920aac01c802b0042005c0ee804b060a035401782d91fee019c1518863011d019e1288221039e0974bb3958280970c140cc402b805e0b6401c802b00a100be837802e8073) (ReplayFast.packedGroup 6 0x4622006c00b0076007c01e958f001a003c00b401b8832481200bc0550f0e05ca007c4230855003600b804d001a002c00783e30472238c00484ad008d003e00f800b002e0064026801b2b1e00ec0078a0102e6015200dc049013d005e005803d00ce002c01e923d003e002c01e800f0092014c02c400f801600f4215400d801a08441d683b3041e00ec00f801703aa01ec0078368802f0eb41d9836b001f1d5c813400d801600f4acb801f132e0e941d98335000606347fd4003801600ec01e8017058a00340be800f003a000c01f800b0036016a006c01700ba02ac0be800f003a000c01f801f00760154005803d118e0104006906a8083003c020401b80ba02ac0be800f0006415c00f803b00aa0aac075800b0076005c02e80ab02fa003c00e8003007e007c02a803d00e2006c0cd804180ea27fa00bc17d001e007401f800b00de05f4007801d0006007c02a801708f6049200bc00b007a565c0be800f003a000c01f801f0076015400b8053265610bc3b9804100e2022420b404183364f9c1de95c0803b002c03c400382fa007c0058003014e00740524003803e021401f817d001600f400180a7008200740cd8056808305f401d801f00ee13140eb403f8032007c00580a502fa007c02a80190016000c0e38b74805f00247aa8040802f005c01789ff03c2079c134920c805f005c03189ff03c6448c132911e800f00ec00340178146010c8f4826923d5001e00b829d000e516c017876f00fd00be01e80072b5a00f400f8007005e00fca2d805100b30154bdc832f0359005e00f803d000e00bc01f801728b601643b7803300af015403a80572261016601e8007058a01b401c84c6807f565c0ae803f078204f2021c0a3012e05ec8f3402f8076001c01e801f004728042154017800e516c01e95ad0259001e01e8007003a005c0c3853f290e469ca14829d00fa236c01c8069040a17b429c808d0046007ca058175005e56543b7805f047a0b4a017c5f70bda00e4035801d00d200f408783af00aa00bc0138218805f00e400e805f047a342c6e58dd9193600bc6e84023802e061c29f8007003a01a40114017800e00740fc942f008602040fc82fb0a7e065a003d3e9030e14fc14e9487002e40bc0b2801f00ea001c01e805500661be437882ab05b202ac342805904fa36941848dc480b32dbc0308659166d005e01e81870a7e01f400b81fb28161dbcaca8175002600841978054802f005c001807502c9005e0c38017011601640ac853f053a07d4176870d006652ec009408b830e14fc0454017830e14fc02c80170117007c168401780fa14fc0aa801702e901660c3853f0047007c0eb401782b2055400a80230a7e00f446d948700720a740b081b7097e016402a839f2976005c01685e7065d016e04580f300b605ec909407f8126025403f826922d9024e97f92f504da45a203fc2650129018e8a5914904ca453202fc019004200b202bd1cd03ce497a025c01d00d100460258057002209a4942401180221dac8b9401180ae004402f916122ce09948b5405f80be05ec13492f680bf4bec13692f080af00a494c404b802249ea023c025009a165404987490be210a2020c02500fa02a404881df0081004694c8029226a004413c9284806b1dac0094011815e004487190ab0c4a040a008c0af202a00d4254927100be40540599381096612c446d82c5002202c40314035806a02b405792e9272a485c00f805503ca1dc402b4035807202b40579015009600d403f87b7247a04bc0234035a02a0b1401a850f0b29012e9c080af097a12ec02588db058a004428b958f00c74a9c8dd9305257a4c1c8f78063265209da025c0ad015e1104078804b2b1e011c91e91ef03c24892057c0af015b02b48ac40b39f1e00e42548510816300e4254851e815b02b446d91411e6a40549c0958f058a44ec88b80350a2e143c01c948922e2165488482770976204c0de916e815f40540bd9271008e02b446d93812b1e0b1401a85170a1e02448f681e1015d024601c84a9012102be0bd8433202a435495a922d2606089ca4482770caa46dc4099301264e3d8a056c0470a7e563c178404780aa011c06840a9804a0134a1484a90122015402385388147085c88940a1803a512204ec019014902660bb8658812f09b41329112812b4be40bd9162812700d4026850f012300242ca408fa4be498413a925c8117448488e8275224501162ce8545002a0112020c15b008100ae019802a808312cc25788f0805700ac0208079803e0292020c02b00ea00a401e876b270a0592015c019003a1974015803b088a01cc03c8146805700ac3b58040805700aca654037803a538c1098146800700dc00140418082000a042c22b0005011602280028107090400140818306000a03fc0bf000501de164800280e3025c001406d837e000a034c1290005019e235800280cb05e4001405fad16000a02ed4a7000501469ec8002809f507c001404d8b9a000a025c5490005011e2af8002807b1574001403b8aa6000a01cc5af000500d62cb800280671e9c001402d8bb6000a014c5d90005009e2ea8002804b174c00140218b32000a00fc569000500260018565001100662748002802f588c0014013a83a000a006c4390005002e2b28003801a00b40138025004200641c18013002e13ac001805100ca))) (q (ReplayFast.packedGroup 4 0x260048007001e005c00f8055001600ec01e80130056008401f80288057015400c82ab035606a403980e5008a12cca6e8d05029a026463b40298026001c0078017003e01540b9802900433fec0f28f12802700843ab80128043008401a8007001e002c01d801711b6007c02a802b005a012c0058007001a007c02a800f0302079403a9130805b0db4016402b801600ec00b88db000e0db40108009001e007c02a803d005600b60758e8f034e359a015c0e10bf200e41078237135e52241cc94da804300cc02740078016005c00f802f272a001a007c017003e0154005803b007a00aca7188c700060024016820d20d60472001c00b0076005c46d875b06da231ca71801f00aa000c01e8021004a41ac01b8435001e27fa016c02b0ed600e4016803f802e002c01d94e3003e01540b984a900020102015c017003e0154006800b0056016c0b98fcd00530024012804d005200ec01e84a90122020c0ab870b03b100ae005801f013a002c00b803b01c218dc03994cf06de00fc46d800b008e002c01580432441011e9118275244d00ae00587630056010c90c921f240e487490d86110dfa090c04d8694808709d48fe403f801a47e200bc00d0016005c01f802901b1010632d8082807f007c005809c802f003400581970ed607ca007c20104fa) (q (ReplayFast.packedGroup 3 0x2c01d803d000a4a2c949827502f649d41af9138800b0004001876f0ee2002c945929304ca4a02000c0030ebe00142588065003e002c01784b329ba0154000803d0076001c00c8373055617bc0088109273a03fc0438030800f009400c80a101c216742fc801506c2140c04840058032000c3b8800b000a0074ac7811a800b001c001875f000a00643b7803b00360aaa003c01900061dc4005803b003e00f400e811b0046006401e800b00061dc400e811b2b5a01443b7801f0706067402a4003801a002c00f8055002e001c0078009004a009c001801300e651ac04781e323924a4c13a928a802706040f282252261) (ReplayFast.packedGroup 0 0x4001876f0ee2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36687 : (runProg 6 (evenMask 217) (s36687,get4 s36687 0) p36687).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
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
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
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
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h20 h22 h46 h56 h62 h64 h80 h84 h86 h102 h103 h108 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u22 Z1509 22) 29) 62)
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s36687 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3455,(R (R Z6310 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R u108 Z611 108),Z4250,(R (R Z7304 u16 16) u80 80),(R u108 Z611 108)⟩,⟨(R Z1655 u80 80),(R (R Z4940 u20 20) u84 84),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2516 113),(R Z5538 u56 56),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z141,Z3668,Z6478,Z141⟩,⟨(R u29 (R u22 Z1044 22) 29),Z4471,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u29 (R u22 Z1044 22) 29)⟩,⟨(R u108 Z1861 108),Z5067,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2720 113),(R (R Z5676 u56 56) u102 102),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3874,Z6723,(R u103 Z342 103)⟩,⟨Z1278,Z4676,Z7808,Z1278⟩,⟨(R u109 Z2122 109),(R (R Z5198 u20 20) u84 84),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2907 49),Z5914,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z491,Z4103,(R (R Z6933 u16 16) u80 80),Z491⟩,⟨Z1442,(R Z4817 u102 102),Z1442,Z1442⟩,⟨(R u109 Z2317 109),(R (R (R Z5336 u20 20) u56 56) u84 84),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R (R Z6110 u16 16) u80 80),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3505,(R (R Z6342 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z719 u80 80),(R (R Z4290 u20 20) u84 84),Z7375,(R Z719 u80 80)⟩,⟨Z1734,Z4974,Z1734,Z1734⟩,⟨(R u113 Z2549 113),Z5572,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3722,Z6537,(R Z190 u84 84)⟩,⟨(R (R u22 Z1120 22) u30 30),(R Z4519 u102 102),(R (R (R Z7487 u16 16) u64 64) u80 80),(R (R u22 Z1120 22) u30 30)⟩,⟨(R Z1946 u46 46),Z5103,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2787,(R Z5713 u56 56),Z2787,Z2787⟩⟩,⟨⟨Z372,Z3983,Z6771,Z372⟩,⟨Z1323,Z4738,Z1323,Z1323⟩,⟨Z2182,(R Z5238 u102 102),Z2182,Z2182⟩,⟨(R u124 Z2976 124),Z5984,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z512,Z4143,(R Z7030 u64 64),Z512⟩,⟨(R u93 Z1485 93),Z4849,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2383 45),(R (R (R Z5359 u20 20) u56 56) u84 84),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3298,(R Z6165 u64 64),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3578,Z6388,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4380,(R (R Z7418 u16 16) u80 80),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 Z1808 103),(R Z5003 u102 102),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2586 49),Z5603,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u22 Z259 22),Z3769,Z6578,(R u22 Z259 22)⟩,⟨Z1180,(R Z4555 u102 102),Z7652,Z1180⟩,⟨(R u103 Z2021 103),Z5131,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2830 103),(R Z5749 u56 56),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z401 u80 80),Z4031,Z6813,(R Z401 u80 80)⟩,⟨Z1360,Z4758,Z1360,Z1360⟩,⟨(R u108 Z2225 108),Z5262,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u124 Z3032 124),(R Z6028 u64 64),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z546,Z4188,(R Z7187 u64 64),Z546⟩,⟨(R u93 Z1532 93),Z4888,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2435,(R (R (R Z5385 u20 20) u84 84) u102 102),Z2435,Z2435⟩,⟨Z3327,Z6216,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3620,Z6434,(R u1 Z99 1)⟩,⟨Z936,Z4428,(R (R Z7438 u16 16) u80 80),Z936⟩,⟨Z1845,(R Z5038 u56 56),Z1845,Z1845⟩,⟨Z2628,Z5642,Z2628,Z2628⟩⟩,⟨⟨Z303,Z3830,(R Z6628 u64 64),Z303⟩,⟨(R u22 Z1215 22),(R (R Z4605 u56 56) u102 102),(R Z7740 u64 64),(R u22 Z1215 22)⟩,⟨(R u103 Z2061 103),(R Z5159 u102 102),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2879,(R Z5802 u102 102),Z2879,Z2879⟩⟩,⟨⟨Z460,Z4074,Z6851,Z460⟩,⟨Z1395,Z4783,Z1395,Z1395⟩,⟨(R u124 (R u108 Z2282 108) 124),(R Z5294 u56 56),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R u124 Z3089 124),Z6064,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z567,Z4212,Z7248,Z567⟩,⟨(R u93 Z1590 93),(R Z4917 u56 56),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2497 49),Z5515,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3394,Z6272,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3462,(R (R Z6316 u16 16) u80 80),(R u1 Z10 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z4262 u20 20) u84 84),Z7335,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1659,(R (R Z4945 u20 20) u84 84),Z1659,Z1659⟩,⟨(R u113 Z2521 113),Z5545,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z162 u20 20),Z3675,Z6496,(R Z162 u20 20)⟩,⟨(R u93 Z1083 93),Z4487,(R (R Z7466 u16 16) u80 80),(R u93 Z1083 93)⟩,⟨Z1867,(R (R Z5074 u20 20) u84 84),Z1867,Z1867⟩,⟨(R u62 (R u22 Z2743 22) 62),(R Z5689 u56 56),(R u62 (R u22 Z2743 22) 62),(R u62 (R u22 Z2743 22) 62)⟩⟩,⟨⟨(R u103 Z346 103),Z3878,Z6743,(R u103 Z346 103)⟩,⟨(R u93 Z1292 93),Z4692,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R Z5203 u20 20) u84 84),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u113 Z2927 113),Z5956,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z497,Z4117,(R (R Z6938 u16 16) u80 80),Z497⟩,⟨(R u124 Z1449 124),Z4825,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2321 109),(R (R Z5342 u20 20) u84 84),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6120,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3531,(R (R (R Z6348 u16 16) u64 64) u80 80),(R u65 Z31 65)⟩,⟨Z724,(R (R Z4294 u20 20) u84 84),(R (R Z7399 u16 16) u80 80),Z724⟩,⟨(R Z1759 u102 102),Z4981,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2553 113),Z5580,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z194,Z3738,Z6548,Z194⟩,⟨Z1152,Z4528,Z7573,Z1152⟩,⟨(R u103 Z2004 103),Z5109,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z5720 u102 102),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R Z379 u16 16),Z3994,(R (R Z6781 u16 16) u80 80),(R Z379 u16 16)⟩,⟨Z1341,(R Z4742 u102 102),Z1341,Z1341⟩,⟨Z2205,(R Z5243 u56 56),Z2205,Z2205⟩,⟨Z2999,Z5994,Z2999,Z2999⟩⟩,⟨⟨Z519,Z4152,(R (R Z7071 u16 16) u80 80),Z519⟩,⟨(R u93 Z1489 93),(R Z4855 u56 56),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2395 45),(R (R Z5367 u20 20) u84 84),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u124 Z3308 124),(R (R Z6176 u16 16) u80 80),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3589,(R Z6398 u64 64),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4385 u102 102),(R (R Z7423 u16 16) u80 80),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1819,(R Z5008 u56 56),Z1819,Z1819⟩,⟨(R u49 Z2590 49),Z5611,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u22 Z264 22),Z3793,Z6590,(R u22 Z264 22)⟩,⟨Z1190,(R Z4575 u56 56),Z7665,Z1190⟩,⟨(R u103 Z2025 103),Z5138,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2867,(R Z5760 u102 102),Z2867,Z2867⟩⟩,⟨⟨(R Z405 u80 80),Z4046,Z6830,(R Z405 u80 80)⟩,⟨Z1368,(R Z4764 u56 56),Z1368,Z1368⟩,⟨(R u108 Z2269 108),(R Z5268 u102 102),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3043,Z6038,Z3043,Z3043⟩⟩,⟨⟨Z554,(R (R Z4192 u20 20) u84 84),(R (R Z7192 u16 16) u80 80),Z554⟩,⟨(R u29 Z1556 29),(R Z4900 u56 56),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z5398 u20 20) u84 84),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3339,(R Z6232 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3637,(R Z6445 u64 64),(R u1 Z103 1)⟩,⟨(R Z958 u20 20),(R Z4435 u102 102),(R (R (R Z7443 u16 16) u64 64) u80 80),(R Z958 u20 20)⟩,⟨(R u108 Z1849 108),Z5046,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z5654 u102 102),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z317,Z3848,Z6664,Z317⟩,⟨Z1247,(R Z4618 u102 102),Z7754,Z1247⟩,⟨(R u103 Z2065 103),Z5172,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2883,(R Z5810 u102 102),Z2883,Z2883⟩⟩,⟨⟨Z470,Z4078,(R Z6862 u64 64),Z470⟩,⟨Z1408,(R (R Z4788 u20 20) u84 84),Z1408,Z1408⟩,⟨(R u124 (R u108 Z2287 108) 124),Z5302,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z6072,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z4218 u102 102),Z7259,(R (R Z587 u16 16) u44 44)⟩,⟨(R u93 Z1594 93),Z4924,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2502 49),Z5521,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3413,(R Z6292 u64 64),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3467,(R (R Z6328 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4272 u20 20) u84 84),(R Z7352 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4951 u20 20) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2525 49),(R Z5553 u102 102),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z167 u20 20),Z3703,Z6504,(R Z167 u20 20)⟩,⟨(R u22 Z1105 22),(R Z4498 u56 56),(R (R Z7477 u16 16) u80 80),(R u22 Z1105 22)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5078 u20 20) u84 84),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u22 Z2753 22),Z5697,(R u22 Z2753 22),(R u22 Z2753 22)⟩⟩,⟨⟨Z356,Z3882,Z6755,Z356⟩,⟨Z1309,(R Z4696 u56 56),Z1309,Z1309⟩,⟨Z2170,Z5225,Z2170,Z2170⟩,⟨Z2946,Z5968,Z2946,Z2946⟩⟩,⟨⟨Z502,Z4123,(R (R Z6944 u16 16) u80 80),Z502⟩,⟨(R u124 Z1458 124),Z4833,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2325 109),(R (R Z5347 u20 20) u84 84),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3258,Z6132,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3553,Z6360,(R u1 Z36 1)⟩,⟨(R Z748 u16 16),(R (R (R Z4298 u20 20) u56 56) u84 84),(R (R Z7406 u16 16) u80 80),(R Z748 u16 16)⟩,⟨(R Z1763 u102 102),Z4990,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2557 113),(R Z5589 u102 102),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3759,Z6558,(R u65 Z226 65)⟩,⟨Z1161,Z4534,Z7597,Z1161⟩,⟨(R u103 Z2009 103),Z5115,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2818,Z5733,Z2818,Z2818⟩⟩,⟨⟨Z385,Z4003,(R (R Z6785 u16 16) u80 80),Z385⟩,⟨Z1350,(R Z4747 u56 56),Z1350,Z1350⟩,⟨(R Z2211 u44 44),(R Z5249 u102 102),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3017,Z6006,Z3017,Z3017⟩⟩,⟨⟨Z531,Z4161,(R (R (R Z7081 u16 16) u64 64) u80 80),Z531⟩,⟨(R u93 Z1493 93),(R Z4864 u56 56),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2411 109),(R (R (R Z5373 u20 20) u84 84) u102 102),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3317,Z6192,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3596,Z6412,(R u65 Z69 65)⟩,⟨Z883,Z4401,(R (R Z7428 u16 16) u80 80),Z883⟩,⟨Z1825,(R Z5017 u56 56),Z1825,Z1825⟩,⟨(R u113 Z2604 113),(R Z5619 u102 102),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3800,Z6606,(R Z294 u86 86)⟩,⟨Z1197,(R Z4593 u102 102),Z7689,Z1197⟩,⟨(R u103 Z2029 103),Z5143,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2871,(R Z5775 u56 56),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z421 1),Z4056,(R Z6838 u64 64),(R u1 Z421 1)⟩,⟨Z1375,Z4771,Z1375,Z1375⟩,⟨(R u108 Z2273 108),Z5276,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u124 Z3080 124),Z6046,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z558,Z4202,(R (R Z7197 u16 16) u80 80),Z558⟩,⟨(R u29 Z1566 29),Z4908,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2469,(R (R (R Z5404 u20 20) u56 56) u84 84),Z2469,Z2469⟩,⟨Z3355,Z6238,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3644,Z6456,(R u65 Z117 65)⟩,⟨Z979,Z4451,(R (R Z7448 u16 16) u80 80),Z979⟩,⟨(R u108 Z1853 108),(R (R Z5057 u20 20) u84 84),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2660,(R Z5659 u56 56),Z2660,Z2660⟩⟩,⟨⟨(R u103 Z330 103),Z3854,Z6680,(R u103 Z330 103)⟩,⟨(R Z1251 u86 86),Z4653,Z7771,(R Z1251 u86 86)⟩,⟨(R Z2082 u102 102),Z5178,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z2887,Z5842,Z2887,Z2887⟩⟩,⟨⟨Z476,(R Z4085 u102 102),Z6875,Z476⟩,⟨Z1412,(R (R Z4793 u20 20) u84 84),Z1412,Z1412⟩,⟨(R u45 Z2303 45),(R (R Z5327 u20 20) u84 84),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z6086,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨Z593,Z4228,(R Z7291 u64 64),Z593⟩,⟨(R (R Z1628 u30 30) u64 64),(R Z4928 u102 102),(R (R Z1628 u30 30) u64 64),(R (R Z1628 u30 30) u64 64)⟩,⟨(R u113 Z2508 113),Z5526,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3427,(R (R Z6298 u16 16) u80 80),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,(R (R Z6334 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z4277 u20 20) u84 84) u102 102),Z7371,(R (R (R Z694 u16 16) u30 30) u46 46)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4969,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2529 49),Z5566,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z180,Z3715,Z6524,Z180⟩,⟨(R u22 Z1114 22),Z4512,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u22 Z1114 22)⟩,⟨Z1937,(R (R Z5083 u20 20) u84 84),Z1937,Z1937⟩,⟨(R (R Z2783 u86 86) u102 102),(R Z5708 u102 102),(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩⟩,⟨⟨Z363,Z3927,(R Z6763 u64 64),Z363⟩,⟨Z1316,Z4733,Z1316,Z1316⟩,⟨(R u108 Z2177 108),Z5230,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u62 Z2963 62),Z5976,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z507,Z4134,Z7010,Z507⟩,⟨(R u29 Z1475 29),Z4842,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2359 109),(R (R (R Z5354 u20 20) u84 84) u102 102),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3263,Z6148,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3566,Z6378,(R u1 Z40 1)⟩,⟨(R Z773 u80 80),(R (R Z4311 u20 20) u84 84),(R (R Z7411 u16 16) u80 80),(R Z773 u80 80)⟩,⟨Z1789,Z4997,Z1789,Z1789⟩,⟨(R u49 Z2576 49),Z5597,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z244,Z3763,(R Z6568 u64 64),Z244⟩,⟨Z1172,(R Z4540 u56 56),Z7610,Z1172⟩,⟨(R u103 Z2013 103),(R Z5123 u56 56),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2822,(R Z5739 u56 56),Z2822,Z2822⟩⟩,⟨⟨Z392,(R Z4015 u102 102),(R (R (R Z6792 u16 16) u64 64) u80 80),Z392⟩,⟨Z1356,Z4754,Z1356,Z1356⟩,⟨(R u108 Z2219 108),Z5257,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u124 Z3028 124),Z6016,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z542,Z4171,(R Z7151 u64 64),Z542⟩,⟨(R u93 Z1497 93),(R (R Z4872 u56 56) u102 102),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2421 109),(R (R (R Z5378 u20 20) u56 56) u84 84),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3321,Z6202,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3616,Z6420,(R u1 Z89 1)⟩,⟨(R (R Z930 u84 84) u86 86),Z4420,(R (R Z7432 u16 16) u80 80),(R (R Z930 u84 84) u86 86)⟩,⟨Z1834,(R Z5024 u102 102),Z1834,Z1834⟩,⟨(R u113 Z2615 113),Z5633,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3822,Z6620,(R (R Z298 u86 86) u102 102)⟩,⟨Z1201,(R Z4599 u102 102),Z7706,Z1201⟩,⟨Z2045,Z5150,Z2045,Z2045⟩,⟨Z2875,(R Z5796 u102 102),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z446 65),Z4066,Z6843,(R u65 Z446 65)⟩,⟨Z1383,(R Z4775 u102 102),Z1383,Z1383⟩,⟨(R u124 (R u108 Z2278 108) 124),(R (R Z5281 u56 56) u102 102),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨(R u124 Z3085 124),Z6054,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z562,Z4207,Z7219,Z562⟩,⟨(R u93 Z1580 93),(R Z4912 u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u108 Z2478 108),(R (R (R Z5414 u20 20) u56 56) u84 84),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3385,Z6256,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3651,Z6464,(R u65 Z127 65)⟩,⟨(R Z985 u84 84),Z4466,(R (R Z7455 u16 16) u80 80),(R Z985 u84 84)⟩,⟨Z1857,Z5062,Z1857,Z1857⟩,⟨(R Z2677 u84 84),(R Z5668 u56 56),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u103 Z335 103),Z3861,(R Z6700 u64 64),(R u103 Z335 103)⟩,⟨(R u29 Z1260 29),Z4671,(R Z7786 u64 64),(R u29 Z1260 29)⟩,⟨Z2107,Z5186,Z2107,Z2107⟩,⟨Z2891,(R Z5853 u56 56),Z2891,Z2891⟩⟩,⟨⟨Z483,Z4095,(R Z6900 u64 64),Z483⟩,⟨Z1419,Z4813,Z1419,Z1419⟩,⟨(R u109 Z2313 109),(R (R (R Z5331 u20 20) u84 84) u102 102),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6094,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u108 Z600 108),Z4235,(R (R Z7297 u16 16) u80 80),(R u108 Z600 108)⟩,⟨Z1637,(R Z4933 u56 56),Z1637,Z1637⟩,⟨(R u113 Z2512 113),(R Z5533 u102 102),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3436,(R (R Z6304 u16 16) u80 80),Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3456,(R (R Z6312 u16 16) u80 80),(R u1 Z5 1)⟩,⟨(R Z612 u80 80),Z4251,(R (R Z7305 u16 16) u80 80),(R Z612 u80 80)⟩,⟨(R Z1656 u80 80),(R (R Z4941 u20 20) u84 84),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2517 113),Z5541,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z146,Z3671,(R Z6489 u64 64),Z146⟩,⟨(R u29 (R u22 Z1050 22) 29),Z4472,(R (R Z7462 u16 16) u80 80),(R u29 (R u22 Z1050 22) 29)⟩,⟨(R u108 Z1862 108),Z5068,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2731,(R Z5679 u102 102),Z2731,Z2731⟩⟩,⟨⟨Z343,Z3875,Z6726,Z343⟩,⟨(R u93 Z1281 93),(R Z4679 u56 56),Z7809,(R u93 Z1281 93)⟩,⟨Z2133,(R (R (R Z5199 u20 20) u84 84) u102 102),Z2133,Z2133⟩,⟨(R u49 Z2908 49),Z5930,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z492,Z4104,(R (R Z6934 u16 16) u80 80),Z492⟩,⟨(R u124 Z1443 124),Z4819,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2318 109),(R (R Z5339 u20 20) u84 84),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3211,(R (R Z6112 u16 16) u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3506,(R (R Z6344 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z720 u80 80),(R (R Z4291 u20 20) u84 84),(R Z7376 u64 64),(R Z720 u80 80)⟩,⟨Z1735,(R Z4975 u56 56),Z1735,Z1735⟩,⟨(R u113 Z2550 113),(R Z5573 u56 56),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3733,Z6538,(R Z191 u84 84)⟩,⟨(R (R u22 Z1121 22) u30 30),(R Z4520 u102 102),(R (R (R Z7488 u16 16) u64 64) u80 80),(R (R u22 Z1121 22) u30 30)⟩,⟨(R Z1948 u46 46),Z5104,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2802,Z5716,Z2802,Z2802⟩⟩,⟨⟨(R Z374 u16 16),Z3984,Z6773,(R Z374 u16 16)⟩,⟨Z1327,Z4739,Z1327,Z1327⟩,⟨Z2187,Z5240,Z2187,Z2187⟩,⟨(R u124 Z2987 124),Z5988,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z513,Z4146,(R (R Z7053 u16 16) u80 80),Z513⟩,⟨(R u93 Z1486 93),(R Z4850 u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2385 45),(R (R Z5363 u20 20) u84 84),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3299,(R Z6168 u64 64),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3581,Z6390,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4381,(R (R Z7419 u16 16) u80 80),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u103 Z1809 103),Z5005,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2587 49),(R Z5604 u56 56),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u22 Z261 22),Z3771,Z6580,(R u22 Z261 22)⟩,⟨Z1181,(R Z4556 u102 102),Z7661,Z1181⟩,⟨(R u103 Z2022 103),Z5132,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2832 103),(R Z5754 u102 102),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z402,Z4032,Z6824,Z402⟩,⟨Z1362,(R Z4759 u102 102),Z1362,Z1362⟩,⟨Z2230,Z5263,Z2230,Z2230⟩,⟨(R u124 Z3034 124),Z6030,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z548,(R (R Z4189 u20 20) u84 84),(R (R Z7188 u16 16) u80 80),Z548⟩,⟨Z1553,(R Z4890 u56 56),Z1553,Z1553⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R (R Z5386 u20 20) u56 56) u84 84) u102 102),(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨Z3331,Z6218,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3632,Z6438,(R u1 Z100 1)⟩,⟨Z953,Z4431,(R (R Z7439 u16 16) u80 80),Z953⟩,⟨(R u108 Z1846 108),Z5041,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z5643 u56 56),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z306,Z3841,Z6656,Z306⟩,⟨Z1235,(R (R Z4606 u56 56) u102 102),Z7742,Z1235⟩,⟨(R u103 Z2062 103),(R Z5160 u102 102),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2880,(R (R Z5803 u56 56) u102 102),Z2880,Z2880⟩⟩,⟨⟨Z463,Z4075,(R Z6855 u64 64),Z463⟩,⟨Z1396,(R (R Z4785 u20 20) u84 84),Z1396,Z1396⟩,⟨(R u124 (R u108 Z2284 108) 124),Z5297,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨(R u124 (R u108 Z3090 108) 124),Z6066,(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨Z568,Z4215,Z7249,Z568⟩,⟨(R u93 Z1591 93),Z4920,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2498 49),Z5516,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3395,Z6276,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3463,(R (R Z6318 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R u45 (R u29 Z637 29) 45),(R (R Z4266 u20 20) u84 84),(R Z7342 u64 64),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4946 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2522,(R Z5547 u56 56),Z2522,Z2522⟩⟩,⟨⟨(R Z164 u20 20),Z3677,Z6498,(R Z164 u20 20)⟩,⟨(R Z1091 u86 86),Z4491,(R (R (R Z7467 u16 16) u64 64) u80 80),(R Z1091 u86 86)⟩,⟨Z1871,(R (R Z5075 u20 20) u84 84),Z1871,Z1871⟩,⟨(R u22 Z2744 22),Z5692,(R u22 Z2744 22),(R u22 Z2744 22)⟩⟩,⟨⟨Z347,Z3879,(R Z6747 u64 64),Z347⟩,⟨(R u93 Z1293 93),(R Z4693 u56 56),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2158 u44 44) u46 46),(R (R (R Z5204 u20 20) u56 56) u84 84),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R u113 Z2933 113),Z5958,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z498,Z4118,(R (R Z6940 u16 16) u80 80),Z498⟩,⟨Z1451,Z4826,Z1451,Z1451⟩,⟨(R u109 Z2322 109),(R (R (R Z5343 u20 20) u84 84) u102 102),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6122,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3533,Z6350,(R u65 Z32 65)⟩,⟨(R Z745 u16 16),(R (R Z4295 u20 20) u84 84),(R (R Z7401 u16 16) u80 80),(R Z745 u16 16)⟩,⟨(R Z1760 u102 102),(R Z4982 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2554 113),(R Z5583 u56 56),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3741,Z6552,(R u1 Z195 1)⟩,⟨Z1154,Z4529,(R Z7577 u64 64),Z1154⟩,⟨(R u103 Z2006 103),Z5110,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2815,(R (R Z5721 u56 56) u102 102),Z2815,Z2815⟩⟩,⟨⟨Z380,Z3996,(R (R Z6782 u16 16) u80 80),Z380⟩,⟨Z1344,Z4744,Z1344,Z1344⟩,⟨Z2206,Z5246,Z2206,Z2206⟩,⟨Z3011,Z5996,Z3011,Z3011⟩⟩,⟨⟨Z522,(R Z4153 u102 102),(R (R Z7073 u16 16) u80 80),Z522⟩,⟨(R u93 Z1490 93),Z4858,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2398 45),(R (R Z5368 u20 20) u84 84),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u124 Z3309 124),Z6178,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3591,Z6402,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4387 u102 102),(R (R Z7424 u16 16) u80 80),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1821,Z5011,Z1821,Z1821⟩,⟨(R u49 Z2591 49),Z5612,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u22 Z267 22),Z3794,Z6592,(R u22 Z267 22)⟩,⟨Z1193,(R Z4576 u56 56),(R Z7666 u64 64),Z1193⟩,⟨(R u103 Z2026 103),(R Z5139 u102 102),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2868,Z5768,Z2868,Z2868⟩⟩,⟨⟨(R u1 Z408 1),Z4047,Z6831,(R u1 Z408 1)⟩,⟨Z1369,Z4767,Z1369,Z1369⟩,⟨(R u108 Z2270 108),Z5270,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3044,Z6040,Z3044,Z3044⟩⟩,⟨⟨Z555,Z4197,(R (R Z7193 u16 16) u80 80),Z555⟩,⟨(R u29 Z1557 29),Z4904,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R Z5399 u20 20) u56 56) u84 84),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3351,(R (R Z6233 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3639,(R Z6446 u64 64),(R u1 Z104 1)⟩,⟨(R Z959 u20 20),Z4442,(R (R Z7444 u16 16) u80 80),(R Z959 u20 20)⟩,⟨Z1850,(R Z5047 u56 56),Z1850,Z1850⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z5656,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z321,Z3850,Z6668,Z321⟩,⟨(R (R Z1248 u84 84) u86 86),(R Z4619 u102 102),(R Z7762 u64 64),(R (R Z1248 u84 84) u86 86)⟩,⟨(R u103 Z2066 103),Z5173,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2884,(R (R Z5813 u56 56) u102 102),Z2884,Z2884⟩⟩,⟨⟨Z471,Z4079,Z6869,Z471⟩,⟨Z1409,(R (R Z4789 u20 20) u84 84),Z1409,Z1409⟩,⟨(R u124 (R u108 Z2288 108) 124),(R Z5303 u56 56),(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨(R u124 (R u108 Z3095 108) 124),Z6078,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4219 u102 102),Z7266,(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1595 93),Z4925,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2505 49),Z5522,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3417,(R (R Z6293 u16 16) u80 80),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3488,(R (R Z6329 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4274 u20 20) u84 84),Z7354,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4966,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2526 49),(R Z5554 u102 102),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z172,Z3707,Z6512,Z172⟩,⟨(R u22 Z1107 22),(R Z4500 u56 56),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u22 Z1107 22)⟩,⟨Z1925,(R (R (R Z5079 u20 20) u84 84) u102 102),Z1925,Z1925⟩,⟨(R u62 (R u22 Z2754 22) 62),(R Z5698 u56 56),(R u62 (R u22 Z2754 22) 62),(R u62 (R u22 Z2754 22) 62)⟩⟩,⟨⟨Z357,Z3883,Z6756,Z357⟩,⟨Z1310,Z4707,Z1310,Z1310⟩,⟨Z2171,(R Z5226 u102 102),Z2171,Z2171⟩,⟨(R u62 Z2952 62),(R (R Z5970 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z503,(R (R Z4126 u20 20) u84 84),(R (R (R Z6945 u16 16) u64 64) u80 80),Z503⟩,⟨(R Z1460 u84 84),Z4837,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2326 109),(R (R (R Z5348 u20 20) u56 56) u84 84),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3259,Z6134,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3555,Z6362,(R u1 Z37 1)⟩,⟨Z750,(R (R (R Z4300 u20 20) u56 56) u84 84),(R (R Z7408 u16 16) u80 80),Z750⟩,⟨Z1765,Z4991,Z1765,Z1765⟩,⟨(R u113 Z2558 113),Z5592,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3760,Z6560,(R u65 Z227 65)⟩,⟨Z1167,Z4535,Z7606,Z1167⟩,⟨(R u103 Z2010 103),Z5117,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u103 Z2819 103),(R Z5734 u56 56),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z386,Z4011,(R (R Z6787 u16 16) u80 80),Z386⟩,⟨Z1353,Z4750,Z1353,Z1353⟩,⟨(R Z2212 u44 44),Z5252,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3018,Z6008,Z3018,Z3018⟩⟩,⟨⟨Z536,Z4163,Z7099,Z536⟩,⟨(R u93 Z1494 93),Z4867,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2412 109),(R (R Z5375 u20 20) u84 84),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3318,Z6194,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,Z6414,(R u65 Z70 65)⟩,⟨(R u22 Z901 22),Z4403,(R (R Z7429 u16 16) u80 80),(R u22 Z901 22)⟩,⟨Z1828,Z5020,Z1828,Z1828⟩,⟨(R u113 Z2605 113),(R Z5620 u102 102),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3818,Z6608,(R Z295 u102 102)⟩,⟨Z1198,(R Z4594 u102 102),Z7691,Z1198⟩,⟨Z2030,(R Z5144 u56 56),Z2030,Z2030⟩,⟨Z2872,(R Z5779 u56 56),Z2872,Z2872⟩⟩,⟨⟨Z429,(R (R Z4058 u20 20) u84 84),Z6839,Z429⟩,⟨Z1376,Z4772,Z1376,Z1376⟩,⟨(R u124 (R u108 Z2274 108) 124),(R Z5278 u102 102),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z6048,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨Z559,Z4203,(R (R Z7199 u16 16) u80 80),Z559⟩,⟨(R u29 Z1567 29),Z4909,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u108 Z2472 108),(R (R Z5407 u20 20) u84 84),(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3357,Z6242,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3645,Z6458,(R u65 Z118 65)⟩,⟨Z980,Z4452,(R (R Z7451 u16 16) u80 80),Z980⟩,⟨Z1854,Z5059,Z1854,Z1854⟩,⟨(R u124 Z2662 124),Z5662,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z331,Z3855,(R Z6688 u64 64),Z331⟩,⟨(R (R Z1253 u84 84) u86 86),Z4655,Z7774,(R (R Z1253 u84 84) u86 86)⟩,⟨(R u45 Z2084 45),(R Z5179 u56 56),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2888,(R Z5843 u56 56),Z2888,Z2888⟩⟩,⟨⟨Z477,(R Z4086 u102 102),(R Z6877 u64 64),Z477⟩,⟨Z1413,(R (R Z4794 u20 20) u84 84),Z1413,Z1413⟩,⟨(R u45 Z2305 45),(R (R Z5328 u20 20) u84 84),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z3100 124),Z6088,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z594,Z4229,(R (R Z7293 u16 16) u80 80),Z594⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),Z4930,(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2509 113),Z5527,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3430,(R (R Z6300 u16 16) u80 80),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,(R (R Z6336 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z4278 u20 20) u84 84) u102 102),Z7372,(R (R (R Z695 u16 16) u30 30) u46 46)⟩,⟨Z1712,(R Z4970 u102 102),Z1712,Z1712⟩,⟨(R u49 Z2530 49),Z5567,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z185,Z3716,Z6533,Z185⟩,⟨(R (R u22 Z1116 22) u30 30),Z4514,(R (R Z7484 u16 16) u80 80),(R (R u22 Z1116 22) u30 30)⟩,⟨Z1940,(R (R (R Z5084 u20 20) u56 56) u84 84),Z1940,Z1940⟩,⟨(R (R (R Z2784 u86 86) u102 102) u126 126),Z5710,(R (R (R Z2784 u86 86) u102 102) u126 126),(R (R (R Z2784 u86 86) u102 102) u126 126)⟩⟩,⟨⟨Z365,(R Z3939 u102 102),(R (R Z6764 u16 16) u80 80),Z365⟩,⟨Z1317,Z4734,Z1317,Z1317⟩,⟨(R u108 Z2178 108),(R Z5231 u56 56),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u62 Z2964 62),Z5978,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z508,Z4137,Z7011,Z508⟩,⟨(R u29 Z1477 29),Z4844,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2362 109),(R (R Z5356 u20 20) u84 84),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u124 Z3295 124),Z6152,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3570,Z6380,(R u1 Z42 1)⟩,⟨(R Z774 u80 80),(R (R Z4312 u20 20) u84 84),(R (R Z7413 u16 16) u80 80),(R Z774 u80 80)⟩,⟨(R u103 Z1796 103),(R Z4998 u56 56),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2577 49),Z5598,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z247,Z3764,Z6569,Z247⟩,⟨Z1175,Z4551,(R Z7611 u64 64),Z1175⟩,⟨(R u103 Z2015 103),Z5126,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2823 103),Z5742,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z395,(R Z4016 u102 102),Z6801,Z395⟩,⟨Z1357,Z4755,Z1357,Z1357⟩,⟨(R u108 Z2220 108),Z5258,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u124 Z3029 124),Z6020,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z543,(R Z4175 u56 56),Z7158,Z543⟩,⟨(R u93 Z1499 93),(R Z4875 u102 102),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z5381 u20 20) u84 84),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3323,Z6204,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3617,Z6426,(R u1 Z90 1)⟩,⟨(R (R Z931 u84 84) u86 86),Z4422,(R (R (R Z7433 u16 16) u64 64) u80 80),(R (R Z931 u84 84) u86 86)⟩,⟨Z1837,(R (R Z5025 u56 56) u102 102),Z1837,Z1837⟩,⟨(R u113 Z2616 113),(R Z5634 u56 56),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3823,Z6622,(R (R Z299 u86 86) u102 102)⟩,⟨(R u22 Z1203 22),(R Z4602 u102 102),Z7707,(R u22 Z1203 22)⟩,⟨Z2048,(R Z5153 u56 56),Z2048,Z2048⟩,⟨Z2876,(R Z5797 u102 102),Z2876,Z2876⟩⟩,⟨⟨(R u65 Z447 65),Z4070,(R Z6847 u64 64),(R u65 Z447 65)⟩,⟨Z1386,Z4777,Z1386,Z1386⟩,⟨(R u108 Z2279 108),(R Z5284 u102 102),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z6056,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨Z563,Z4208,Z7233,Z563⟩,⟨(R u93 Z1581 93),Z4914,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2485 u80 80),Z5509,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3388,Z6258,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3652,Z6470,(R u65 Z128 65)⟩,⟨(R Z986 u84 84),Z4467,(R (R Z7456 u16 16) u80 80),(R Z986 u84 84)⟩,⟨(R u108 Z1858 108),Z5063,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u49 Z2682 49),(R Z5673 u102 102),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3866,Z6704,(R u103 Z336 103)⟩,⟨(R u29 Z1261 29),Z4672,Z7803,(R u29 Z1261 29)⟩,⟨(R u109 Z2110 109),(R Z5189 u56 56),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2892,Z5856,Z2892,Z2892⟩⟩,⟨⟨Z486,Z4099,(R (R Z6902 u16 16) u80 80),Z486⟩,⟨Z1425,Z4814,Z1425,Z1425⟩,⟨(R u109 Z2314 109),(R (R Z5333 u20 20) u84 84),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R Z6100 u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4238 u56 56),(R (R Z7299 u16 16) u80 80),(R u108 Z601 108)⟩,⟨Z1650,Z4936,Z1650,Z1650⟩,⟨(R u113 Z2513 113),Z5535,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3451,(R (R Z6306 u16 16) u80 80),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3458,(R (R Z6313 u16 16) u80 80),(R u1 Z6 1)⟩,⟨Z618,Z4252,(R (R (R Z7306 u16 16) u64 64) u80 80),Z618⟩,⟨(R Z1657 u80 80),(R (R Z4942 u20 20) u84 84),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2518 113),(R Z5542 u102 102),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z148,Z3672,(R Z6492 u64 64),Z148⟩,⟨(R u29 (R u22 Z1051 22) 29),Z4475,(R (R Z7463 u16 16) u80 80),(R u29 (R u22 Z1051 22) 29)⟩,⟨Z1863,(R Z5069 u56 56),Z1863,Z1863⟩,⟨Z2734,Z5687,Z2734,Z2734⟩⟩,⟨⟨(R u103 Z344 103),Z3876,(R Z6730 u64 64),(R u103 Z344 103)⟩,⟨(R u93 Z1286 93),(R Z4680 u56 56),Z7833,(R u93 Z1286 93)⟩,⟨Z2136,(R (R Z5201 u20 20) u84 84),Z2136,Z2136⟩,⟨(R Z2916 u61 61),Z5934,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z495,(R Z4107 u56 56),(R (R Z6935 u16 16) u80 80),Z495⟩,⟨Z1445,Z4821,Z1445,Z1445⟩,⟨(R u109 Z2319 109),(R (R Z5340 u20 20) u84 84),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3228,Z6114,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3527,(R (R (R Z6345 u16 16) u64 64) u80 80),(R u65 Z29 65)⟩,⟨(R Z721 u80 80),(R (R Z4292 u20 20) u84 84),Z7383,(R Z721 u80 80)⟩,⟨Z1736,Z4978,Z1736,Z1736⟩,⟨(R u113 Z2551 113),Z5576,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3735,Z6540,(R Z192 u84 84)⟩,⟨Z1148,Z4526,(R Z7500 u64 64),Z1148⟩,⟨(R Z1949 u46 46),(R Z5106 u102 102),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2805,(R Z5718 u102 102),Z2805,Z2805⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z3986 u20 20) u84 84),(R Z6778 u64 64),(R Z377 u16 16)⟩,⟨(R Z1330 u30 30),Z4740,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2189,Z5241,Z2189,Z2189⟩,⟨(R u124 Z2988 124),Z5990,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z515,Z4147,(R (R Z7069 u16 16) u80 80),Z515⟩,⟨(R u93 Z1487 93),Z4852,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2386 45),(R (R (R Z5364 u20 20) u84 84) u102 102),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3300,Z6170,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3582,Z6392,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4382,(R (R Z7421 u16 16) u80 80),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1815,Z5006,Z1815,Z1815⟩,⟨(R u49 Z2588 49),Z5607,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z262,Z3773,Z6584,Z262⟩,⟨Z1182,Z4563,Z7662,Z1182⟩,⟨(R u103 Z2023 103),Z5133,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2833 103),(R Z5755 u102 102),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z403 u80 80),(R Z4035 u56 56),(R Z6828 u64 64),(R Z403 u80 80)⟩,⟨Z1363,Z4761,Z1363,Z1363⟩,⟨Z2235,(R Z5264 u56 56),Z2235,Z2235⟩,⟨(R u124 Z3035 124),Z6034,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z550,(R (R Z4190 u20 20) u84 84),(R (R Z7190 u16 16) u80 80),Z550⟩,⟨(R u29 Z1554 29),(R Z4894 u56 56),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z5389 u20 20) u84 84) u102 102),(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨Z3333,Z6220,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3633,Z6440,(R u1 Z101 1)⟩,⟨Z954,Z4432,(R (R Z7440 u16 16) u80 80),Z954⟩,⟨Z1847,Z5042,Z1847,Z1847⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z5646,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z308,Z3842,Z6658,Z308⟩,⟨Z1236,(R (R Z4607 u56 56) u102 102),Z7743,Z1236⟩,⟨(R u103 Z2063 103),(R (R Z5161 u56 56) u102 102),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2881,(R Z5806 u102 102),Z2881,Z2881⟩⟩,⟨⟨Z465,Z4076,Z6857,Z465⟩,⟨Z1406,(R (R Z4786 u20 20) u84 84),Z1406,Z1406⟩,⟨(R u124 (R u108 Z2285 108) 124),Z5298,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z6068,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨Z573,Z4216,Z7251,Z573⟩,⟨(R u93 Z1592 93),(R (R Z4921 u20 20) u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2499 49),(R Z5517 u56 56),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3399,Z6278,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3464,(R (R Z6320 u16 16) u80 80),(R u1 Z15 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4268 u20 20) u84 84),Z7344,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4947 u20 20) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2523 49),Z5550,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3691,Z6500,(R Z165 u20 20)⟩,⟨(R u22 Z1099 22),Z4492,(R (R Z7474 u16 16) u80 80),(R u22 Z1099 22)⟩,⟨(R Z1894 u39 39),(R (R Z5076 u20 20) u84 84),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u62 Z2751 62),Z5693,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z353,Z3880,(R (R Z6749 u16 16) u80 80),Z353⟩,⟨Z1304,(R Z4694 u56 56),Z1304,Z1304⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z5207 u20 20) u84 84),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u113 Z2934 113),Z5960,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z499,Z4119,(R (R Z6941 u16 16) u80 80),Z499⟩,⟨(R u124 Z1452 124),Z4827,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2323 109),(R (R Z5345 u20 20) u84 84),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6126,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3536,Z6356,(R u65 Z34 65)⟩,⟨(R Z746 u16 16),(R (R Z4296 u20 20) u84 84),(R (R Z7403 u16 16) u80 80),(R Z746 u16 16)⟩,⟨(R Z1761 u102 102),Z4986,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2555 113),Z5587,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3756,Z6554,(R u1 Z207 1)⟩,⟨Z1155,Z4530,Z7580,Z1155⟩,⟨(R u103 Z2007 103),(R Z5111 u56 56),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u103 Z2816 103),(R Z5724 u102 102),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z382,Z3999,(R (R Z6783 u16 16) u80 80),Z382⟩,⟨Z1345,Z4745,Z1345,Z1345⟩,⟨Z2209,Z5247,Z2209,Z2209⟩,⟨Z3012,Z5998,Z3012,Z3012⟩⟩,⟨⟨Z524,(R Z4155 u102 102),(R (R Z7074 u16 16) u80 80),Z524⟩,⟨(R u93 Z1491 93),(R Z4859 u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2409 109),(R (R (R Z5369 u20 20) u56 56) u84 84),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3310,Z6180,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3594,Z6408,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4388 u102 102),(R (R Z7425 u16 16) u80 80),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1822,(R Z5012 u102 102),Z1822,Z1822⟩,⟨(R u113 Z2602 113),(R Z5613 u56 56),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z275,Z3797,Z6596,Z275⟩,⟨Z1195,Z4587,Z7679,Z1195⟩,⟨(R u103 Z2027 103),Z5141,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2869,Z5769,Z2869,Z2869⟩⟩,⟨⟨(R u1 Z414 1),Z4051,Z6833,(R u1 Z414 1)⟩,⟨Z1370,(R (R Z4768 u20 20) u84 84),Z1370,Z1370⟩,⟨(R u124 (R u108 Z2271 108) 124),Z5271,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3051,(R (R Z6042 u16 16) u80 80),Z3051,Z3051⟩⟩,⟨⟨Z556,Z4198,(R (R Z7194 u16 16) u80 80),Z556⟩,⟨(R u29 Z1564 29),(R (R Z4905 u20 20) u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u108 Z2466 108),(R (R Z5402 u20 20) u84 84),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3352,(R (R Z6234 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,(R Z6448 u64 64),(R u65 Z115 65)⟩,⟨(R Z960 u20 20),Z4443,(R (R Z7445 u16 16) u80 80),(R Z960 u20 20)⟩,⟨Z1851,Z5050,Z1851,Z1851⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z5657,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R Z323 u39 39),Z3852,(R Z6672 u64 64),(R Z323 u39 39)⟩,⟨(R (R Z1249 u84 84) u86 86),(R Z4620 u102 102),(R Z7767 u64 64),(R (R Z1249 u84 84) u86 86)⟩,⟨Z2075,(R Z5174 u56 56),Z2075,Z2075⟩,⟨Z2885,Z5838,Z2885,Z2885⟩⟩,⟨⟨Z472,Z4080,(R Z6873 u64 64),Z472⟩,⟨Z1410,(R (R (R Z4790 u20 20) u84 84) u102 102),Z1410,Z1410⟩,⟨(R u108 Z2290 108),Z5306,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨(R u124 Z3096 124),Z6080,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4220 u102 102),Z7267,(R (R Z590 u16 16) u44 44)⟩,⟨Z1606,Z4926,Z1606,Z1606⟩,⟨(R u113 Z2506 113),(R Z5523 u102 102),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3422,(R (R Z6294 u16 16) u80 80),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,(R (R Z6330 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z671,(R (R Z4275 u20 20) u84 84),Z7356,Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4967,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2527 49),(R (R Z5555 u56 56) u102 102),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z174,Z3708,Z6516,Z174⟩,⟨(R u22 Z1108 22),Z4510,(R (R Z7480 u16 16) u80 80),(R u22 Z1108 22)⟩,⟨Z1930,(R (R Z5081 u20 20) u84 84),Z1930,Z1930⟩,⟨(R (R Z2781 u102 102) u126 126),Z5701,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z359,Z3885,Z6758,Z359⟩,⟨Z1311,(R Z4719 u56 56),Z1311,Z1311⟩,⟨(R u108 Z2173 108),Z5228,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u62 Z2953 62),(R (R Z5972 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z504,(R (R Z4127 u20 20) u84 84),(R Z6981 u64 64),Z504⟩,⟨(R u29 Z1473 29),Z4838,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2328 109),(R (R Z5352 u20 20) u84 84),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3260,Z6138,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3559,Z6366,(R u1 Z38 1)⟩,⟨(R Z771 u80 80),(R (R Z4309 u20 20) u84 84),(R (R Z7409 u16 16) u80 80),(R Z771 u80 80)⟩,⟨(R Z1786 u39 39),(R Z4993 u102 102),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2574,Z5593,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z232 65),Z3761,Z6564,(R u65 Z232 65)⟩,⟨Z1169,Z4536,Z7607,Z1169⟩,⟨(R u103 Z2011 103),(R Z5118 u102 102),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2820,Z5737,Z2820,Z2820⟩⟩,⟨⟨Z389,Z4012,(R (R Z6788 u16 16) u80 80),Z389⟩,⟨Z1354,Z4751,Z1354,Z1354⟩,⟨(R Z2213 u44 44),Z5253,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R Z3023 u60 60),Z6012,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z539,Z4164,(R Z7117 u64 64),Z539⟩,⟨(R u93 Z1495 93),(R Z4869 u102 102),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z5376 u20 20) u84 84),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3319,Z6198,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3614,Z6416,(R u65 Z71 65)⟩,⟨(R Z907 u20 20),(R Z4406 u56 56),(R (R Z7430 u16 16) u80 80),(R Z907 u20 20)⟩,⟨Z1830,(R Z5022 u102 102),Z1830,Z1830⟩,⟨(R u113 Z2613 113),(R (R Z5621 u56 56) u102 102),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3820,Z6612,(R (R Z296 u86 86) u102 102)⟩,⟨Z1199,(R Z4595 u102 102),Z7692,Z1199⟩,⟨Z2041,Z5147,Z2041,Z2041⟩,⟨Z2873,Z5782,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4059 u20 20) u84 84),Z6840,(R u65 Z434 65)⟩,⟨Z1380,Z4773,Z1380,Z1380⟩,⟨(R u108 Z2275 108),(R Z5279 u102 102),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u124 Z3082 124),Z6050,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z560,Z4204,(R (R Z7200 u16 16) u80 80),Z560⟩,⟨(R u29 Z1568 29),Z4910,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u108 Z2473 108),(R (R (R Z5408 u20 20) u56 56) u84 84),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3359,Z6252,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3647,Z6460,(R u65 Z125 65)⟩,⟨(R Z983 u84 84),(R Z4454 u56 56),(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z983 u84 84)⟩,⟨(R u108 Z1855 108),Z5060,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u124 Z2665 124),(R Z5663 u102 102),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u103 Z333 103),Z3856,Z6690,(R u103 Z333 103)⟩,⟨Z1254,Z4656,(R Z7775 u64 64),Z1254⟩,⟨(R u45 Z2089 45),Z5182,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2889,Z5846,Z2889,Z2889⟩⟩,⟨⟨Z478,(R Z4087 u102 102),(R (R Z6886 u16 16) u80 80),Z478⟩,⟨Z1414,(R (R (R Z4795 u20 20) u56 56) u84 84),Z1414,Z1414⟩,⟨(R u45 Z2306 45),(R (R Z5329 u20 20) u84 84),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6090,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u108 Z595 108),Z4231,(R (R Z7295 u16 16) u80 80),(R u108 Z595 108)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z4931,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2510 113),(R Z5528 u56 56),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3433,(R (R Z6301 u16 16) u80 80),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3500,(R (R Z6340 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z714,(R (R (R Z4280 u20 20) u84 84) u102 102),Z7373,Z714⟩,⟨Z1723,Z4972,Z1723,Z1723⟩,⟨(R u49 Z2531 49),(R Z5568 u56 56),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3718,Z6534,(R Z188 u84 84)⟩,⟨(R (R u22 Z1117 22) u30 30),Z4516,(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R u22 Z1117 22) u30 30)⟩,⟨Z1943,(R (R Z5087 u20 20) u84 84),Z1943,Z1943⟩,⟨(R (R (R Z2785 u86 86) u102 102) u126 126),Z5711,(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R (R Z2785 u86 86) u102 102) u126 126)⟩⟩,⟨⟨Z366,Z3975,Z6769,Z366⟩,⟨Z1321,(R (R Z4735 u20 20) u84 84),Z1321,Z1321⟩,⟨Z2179,Z5234,Z2179,Z2179⟩,⟨(R u62 Z2965 62),Z5980,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z509,Z4139,(R Z7015 u64 64),Z509⟩,⟨(R (R (R u29 Z1483 29) u30 30) u61 61),(R Z4845 u56 56),(R (R (R u29 Z1483 29) u30 30) u61 61),(R (R (R u29 Z1483 29) u30 30) u61 61)⟩,⟨(R (R Z2381 u102 102) u126 126),(R (R Z5357 u20 20) u84 84),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨(R u124 Z3296 124),Z6154,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3572,Z6384,(R u1 Z43 1)⟩,⟨Z776,Z4374,(R (R Z7414 u16 16) u80 80),Z776⟩,⟨(R u103 Z1797 103),Z5001,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2578 49),(R Z5599 u102 102),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u22 Z250 22),Z3765,Z6570,(R u22 Z250 22)⟩,⟨Z1177,Z4552,Z7618,Z1177⟩,⟨(R u103 Z2016 103),Z5127,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2827 103),(R Z5743 u56 56),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z398,Z4023,(R Z6805 u64 64),Z398⟩,⟨Z1358,Z4756,Z1358,Z1358⟩,⟨(R u108 Z2223 108),(R Z5259 u102 102),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u124 Z3030 124),Z6024,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z544,(R Z4176 u56 56),(R (R Z7173 u16 16) u80 80),Z544⟩,⟨(R u93 Z1527 93),Z4884,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R (R Z5383 u20 20) u84 84) u102 102),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3325,Z6210,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3618,Z6428,(R u1 Z91 1)⟩,⟨(R (R Z932 u84 84) u86 86),Z4424,(R (R Z7434 u16 16) u80 80),(R (R Z932 u84 84) u86 86)⟩,⟨(R Z1839 u44 44),(R Z5028 u102 102),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2617 113),Z5638,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z300,Z3824,Z6624,Z300⟩,⟨(R u22 Z1204 22),(R Z4603 u102 102),Z7733,(R u22 Z1204 22)⟩,⟨(R (R Z2053 u39 39) u56 56),Z5156,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z2877,(R (R Z5798 u56 56) u102 102),Z2877,Z2877⟩⟩,⟨⟨Z455,Z4071,Z6848,Z455⟩,⟨Z1388,Z4779,Z1388,Z1388⟩,⟨(R u124 (R u108 Z2280 108) 124),Z5292,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u124 Z3087 124),Z6058,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z564,Z4210,Z7240,Z564⟩,⟨(R u93 Z1582 93),Z4915,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2490 49),Z5510,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3390,Z6262,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3656,Z6472,(R u65 Z129 65)⟩,⟨Z988,Z4468,(R (R Z7458 u16 16) u80 80),Z988⟩,⟨(R u108 Z1859 108),(R Z5064 u102 102),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u49 Z2693 49),(R Z5674 u102 102),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z340,Z3868,(R Z6708 u64 64),Z340⟩,⟨(R u29 Z1266 29),Z4673,Z7806,(R u29 Z1266 29)⟩,⟨(R u109 Z2116 109),(R (R Z5194 u20 20) u84 84),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u49 Z2895 49),(R Z5865 u56 56),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z488,Z4100,(R (R Z6917 u16 16) u80 80),Z488⟩,⟨(R (R Z1437 u20 20) u60 60),Z4815,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2315 109),(R (R Z5334 u20 20) u84 84),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),Z6106,(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4239 u56 56),(R (R Z7301 u16 16) u80 80),(R u108 Z606 108)⟩,⟨(R Z1653 u80 80),(R (R Z4938 u20 20) u84 84),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2514 113),Z5536,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3452,(R (R Z6308 u16 16) u80 80),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3460,(R (R Z6314 u16 16) u80 80),(R u1 Z7 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z4258 u20 20) u84 84),Z7324,(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1658 u80 80),(R (R (R Z4943 u20 20) u84 84) u102 102),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2519 113),Z5544,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z159,Z3674,Z6494,Z159⟩,⟨(R u93 Z1082 93),(R Z4478 u102 102),(R (R Z7464 u16 16) u80 80),(R u93 Z1082 93)⟩,⟨(R u108 Z1864 108),Z5072,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u62 Z2742 62),Z5688,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u103 Z345 103),Z3877,(R (R Z6733 u16 16) u80 80),(R u103 Z345 103)⟩,⟨(R u93 Z1287 93),Z4691,Z7834,(R u93 Z1287 93)⟩,⟨Z2156,(R (R Z5202 u20 20) u84 84),Z2156,Z2156⟩,⟨(R u113 Z2921 113),Z5954,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z496,(R Z4108 u56 56),(R (R Z6936 u16 16) u80 80),Z496⟩,⟨(R u124 Z1446 124),(R Z4822 u56 56),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2320 109),(R (R Z5341 u20 20) u84 84),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3229,Z6118,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3528,(R (R (R Z6346 u16 16) u64 64) u80 80),(R u65 Z30 65)⟩,⟨Z722,(R (R Z4293 u20 20) u84 84),(R Z7387 u64 64),Z722⟩,⟨Z1737,Z4980,Z1737,Z1737⟩,⟨(R u113 Z2552 113),(R Z5577 u56 56),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3737,Z6546,(R Z193 u84 84)⟩,⟨Z1151,Z4527,Z7552,Z1151⟩,⟨(R Z1950 u46 46),Z5108,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R Z2808 u39 39) u56 56),(R Z5719 u102 102),(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z3988 u20 20) u84 84),(R (R Z6779 u16 16) u80 80),(R Z378 u16 16)⟩,⟨Z1336,Z4741,Z1336,Z1336⟩,⟨Z2203,Z5242,Z2203,Z2203⟩,⟨(R Z2997 u126 126),Z5992,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z518,Z4151,(R (R Z7070 u16 16) u80 80),Z518⟩,⟨(R u93 Z1488 93),Z4854,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2394 45),(R (R Z5366 u20 20) u84 84),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u124 Z3307 124),(R (R Z6173 u16 16) u80 80),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3585,Z6394,(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4383,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1818,Z5007,Z1818,Z1818⟩,⟨(R u49 Z2589 49),Z5610,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u22 Z263 22),Z3774,Z6586,(R u22 Z263 22)⟩,⟨Z1184,Z4567,Z7664,Z1184⟩,⟨(R u103 Z2024 103),Z5137,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2835,(R (R Z5757 u56 56) u102 102),Z2835,Z2835⟩⟩,⟨⟨(R Z404 u80 80),(R Z4036 u56 56),Z6829,(R Z404 u80 80)⟩,⟨Z1364,Z4763,Z1364,Z1364⟩,⟨Z2241,Z5267,Z2241,Z2241⟩,⟨Z3038,Z6036,Z3038,Z3038⟩⟩,⟨⟨Z551,(R (R Z4191 u20 20) u84 84),(R (R Z7191 u16 16) u80 80),Z551⟩,⟨(R u29 Z1555 29),Z4897,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R Z5397 u20 20) u84 84),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3337,Z6224,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3635,Z6442,(R u1 Z102 1)⟩,⟨(R Z957 u20 20),(R Z4434 u102 102),(R (R Z7442 u16 16) u80 80),(R Z957 u20 20)⟩,⟨Z1848,(R Z5043 u56 56),Z1848,Z1848⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z5649 u56 56),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z314,Z3847,Z6660,Z314⟩,⟨Z1237,(R (R Z4608 u56 56) u102 102),(R Z7747 u64 64),Z1237⟩,⟨(R u103 Z2064 103),(R Z5164 u102 102),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2882,(R (R Z5807 u56 56) u102 102),Z2882,Z2882⟩⟩,⟨⟨Z466,Z4077,Z6858,Z466⟩,⟨Z1407,(R (R Z4787 u20 20) u84 84),Z1407,Z1407⟩,⟨(R u108 Z2286 108),(R Z5299 u56 56),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u124 Z3093 124),Z6070,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z579,(R Z4217 u102 102),Z7257,Z579⟩,⟨(R u93 Z1593 93),Z4923,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2500 49),Z5520,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3403,Z6286,Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3465,(R (R Z6326 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4270 u20 20) u84 84),Z7345,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z4948 u20 20) u56 56) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),(R Z5552 u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z166 u20 20),Z3699,Z6502,(R Z166 u20 20)⟩,⟨(R u22 Z1101 22),Z4495,(R (R Z7475 u16 16) u80 80),(R u22 Z1101 22)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5077 u20 20) u84 84),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u62 (R u22 Z2752 22) 62),(R Z5694 u56 56),(R u62 (R u22 Z2752 22) 62),(R u62 (R u22 Z2752 22) 62)⟩⟩,⟨⟨Z354,Z3881,Z6754,Z354⟩,⟨Z1307,(R Z4695 u56 56),Z1307,Z1307⟩,⟨(R u108 Z2164 108),Z5224,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2942,Z5964,Z2942,Z2942⟩⟩,⟨⟨Z501,Z4120,(R (R Z6943 u16 16) u80 80),Z501⟩,⟨(R u124 Z1455 124),(R Z4829 u102 102),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2324 109),(R (R Z5346 u20 20) u84 84),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3237 u61 61),Z6130,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨Z35,Z3540,Z6358,Z35⟩,⟨(R Z747 u16 16),(R (R (R Z4297 u20 20) u56 56) u84 84),(R (R Z7405 u16 16) u80 80),(R Z747 u16 16)⟩,⟨Z1762,(R Z4987 u56 56),Z1762,Z1762⟩,⟨(R u113 Z2556 113),Z5588,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3758,Z6556,(R u65 Z221 65)⟩,⟨Z1158,Z4531,Z7589,Z1158⟩,⟨(R u103 Z2008 103),Z5114,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2817,Z5732,Z2817,Z2817⟩⟩,⟨⟨Z383,Z4002,(R (R Z6784 u16 16) u80 80),Z383⟩,⟨Z1347,Z4746,Z1347,Z1347⟩,⟨(R Z2210 u44 44),Z5248,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3016,Z6000,Z3016,Z3016⟩⟩,⟨⟨Z525,(R Z4156 u102 102),(R (R Z7080 u16 16) u80 80),Z525⟩,⟨(R u93 Z1492 93),Z4861,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z5372 u20 20) u84 84),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3314 u126 126),Z6182,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3595,Z6410,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4399,(R (R Z7426 u16 16) u80 80),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1824,Z5014,Z1824,Z1824⟩,⟨(R u113 Z2603 113),(R Z5618 u102 102),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z284,Z3799,(R Z6600 u64 64),Z284⟩,⟨Z1196,Z4588,(R Z7681 u64 64),Z1196⟩,⟨(R u103 Z2028 103),Z5142,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2870,(R Z5770 u56 56),Z2870,Z2870⟩⟩,⟨⟨(R u1 Z420 1),Z4055,Z6834,(R u1 Z420 1)⟩,⟨Z1374,Z4770,Z1374,Z1374⟩,⟨(R u108 Z2272 108),(R Z5273 u56 56),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u124 Z3079 124),(R (R Z6044 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z557,Z4200,(R (R Z7196 u16 16) u80 80),Z557⟩,⟨(R u29 Z1565 29),Z4907,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u108 Z2467 108),(R (R Z5403 u20 20) u84 84),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3353,(R (R Z6236 u16 16) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3642,Z6454,(R u65 Z116 65)⟩,⟨Z962,Z4447,(R (R Z7447 u16 16) u80 80),Z962⟩,⟨(R u108 Z1852 108),(R Z5053 u56 56),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u124 Z2659 124),Z5658,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z328,Z3853,Z6676,Z328⟩,⟨(R (R Z1250 u84 84) u86 86),Z4651,Z7770,(R (R Z1250 u84 84) u86 86)⟩,⟨Z2076,Z5177,Z2076,Z2076⟩,⟨Z2886,(R Z5839 u56 56),Z2886,Z2886⟩⟩,⟨⟨Z475,Z4083,Z6874,Z475⟩,⟨Z1411,(R (R Z4792 u20 20) u84 84),Z1411,Z1411⟩,⟨(R u45 Z2302 45),(R Z5309 u56 56),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 (R u108 Z3097 108) 124),Z6084,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4227,Z7278,(R (R Z591 u16 16) u44 44)⟩,⟨(R (R Z1627 u16 16) u30 30),Z4927,(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨(R u113 Z2507 113),Z5525,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3424,(R (R Z6296 u16 16) u80 80),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3493,(R (R Z6332 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R (R Z693 u16 16) u46 46),(R (R Z4276 u20 20) u84 84),Z7357,(R (R Z693 u16 16) u46 46)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4968,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2528 49),(R Z5558 u102 102),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z178,Z3710,Z6518,Z178⟩,⟨(R u22 Z1111 22),Z4511,(R (R Z7481 u16 16) u80 80),(R u22 Z1111 22)⟩,⟨Z1936,(R (R Z5082 u20 20) u84 84),Z1936,Z1936⟩,⟨(R (R Z2782 u86 86) u126 126),(R Z5704 u56 56),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨Z360,Z3886,Z6759,Z360⟩,⟨Z1315,(R Z4720 u56 56),Z1315,Z1315⟩,⟨(R u108 Z2176 108),Z5229,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2956,Z5974,Z2956,Z2956⟩⟩,⟨⟨Z506,(R (R Z4128 u20 20) u84 84),Z7001,Z506⟩,⟨(R u29 Z1474 29),(R Z4840 u102 102),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2356 109),(R (R Z5353 u20 20) u84 84),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3261,Z6146,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3561,Z6368,(R u1 Z39 1)⟩,⟨(R Z772 u80 80),(R (R Z4310 u20 20) u84 84),(R (R (R Z7410 u16 16) u64 64) u80 80),(R Z772 u80 80)⟩,⟨(R Z1788 u39 39),Z4996,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2575,(R Z5594 u56 56),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z233 65),Z3762,(R Z6566 u64 64),(R u65 Z233 65)⟩,⟨Z1170,(R Z4539 u56 56),Z7609,Z1170⟩,⟨(R u103 Z2012 103),Z5122,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u103 Z2821 103),Z5738,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z391,(R Z4013 u102 102),(R (R Z6791 u16 16) u80 80),Z391⟩,⟨Z1355,(R (R Z4752 u20 20) u84 84),Z1355,Z1355⟩,⟨(R u108 Z2217 108),(R Z5254 u56 56),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u124 Z3026 124),Z6014,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z541,Z4167,Z7147,Z541⟩,⟨(R u93 Z1496 93),(R Z4871 u102 102),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2420 109),(R (R Z5377 u20 20) u84 84),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3320,Z6200,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z88,Z3615,Z6418,Z88⟩,⟨Z929,Z4418,(R (R Z7431 u16 16) u80 80),Z929⟩,⟨Z1831,(R Z5023 u102 102),Z1831,Z1831⟩,⟨(R u113 Z2614 113),(R Z5624 u102 102),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3821,Z6614,(R (R Z297 u86 86) u102 102)⟩,⟨Z1200,(R Z4596 u102 102),Z7697,Z1200⟩,⟨Z2043,(R Z5148 u102 102),Z2043,Z2043⟩,⟨Z2874,(R Z5785 u56 56),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4060 u20 20) u84 84),Z6842,(R u65 Z441 65)⟩,⟨Z1381,Z4774,Z1381,Z1381⟩,⟨(R u124 (R u108 Z2276 108) 124),(R Z5280 u102 102),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R u124 (R u108 Z3084 108) 124),Z6052,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨Z561,Z4206,(R (R (R Z7201 u16 16) u64 64) u80 80),Z561⟩,⟨(R u29 Z1569 29),Z4911,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2475,(R (R Z5411 u20 20) u84 84),Z2475,Z2475⟩,⟨Z3382,Z6254,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3649,Z6462,(R u65 Z126 65)⟩,⟨(R Z984 u84 84),(R Z4455 u56 56),(R (R Z7453 u16 16) u80 80),(R Z984 u84 84)⟩,⟨Z1856,Z5061,Z1856,Z1856⟩,⟨(R u124 Z2671 124),Z5666,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z334,Z3857,Z6696,Z334⟩,⟨(R u29 Z1255 29),(R Z4659 u56 56),Z7782,(R u29 Z1255 29)⟩,⟨(R u45 Z2090 45),(R Z5183 u56 56),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2890,(R Z5849 u56 56),Z2890,Z2890⟩⟩,⟨⟨Z480,(R Z4088 u102 102),Z6893,Z480⟩,⟨Z1416,(R (R Z4798 u20 20) u84 84),Z1416,Z1416⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R Z5330 u20 20) u84 84),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6092,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z599,Z4232,(R (R Z7296 u16 16) u80 80),Z599⟩,⟨(R (R (R Z1632 u16 16) u30 30) u64 64),Z4932,(R (R (R Z1632 u16 16) u30 30) u64 64),(R (R (R Z1632 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2511 113),Z5531,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3434,(R (R Z6302 u16 16) u80 80),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3501,(R (R Z6341 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z718 u80 80),(R (R Z4288 u20 20) u84 84),Z7374,(R Z718 u80 80)⟩,⟨Z1733,Z4973,Z1733,Z1733⟩,⟨(R u49 Z2532 49),Z5571,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z189,Z3719,Z6536,Z189⟩,⟨(R (R u22 Z1119 22) u30 30),(R Z4517 u102 102),(R (R Z7486 u16 16) u80 80),(R (R u22 Z1119 22) u30 30)⟩,⟨(R Z1945 u46 46),Z5102,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R (R Z2786 u86 86) u102 102) u126 126),Z5712,(R (R (R Z2786 u86 86) u102 102) u126 126),(R (R (R Z2786 u86 86) u102 102) u126 126)⟩⟩,⟨⟨Z369,Z3979,Z6770,Z369⟩,⟨Z1322,Z4737,Z1322,Z1322⟩,⟨Z2180,Z5235,Z2180,Z2180⟩,⟨(R Z2970 u60 60),Z5982,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z511,Z4140,Z7022,Z511⟩,⟨(R u93 Z1484 93),Z4848,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2382,(R (R Z5358 u20 20) u84 84),Z2382,Z2382⟩,⟨(R u124 Z3297 124),Z6156,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3575,Z6386,(R u1 Z44 1)⟩,⟨Z830,Z4376,(R (R Z7415 u16 16) u80 80),Z830⟩,⟨(R u103 Z1798 103),Z5002,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2579 49),Z5602,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u22 Z255 22),Z3767,Z6572,(R u22 Z255 22)⟩,⟨Z1179,(R Z4553 u102 102),Z7638,Z1179⟩,⟨(R u103 Z2019 103),(R Z5129 u102 102),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2829 103),Z5746,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z400 u80 80),Z4027,Z6810,(R Z400 u80 80)⟩,⟨Z1359,Z4757,Z1359,Z1359⟩,⟨(R u108 Z2224 108),Z5261,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u124 Z3031 124),(R Z6026 u64 64),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z545,Z4187,Z7180,Z545⟩,⟨(R u93 Z1529 93),(R Z4885 u56 56),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2424 109),(R (R (R Z5384 u20 20) u84 84) u102 102),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3326,Z6212,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3619,Z6432,(R u1 Z92 1)⟩,⟨(R Z933 u84 84),Z4427,(R (R Z7436 u16 16) u80 80),(R Z933 u84 84)⟩,⟨(R Z1840 u44 44),Z5037,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2626,(R Z5639 u56 56),Z2626,Z2626⟩⟩,⟨⟨Z302,Z3825,(R Z6626 u64 64),Z302⟩,⟨Z1209,(R Z4604 u102 102),Z7735,Z1209⟩,⟨(R (R Z2055 u39 39) u56 56),(R Z5158 u102 102),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨Z2878,(R Z5801 u102 102),Z2878,Z2878⟩⟩,⟨⟨Z459,Z4073,Z6850,Z459⟩,⟨Z1394,(R Z4780 u56 56),Z1394,Z1394⟩,⟨(R u108 Z2281 108),Z5293,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u124 (R u108 Z3088 108) 124),Z6062,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨Z565,Z4211,(R Z7247 u64 64),Z565⟩,⟨(R u93 Z1583 93),Z4916,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2493 49),(R Z5512 u102 102),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3393,Z6264,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3665,Z6476,(R u65 Z130 65)⟩,⟨Z1042,Z4469,(R (R Z7459 u16 16) u80 80),Z1042⟩,⟨Z1860,Z5066,Z1860,Z1860⟩,⟨(R u113 Z2708 113),(R Z5675 u102 102),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3873,(R (R Z6716 u16 16) u80 80),(R u103 Z341 103)⟩,⟨(R u29 Z1267 29),Z4675,(R Z7807 u64 64),(R u29 Z1267 29)⟩,⟨(R u109 Z2121 109),(R (R Z5197 u20 20) u84 84),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2902 49),Z5874,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z489,Z4101,(R (R Z6932 u16 16) u80 80),Z489⟩,⟨Z1440,Z4816,Z1440,Z1440⟩,⟨(R u109 Z2316 109),(R (R Z5335 u20 20) u84 84),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),Z6108,(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4240 u56 56),(R (R Z7302 u16 16) u80 80),(R u108 Z607 108)⟩,⟨Z1654,(R (R Z4939 u20 20) u84 84),Z1654,Z1654⟩,⟨(R u113 Z2515 113),Z5537,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3454,(R (R Z6309 u16 16) u80 80),Z3454,Z3454⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36687 ok36687)
