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
private def s23692 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 112162266251316) (lf 155659) (lf 155659)) (node (lf 12416524453) (lf 140754334187576) (lf 12416524453) (lf 12416524453)) (node (lf 183625824387086) (lf 972885277557686304) (lf 183625824387086) (lf 183625824387086)) (lf 7986913337)) (node (node (lf 9887652990688889487364) (lf 7896026211044618059816) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12282388627) (lf 1107962482066194444) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061472918) (lf 7305793449980110340134) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3440927)) (node (node (lf 7822230218758660702340) (lf 85221546655756) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3825639449) (lf 9002893891570336563214) (lf 3825639449) (lf 3825639449)) (node (lf 14967038111) (lf 9076843027138708570180) (lf 14967038111) (lf 14967038111)) (lf 3375485)) (node (node (lf 999886538786652302) (lf 1062934734277804054) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 516143) (lf 891795194289324054) (lf 516143) (lf 516143)) (lf 7449976939) (lf 6346391613663047041048))) (node (node (node (lf 1155205) (lf 138551351017536) (lf 1155205) (lf 1155205)) (node (lf 3020201997) (lf 1130531063107223622) (lf 3020201997) (lf 3020201997)) (node (lf 64327403610181) (lf 1108004263508508704) (lf 64327403610181) (lf 64327403610181)) (lf 1711436585663037500)) (node (node (lf 3154255887) (lf 7896026213243641315372) (lf 3154255887) (lf 3154255887)) (node (lf 134702859460757) (lf 8707745985290935238668) (lf 134702859460757) (lf 134702859460757)) (node (lf 729173) (lf 9076843010646034153510) (lf 729173) (lf 729173)) (lf 3244337)) (node (node (lf 100615985504407) (lf 140754333827084) (lf 100615985504407) (lf 100615985504407)) (node (lf 864792845495992488) (lf 8781713106670514438158) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1990885) (lf 9076843028238220197958) (lf 1990885) (lf 1990885)) (lf 7895891089861657165840)) (node (node (lf 29140078370853) (lf 127553751547936) (lf 29140078370853) (lf 29140078370853)) (node (lf 1153027620231151800) (lf 8707745990788493377558) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1135037413930598604) (lf 9297978751853001097240))) (node (node (node (lf 1171591) (lf 92369580261406) (lf 1171591) (lf 1171591)) (node (lf 7449468967) (lf 1130538760896692312) (lf 7449468967) (lf 7449468967)) (node (lf 121510330671253) (lf 7969741127546529169444) (lf 121510330671253) (lf 121510330671253)) (lf 141304224555201)) (node (node (lf 1187857) (lf 116559910174766) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 9076861010750892507148) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761883) (lf 8781541992974418231352) (lf 761883) (lf 761883)) (lf 3391821)) (node (node (lf 7896026205551422750854) (lf 1062934733740933134) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564851) (lf 7969732111551181389844) (lf 1564851) (lf 1564851)) (node (lf 15638241445) (lf 9076861052532334362712) (lf 15638241445) (lf 15638241445)) (lf 6715326490739862650896)) (node (node (lf 1026919682631049348) (lf 1044925283906158628) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 15436669062) (lf 1153049058022850582) (lf 15436669062) (lf 15436669062)) (lf 9224480056519836713138) (lf 1294366))) (node (node (node (lf 11342651537) (lf 117658348077086) (lf 11342651537) (lf 11342651537)) (node (lf 4362461225) (lf 140754334679156) (lf 4362461225) (lf 4362461225)) (node (lf 119311441748167) (lf 8560262117887677497380) (lf 119311441748167) (lf 119311441748167)) (lf 3383707)) (node (node (lf 7748434236364146507923) (lf 117659958689846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 7969741115451901263886) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956932425629850) (lf 9076870042139403075640) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3375457)) (node (node (lf 14563877015) (lf 1130531059751780372) (lf 14563877015) (lf 14563877015)) (node (lf 8389107757) (lf 7969885233938512265236) (lf 8389107757) (lf 8389107757)) (node (lf 15638257863) (lf 1153056760375722092) (lf 15638257863) (lf 15638257863)) (lf 7896071233846752313360)) (node (node (lf 1035927981531652230) (lf 1130534359494672422) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12249052438445024641036) (lf 891803990382395424) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 9298262528114529304756) (lf 105564659515436)))) (node (node (node (node (lf 1204357) (lf 138550545711156) (lf 1204357) (lf 1204357)) (node (lf 1044936279962468516) (lf 1130522266879852612) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15034056848) (lf 1107993268392067104) (lf 15034056848) (lf 15034056848)) (lf 7852597337)) (node (node (lf 112711552835723) (lf 112161460944936) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339638464533) (lf 7305649320498383061004) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973401685) (lf 8781532975879558823974) (lf 5973401685) (lf 5973401685)) (lf 3178789)) (node (node (lf 30238650343447) (lf 882790748511567884) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825541145) (lf 9002902898769591320590) (lf 3825541145) (lf 3825541145)) (node (lf 1585320401323098144) (lf 1153051260133146692) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3473789)) (node (node (lf 18144022437905) (lf 140754333909014) (lf 18144022437905) (lf 18144022437905)) (node (lf 12953575583) (lf 1107967979624333334) (lf 12953575583) (lf 12953575583)) (lf 16040943819) (lf 6715371531134182948888))) (node (node (node (lf 10000375941) (lf 117661971955796) (lf 10000375941) (lf 10000375941)) (node (lf 59926403915789) (lf 1130534361642156102) (lf 59926403915789) (lf 59926403915789)) (node (lf 102762974726248130400632900) (lf 1099005860212703264) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 141304224719085)) (node (node (lf 87420906365067) (lf 116559775957036) (lf 87420906365067) (lf 87420906365067)) (node (lf 9002857885867424759956) (lf 7969885229540465754124) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510288921) (lf 1153056755678101542) (lf 6510288921) (lf 6510288921)) (lf 3424567)) (node (node (lf 118209782161559) (lf 738675560569667598) (lf 118209782161559) (lf 118209782161559)) (node (lf 864792845361676440) (lf 9076897040647423164430) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 133056612319460) (lf 9076861042636729712710) (lf 133056612319460) (lf 133056612319460)) (lf 95667175669776)) (node (node (lf 10773348927599102173188) (lf 138004682096672) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1613893) (lf 8707754997987748134934) (lf 1613893) (lf 1613893)) (lf 1957999) (lf 117657945423896))) (node (node (node (lf 10134610055) (lf 6715398556030482104350) (lf 10134610055) (lf 10134610055)) (node (lf 131403384971431) (lf 1130534363923857512) (lf 131403384971431) (lf 131403384971431)) (node (lf 9003002018649834406036) (lf 7231952429390097743908) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 141304157438144)) (node (node (lf 2214731789) (lf 7822239241346715402292) (lf 2214731789) (lf 2214731789)) (node (lf 101717107957911) (lf 9076473702282449567758) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810635) (lf 8560262128882793775160) (lf 1810635) (lf 1810635)) (lf 3359055)) (node (node (lf 48929945346069) (lf 1130538755930636302) (lf 48929945346069) (lf 48929945346069)) (node (lf 1466539) (lf 8560036929110215540756) (lf 1466539) (lf 1466539)) (node (lf 16443547845) (lf 1153056759033544792) (lf 16443547845) (lf 16443547845)) (lf 6420223621556246741008)) (node (node (lf 10847144912193109426215) (lf 140754334023716) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 7047012421) (lf 9076897045045469675542) (lf 7047012421) (lf 7047012421)) (lf 7852433461) (lf 98967321215016))) (node (node (node (lf 92369178378372) (lf 7084324435803647606824) (lf 92369178378372) (lf 92369178378372)) (node (lf 3020234769) (lf 7969633027961332547596) (lf 3020234769) (lf 3020234769)) (node (lf 122610110881943) (lf 8707908128071660404772) (lf 122610110881943) (lf 122610110881943)) (lf 3293453)) (node (node (lf 10182981044251920580612) (lf 112163071557696) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35737953558581) (lf 7305739393590442262542) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389402717) (lf 1153056756886061112) (lf 8389402717) (lf 8389402717)) (lf 3539297)) (node (node (lf 14564139161) (lf 140754333892628) (lf 14564139161) (lf 14564139161)) (node (lf 12685058221) (lf 8560262109091584475156) (lf 12685058221) (lf 12685058221)) (lf 16040911015) (lf 86871619387416)) (node (node (lf 57727112241189) (lf 882806692436803640) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758980237) (lf 1071947978161569824) (lf 13758980237) (lf 13758980237)) (lf 974903) (lf 123156845821996)))) (node (node (node (node (lf 80273610948740) (lf 117659958689846) (lf 80273610948740) (lf 80273610948740)) (node (lf 11611234443) (lf 1071964473856475204) (lf 11611234443) (lf 11611234443)) (node (lf 14430150867) (lf 1062958370958917664) (lf 14430150867) (lf 14430150867)) (lf 1693418338862825528)) (node (node (lf 774698310208405636) (lf 7084333445201925619756) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 93091568025198314593337364) (lf 7969822179145682452492) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510288983) (lf 1153030367398641702) (lf 6510288983) (lf 6510288983)) (lf 3309861)) (node (node (lf 84022336846697872777953286) (lf 972862741059141644) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107974297) (lf 8707836058382994440206) (lf 101717107974297) (lf 101717107974297)) (node (lf 17248821471) (lf 8560262136579375169606) (lf 17248821471) (lf 17248821471)) (lf 3383707)) (node (node (lf 53328528793617) (lf 137999849668640) (lf 53328528793617) (lf 53328528793617)) (node (lf 864796144030826654) (lf 1153012774138593302) (lf 864796144030826654) (lf 864796144030826654)) (lf 68726792233005) (lf 6420241640352802766872))) (node (node (node (lf 13221666949) (lf 138552827412566) (lf 13221666949) (lf 13221666949)) (node (lf 846771849111306380) (lf 140754334302278) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 134704470319301) (lf 1108016358136594464) (lf 134704470319301) (lf 134704470319301)) (lf 9445872513900345000124)) (node (node (lf 96217938927759) (lf 98967723868206) (lf 96217938927759) (lf 96217938927759)) (node (lf 1499191) (lf 8560262104693537964044) (lf 1499191) (lf 1499191)) (node (lf 123709622509721) (lf 8707746009480191049784) (lf 123709622509721) (lf 123709622509721)) (lf 3391803)) (node (node (lf 100615985488007) (lf 882790748645785614) (lf 100615985488007) (lf 100615985488007)) (node (lf 516147) (lf 828743699054985236) (lf 516147) (lf 516147)) (node (lf 7047258149) (lf 1153056757825585222) (lf 7047258149) (lf 7047258149)) (lf 116557896908816)) (node (node (lf 125905692598437) (lf 17181925408) (lf 125905692598437) (lf 125905692598437)) (node (lf 125358554316997) (lf 8707836062781040951318) (lf 125358554316997) (lf 125358554316997)) (lf 131407344877742) (lf 95668115193886))) (node (node (node (lf 13355901063) (lf 7084369466302363254814) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664260774) (lf 1108015258624950299) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1761367) (lf 8707691955289546227748) (lf 1761367) (lf 1761367)) (lf 3195139)) (node (node (lf 1187981) (lf 117659824472116) (lf 1187981) (lf 1187981)) (node (lf 135801968418983) (lf 891790796242812942) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827019) (lf 9076770962947600744504) (lf 1827019) (lf 1827019)) (lf 3424597)) (node (node (lf 31338296188949) (lf 747682760227078164) (lf 31338296188949) (lf 31338296188949)) (node (lf 2056363) (lf 8560117993903508357140) (lf 2056363) (lf 2056363)) (node (lf 7047274567) (lf 9076870068527682142312) (lf 7047274567) (lf 7047274567)) (lf 6641602564839673528336)) (node (node (lf 127005338443943) (lf 891803996086911014) (lf 127005338443943) (lf 127005338443943)) (node (lf 630859) (lf 882795691481792544) (lf 630859) (lf 630859)) (lf 139104664461525) (lf 116559507521576))) (node (node (node (lf 9597722763) (lf 7084333443002902364200) (lf 9597722763) (lf 9597722763)) (node (lf 1369129474180087848) (lf 1153002877862707212) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 135804116164807) (lf 9076861023945032040484) (lf 135804116164807) (lf 135804116164807)) (lf 3162391)) (node (node (lf 117110136283283) (lf 117661435084876) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953558569) (lf 9002839848374808018958) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101305045) (lf 8781541999571487998020) (lf 15101305045) (lf 15101305045)) (lf 3482023)) (node (node (lf 1269907) (lf 828747553654112278) (lf 1269907) (lf 1269907)) (node (lf 4362592311) (lf 8707908119275567382548) (lf 4362592311) (lf 4362592311)) (lf 1908841) (lf 98966247473176)) (node (node (lf 3825541157) (lf 1130522266074546232) (lf 3825541157) (lf 3825541157)) (node (lf 15906480269) (lf 891813885987192864) (lf 15906480269) (lf 15906480269)) (lf 135805189939383) (lf 105564793733166)))) (node (node (node (node (lf 4630618117) (lf 116561118134336) (lf 4630618117) (lf 4630618117)) (node (lf 15771984011) (lf 140754334285892) (lf 15771984011) (lf 15771984011)) (node (lf 14430134419) (lf 1044953867785797664) (lf 14430134419) (lf 14430134419)) (lf 2056435)) (node (node (lf 918828891648401540) (lf 7822230229749414133804) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103916265447573) (lf 1153022669072302092) (lf 103916265447573) (lf 103916265447573)) (node (lf 5973401625) (lf 9076770953051996094502) (lf 5973401625) (lf 5973401625)) (lf 3260711)) (node (node (lf 87421443301523) (lf 1062934733606715404) (lf 87421443301523) (lf 87421443301523)) (node (lf 106115288703145) (lf 8707908115977032499214) (lf 106115288703145) (lf 106115288703145)) (node (lf 1153045214564942040) (lf 9076770970644182138950) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3506559)) (node (node (lf 53330676293657) (lf 108862053597216) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197744825) (lf 9076626829067826954262) (lf 141300197744825) (lf 141300197744825)) (lf 139104127639725) (lf 6715425574329711493144))) (node (node (node (lf 2617368583) (lf 6420223629252828135454) (lf 2617368583) (lf 2617368583)) (node (lf 8707709974640019669132) (lf 1130533263338471512) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 134704738771141) (lf 140753998102560) (lf 134704738771141) (lf 134704738771141)) (lf 210014640652350)) (node (node (lf 711647915559436422) (lf 7527136368864564609070) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 65424767508503) (lf 8707908114877520871436) (lf 65424767508503) (lf 65424767508503)) (node (lf 123159866687640) (lf 1153029269094957112) (lf 123159866687640) (lf 123159866687640)) (lf 3506497)) (node (node (lf 7895918115861830975622) (lf 972862741193359374) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548467) (lf 1098959680723746836) (lf 1548467) (lf 1548467)) (node (lf 6778560549) (lf 9076843038133824847960) (lf 6778560549) (lf 6778560549)) (lf 138548129792016)) (node (node (lf 810742502202318980) (lf 891802896575283236) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1630279) (lf 1153040261929697302) (lf 1630279) (lf 1630279)) (lf 16577896691) (lf 112160789856286))) (node (node (node (lf 11342651527) (lf 7822284265248361283614) (lf 11342651527) (lf 11342651527)) (node (lf 8781505959233624260750) (lf 1108016358136594459) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426780905495) (lf 9076680879959936892964) (lf 65426780905495) (lf 65426780905495)) (lf 3293443)) (node (node (lf 12013707411) (lf 7896071254737473241142) (lf 12013707411) (lf 12013707411)) (node (lf 135801968320663) (lf 1107963581577822222) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056403) (lf 9076843020541638803512) (lf 2056403) (lf 2056403)) (lf 3490135)) (node (node (lf 84628054252200188107210772) (lf 1130512368053829652) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4362575917) (lf 8560172037099036901396) (lf 4362575917) (lf 4362575917)) (node (lf 7986798631) (lf 9076870070726705397868) (lf 7986798631) (lf 7986798631)) (lf 7084333429808762830864)) (node (node (lf 819750800968704134) (lf 1044926383417786406) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 128656552321162) (lf 1062939679260966944) (lf 128656552321162) (lf 128656552321162)) (lf 1135041812513980628) (lf 138549740404776))) (node (node (node (lf 13624500363) (lf 98967321215016) (lf 13624500363) (lf 13624500363)) (node (lf 3691421747) (lf 891789696731185164) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571270) (lf 7305739406784581795878) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3408153)) (node (node (lf 117110136283269) (lf 138552827412566) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953542169) (lf 7969876223440722624526) (lf 35737953542169) (lf 35737953542169)) (node (lf 16980353237) (lf 8781623064364780814404) (lf 16980353237) (lf 16980353237)) (lf 3424633)) (node (node (lf 10551816850933027127318) (lf 1130512368188047382) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 4228309039) (lf 1153051256911921172) (lf 4228309039) (lf 4228309039)) (lf 128108541542568) (lf 117657945423896)) (node (node (lf 11342766245) (lf 1130533261190987832) (lf 11342766245) (lf 11342766245)) (node (lf 7449665551) (lf 1098979471933243424) (lf 7449665551) (lf 7449665551)) (lf 1112522164304265398) (lf 1425454))))) (node (node (node (node (node (lf 1161938600137375748) (lf 116560312827956) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 128105521160357) (lf 891820488761327684) (lf 128105521160357) (lf 128105521160357)) (node (lf 15101173905) (lf 1044942872669356064) (lf 15101173905) (lf 15101173905)) (lf 7986815065)) (node (node (lf 81000834017446539126980612) (lf 100066832859176) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16308953267) (lf 140746883858444) (lf 16308953267) (lf 16308953267)) (node (lf 9076798001593970114710) (lf 7969876236634862157862) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3473695)) (node (node (lf 954862087049461892) (lf 137998104789004) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35737953443865) (lf 7969885230639977381902) (lf 35737953443865) (lf 35737953443865)) (node (lf 1843297) (lf 8781713136357328388164) (lf 1843297) (lf 1843297)) (lf 3391869)) (node (node (lf 999903581552459926) (lf 1071941933532561430) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 516127) (lf 972859988789952534) (lf 516127) (lf 516127)) (lf 16040960235) (lf 7895918115857467949080))) (node (node (node (lf 1220741) (lf 117661435084876) (lf 1220741) (lf 1220741)) (node (lf 7315234853) (lf 1062958374113345606) (lf 7315234853) (lf 7315234853)) (node (lf 48933972254741) (lf 140751984590880) (lf 48933972254741) (lf 48933972254741)) (lf 1711436585662906428)) (node (node (lf 2080497675) (lf 100067101294636) (lf 2080497675) (lf 2080497675)) (node (lf 134702322458773) (lf 8781532961585907662860) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973385241) (lf 9076861025044543668262) (lf 5973385241) (lf 5973385241)) (lf 3391797)) (node (node (lf 118208171548823) (lf 698140415144149006) (lf 118208171548823) (lf 118208171548823)) (node (lf 864792845495992472) (lf 9076861011850404134926) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1925351) (lf 1153049061244076102) (lf 1925351) (lf 1925351)) (lf 86871082516496)) (node (node (lf 10773132750418941878276) (lf 138004279394336) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 140750441922748) (lf 1153029266813255702) (lf 140750441922748) (lf 140750441922748)) (lf 1067481769849749676) (lf 112160387203096))) (node (node (node (lf 1237127) (lf 6420241643651337650206) (lf 1237127) (lf 1237127)) (node (lf 7449468943) (lf 140754334449752) (lf 7449468943) (lf 7449468943)) (node (lf 134704470204565) (lf 8560036937906308562980) (lf 134704470204565) (lf 134704470204565)) (lf 17249042656)) (node (node (lf 18143082831885) (lf 117659421818926) (lf 18143082831885) (lf 18143082831885)) (node (lf 93696104703966975552176150) (lf 9076897039547911536652) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1558296054108602394) (lf 9002902921859335503928) (lf 1558296054108602394) (lf 1558296054108602394)) (lf 3440973)) (node (node (lf 1253401) (lf 1071941932995690510) (lf 1253401) (lf 1253401)) (node (lf 1564843) (lf 8560027921910960783380) (lf 1564843) (lf 1564843)) (node (lf 16443613413) (lf 1153051261475323992) (lf 16443613413) (lf 16443613413)) (lf 7084261372214724771856)) (node (node (lf 1368103) (lf 1130531060825522212) (lf 1368103) (lf 1368103)) (node (lf 126458200121478) (lf 9076861016248450646038) (lf 126458200121478) (lf 126458200121478)) (lf 2007157) (lf 138549069316126))) (node (node (node (lf 756688309946728580) (lf 138549069316126) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 3154452497) (lf 140753998405750) (lf 3154452497) (lf 3154452497)) (node (lf 135804250415315) (lf 8707836070477622345764) (lf 135804250415315) (lf 135804250415315)) (lf 3178765)) (node (node (lf 1220629) (lf 138550679928886) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 8560036925811680657422) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 1153052358839484472) (lf 1810525) (lf 1810525)) (lf 3408225)) (node (node (lf 119309428007063) (lf 1062934734143586324) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953559221) (lf 8560181044298291658772) (lf 12953559221) (lf 12953559221)) (node (lf 15638257831) (lf 1153056760509939822) (lf 15638257831) (lf 15638257831)) (lf 8265006115321614434320)) (node (node (lf 1384489) (lf 1130537658029604902) (lf 1384489) (lf 1384489)) (node (lf 12249124504285601153036) (lf 972868784883023904) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 1135041811574325428) (lf 112161729380396)))) (node (node (node (node (lf 1138823) (lf 105565330604086) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 1044942876092203076) (lf 1400875) (lf 1400875)) (node (lf 1835152) (lf 140750642249760) (lf 1835152) (lf 1835152)) (lf 7852597305)) (node (node (lf 95117487743109) (lf 116559507521576) (lf 95117487743109) (lf 95117487743109)) (node (lf 64325255864357) (lf 7969732107153134878732) (lf 64325255864357) (lf 64325255864357)) (node (lf 5973401685) (lf 7969885243834116915238) (lf 5973401685) (lf 5973401685)) (lf 3195173)) (node (node (lf 47830836387863) (lf 1130511268005314572) (lf 47830836387863) (lf 47830836387863)) (node (lf 94298575369917379513745432) (lf 9076689875064563744782) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 193520556802080) (lf 9076870048736472842308) (lf 193520556802080) (lf 193520556802080)) (lf 3506557)) (node (node (lf 35736342749209) (lf 90170355646496) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819292335) (lf 140747554947094) (lf 12819292335) (lf 12819292335)) (lf 15772246187) (lf 7084306412609045069848))) (node (node (node (lf 11074117765) (lf 1736788) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125925) (lf 1130537660177088582) (lf 130303739125925) (lf 130303739125925)) (node (lf 102762974726248130400632852) (lf 1108013059601661984) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 141304224719037)) (node (node (lf 96216999387275) (lf 9298113870836938735660) (lf 96216999387275) (lf 96216999387275)) (node (lf 9002839869819446395028) (lf 8560181039900245147660) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 729113) (lf 7305793459875714990136) (lf 729113) (lf 729113)) (lf 3506487)) (node (node (lf 100615985488019) (lf 747682759824424974) (lf 100615985488019) (lf 100615985488019)) (node (lf 516157) (lf 675621310113693716) (lf 516157) (lf 516157)) (node (lf 1876069) (lf 1153051260267364422) (lf 1876069) (lf 1876069)) (lf 98965710602256)) (node (node (lf 10773348927599370608644) (lf 135250333057056) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 5704884293) (lf 9002902903167637831702) (lf 5704884293) (lf 5704884293)) (lf 909359) (lf 138548666662936))) (node (node (node (lf 11208351879) (lf 7084333437505344225310) (lf 11208351879) (lf 11208351879)) (node (lf 131404458746023) (lf 1130538761970434152) (lf 131404458746023) (lf 131404458746023)) (node (lf 9002984002601856041108) (lf 7305739405685070168100) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17248813248)) (node (node (lf 9731956877) (lf 100067638165556) (lf 9731956877) (lf 9731956877)) (node (lf 101717107859607) (lf 1153003977508569102) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056413) (lf 8707836081472738623544) (lf 2056413) (lf 2056413)) (lf 3408207)) (node (node (lf 31338296188951) (lf 140747891392526) (lf 31338296188951) (lf 31338296188951)) (node (lf 1466523) (lf 7231952420594004721684) (lf 1466523) (lf 1466523)) (node (lf 16443547813) (lf 9003074085033454960744) (lf 16443547813) (lf 16443547813)) (lf 6715371526736136437776)) (node (node (lf 10847144907794660253702) (lf 828753601303609382) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7047159879) (lf 1153055655092715542) (lf 7047159879) (lf 7047159879)) (lf 139104664576213) (lf 100066832859176))) (node (node (node (lf 92369178460294) (lf 7527046293573482151976) (lf 92369178460294) (lf 92369178460294)) (node (lf 4362444817) (lf 8559928838321111941132) (lf 4362444817) (lf 4362444817)) (node (lf 135804250415303) (lf 8781695104366632828964) (lf 135804250415303) (lf 135804250415303)) (lf 3162383)) (node (node (lf 83418980840614172431630340) (lf 7896161332227578953792) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772813353) (lf 7969822180245194080270) (lf 31339772813353) (lf 31339772813353)) (node (lf 6241820749) (lf 7969885260326791331908) (lf 6241820749) (lf 6241820749)) (lf 3195245)) (node (node (lf 972878684850667668) (lf 85222217744406) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 16980091061) (lf 8707836061681529323540) (lf 16980091061) (lf 16980091061)) (lf 16577781959) (lf 92369177608216)) (node (node (lf 3825541159) (lf 1130511270958104632) (lf 3825541159) (lf 3825541159)) (node (lf 14832738501) (lf 1107976775717404704) (lf 14832738501) (lf 14832738501)) (lf 7986667575) (lf 1409068)))) (node (node (node (node (lf 1089541) (lf 1490998) (lf 1089541) (lf 1089541)) (node (lf 15772000427) (lf 1130537660042870852) (lf 15772000427) (lf 15772000427)) (node (lf 16309199059) (lf 1071965570347876384) (lf 16309199059) (lf 16309199059)) (lf 1693418338862694456)) (node (node (lf 918813498284261508) (lf 7527055302971760164908) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101716973740197) (lf 8560117989505461846028) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287348761) (lf 8560262118987189125158) (lf 53332287348761) (lf 53332287348761)) (lf 3162407)) (node (node (lf 84023517438318590189256710) (lf 1130522263121756172) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106115288719529) (lf 8781623034677966864398) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101305049) (lf 8707836089169320017990) (lf 15101305049) (lf 15101305049)) (lf 3408255)) (node (node (lf 53330676293663) (lf 101165472088096) (lf 53330676293663) (lf 53330676293663)) (node (lf 1581121) (lf 7305739397988488773654) (lf 1581121) (lf 1581121)) (lf 13429788191944845590572) (lf 7895981166252251250712))) (node (node (node (lf 13221798021) (lf 1835104) (lf 13221798021) (lf 13221798021)) (node (lf 1062952877763674276) (lf 1044953871208480856) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 117112149942421) (lf 140753461166112) (lf 117112149942421) (lf 117112149942421)) (lf 9445872513899808129212)) (node (node (lf 96217938911371) (lf 7084369475098456277038) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339772796951) (lf 8707836057283482812428) (lf 31339772796951) (lf 31339772796951)) (node (lf 123709622493337) (lf 8781532985775163473976) (lf 123709622493337) (lf 123709622493337)) (lf 3522875)) (node (node (lf 118208171532423) (lf 1130511268139532302) (lf 118208171532423) (lf 118208171532423)) (node (lf 516123) (lf 972858889278324756) (lf 516123) (lf 516123)) (node (lf 7315693637) (lf 8707908156658962727000) (lf 7315693637) (lf 7315693637)) (lf 117657408552976)) (node (node (lf 99517145063557) (lf 747687708499165220) (lf 99517145063557) (lf 99517145063557)) (node (lf 116561924366468) (lf 8781623039076013375510) (lf 116561924366468) (lf 116561924366468)) (lf 16040935598) (lf 98966650126366))) (node (node (node (lf 13356032135) (lf 7896026205547059920926) (lf 13356032135) (lf 13356032135)) (node (lf 1071952929991475342) (lf 1108015261108060268) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 65426915254343) (lf 8560172045895129923620) (lf 65426915254343) (lf 65426915254343)) (lf 3219847)) (node (node (lf 1204243) (lf 138550545711156) (lf 1204243) (lf 1204243)) (node (lf 135801968418967) (lf 972855590743441422) (lf 135801968418967) (lf 135801968418967)) (node (lf 2056415) (lf 1153040264211398712) (lf 2056415) (lf 2056415)) (lf 3359063)) (node (node (lf 48930482233365) (lf 882790749048438804) (lf 48930482233365) (lf 48930482233365)) (node (lf 9224227824150015983770) (lf 1153022669609173012) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7047274535) (lf 1153052362060709992) (lf 7047274535) (lf 7047274535)) (lf 7084324422609508073488)) (node (node (lf 100617059360903) (lf 1130512369261789222) (lf 100617059360903) (lf 100617059360903)) (node (lf 15772262603) (lf 891802890870751264) (lf 15772262603) (lf 15772262603)) (lf 139104664461493) (lf 117659019165736))) (node (node (node (lf 13624254603) (lf 95668786282536) (lf 13624254603) (lf 13624254603)) (node (lf 1369119578441187344) (lf 1153003977374351372) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 118211661586583) (lf 1153051257985663012) (lf 118211661586583) (lf 118211661586583)) (lf 3211543)) (node (node (lf 99516071190661) (lf 138552156323916) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362543159) (lf 9076626824669780443150) (lf 4362543159) (lf 4362543159)) (node (lf 15101305037) (lf 9076689904751377694788) (lf 15101305037) (lf 15101305037)) (lf 3252619)) (node (node (lf 1269899) (lf 882790749182656534) (lf 1269899) (lf 1269899)) (node (lf 4362592303) (lf 9076843000750429503508) (lf 4362592303) (lf 4362592303)) (lf 860201) (lf 100065759117336)) (node (node (lf 7046766629) (lf 1044936279022436408) (lf 7046766629) (lf 7046766629)) (node (lf 130305886822541) (lf 972878680487821344) (lf 130305886822541) (lf 130305886822541)) (lf 135805928259798) (lf 112161863598126)))) (node (node (node (node (lf 2483200005) (lf 117660629778496) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 972886381565771846) (lf 1417261) (lf 1417261)) (node (lf 16309182611) (lf 1062968266563715104) (lf 16309182611) (lf 16309182611)) (lf 2056427)) (node (node (lf 1171471) (lf 7896017206044386557996) (lf 1171471) (lf 1171471)) (node (lf 101716973625493) (lf 7305793435686459179020) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288981) (lf 8707908129171172032550) (lf 6510288981) (lf 6510288981)) (lf 3309863)) (node (node (lf 100615582834835) (lf 1071941932861472780) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288703129) (lf 8781695092272004923406) (lf 106115288703129) (lf 106115288703129)) (node (lf 843877) (lf 1153040265150922822) (lf 843877) (lf 843877)) (lf 3539327)) (node (node (lf 53330676293649) (lf 138001997414432) (lf 53330676293649) (lf 53330676293649)) (node (lf 141300197728441) (lf 1153022669743390742) (lf 141300197728441) (lf 141300197728441)) (lf 139104127590605) (lf 7084360455804573614104))) (node (node (node (lf 4764852231) (lf 6715371534432717832222) (lf 4764852231) (lf 4764852231)) (node (lf 1062952877763625100) (lf 1130534362850115672) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 119311307415701) (lf 6789149506826970382372) (lf 119311307415701) (lf 119311307415701)) (lf 25636552766)) (node (node (lf 783705509597364358) (lf 7822284274044454305838) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 65424633258007) (lf 9003056020057410568204) (lf 65424633258007) (lf 65424633258007)) (node (lf 123159866671256) (lf 7969885253729721565240) (lf 123159866671256) (lf 123159866671256)) (lf 3522881)) (node (node (lf 7896026205551489900690) (lf 1130522263255973902) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1548459) (lf 1107966880112705556) (lf 1548459) (lf 1548459)) (node (lf 15906709733) (lf 1153049062452035672) (lf 15906709733) (lf 15906709733)) (lf 6198817656675055681552)) (node (node (lf 1026919682631073957) (lf 1130512369127571492) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 712775) (lf 8707908120375079010326) (lf 712775) (lf 712775)) (lf 16443662547) (lf 116558836432926))) (node (node (node (lf 10268844165) (lf 105563719991326) (lf 10268844165) (lf 10268844165)) (node (lf 3154485289) (lf 1108016360619688046) (lf 3154485289) (lf 3154485289)) (node (lf 12618104419557713788998) (lf 7969885242734605287460) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3449251)) (node (node (lf 14161191059) (lf 105565330604086) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 140747018076174) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728667) (lf 1153049060304551992) (lf 1728667) (lf 1728667)) (lf 3359067)) (node (node (lf 10330573028833030774806) (lf 972862741596012564) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8389140541) (lf 8707745989688981749780) (lf 8389140541) (lf 8389140541)) (node (lf 6912794663) (lf 1153052362329145452) (lf 6912794663) (lf 6912794663)) (lf 95667175669776)) (node (node (lf 1035927981531660455) (lf 1130531060959739942) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1679437) (lf 1107975676205760544) (lf 1679437) (lf 1679437)) (lf 1135041812513980596) (lf 95669054717996))) (node (node (node (lf 7453250302387237781643) (lf 9297969753449839362088) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12282405043) (lf 972854491231813644) (lf 12282405043) (lf 12282405043)) (node (lf 8191327264458147414166) (lf 7969822193439333613606) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3424537)) (node (node (lf 810731505810817156) (lf 698136016963354636) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362543157) (lf 8560172033800502018062) (lf 4362543157) (lf 4362543157)) (node (lf 16980353229) (lf 9076770969544670511172) (lf 16980353229) (lf 16980353229)) (lf 3449251)) (node (node (lf 10551816850933027127310) (lf 1130522263792844822) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 4228309023) (lf 1153052356423565332) (lf 4228309023) (lf 4228309023)) (lf 128108541542568) (lf 123155503644696)) (node (node (lf 12416524455) (lf 1071957876786708536) (lf 12416524455) (lf 12416524455)) (node (lf 183625824419910) (lf 1107986671322202144) (lf 183625824419910) (lf 183625824419910)) (lf 135805122822326) (lf 138550143057966))))) (node (node (node (node (node (lf 1106053) (lf 117659824472116) (lf 1106053) (lf 1106053)) (node (lf 15637749925) (lf 1130512371275055172) (lf 15637749925) (lf 15637749925)) (node (lf 1835212) (lf 1062957271447273504) (lf 1835212) (lf 1835212)) (lf 7986815033)) (node (node (lf 95117487743115) (lf 7822284270745919422504) (lf 95117487743115) (lf 95117487743115)) (node (lf 1089971177462849682) (lf 6789140486433576091660) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1777753) (lf 8560172046994641551398) (lf 1777753) (lf 1777753)) (lf 3490079)) (node (node (lf 954862087250813060) (lf 738675560435449868) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4362543145) (lf 8560181040999756775438) (lf 4362543145) (lf 4362543145)) (node (lf 53332555800609) (lf 9003074065242245660740) (lf 53332555800609) (lf 53332555800609)) (lf 3416479)) (node (node (lf 999903581552459918) (lf 1130537656955863062) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575607) (lf 1044917583901622294) (lf 12953575607) (lf 12953575607)) (lf 15906726091) (lf 6420223625954293252120))) (node (node (node (lf 1351813) (lf 1671244) (lf 1351813) (lf 1351813)) (node (lf 4094009357) (lf 1130533262130511942) (lf 4094009357) (lf 4094009357)) (node (lf 64327403610133) (lf 1062977062656868384) (lf 64327403610133) (lf 64327403610133)) (lf 1711436585126035516)) (node (node (lf 3154370575) (lf 105564659515436) (lf 3154370575) (lf 3154370575)) (node (lf 6936804533563976614036) (lf 9002893890470824935436) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973385241) (lf 1153051258119880742) (lf 5973385241) (lf 5973385241)) (lf 3424565)) (node (node (lf 100615582834823) (lf 85221680873486) (lf 100615582834823) (lf 100615582834823)) (node (lf 833265998702641304) (lf 1153051256509267982) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1990887) (lf 8781713137456840015942) (lf 1990887) (lf 1990887)) (lf 92368640737296)) (node (node (lf 10773348927599370633253) (lf 129752774836256) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 140750441922744) (lf 7969885235038023893014) (lf 140750441922744) (lf 140750441922744)) (lf 1135037413930401964) (lf 7896161310237346398232))) (node (node (node (lf 1368199) (lf 7084324430306089467934) (lf 1368199) (lf 1368199)) (node (lf 61026049777679) (lf 1062977065811017832) (lf 61026049777679) (lf 61026049777679)) (node (lf 9003002018649834406084) (lf 9002758795676143108132) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17249042624)) (node (node (lf 1140973581) (lf 138550143057966) (lf 1140973581) (lf 1140973581)) (node (lf 93696104730989123407757334) (lf 7305586271203111387150) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827037) (lf 9076689898154307928120) (lf 1827037) (lf 1827037)) (lf 3457357)) (node (node (lf 18143619768341) (lf 1130534357884059662) (lf 18143619768341) (lf 18143619768341)) (node (lf 1564827) (lf 7231871355800711905300) (lf 1564827) (lf 1564827)) (node (lf 15906676933) (lf 1153052360986968152) (lf 15906676933) (lf 15906676933)) (lf 7895918111459421437968)) (node (node (lf 30239724216359) (lf 1062939682415673380) (lf 30239724216359) (lf 30239724216359)) (node (lf 126458200121478) (lf 1153051257046138902) (lf 126458200121478) (lf 126458200121478)) (lf 8389566549) (lf 94569274638376))) (node (node (node (lf 83572548485252) (lf 6420241649148895789096) (lf 83572548485252) (lf 83572548485252)) (node (lf 4362461201) (lf 140754334695542) (lf 4362461201) (lf 4362461201)) (node (lf 119311441748119) (lf 9002983975657512042532) (lf 119311441748119) (lf 119311441748119)) (lf 3195149)) (node (node (lf 29138736029715) (lf 7822338327135587500096) (lf 29138736029715) (lf 29138736029715)) (node (lf 9076653868811560468630) (lf 1153012773601722382) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321749) (lf 9076897063737167347768) (lf 6510321749) (lf 6510321749)) (lf 3490145)) (node (node (lf 12416393365) (lf 1130537656821645332) (lf 12416393365) (lf 12416393365)) (node (lf 12953559213) (lf 8707754996888236507156) (lf 12953559213) (lf 12953559213)) (node (lf 16577847527) (lf 1153056760912593012) (lf 16577847527) (lf 16577847527)) (lf 105562780467216)) (node (node (lf 2751782949) (lf 1130538757541249062) (lf 2751782949) (lf 2751782949)) (node (lf 13758980293) (lf 1044926379994693664) (lf 13758980293) (lf 13758980293)) (lf 2023543) (lf 116559775957036)))) (node (node (node (node (lf 1204359) (lf 112162400469046) (lf 1204359) (lf 1204359)) (node (lf 3154485291) (lf 1130531062973005892) (lf 3154485291) (lf 3154485291)) (node (lf 1728595) (lf 972886377069330464) (lf 1728595) (lf 1728595)) (lf 7852466233)) (node (node (lf 112709673787525) (lf 117659019165736) (lf 112709673787525) (lf 112709673787525)) (node (lf 64324987297813) (lf 1153011673955860492) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106603545) (lf 8560181054193896308774) (lf 48934106603545) (lf 48934106603545)) (lf 3227941)) (node (node (lf 47832447000599) (lf 891797947766325260) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115288719541) (lf 1153030365788028942) (lf 106115288719541) (lf 106115288719541)) (node (lf 193520556769312) (lf 1153052359644790852) (lf 193520556769312) (lf 193520556769312)) (lf 3539325)) (node (node (lf 53328528793625) (lf 137999715434528) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819292319) (lf 7305649325995941199894) (lf 12819292319) (lf 12819292319)) (lf 9224444023324234301610) (lf 7822176175558769311768))) (node (node (node (lf 13221601413) (lf 138552693194836) (lf 13221601413) (lf 13221601413)) (node (lf 103915460010125) (lf 1107994370387132486) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311307530437) (lf 140753058463776) (lf 119311307530437) (lf 119311307530437)) (lf 141304224653533)) (node (node (lf 87420906365063) (lf 117659287601196) (lf 87420906365063) (lf 87420906365063)) (node (lf 9002857884217955877012) (lf 8707754992490189996044) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622509781) (lf 7969876246530466807864) (lf 123709622509781) (lf 123709622509781)) (lf 3277113)) (node (node (lf 118208171532435) (lf 1130494775464869902) (lf 118208171532435) (lf 118208171532435)) (node (lf 499763) (lf 7969669061156398088212) (lf 499763) (lf 499763)) (node (lf 7315726437) (lf 9076870049835984470086) (lf 7315726437) (lf 7315726437)) (lf 100065222246416)) (node (node (lf 99517413531813) (lf 138005219033120) (lf 99517413531813) (lf 99517413531813)) (node (lf 125908377247941) (lf 1153030366324899862) (lf 125908377247941) (lf 125908377247941)) (lf 16040935654) (lf 92369580261406))) (node (node (node (lf 13355835527) (lf 95668115193886) (lf 13355835527) (lf 13355835527)) (node (lf 131403384938639) (lf 140754334580840) (lf 131403384938639) (lf 131403384938639)) (node (lf 9003002017000365523092) (lf 7969822192339821985828) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 141304157438144)) (node (node (lf 9731956877) (lf 7896125296833490157620) (lf 9731956877) (lf 9731956877)) (node (lf 135802102669479) (lf 747675606019473422) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810587) (lf 8781623057767711047736) (lf 1810587) (lf 1810587)) (lf 3457359)) (node (node (lf 48930482233367) (lf 140754333843470) (lf 48930482233367) (lf 48930482233367)) (node (lf 2056371) (lf 7305739396888977145876) (lf 2056371) (lf 2056371)) (node (lf 15369543845) (lf 9076861061328427384936) (lf 15369543845) (lf 15369543845)) (lf 7084306408210998558736)) (node (node (lf 10847144912192706764806) (lf 882796796832153638) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 7047159877) (lf 1153056754604359702) (lf 7047159877) (lf 7047159877)) (lf 139104664576181) (lf 105564391079976))) (node (node (node (lf 92369178460292) (lf 94569274638376) (lf 92369178460292) (lf 92369178460292)) (node (lf 4362412049) (lf 8707529812508821061644) (lf 4362412049) (lf 4362412049)) (node (lf 119311441649815) (lf 9003056033251550101540) (lf 119311441649815) (lf 119311441649815)) (lf 3244303)) (node (node (lf 99516071190675) (lf 117660629778496) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772813337) (lf 8560117990604973473806) (lf 31339772813337) (lf 31339772813337)) (node (lf 8389369941) (lf 8560181070686570725444) (lf 8389369941) (lf 8389369941)) (lf 3244397)) (node (node (lf 253979) (lf 738675561106538518) (lf 253979) (lf 253979)) (node (lf 16980091053) (lf 9002983966861419020308) (lf 16980091053) (lf 16980091053)) (lf 16577781927) (lf 94568200896536)) (node (node (lf 7046766631) (lf 891813891691561016) (lf 7046766631) (lf 7046766631)) (node (lf 15906480325) (lf 140748628738080) (lf 15906480325) (lf 15906480325)) (lf 7986667575) (lf 138550008840236)))) (node (node (node (node (lf 1409392645) (lf 138550679928886) (lf 1409392645) (lf 1409392645)) (node (lf 11745452171) (lf 1130538759554515012) (lf 11745452171) (lf 11745452171)) (node (lf 14295916691) (lf 1107994367903711264) (lf 14295916691) (lf 14295916691)) (lf 1693418338057388088)) (node (node (lf 7527046280383705464964) (lf 8264925065921484406828) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101716973740181) (lf 8707691942095406694412) (lf 101716973740181) (lf 101716973740181)) (node (lf 729175) (lf 8707836071577133973542) (lf 729175) (lf 729175)) (lf 3211559)) (node (node (lf 84023517546404981246148614) (lf 1044920335097200652) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115288719513) (lf 9002983963562884136974) (lf 106115288719513) (lf 106115288719513)) (node (lf 17248821469) (lf 8781623065464292442182) (lf 17248821469) (lf 17248821469)) (lf 3441023)) (node (node (lf 35736342700049) (lf 107762541953056) (lf 35736342700049) (lf 35736342700049)) (node (lf 4362543137) (lf 7969822184643240591382) (lf 4362543137) (lf 4362543137)) (lf 13429720636300764741676) (lf 8264916047727113371672))) (node (node (node (lf 1105927) (lf 2064508) (lf 1105927) (lf 1105927)) (node (lf 1062944631225090188) (lf 1130531064315183192) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 134704470319253) (lf 1108019656671526944) (lf 134704470319253) (lf 134704470319253)) (lf 9335178535360133824700)) (node (node (lf 96217938911367) (lf 7896026214343152943150) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339772698647) (lf 9002983962463372509196) (lf 31339772698647) (lf 31339772698647)) (node (lf 1008925627905638552) (lf 9002893914660080746552) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3375425)) (node (node (lf 118209782210711) (lf 891797947900542990) (lf 118209782210711) (lf 118209782210711)) (node (lf 11584834534455200006170) (lf 1044916484389994516) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 7315693605) (lf 8781695132953935151192) (lf 7315693605) (lf 7315693605)) (lf 123154966773776)) (node (node (lf 99517413499013) (lf 1130494776941264932) (lf 99517413499013) (lf 99517413499013)) (node (lf 125358017388676) (lf 9002983967960930648086) (lf 125358017388676) (lf 125358017388676)) (lf 16040902830) (lf 100066161770526))) (node (node (node (lf 10268844167) (lf 100066161770526) (lf 10268844167) (lf 10268844167)) (node (lf 1071961176664260750) (lf 1130538762238869612) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48934106488855) (lf 8707745998485074772004) (lf 48934106488855) (lf 48934106488855)) (lf 3227907)) (node (node (lf 1543675923) (lf 7527136373262611120182) (lf 1543675923) (lf 1543675923)) (node (lf 135802505322663) (lf 1044913185855111182) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826971) (lf 8707908139066776682552) (lf 1826971) (lf 1826971)) (lf 3408215)) (node (node (lf 48932092846101) (lf 1130511268542185492) (lf 48932092846101) (lf 48932092846101)) (node (lf 1548349) (lf 7305793440084505690132) (lf 1548349) (lf 1548349)) (node (lf 7986864231) (lf 9076897090125446414440) (lf 7986864231) (lf 7986864231)) (lf 94567664025616)) (node (node (lf 127005875364007) (lf 972868789379727398) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758980235) (lf 972867685371379744) (lf 13758980235) (lf 13758980235)) (lf 139104664330421) (lf 123156577386536))) (node (node (node (lf 11476787339) (lf 7084360464600666636328) (lf 11476787339) (lf 11476787339)) (node (lf 1369129474180055056) (lf 738667307118886924) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 135804116164759) (lf 1153055656032239652) (lf 135804116164759) (lf 135804116164759)) (lf 3277079)) (node (node (lf 117108257235077) (lf 117661971955796) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825655849) (lf 1153022669206519822) (lf 3825655849) (lf 3825655849)) (node (lf 16980386013) (lf 8560262135479863541828) (lf 16980386013) (lf 16980386013)) (lf 3375481)) (node (node (lf 1302559) (lf 1130511268676403222) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 1153049057888632852) (lf 4362592287) (lf 4362592287)) (lf 15638249700) (lf 105563317338136)) (node (node (lf 57728185999397) (lf 1130531062167699512) (lf 57728185999397) (lf 57728185999397)) (node (lf 8707854107422429315212) (lf 1044936275599491104) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 135805928259766) (lf 116559910174766)))) (node (node (node (node (lf 4630683653) (lf 123158187999296) (lf 4630683653) (lf 4630683653)) (node (lf 3020251149) (lf 1130522267014070342) (lf 3020251149) (lf 3020251149)) (node (lf 1089988771796639890) (lf 1071975465952673824) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 2072701)) (node (node (lf 1140973579) (lf 98967589650476) (lf 1140973579) (lf 1140973579)) (node (lf 134702591025317) (lf 7969876222341210996748) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510288981) (lf 8781695105466144456742) (lf 6510288981) (lf 6510288981)) (lf 3178801)) (node (node (lf 118207768879251) (lf 1098963530625744908) (lf 118207768879251) (lf 118207768879251)) (node (lf 101716973658265) (lf 9003056021156922195982) (lf 101716973658265) (lf 101716973658265)) (node (lf 1892581) (lf 8707908146763358076998) (lf 1892581) (lf 1892581)) (lf 83572547584016)) (node (node (lf 87046201075363972919787536) (lf 118757658394656) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115624304824) (lf 7305793441184017317910) (lf 106115624304824) (lf 106115624304824)) (lf 139104127590573) (lf 7084369463003828371480))) (node (node (node (lf 2617434119) (lf 7084306415907579953182) (lf 2617434119) (lf 2617434119)) (node (lf 1433647) (lf 1130537661385048152) (lf 1433647) (lf 1433647)) (node (lf 134704738771093) (lf 7231871364596804927524) (lf 134704738771093) (lf 134704738771093)) (lf 25636487230)) (node (node (lf 783713206245908614) (lf 105564793733166) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 65424633159703) (lf 9076842996352382992396) (lf 65424633159703) (lf 65424633159703)) (node (lf 761939) (lf 8560181064089500958776) (lf 761939) (lf 761939)) (lf 3547567)) (node (node (lf 7896026202252887867526) (lf 1044920335231418382) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548443) (lf 140747420729364) (lf 1548443) (lf 1548443)) (node (lf 16443580645) (lf 8781713147352444665944) (lf 16443580645) (lf 16443580645)) (lf 6346391609265000529936)) (node (node (lf 1026915284316102788) (lf 972867689868099620) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 15436792007) (lf 8781695096670051434518) (lf 15436792007) (lf 15436792007)) (lf 16577880275) (lf 117658348077086))) (node (node (node (lf 11342585989) (lf 112160789856286) (lf 11342585989) (lf 11342585989)) (node (lf 4362461229) (lf 1130538762373087342) (lf 4362461229) (lf 4362461229)) (node (lf 12618104419557713788950) (lf 8560181053094384680996) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3482023)) (node (node (lf 12013723795) (lf 112162400469046) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 7305649321597894688782) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056395) (lf 9076861034940148318264) (lf 2056395) (lf 2056395)) (lf 3391835)) (node (node (lf 10268893333) (lf 1130522263658627092) (lf 10268893333) (lf 10268893333)) (node (lf 4094074925) (lf 9076680871163843870740) (lf 4094074925) (lf 4094074925)) (node (lf 16040927463) (lf 9076897092324469669996) (lf 16040927463) (lf 16040927463)) (lf 7822230214356251344912)) (node (node (lf 1035923583082487942) (lf 1062940781927301158) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 59928551661581) (lf 140748494503968) (lf 59928551661581) (lf 59928551661581)) (lf 1135041812513849524) (lf 98967589650476))) (node (node (node (lf 1155085) (lf 7084369471799921393704) (lf 1155085) (lf 1155085)) (node (lf 12148170899) (lf 1044912086343483404) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571222) (lf 8560118003799113007142) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3490073)) (node (node (lf 954846693886673028) (lf 698139315498287116) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 31339638497305) (lf 8707745986390446866446) (lf 31339638497305) (lf 31339638497305)) (node (lf 15101321431) (lf 1153040265016705092) (lf 15101321431) (lf 15101321431)) (lf 3187075)) (node (node (lf 10551816850382935736334) (lf 1044920335768289302) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 516151) (lf 1153056754470141972) (lf 516151) (lf 516151)) (lf 15638249640) (lf 1245208)) (node (node (lf 128105521160359) (lf 1107986671322202139) (lf 128105521160359) (lf 128105521160359)) (node (lf 183623408467982) (lf 140749836845088) (lf 183623408467982) (lf 183623408467982)) (lf 7986913385) (lf 100067638165556))))) (node (node (node (node (node (lf 1138821) (lf 1474612) (lf 1138821) (lf 1138821)) (node (lf 15637881001) (lf 972885282054144068) (lf 15637881001) (lf 15637881001)) (node (lf 1671312) (lf 1071964470836232224) (lf 1671312) (lf 1671312)) (lf 7986683961)) (node (node (lf 112709673787531) (lf 105564391079976) (lf 112709673787531) (lf 112709673787531)) (node (lf 1482805) (lf 7231862344203410636812) (lf 1482805) (lf 1482805)) (node (lf 53332287348821) (lf 8707745999584586399782) (lf 53332287348821) (lf 53332287348821)) (lf 3178785)) (node (node (lf 1237015) (lf 747682759690207244) (lf 1237015) (lf 1237015)) (node (lf 4362543129) (lf 8707754993589701623822) (lf 4362543129) (lf 4362543129)) (node (lf 193520556802136) (lf 9076861041537218084932) (lf 193520556802136) (lf 193520556802136)) (lf 3441021)) (node (node (lf 8191210140077751713934) (lf 140747891458070) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575599) (lf 1062931982679539734) (lf 12953575599) (lf 12953575599)) (lf 15906726059) (lf 6641584554839210524696))) (node (node (node (lf 1613957) (lf 138552156323916) (lf 1613957) (lf 1613957)) (node (lf 7315234829) (lf 1071965573368102982) (lf 7315234829) (lf 7315234829)) (node (lf 64327135043605) (lf 1071984262045827104) (lf 64327135043605) (lf 64327135043605)) (lf 14020088509751603462204)) (node (node (lf 81604190059559036492267526) (lf 112161729380396) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 9002857885867424759972) (lf 9076680866765797359628) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 794713) (lf 1153052357631524902) (lf 794713) (lf 794713)) (lf 3359031)) (node (node (lf 118207768879239) (lf 137998239006734) (lf 118207768879239) (lf 118207768879239)) (node (lf 864792845495894168) (lf 1153052356020912142) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1990891) (lf 9003074066341757288518) (lf 1990891) (lf 1990891)) (lf 94567664025616)) (node (node (lf 10773348923201055662084) (lf 130852286480416) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 140750441906360) (lf 8560181045397803286550) (lf 140750441906360) (lf 140750441906360)) (lf 1135037413527748780) (lf 116558433779736))) (node (node (node (lf 1630343) (lf 94568603549726) (lf 1630343) (lf 1630343)) (node (lf 96218744414351) (lf 1071984265065775208) (lf 96218744414351) (lf 96218744414351)) (node (lf 8117540287063797563540) (lf 1153012775078117412) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 141304157438144)) (node (node (lf 2214731791) (lf 7084369478396991160372) (lf 2214731791) (lf 2214731791)) (node (lf 101717107957927) (lf 7969669057857863204878) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810643) (lf 1153030368606601272) (lf 1810643) (lf 1810643)) (lf 3490125)) (node (node (lf 31337759301653) (lf 1107970730014720014) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056383) (lf 7969741118750436147220) (lf 2056383) (lf 2056383)) (node (lf 15906676901) (lf 9076897081329353392216) (lf 15906676901) (lf 15906676901)) (lf 6346436645261274316816)) (node (node (lf 10846928735012546469894) (lf 1130538757407031332) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 5973270597) (lf 1153052356557783062) (lf 5973270597) (lf 5973270597)) (lf 8389566517) (lf 95668786282536))) (node (node (node (lf 92368641507460) (lf 6641602578033813061672) (lf 92368641507460) (lf 92368641507460)) (node (lf 4362444841) (lf 7231763265011608305676) (lf 4362444841) (lf 4362444841)) (node (lf 122610110881991) (lf 9076770951952484466724) (lf 122610110881991) (lf 122610110881991)) (lf 3244301)) (node (node (lf 46732801155093) (lf 7896125303430559924288) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515577) (lf 7231952417295469838350) (lf 1515577) (lf 1515577)) (node (lf 6510321741) (lf 1153055657374416952) (lf 6510321741) (lf 6510321741)) (lf 3514795)) (node (node (lf 14563877013) (lf 140747891441684) (lf 14563877013) (lf 14563877013)) (node (lf 16980123837) (lf 1153030366190682132) (lf 16980123837) (lf 16980123837)) (lf 16040911047) (lf 9298113855443775946768)) (node (node (lf 31338833174565) (lf 140754334040102) (lf 31338833174565) (lf 31338833174565)) (node (lf 15906480331) (lf 1062940778772611104) (lf 15906480331) (lf 15906480331)) (lf 974935) (lf 117659287601196)))) (node (node (node (node (lf 1204363) (lf 116560447045686) (lf 1204363) (lf 1204363)) (node (lf 11745468587) (lf 1062957274601717828) (lf 11745468587) (lf 11745468587)) (node (lf 5839167571) (lf 1044943972181000224) (lf 5839167571) (lf 5839167571)) (lf 7047159865)) (node (node (lf 112711552868493) (lf 138549740404776) (lf 112711552868493) (lf 112711552868493)) (node (lf 93091568025198314593337380) (lf 7305739392490930634764) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510288983) (lf 8707755006783841157158) (lf 6510288983) (lf 6510288983)) (lf 3260709)) (node (node (lf 47832447049751) (lf 1130512367516958732) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107974313) (lf 8560262105793049591822) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101321433) (lf 1153056757691367492) (lf 15101321433) (lf 15101321433)) (lf 3359103)) (node (node (lf 35736342749201) (lf 91269867290656) (lf 35736342749201) (lf 35736342749201)) (node (lf 12819226783) (lf 1153011674626949142) (lf 12819226783) (lf 12819226783)) (lf 1941613) (lf 9297915701458217795608))) (node (node (node (lf 11074183301) (lf 1753174) (lf 11074183301) (lf 11074183301)) (node (lf 130303739076749) (lf 1130538759688732742) (lf 130303739076749) (lf 130303739076749)) (node (lf 134704738771155) (lf 1108015258624950304) (lf 134704738771155) (lf 134704738771155)) (lf 9445872513900345131228)) (node (node (lf 96216999387271) (lf 138550008840236) (lf 96216999387271) (lf 96216999387271)) (node (lf 9002857885867424645268) (lf 9076689873965052117004) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441764505) (lf 8560172056890246201400) (lf 119311441764505) (lf 119311441764505)) (lf 3359035)) (node (node (lf 118209782145171) (lf 828747553117241358) (lf 118209782145171) (lf 118209782145171)) (node (lf 499739) (lf 8707538824106122330132) (lf 499739) (lf 499739)) (node (lf 7047258181) (lf 9076897071433748742214) (lf 7047258181) (lf 7047258181)) (lf 105562780467216)) (node (node (lf 95119098552453) (lf 17181138976) (lf 95119098552453) (lf 95119098552453)) (node (lf 117111747289221) (lf 8560262110191096102934) (lf 117111747289221) (lf 117111747289221)) (lf 131407344877742) (lf 94568603549726))) (node (node (node (lf 11208417415) (lf 98966650126366) (lf 11208417415) (lf 11208417415)) (node (lf 855780147877691534) (lf 1071986464089030764) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9003002018649834291348) (lf 8560118002699601379364) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3162371)) (node (node (lf 1187983) (lf 112162266251316) (lf 1187983) (lf 1187983)) (node (lf 135802102669463) (lf 882783596853854222) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827027) (lf 9002983986652628320312) (lf 1827027) (lf 1827027)) (lf 3391829)) (node (node (lf 48932092846103) (lf 738675560972320788) (lf 48932092846103) (lf 48932092846103)) (node (lf 1400987) (lf 7969822183543728963604) (lf 1400987) (lf 1400987)) (node (lf 7449944167) (lf 1153051262549065832) (lf 7449944167) (lf 7449944167)) (lf 6420241635954756255760)) (node (node (lf 100617059377319) (lf 1130511269750145062) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663051) (lf 747687700647411744) (lf 1663051) (lf 1663051)) (lf 134706483601589) (lf 112161460944936))) (node (node (node (lf 1006739467) (lf 6715398561528040243240) (lf 1006739467) (lf 1006739467)) (node (lf 11215908652483279650832) (lf 9002677717688710758412) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 135804250415255) (lf 9076843009546522525732) (lf 135804250415255) (lf 135804250415255)) (lf 3277077)) (node (node (lf 117108257235091) (lf 116561923440716) (lf 117108257235091) (lf 117108257235091)) (node (lf 3825655861) (lf 8781478919489890746382) (lf 3825655861) (lf 3825655861)) (node (lf 8389369933) (lf 8707755023276515573828) (lf 8389369933) (lf 8389369933)) (lf 3285391)) (node (node (lf 1302683) (lf 747682760361295894) (lf 1302683) (lf 1302683)) (node (lf 1564735) (lf 9076770943156391444500) (lf 1564735) (lf 1564735)) (lf 15503777959) (lf 95667712540696)) (node (node (lf 57728185999399) (lf 1130512370469748792) (lf 57728185999399) (lf 57728185999399)) (node (lf 13758931085) (lf 882806686598234144) (lf 13758931085) (lf 13758931085)) (lf 135805995245751) (lf 100067235512366)))) (node (node (node (node (lf 2483134469) (lf 112163071557696) (lf 2483134469) (lf 2483134469)) (node (lf 15772016811) (lf 140750642962500) (lf 15772016811) (lf 15772016811)) (node (lf 16309215443) (lf 140750776483872) (lf 16309215443) (lf 16309215443)) (lf 2072827)) (node (node (lf 918828891648401546) (lf 95669054717996) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 103916265447589) (lf 9076626823570268815372) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973401625) (lf 8781623047872106397734) (lf 5973401625) (lf 5973401625)) (lf 3227943)) (node (node (lf 84023517546408279848181766) (lf 1130531059214909452) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101717107875993) (lf 9076770939857856561166) (lf 101717107875993) (lf 101717107875993)) (node (lf 17248821465) (lf 9002983994349209714758) (lf 17248821465) (lf 17248821465)) (lf 3473791)) (node (node (lf 53328528744465) (lf 138001863180320) (lf 53328528744465) (lf 53328528744465)) (node (lf 11806208975238779568160) (lf 8781478923887937257494) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 139104127639757) (lf 94568200896536))) (node (node (node (lf 1543626759) (lf 6346436652957855711262) (lf 1543626759) (lf 1543626759)) (node (lf 1062952877763674252) (lf 1062968269717995608) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 134705007239381) (lf 140753863868448) (lf 134705007239381) (lf 134705007239381)) (lf 25636552814)) (node (node (lf 6420178585566483398790) (lf 100067235512366) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 65424767508519) (lf 9076770938758344933388) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311374647448) (lf 9076680890955053170744) (lf 119311374647448) (lf 119311374647448)) (lf 3408193)) (node (node (lf 6715326495144419672198) (lf 1130512367651176462) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564861) (lf 1062930883167911956) (lf 1564861) (lf 1564861)) (node (lf 7852564517) (lf 9003056061838852423768) (lf 7852564517) (lf 7852564517)) (lf 1179664)) (node (node (lf 125906229502117) (lf 882795697320525860) (lf 125906229502117) (lf 125906229502117)) (node (lf 125358554259588) (lf 9076770944255903072278) (lf 125358554259588) (lf 125358554259588)) (lf 131407344877742) (lf 105563719991326))) (node (node (node (lf 11342585991) (lf 7527136360068471586846) (lf 11342585991) (lf 11342585991)) (node (lf 1071961176664227982) (lf 140754334613612) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426915254295) (lf 8781532974780047196196) (lf 65426915254295) (lf 65426915254295)) (lf 3260675)) (node (node (lf 10134659219) (lf 7822284278442500816950) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322647) (lf 1071934784021987342) (lf 135802505322647) (lf 135802505322647)) (node (lf 1728715) (lf 9003056044246666379320) (lf 1728715) (lf 1728715)) (lf 3424599)) (node (node (lf 48932092911641) (lf 891797948303196180) (lf 48932092911641) (lf 48932092911641)) (node (lf 4362575925) (lf 7969876226739257507860) (lf 4362575925) (lf 4362575925)) (node (lf 7449927719) (lf 1153056760107286632) (lf 7449927719) (lf 7449927719)) (lf 6715398548333900709904)) (node (node (lf 127005338427527) (lf 1130522264866586662) (lf 127005338427527) (lf 127005338427527)) (node (lf 15772246155) (lf 1044925280483049504) (lf 15772246155) (lf 15772246155)) (lf 134705544077493) (lf 1376296))) (node (node (node (lf 13624270987) (lf 7822230227550390878248) (lf 13624270987) (lf 13624270987)) (node (lf 1369129474045837328) (lf 882782497342226444) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 135804116066455) (lf 1153056755543883812) (lf 135804116066455) (lf 135804116066455)) (lf 3375385)) (node (node (lf 117110136316053) (lf 138552693194836) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825655833) (lf 7305793436785970806798) (lf 3825655833) (lf 3825655833)) (node (lf 14832804045) (lf 8707836088069808390212) (lf 14832804045) (lf 14832804045)) (lf 3408249)) (node (node (lf 18144022421519) (lf 891797948437413910) (lf 18144022421519) (lf 18144022421519)) (node (lf 532543) (lf 9076861015148939018260) (lf 532543) (lf 532543)) (lf 128108541542568) (lf 116558433779736)) (node (node (lf 7046897705) (lf 1062950677531951160) (lf 7046897705) (lf 7046897705)) (node (lf 7449698375) (lf 1062950674377408544) (lf 7449698375) (lf 7449698375)) (lf 135805928128694) (lf 117659421818926)))) (node (node (node (node (lf 4630814725) (lf 1572928) (lf 4630814725) (lf 4630814725)) (node (lf 59926403964965) (lf 1044943975603830854) (lf 59926403964965) (lf 59926403964965)) (node (lf 1744981) (lf 1098997064119549984) (lf 1744981) (lf 1744981)) (lf 1711436585663037532)) (node (node (lf 2080514063) (lf 7084369473998944649260) (lf 2080514063) (lf 2080514063)) (node (lf 134702591025301) (lf 8560172032700990390284) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287332377) (lf 9003056034351061729318) (lf 53332287332377) (lf 53332287332377)) (lf 3211569)) (node (node (lf 87421443301511) (lf 140747891376140) (lf 87421443301511) (lf 87421443301511)) (node (lf 106115288604825) (lf 9076842997451894620174) (lf 106115288604825) (lf 106115288604825)) (node (lf 1925349) (lf 9003056051943247773766) (lf 1925349) (lf 1925349)) (lf 6346364587667236257808)) (node (node (lf 1351717) (lf 138003205521440) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151800) (lf 7969876227838769135638) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 139104127393965) (lf 8264961083723387158552))) (node (node (node (lf 4765048839) (lf 7822176178857304195102) (lf 4765048839) (lf 4765048839)) (node (lf 3154436111) (lf 1108004263508508699) (lf 3154436111) (lf 3154436111)) (node (lf 134705007206597) (lf 7305658340891777351716) (lf 134705007206597) (lf 134705007206597)) (lf 210014640652350)) (node (node (lf 783713206178758790) (lf 112161863598126) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93696104730989123407855654) (lf 9003074034455920082956) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 761931) (lf 8707755016679445807160) (lf 761931) (lf 761931)) (lf 3375437)) (node (node (lf 7896026205551489900678) (lf 1130531059349127182) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 2056381) (lf 7231862348601457147924) (lf 2056381) (lf 2056381)) (node (lf 15638241477) (lf 9003074076237361938520) (lf 15638241477) (lf 15638241477)) (lf 6420178585559972954128)) (node (node (lf 1026919682362613892) (lf 1130522264732368932) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14362927238) (lf 9076843001849941131286) (lf 14362927238) (lf 14362927238)) (lf 16577880243) (lf 123155906297886))) (node (node (node (lf 11342651525) (lf 116558836432926) (lf 11342651525) (lf 11342651525)) (node (lf 3154485265) (lf 140754334629998) (lf 3154485265) (lf 3154485265)) (node (lf 12618104419557713690646) (lf 8707755005684329529380) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3547567)) (node (node (lf 14161207443) (lf 116560447045686) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 1153011674090078222) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1663131) (lf 1153051259327840312) (lf 1663131) (lf 1663131)) (lf 3318163)) (node (node (lf 12416393367) (lf 1044920335634071572) (lf 12416393367) (lf 12416393367)) (node (lf 8389107765) (lf 1153029266679037972) (lf 8389107765) (lf 8389107765)) (node (lf 16577798375) (lf 1153055660864077932) (lf 16577798375) (lf 16577798375)) (lf 9297969740255699828752)) (node (node (lf 1035927981128999046) (lf 1071947981182058534) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 12249124504285601153092) (lf 882796790993436704) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 1103514964915290292) (lf 100067101294636))) (node (node (node (lf 42334217707533) (lf 7822239234749645635624) (lf 42334217707533) (lf 42334217707533)) (node (lf 16308936883) (lf 1062926485121400844) (lf 16308936883) (lf 16308936883)) (node (lf 9076770979996205891734) (lf 8781478932684030279718) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3359007)) (node (node (lf 954862087250813074) (lf 698140415009931276) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3825639465) (lf 8781532962685419290638) (lf 3825639465) (lf 3825639465)) (node (lf 15101321375) (lf 8707908145663846449220) (lf 15101321375) (lf 15101321375)) (lf 3219847)) (node (node (lf 855771350710796430) (lf 1130531059885998102) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228243487) (lf 828744798566613014) (lf 4228243487) (lf 4228243487)) (lf 15638233256) (lf 138548666662936)) (node (node (lf 15637749927) (lf 1130538758749208632) (lf 15637749927) (lf 15637749927)) (node (lf 183625824419854) (lf 891820483057057824) (lf 183625824419854) (lf 183625824419854)) (lf 7986913369) (lf 105565196386356))))))
set_option maxRecDepth 524288 in
private def p23692 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14cc1ee85949d2b1a4c1394b31857a11645988e729d27059c748c02300d13a3e29f8e74800300040884e75887639d2357c7110d5e0cd2746c0d50292108c00e80ea9d170ad47394e8982ce3a1e01180649d0b16e42fa444f82ba01a2225c44b098e113a741c55f0aed1a760e582750d271a743494e81870a0b6c19c839c8ce3158c0ff857a85331bf4338429585320a541a945958b0216526f3c5611bcd0b2616483529cff08f405d43f3805a0fcc1da42d185a20b541a9457b8a7e15ea719c5591c6539f616681de890312042d04e7b8b7218a42ec4e79842e0d4a73bc5b90be539d601883b69ce7156c0e641fd8ac607f2377c43b01f916de0a582b503de044437781cc88d315946da85270b6d1196234846509c139c612081ca8903149c2ec447f88fe133c2404e6f80a63782736c41108f939ae2dc85490a5139a62a484391c41399e15e8dca9ccb05841e1c04300d10b8e2b5804707850b86170834105c5044e01b817702251bce11f81cb014e1a5c336c6f30cd9398e0048005026d372e2a9803d03992dfe06a8147056a0734598c1150ddf1a6433ac6ef0ce92cae103806a855f01341e042ab855e0ce415545e380a6372a235c1230a0211f209fc46b077904ee09f800d0275055618483050f35053e0a78b3317e6051c5c1414f82aa2cc40a78b2a82ab05540a48b7e8bbb035c07d45a78bc614842ee45a58b4e147c2d24e618a9a070272fc2d9059e0822219c43309c139762c185ae9cb701c40484e598b72176a72bc5490bb5061619e833709fe061272ac38d071e078258ac38b05b52bb658a8aec9ca7035c09c4e518a3a147c2d74aed95d62bb43048af0962b3944307860b16293946587860d1639393e24e87769c9b005c11481a69c9701c405b4e498c2e191a2fdcdb90bbd17de2fb85250bf5391e2cf86429c8715b40f0471b870e375a35ec343046518ce3198e428d671c6c19a86bd0d65391616087150d531bec3544e438ef606243df4e41859e11ea71fce3f032a063c3b44e3f8eea06243db4e3d80e2024a71dc1730125170620985c09c7301c405c4e37849e16ca71ac211002138ce15b81cc9c630e1c1ce4ce599ca182c3048cd099cb33943078d469c5f159c2d64e2d84f60d4a715c6010bfe3322714c5690a51389e0fd85690ecf01140ee475f840208c23aec7670ebe17143ae47678b8e17243b346a18de61a8234ec6fd0d393896006800f0171388e2e288768da31bec3684e21804e0eda70fce050e6d38762ae857691b70c1c17b88da97cb15cc44346f98e0e184c32dc65b0df12f3e5e78be503ca2f5a5e7c1f303da2f3a70dc04300c938660bb873a9c2f15742ba4e138c32384a70ac6670d19384e2dd84e09c230a24298801b0351383e2ea86308133060c1c785b2812f025c00380989b0f0e346c34e0d82da0dec08481789c1705b41bf80a502f538262e885cb0a5118961b085910c491ae637286e70d71060e0b781828937139424d85069c0f117436b86809c0b1df40c487c08c67065c0c88768874f13ec31941058c2e18c431985b90a8614a207fc0ff001204121d2c0250a960a7410081be80db0e9c19b83a480d701b4002806a8ca700c41d946518006194c3284e0380e60fa404a4dfb80a237ea700c50b1bff18f46fec70f0dc119ee37d867a9bf711dc2b583c483fb0b2c0fe81de9bf314c40d3443f886210fc2704df78a7a15da6fac28306a532866fa8c930c0e32826fac60f0c0a32626f9c27b05b92c7e6f98b1f162e183c5794df39be62c3c3028aea9be7181c3018aec8d5b1bbc3564df1882213826f7c20f0461250e4a2894309c137b62a6803307691a2e37f868a9bd711b41df4de98ac20f026f3c46d0785040601782a3020101ee0b9807a9bcb01dc05c4ddb8ade094233fcddb0cfd36062d4825487fb0ff4341c65d0d051b366c086cc9bc7160c2d64de18ade0f026efc56d03bd377606b81369bb71c443704dd981de03d40084dd7841e09526eac56f0789374e2b781e09ba3104422646678de6199a364c7110d9119be377866e8ddb1bcc3764dcf8b7217626e6c6170c65372e2b781de8da71c44369465d8cba1b3236cc6e70db11b5e32d86d68d571b6437386aa9b930d946d24dc782de05cc05c4dc58b8e0d7c3114dc3841e09426e0c55f0ae936fe29e85db0a4a15d26dec51d0be915fe2bf86090c162fca2bfcbf50c1a30622bec57d0a3a15fa6ddcbf9183e183c6144db98a4a149c2d64db78a3a147c2d64db58aca17d26d9c55d0af936c631d8daf8e1e1c026d6c365073936ae18f839c9b530c6c6b64da785ca0d2412c4da39b460e5a6d2c20f046d368e6b4863c9b4318042ff8bf29b3f0f542704d9d867609426cdc61706da167c31a4d998bfe17f460c46a78082019c00380b88cc3198435382c09b130dc46c44d97835a0da41184d95816a0612351c7050d45364e207845c9b230a4c6c64d8f84f63636107836906a5362e38186b69b1309e41604d8782de04840c14d858a7a15d26c1c549076d1aee34485b58dfa1a4a2d9c5b30a4616d232fc65f0d7536063788716817b010405e4d7f82de06126bec41108911c0e38287029af7010405c4d798d6a35de388867e9aeb1c64342c6e70d091c3e388870e9ae70e746b8c33905b935be18c8d6d86c60e726b5c369046535a638787110d69359e0b6837502f1) (q (ReplayFast.packedGroup 6 0x341c1168bc30d1e078c0f981e503e235346518cdd008a158c06780d116462b047488df7006e01bc5bb8d5d051a3a32000c0370cd60a6400080a68d1f341c00f853901c6030406780d116462b040378221034e1a343338080845b341c02187611a81038e6a0822d1a52038c01383c71a0d038e6a080e3045a34a4347873d1a9a31c41e38d070a7e30bc75c8ac1046a088406487268ea305740af8cdd05122dda39ec7510e7a3ba23a8c027079a341a39ec15f1c351a3e0718d41004a1a3c6a6860f19ba080477e468f804a038c021820500cd19be0f981e503e2353465181fd19b908b607180431a8208b40138d07079a092e6f48d4c845b038c6a0804300ca057c66e81151ddd071e01c823f022f154c34e4115808637a2071cbc301c62b040108115164600dc3378d29008e08b46a68ebd0dfa01940338ca308a2050c0f18207047e337415a81c70d3219d477f8116845b35040718ac1022a19bc694868f0aa6328c2a78d59045a3ba45918bc314aa294c0fd824b066e05fc70c8c2e845b011c0108a5514a6078c0fb81f300c6178c66e8c7104960c4411681b88d1f19bc694868f08a23a2a347c66f1a52011c5e18115164600dc0718ac10042350439e8ca3047e07b40e586990cea01940a183cd1a0e1a3c0b2844319c91cf63378e6f1a5119be0718ac11a8200841e5866f1a991a3e6178ecd16ed19be1e38d070a7e3ae208ac0e31582008402080671a82038c56080410042045466e82071a9a19bc1e58d288cdf1d846838eb90a3a0aba08ac041004201940a181e300e22f0c307860d1a9a35740ff853d194600f415a866f0d3219d42ba8561002234a40698455022919be73f81c681d307fc65140e3978635040718b230ec603a410082051ded03a639e876303c6010403e8c71046a005c11087611a0e009c03281430ea2337410381651a9a2ddc6fc84a101aa1a3c33780e88ea3050c0138751088618346ae475185ce31c45bb80d505121d440d182ab0d1e152433783b7083e03aa3b1c04100ce009c6838761879a0f1c77a8d4c8e7b0324617472182ee1c8a38fc1df03ba06fc16381bc843b15340df40e3818a01f45e18d4101c6087423f804700ca00940118c71046a2ddc11081490e3d087625584950e41038e062809b00fa2f0c6a080e316ee008c0b28c2f19ba0e540bb87610e860874159c365073a08961a18236843b03145e18c2f02ee0e543a18f0318e2026c528873d044a08741598da9037239841028d07079a3532159c36f070e0e1439f874104860acc31cc6b30c711d860bf81811d4e0e242808763091e1d82781c0c5013601f40cf8221046a1cf63a98ebf0e79038e0a180c500de2f0c01b80d5002a038c7818c7104423c1604086670ca93c0e5e180d51a820e946ae8425000603a2780c54d03793bfe0bb8c2e9dfb010c0af80629df700940dc4e8d803a03540018e8c9df33a6c6944ef79dd2353277acde91a513bce337868e9de3009c0334eef8c1e3532776c2e705c20ad44404eeb8a2e3582774c60f19b93b9e2da8e7f03953b96126856903c13b8e18a839c9dc309ec1524edf8ada077276ec2830b813b6e10b85289db303840084ed78a46168276ac1eb0dcd3b4e1c483a29da3133c2234ecf8aba3b2a766c0d502253b2e29d85768c5f13d43174ec989e2111a763c0f101c13b1611f81ca9d87009c760c53f07693afe1c4817e9d7b07fc02280669877157c73b46ff8dfe313c0f68c3a9d770ed41d9854908913a9e27f81808887110c6c14e8b808e0efa715c0470df9383e1ea807a9b4f26e44dd84e08d370e2c6d346598cb21a6a6ddc039047e154c0e54d958a7615d26c4c5450769310e6db8e16966336e47554711871a1c1627f8d7e8dff07dc0f58c42800719bc00146fd8ac20f122dbc5530b6d1bce01c86f28df705bc75346f1807e2cc22bfc57f1b751b9e01f8e8a8dcb17f471546df8c2e383a0bdc16d02f51b761748d8882fb05b40be417982da05e236dc38f1b291b1e37386e48d8b1b9c363467d8dce19f232cc6df0cb119a636f86688d831bc436246a58df61a9232bc7050cad0cd638283348d631c1436044c38e22130a332c6ff0cc9193e37e864e89871b6c26146578dba130a19ac6b10669000e32b80028cab1954001464f8c9e000a32cc65900052cae0b48b2a9ce700fc73945c18c321702726c5351c990e9e30b83a69c2307d47084dad870e36b26f5c0511bd503860b880e09acf064c6b3458d8c361632318c6170c6118be30b862e830305bc0c0418782de061a0bfc16f02fd18d630b863485b3013c16c41fd809e07f26e9c0531ba5366e27d8d9a9d730fbc1da4eb786920d0c16e4eb5882211e2751c119002108ee0fd8ea2846b08d419d823a81c7038c0b54eb38ad60f0270cc0c71c313ac60238eaf8ace0f026c7c5830b410fce2a283f2858f0e2c6c7424b83f6011471385690492092c1634e7d808a07ec73e4ead898e11e2163c1df058e0d4a755c5650be53aa60138e649bbf001c05d42d985b2377a753ce5502fd04fe2b5813e9d4b1b8c367c7050d9d37560298dd48883036c2704433888210ca73dc5431cf53a8e16585e29d4301341e24e7d8ada39f274fc58509c13a460b28e909bcf01446f34b7f807a2dfa74ec4f708913a6e2b08e99808e0f0274bc05307811bae37f86ea8cd71bf43354533844e) (ReplayFast.packedGroup 6 0x1b2427c4ad0a311eae1648403114e228c457889d09de1b061be85e91b6237121cdc65b0e0d0b2620183850d820b2428b83a300da0d941b3831307351c260128068873716943f58f0d104a3bcc6a742c9870a033c3828d6d0d82100c6a186410a220b241ce833906760d9441285a507361eac3be884f19923c4c77b8aef0e11213e184830110f2213c5778b209e27332c779c59110691eae20183850d8235b406787051a86190428882c9073a0ce41b2833b104a0e6c2d287ab1e261c047798591199634cc0fb8f0380c21f5a779c70f1aee211c1c18f030c7a36047794f1389de18946e2889c8f57218c1c187ab020e04a447c83bb1e0b179c31d845f0db31b6438c47ab9e220184782439b8b4a12ac1e8839b0f56125425088f911ee04a4208847b05be1b162b58e9887371df43f584ef0b22189436283df100e01841e687d705fe3352164c31507360b22362c6c50e153c3e2a581ba873712ac3be42c988061b040678d4307360c4c1c287051e1e3c343e08b0f1e220b24165820f192608fc3fc4f0f88061b040678d43062619041c287051ada0e4c06085a5106a3c3c7868b0f1e220b2c1678c931a7200e42ac823f0d3a079477d8c609e1b15cc3eb42c9946a28cc1648f109a870e141d1806d06ca0d9c18a83131e1a14642788f071a853c465878c1902ee2eba787c85d1082211c2b985911a653c3627e87a91a87169441a88251a76350c2c88ef69e170f642704f098ae6222a783c4ab09421e9a3d4c4ab092a1ea26b6c385061a35b2782c573111d3be620188248d830e1477c806d073a145c32085150a2215f419c833b067a0cfc1b18365019e1b02781c38302fa18ec77fc1070bca0b7a360c4030e0a1b02590c5b31162227446980a50b5616445904aef839e093a360cdbf03fe01740308ec305b60b7412785dd0abe112c2ba85210be611d427083cf0e121b0442e88bf11e6233c3d180a50602171c57847098b66211c7798ef5113a1e5c1808aee8d8320d42c884ef0c4a1c2436083df075620aa77cc3130af922262b988889def15cc4364ef58b56225a779c0a5112d3bbe05288c49dd701441df4ee9870a0c541d04ee78a721d82772c15d1ca53b362a08ebd804a06f275cc1f10ec1341629e853f1a093aa62ad81ca9d2f012c7724101887a040273fc501030539c60268eae9a0f15346834b23805e2c8a000c177000139862a680330e3d386e02782cb03bd3586017854b054606fa6aec02d076535662b48e969a9b14c43b04d41870a36a2694c5270a3e177a683c033076d119e233846109c119be33781a899bb0fbc651c43b0ca531c62a68bc2985f14fc5e144438062110a5e1c02d1d712dde2ab8e709647080c2a08ac1853606fa528c28b14a129562b082ae94a314dc0d4468f84f60b7a337cef301d514ae2b781dc81c71a3c0f1866f01c614ac66e816901a201aa347c66f0042038c2958cdd02d2294469480470d1d294e022806894a319bc071852b19ba29446a680d116552946337802101c614ac66e816914a2002c022804119462c8c6dd86950d160344035820118e20f2468383ef0766025421d821b16ee006c6fc4a518cde0084071852b19ba05a4347c0d100c919be34781e30a5633740fd8ca30cde2f0c01e82071a9a154c1008c711582005c1108df90d1216d47628b230082072c11e80e302d21e560678ddf00c91a3e3378bc31582038c2958cdd02d201ac06080cf164630bc03781770d1e011c0228d291946156c37981ed0afa3532347c0e30a5633740b4806b019e2c8c060866f17862b04748806916ee009401b8c708cdf2b04071868f1d52341c00c852b19ba05a40358e6501820094638866f044214e43b0868d0cce033c591806f01011a3e2958cdd03c6080410381fb18e2353465185310aa61d8434485b51b762c8c07180cf0d1e37ac694476382c2386a295c52b1ab2294c3ca857d0816033c02b8b231bd20fe4694452b94a6294465181eb0f2a1d8c2ae857d081615d410280d1019e14ac6388ac116461d8401c86bb1d89294e77580e294a31e4c3cac0e31a9a182c6ae8e691a0e1e541e48d288f2b1e547378ca28f2b35343ca81f70182033c5918c2f072a071a3cacd6101c6145c20547638ec635342a785511ab23ac469447638ec6328c3c9c1ff0af91d8e2ad8ef88ec3005c11081a68ea3007414481a88e7b00941028e648d1f00fc02180e302c201940038013004a00846388ac10442069c335cee70d11073601e82b5039915e62a581be849709ec1c582de8347131423e40e381c6011c0d1824a845b03dc6be40e9823a0382071c22d1a5203a463880e3040a15040678b230af215741fc8d58891f010c0af8068853315040de423b870e35ba116cd4d034703a46388d410c12357430783a519b903a607180cf01c6030459182991786010c33780d1158230bc00b822101d234a46f48d4d1bf21a2434685b50d4236ec13b8ca3072a08ea074cb2301c60344560806f0442005c1168299178619bc02180270182350401d83cb1a9a3b0c1ed80830cc619a42da8691034e068c28d87511d8a03a4034423b8476337214cc1071646067c07180c11a8203445608235185e08840a68177006e2ddc14c806102ca33740f88395106e3afc43442998f02060475385010f2a123c3c9403780de088400b803701aa3c12116c0e31a82))) (q (ReplayFast.packedGroup 6 0xed2308c5e90c761e9c30846a5882a0382341c0d1046d18fe2f3863a82fb02940be46398462151c0df462185221a9438386228b170d9478a44eb882211ea271c5c90c2512fe13c85e9038a0afc35487151a85117e27e84b10a310ffe1e883fe885303dc15443fb8e161b1c28343e384021c221f0c08f046d0f7e2768dc4879f1a0c1ff436f89fe361a197c5ed04f218e2164c38f16410a3e248850c843f0e0c31d80cd9aea05ea03ec2c910260cbc0668403043e0d941f0807d051e107c25f832f1e2a3b4c03683a305ce0dbc42783cf0dbe0f8a147c82509d620aa03ec21f06ca0cbc201807d019a3c5476983a306de0a3c47788c110be0f4405283de851f087c1b28403065e0f8403e80cd1e2a3b4c1d1836f079e01b417386df051e213c1e883e387c6213443085e90b560eec1fd43e387c6029445888c30bd209e408782c18776125416086ab08bd0f8e1ef83fd11850f7e2f485ab0f2d0f3e47988f7118a218c1e8884f014a0ff447c407d843e0d94197807d07460336320883480fb0e241c3836f065e100c03e864111e6218c3618eef07a210a203ec389070e0dbc10f836507c20cbc201837900fa218c42e8dcd07a20eac2c7858b07bd01f610f806d06ca0e1c2d9838906de0d141a1841f07c20cbc1648403079e01f4066808b076620941e884e31dde37342c783e30b171afc387858a89c70eac57f43cf883e08c411b854709c618fc1e783d111e6188431884fd053a384c2ef463f87fe197438b858b8bd218fa271ceef074a18c21f0c32f043e0d9420184e30a2a13c427a8ed31e2a0e8c47b88f310c61b0c1a183d107563bbc1ff86cb0d620f7c36483e0865f0b2419784e30b161b3c40946c980fa163c11b458b865e145403684f10a260c6c18c8f070b150cbe10f82c908060cbc36885170a22229c45187a911ba232c42a83d11b8a0e2438087050d92026c05883ff0b5622da45fc5ab0c79229e451816d0706229c3d488cb11c237142f38db0914f228c3d488dd11960f446e287010e1e130c31e863b081a16a42d585e5116e11f423c8387041e094402883c103a2178a3d4c8a30d9f1b3c6a146d1865e087c1b284031e2a1ea21fec10f07760ff40be43fb8da20fea3d4c36507460dbc3d488a389de20923d4c3790c7a1b3e40386cd8e26187e3818dc4865f0cbc0368319043e0d9478a857d0b663c341bc8d528b1715f47868d3a865f0b241978812885318f436683fe865f3be410f836508060b2428b8511065e0f442778d430e261ac436788a310560eac25085c507be10a42c7840d07c22824503807d09c201e611b80790b160f62197c81307a213bc1b285e91a861c4c358870311461ea42e1861f0c46163c1978657081a111c14f82a30d7a0e72451c3a91146163c1ef47a9888a112c206841101ee195c3d485f7147d228e1d48ded07c201f411a428f843e0d9416484031e2a3b4c4278620843f0b24201821f0c8220d41478824891313b42e28622851f13bc3f58ef70c49087e10f83630592100c78a828f09e21b7c4278ed30b66188424488e310c61b0c47c83d106f63bbc2f6879787fe1b46366863e8c43237445f88f110ba10061bd85ab077617b4052863f0d9a1002244c403051e13c410f83630dbe213c78a82c90b4a17dc24485910da2356a244c8a31dea17a46b143798b561fe2147c403043e0a3c28984f51df201b418d83191e0e15f42d28f0d1a663bcc3f5428f843e0d8c78a82c908061e5c24488dd117e23bc47883790b560a3c2f686d90c7d12261648403043e0d8c78a86210f2e20d427787eb0b220f44409882f10560eac24485eb0776103c1ef845b0da61afa3cbc4030592087c1b18f150c4213f428c848509621e5c46e88a711e622fc477837d0bd20d842d584ed0b8a18fc3d1cdaf0c451e5e3d188350b22228c3cb88a906fa17a477a82f70b8a18fc444c6130f4f196c38a47a38b4a16cc6ad86c30da313bc2d58ef5116e18946d78d428d8716ac462462186c6185c3188dcd0b9a174c2e1858f0b460ec429185850b0617d42ba862109fa146424284b10da21b0c46e88bf0f4617a42d582f71aa2338418c88888d870f4436146d19182237c3d385ab0bd20bdc6a88ce106323c22361c4eb07560f7c36186d10852103450b84e08c430ef431088d111ea23c446183ab0bd216ac68548d18bda0eec6968cf3117e22b61d588c08c4322dc47085e71a59087e1648403043e13d432083670c6237342a185a30a4e148c2c288ad0bbe13d430b85f5109e0ef447085e70c4122b610f864106ce100c27a86311b9a150c2d185270bbe087c32084f5109e0b2410f83670c8213d43188dcd0a86100c2d185230a4e17d41be8f150b060ef478b88c3115a23442d5820d06ba09e42f48a589e2f0b2410f83670c8213d43188dcd0a86100c2d185230a4e17d42c286170bda188252cca590c7134b62d583bb1a593c561c383a28c430eec51686210a1e1eae24a8d188c4f0e1c12a46218a32130621784e0866b0eec22f421f8592100c3d5862711ba233c10f88f2851f0eec2f68489081e116a10fc37d06ba09e417785c71a861c4c3518703051e188c31084c1043e0cd2313c62710693c4e2f6863a8c4f1eac40383610b2213bc16485c70c4e3bde380870f1026350e1be85e90c75213e27e884e964302c438248af896613c428c4879863e) (q (ReplayFast.packedGroup 6 0x1bbe0b886ee91f7350c6ba8e0c9133293c34f82728f0b090474a8b7681d70b6c0f582b510dd000e00180ea8e8b089c13941af82ee11543a240bf817e00dc06480c7008223ea05fc037120203140208924806f004c0728037069e0cf405f8231035e3c6a05fc17102e63cdc00980e5006e0cf41a2816f017e1e1406489090442241c78d802300be253c391871d031a062c0a987350e5e22644de490982e205cc393890580ba00423c2c01301ca265400980e5006e078c3c280bf07b600644c582211dce1a3433389e91e3e249205fc901017e3c8c47d8909018e2412484c01301ca00dc483c05d1e3502fe00980e5006e0d3c1a2890904aa094405f89069213004c0728037069e0d1478f8eaf049e241e0ff88fc920b0cf41a28f2311f61ca4121823f1236241c71388ff873a1d5247ec9091e5e24523c2c0131e36039401b805d080d193e3c2864f07920f3450d47859406282c1e58a068c9f28cc50f40e58a8a009c0724037806e137c1a7833d09aa133426d816f1e36009411889b7123a1f1479c8785120a03243d68725019e016c494817707920f344b68da70c9e26f23c2cf1b067a0d3c0128231136e1f140118785044223f23c2c91d136e0cf41a78f1b004a08c401b816f1e8224243c2806b07920f3448689111d5e02fc0b088fb1c3223fa3c2c037069e0d14067805b11f60f241e6890d12223abc327891b04aa23fc12181450f0924764db8f1b006e15f44dc8901132a0884527868d0d42247475780bf134e224c49249b9804a262a4dbcf1b004a00dc2be89b31bc207cc4db83c913711f1e48e8994806f15f448a817102e61f1c78f893d1e863cc401b895f0046004201bc0c5136627042b481f1006e27cc70d897c94670f1c5194f438afa24541a78171067a05cc0088025046227047a0c2210f891f1e2be87c71e3e0d3c1a282550afa291c791852b127a0fe450f47c7948e0d3c0b8834502e6276412882410f8e3cdc4d949b7941607cc4db4f399e72242279fc98b03e2264a79ec98f0482269a79dc17102e6009c0084f39844226da79bc02500213cd6110874e90cf0a2c4334765867a0d141ce4203840615f23aac75b0eca09743aa4e159c2a020a799c6bb0395095e0178256817f0d3c1a2817302de02fc6edcddb055d3cae21c83b09e3b15a42d64d4d8aca378a527c1f31a99258e2c18e28859b0b342fa486b8a46168a331c1770ed1193e0b8816f08da04e20d5c54501cb0fb41da40139e360cf41a7823710d624640138a0f004a3c645278f2b144600944e285390046258c009806f018a00ec393808100b6198c334876d0c9e1a4407281aa949f3abc4358f1b004a271478c8027141e24645278f1d1dce1a3435088931e573c7c4a04f29819200da78ec34f068a078c0f281f313ba29142b181dd055e09524f4c06f018a020a44cc517074521ae19e834f046e3c6c4358899044e009c0118f291e3a254c4ca80c90e4e017402d87c50eda07940f881f3028a27344f48a0b03fa25ca794c4cd09be009c1fa8f2a923b26641e489a09133009c012802312123c6479989151e5223f44828909067a13341a584db123a0ab422688989e673abc797c3c912193cb628b84049e5314f470b486b869e0d144358255019e05cc0b7834f068a21ac05c82549133109c14688988d3f1a2c34f4f1d804e00944db4e638596398a508c56f055d21ae19e834f046e3c6c7988a111e3221ac79188fb04861f6a435c4cd09be3c6c01383f5067a0d3c11b8f3114223c640b9816f1e5221ac726868d0dda1a8429988931e3a24c2449c243018a09ca435c02702e605bc4db83dd112621ac121805d016e24a2794c0271e523cbc4db4f2983c6009c0f981e51e5a0f745058f331399284678c80271236137c26683f51e522842799c56303b93cc60128f1a9e5f0f74796c5ab11253cae1138f2987ba1f8a78ccf291e322462794c221044e2712793cf27048608fc4ef4f2789be135426684db12563c9612089429e4705cc0b780be9e430dd41cb49b39e4207cc0f689b29e4327040f289d89e3f033c6e34f1d819e02da78dc17102e6004278cc22312091b7e27c836b0dbd39862b780531cc106460cd81909e2f15142a1844484af0a8c12b45d3842a09522e6c5cd0ba614a2784cd431bfa1422783c38d0a0204d40c14ef98a4a14742ef4ef7871a04840bf4ef58a02048c0c04eef8a02048c0c14ee9871a04c40bf4ee38cfe1432709c4d709a211f26d8c17b1b0319fc284419183221eda6a8c58507b110ae207848d0855095e2a581c084a7095c1a182528c4b139c1fd86249a5b073c1704d0b9c261072590c3dd19711e9e0e78eb704a1138e31d87a705f6138a52cc38704a1076e2b681da947f13a46e24a178832038247cc3871b5523d6011806691e70d9c3208ee891e30d9c32083a291c72eec0bb8b1891c30e0c31e48df8c8601b246ec547037923461c38da88d6717a413c86b30c75232e06d85bd8b7a1072462c6130f4e18ea458c09b1b01213e278884e8b5f15942d741bb8376152c2a38634914f0c6c03648a389de1892148c331052121560e98b148f53179c3cbc3770c751c1e1c28ee288bb1b6422e46d186260e72367c5e90c251b2e1c1863e8d87022c36146c98ac615d2361c08500211afe2a283b6873713b4309839b0c451ac60e182be8c430d7c31046ab8a92) (ReplayFast.packedGroup 6 0x841184a0b841e093c6e1809b0b52282c0bd4a1f808a077a50dc209008a390a507c0230555282e6ba88e0940f0e3c6c64a03891a364a4fdc133030127de1ad862293e739244d849ed8bca24424efc12302d5277607b82aa93b30c4426a49d5807a3cca4e8ce6f08fd27362f1847e939724444e2cd7502f127064888eff02f126f626384d707e922c647088b102f526e61a082a485730ae44a949b7823e3a8a4d9c04100cd269e0d68208934b05ac0218066932705c413e8d8c816b02d44c9439b8b8a12941cd479f860e0bcc3cf499586920cec1534993816600424c7c0ed0021262e5fe8c2d0c1e308a4c1c2a7055200bc0de422f845e0ab24c0cedb06a525f613f83528bf3148428e85f8847308e4156497786a6084c294495b86d2256a4b9c1831afe012405d4971808a07624b7c20f06d2004c6c8823092db027c0bd495f935e0b1a4adc23305270a4c1a94957882611124a9c65f072d25461c683528c23043c0bc4239869208e21fec37b07f916de1be8610838f07b40e34537807a16da26fc18909bd091629b8244928f00e4762494386fa3c4a4a0c047124924f601f8ea8927314ec682493580863b92498c1ed1b7524be1c48704925733942fe86050c06333a36dc16f0db524a60198f0092470814766491987123bba48ac4e70a1524461c1863a921b0dac07b85d5055124260e78b14857335dc3878179057218ea1e2c56b08e20f12483c9131222138247fce0702f1000e0378015000523f6085817890ef14246fe863a8f8f0e2c577478382420e3416d473586b612222a1c453158d0e9e2cf83a6858b150c4b142c3858a0cc41614721804e01a2364c04301ae057409e44818a861202337c6290a2e190a26fc18d0e69091614681a8817f109c1468876812305dc41c40138026011c390408b80ca019c0b48208802719bc364808b0122004c072824509be00dc3e38043008a1e0c4e8890d133225dc2a980be8f8f01044844783808601143e38551079223f44e680bf12e51b2604580910026287c337824509be268401b8915008a010402189d9127a25f42ad80bf80de05dc379408b802614ec36480130a76385c048834f068a094404580411e4e241c47f8783017e0d3c19e874f0e92081411848ff817e0cf41a2821b0afa015c10388fe920f004c045800504891e0e02b857c848b03441224779803e14e40d3408b8026022c78d44df8182137a3a8c1930ed1022e00280370a760fc46ca85230b46022c1f884068e8314e43a846ef87da37b2331c5670b6102460488012845f00ac117464f80621bba26ac12902d5096649e80c3122902463318091069e0d140b7877912320104022824f04b2015426a8971125e272c0638177047e1cfa26ac91904b20154048834b068a1de402282db00820014331833d073a193c494816f02ee135426fc245017d13563a182f10e81096648c8047008a0104048892309aa241c12c84df07f2277c0f78a4684b309644f944d59232011c02089230122135449789ed07f227ea26ac4d50ef2246402384db03c63b2c2af8483008201143c1892983d624aa491c345123201041a780451c6d1e0e48c8047008a1de4331816f09be193c1dd817702961e0a117c547045e06f248cc03703c62492429c02100211de60218721926200da331c663131e01140488f311e7d198e04881eb1325193e0f5896e89bf07ac4e8425983ee07b44e5424587e238ea048c2450122078c12c805b1e3509663318066848b02440af816903c60104022804700aa193c26a84db08f60d3c1a2834b0a763b3c741825905ca1c84122892b13a20fe44ef424589be24d45168a271436091415e84571169137e26a84df099a136c0b7877914b6269c4a182bd08b205dc429477987f224e44a38455057a16ac45a4721924625dc1fc89828123078c0488721008a010c4b781ed0afa25f2390c1e3006e0084068806281230244337c0050cc7008401b42039c7e1c72048c1e30cde034401b80450406151c0df829b0121080e0f1857d1365024633780d1006e011c02280cf01ca078c26684db0a8e0e940df844d0122198c4a881ed0406257a331c10703c6135426d816f096e120c74184bb1202145c0a28663129502461a2834f049e00dc01a810709aa136c23d80910e42256c49c899d047e05143b74721850e1c8449a8a0312ae24340378e8c8e431c841e389528e4311540a487788cdf078c035409189b6133422384d5020e11ec4ea89d1139a254422a842302921e92009c013012201044a042998a6e0a34337409180260244021898081230244507891902de1c8414c805700250a6604d829913ba02445078013000a0d3c19e834502de24a44b680d1049e08dc4d2823f1e0205dc78c884292db05bc390c721134924a60488a0f1233030449489190186269214cc045002502460098005069e0cf40208045008e010c4a089dd144626042ad83c9078e291451b8091040a0a6411b8205134a05bc0688b2b13ee07ac70c4091930227741a7833d02e625b448c80d1046602424b6c9c5134a05dc03780c303ca1bca009c9310025253e2a48f2a9263008478d492980420fbc71d492581a20084033405382e205cc0298010923b0a6c224491b818202f2327c0e5008e01ac0b4864e921303940238931079224d2295c0530a55241e49e81ed125524064d081ed131d)))) (q (q (ReplayFast.packedGroup 6 0x1a461798f388cd313fc1c48182889f010c011844e86970d2c1a282da8a37005c11089e91f5619a428d86911d713eb606084069f57251c4f486670d2d1a4e01f824116ee1a4c1384fa9808201927d3c4d709921112477c8a90b2223ba7d2c4fd09d53e8e27b84449e4f0034793439f86ca0e7a7d0c08f04690e861b183a09f3f12a4286410982120dec0bc4f178c8218c26bec4f1095a35f274fcf170b42186c74f4f5984f23d6246fc31b11bd3e761ad850910ee1b8c37487030cbe27dc3008396885309ec18884289f371be44fb4f9986ca1c1a7cbc3970d7214327cac50308153e4e28686b91ead3e462cd85d10c693d361ab8f4c9f1f140c32583a69f1b12442844f8b870221da6b9c3131ae523f60c588fc9e970c5c7a548bf870222fa122c01b04890cf61a780130b1e0cf411b432f86fa0cba776c1071dd9138e1bb84e29f131dac24987d29f0f3e1c3d64dff9bfe14227c3c18d0ed53e16153844305493e0e64b8ae104822c4a7c0c3610c4503a607680e891fb0dd447e402d805a0eca7bfc36b0c693df61a08337054d3dee06d80fc9c030ddc70044df8a06137a13ec41504f93de620a81408b8309fc2e0495182de25427bbc5f508f103a620c80e88fe31fc43f082650fb51fc6135825f0fe13dd66f683b10ca615241554f73972a334415e8c7a8c6717ac5db402d806600b226fc63309be140c319872289bf137c38e4ec78bd220424d3c36b0b9a18d23d2c7a51e410236046801084fb09f476340e984fa03a2260cded0981173e14d89a68b83173c2e044c1888e0a8c2224437886e13024bbc36912ed3dc63e681930f593dbe27484e510591d463a88f6f0f6e1d460cc87509edf06343ba4f6b983215446064f698a8a0ec24c7c023131e01a27b3c023055936067b5830505e620ea422cf6910892fa601b84e08f4b0d641ad87ec8e9b12a43a64789808e009403341799b0205e23a6c491093a1e9214bc02513650a4e14b829284731e24179878a805b0da401680310471012e1a4833b05590126024804b1a0906460c8872f03261c8a3a3c7470e99269e6f6829d08951d6618e89a68ea7090c11f8be88e9b1d643a9874d10d11d66448887104d21d6264bc243047e325a3a3cf670e8d212e292851d0bb11d0e3a1884b04ca09b441c47438e7e1d0c130873a9097212c131883c908b20f4425825b10893db6285867f02f50256038802101293dae41e82f510a11d3612d825f0e993da67b4883904ba20da7b4c26104ce210a3a7c3751b611d1e3a3874f04ce1d227b3c26b04ca09b4432474784ba09843a3475384c6096c3a942d3859e0c8a142c2d3050938f60108e3c9d47001c7514f2f82be060a05cc007000a02e22dfcf2f144d0a1606e85bf05093d2e08d8f4a8b6f171c2db4f65862a01b225fc10f05810bae1758381097d3d061c58f409e3f3c7c5234f63883203841a684e08857039c2154e37870638dc31f469b81361a6a4e5c38b039e0e0c48489cb05b9363e6db8d8e874f0db41d34f6186da0d4a7afc00f001a02ea505c1cf0716282a6e1c1cf0716370a6d1c3771b453d76060840a916335dc38788b09eb7190c2c546d1870a1b426d5c3891b553d6608682c087470d941d14f5786ee3d327aac6b50d671c3c31f46b18bd21ac233ec67d0e311a6e08385e50b521a6a358c37d05de09e40b68911043e1acc38a809b04161aa4358824e826b0e3409a4f53807e196449e4f4f9e9e1f1a7a8c251062e3d3e1a489089e9b0bec1cb4f4b850224226b9c1cf071235ca160c37d0bda0b02522cef7024229143c14f438462151c7a14f4983a6093a7a3c28106a53d162a081be9e8700940df4f419aee1c3c4e0834911613cfe2a082349e730dc41cb48b1870622c279bc02301f518461bd86109e6714742ed421d80660872798c53d0bb53cbe004800d00c500a6015802905493cae1c7839c9e4f001407e498386d6260c31a4f2384aa09440258e389e3f002c00280949e370e0c0bc4f1986d6175427c86349e270e0c0bd4f0189ee0fd426b844c9cf339e401282a48aef14f42ec85250aed1e7e3cf881c9dff0d8c7184ee58a8214f41554ecf87e21692491c92305553b361288253042a35ea765c5a90136094a762c3bb197503364708383019939e61528e8303792af630d8e7882633834129412b826204ac0084a979d52013c12742bb86fa244415d817895272a4c54b860b15792a4e30085fd152525f630c897c9d530954127856903bd37c627b8df09d47001405d4e958b7236f42ec46d98db2116a746c41909c112362f68943091a103c086845c93830e0c6bb870f13813a0e152854b0551254613d895093070a9c2a389829c93082402281e092db0e0c4b64e3b804603f271bc7190d0a23f21d0c3a1054d04d62808135030d38662b585f49c1b15b42fa4e07871236a2522ca4505bd37866828edf05bd36ee26284469b4f192c36f4d958c96373242ac041008a093a092c12510a90e7e35e839e9b27185c1b4895b0466133414e86349b230da40da8a2287430d041d049cb8bca041c4e54a2d8abe28b42fa4d8d8bce087a505c3831415341613d82da99cb060c0248d7e95df190c1d14137808604da563c5e9043d296e1a48230948f00840324a458ada012c0ee4a378abe17d24e2c3831286043c4e24a33870218fa516c5210aed289e021813c9447) (q (ReplayFast.packedGroup 6 0x7dc5f946ad9ee21f52341c06d073a0d9c321466389ea3c5a029c0330006014c730427584ea29320dcc1b91d39130e0b4806887ef08f4331430b808a3bf416580cf05cb3aa44b842cd87ee130a154c6190ada0b320e3c0251cc906e60178ac0835729342fe8a6081d7145c048c6170c85000e7dc81c706a20cfc012800303563d140dc821d037e151c0488a21122603ac341806a81d70114021897913a6010449b84d3068e0d3402a8169061627ba048c1c7035608740128f45068e000c02084d30086061c0228f1d01a201ac0758a0d012225d2075c34706a2093c1e483c7127e276c51a823f02d203aa0d5c347000601042698043030e01147dc81c706a20cfc154806b01a21ab417283c9035602447db892881230d1c1a8824f139e24cc4cb823f03da02420d5c1c7035625d2172cfb9000601040228043038e0b942be897e85cb1ab430d861905ca276c49685410a5215741fc89e085cb1ab41a38351049e186c30c84d3069a1364373893f0a8214a42af855d05ca120c4a4881d12891b9e356874302ee08fc37347438c3618644d185410a5215741fc89a88dcf0d1c1a8824f068e134c0c387b08d5b0d1c1a8824f09a6061c49b89d312f2266c11f81770f610aa61a380030082134c0218187008a3ee430d83510c320d3402a82a9126e274c4bc86ad14421504294824f0abe08fc1728a2f057a1d5c04f88488d5b000c0218fb912f201144e98041126e01540e384d3068e0d3418589ef02d22472185c18705ce07bc15a82db0e96027c41d42a9800601540a18287068e01040218045038e0d441a6874307960f244aa82e705b625640f782a90dce0ad434c874b0d5a093c185826510dd0aa619f834d12f60aa44ba4959867e0d344eb89cf0553059c1544955867e0d3448e816902ce27ac154ce69055124767dc84cb09b2244c4c28d07074a24723a1c00300aa01040218045038e1d0c0e3857c8e870d1c1a8824f09a6061c49f89db12fe08fc075831b134605dc3a140eb92fe276c1a3834d01d627d2001c1c7004a019c1a884dd0006242e4928e188007071c01280690286019c7dc861b06a2137430c833f09a60d1c265834d09b200440698e2f124a033c78e8287131e03840af811b1cf23a0c75482370a5225c407289130006287451a8907141224ec4f889d70aba325c00c806f1f79000e48589d3121e24dc50289590072108c001490b878e242c49989cf12aa27ac00a8fbf80de08fc7dec1eb1ea53ee60e38025008e01a43c4835109ba2504067807b00223c740748e8a9e3b071c1a8833f037206fc2a382369c5f399474980e0835706ac4944e19819e01ea6eec0c11476033c49d89d703da00e43c24c7182ee268a5bfce6f05c928ae30d8f1c93c717f44f14a158c3238620d5c03306a20cfc0d546638c36198a0d5cc71035608da2f9c46f0be510e621c85d89427186c71749f98bce22d240ec2bd08b220724b2c33f068e185c1ce86448f3f186451b41c783c607e41008fc3038e1e7c3628965069a0d1c16d84d309b211ec2fb498593e20f2c4f74965804a0cfc1a6813f142615346838e6908760aa40e0813f142610ec7348551069a0d1c16d8351067e17dc228896513f2163c7e249658c16278c4b28b7f1309284e2a8834d068e0b6c50a83c912ea273c4f586190c2e182c2fa85f71426147422885d916fe10f44aa4a158aa20d341a382db0c32185c4f789d312f217dc2288b7f12b2182c2fa8a2b0a3a27fe21e85d8913f11f4745481d848222d23dfc4b11d151e7e100879f1f851dee3a8877b0f7e062c40e479f867e0d1c1ce86170c8a09d6500860514c9071e0e38deb0402071c6fd8fc304ea071c1008dfb13fe3f0a0e3c35103f20d1c01282011f86078c0e3889f1f72134c26c8a1508f2159412885f10a9a0ed402184dd067e03945e1839d046e07044cf879f00ca03a40918011017a01ea3cfc61700c23f1c20186450ea21e7c500499f93360f2c4cf4a15804a071c44f8d070ec610ec7de489f80860cfc1a3834d122605843b1846f1f8e0b741ce8ddd142a0f244f789d3145e256444f899a942b0cfc1a3839d069a0b7450a89cf13d625544cb889f856e3efa0e3c025068e0d340e382dd113e05843b1813b1f8f134c1a380cf1afd3ef60128351067e0d342a683b51cd20aa40e0808f1f6f039411b489f869a0d1c16e8351067e244c2a68fb713de274c51782b701ca2f0c1ce899b144a08dc4878395044e227a7dbc3cb04eb3edc4f841c7838e244c13a8fb89227244c1e483cb1411244e50e83cd140909d628e856504ea0d441a38251067e0f241e589d713e228ec504824101ca2f0c51c839d133e08dc4898395044e224213ac9ef0c1e28720e3c551004a1d8c06081c713de274c7de8565145209042fb82b103921a5c3508275072a266a0e3c3c902c212e401287630182033c2018ded139e27ac4998997072a071a7e2cbc3046d3f0e1008205067e0d1c1ce86170c8a29327e0c56b055d3efe1ca81510f393ef630c85f29f7714742f94fb98c3618642a685288aa315442a989d293ff183c30189fe9f6f181452049f981ca27e251cc0e514713ed62ad81e5128e1aec3bc4f1786ce3c5a7d9c04503f6019a335c66b0ef13ec611181a69517088c5454faf808a00940fc80669f3b144c2334f6d8a9235f279cc37709d23e7275cc4e91ed9) (ReplayFast.packedGroup 6 0x123e11180eb090728e4489443989ba134c26584d9133e244c51e80270a92110c2ac8bc312ba0f6c483801b1f56032449d80cf0e4d0d364e983cb0792275c4e7843913c50b9600181f303da26d2154c0bf03f60c2c24782a900d605a42a2891285530d340fd894509b2123c070804506160aa430d835109ba134c1a380cf1216004402d82e50be614ac24189130a2e12e22f9c25503aa16b2172c04506a20d1c172448f808a07ec1a883470596057c2478e6312e2325c035430b83f62514022835109ba0d1c1a684d9004e3bc4185890b1db110e630c86170a9210e22d7c243051a24b22bdc1f303ca276a2acc4cb09b23aea2a2c4d309b239f423e8dd4851b137426984cb09b208fc792427580060d4419f823107e62e02122c351068e39c46ed41c98b56230a0d5c2070af906a6167811581d611ea05fc0bf149a15f405f8a4d040e072205fc0bf146204541e58a42822b02fc5188003139214c40e483510c320cfc30b811503560aa44f383c9143239a40728a6114ae08cc11182451b6a0ac473986950d1606a40d289690b8e172421d88aa848b000c4e48a5704460d4419f823313ce0d1c52f82510482225a0d5ca65017e28c42b883c90356286208ac00303e6272205fc003139202fc08a8a4d03d209d208ac0bf1e9225a40f186c514ca000c4e4833f068e132c1a684d90ac237dc53082ad051a15ec50c844d084e17fc5218de70bd22dfc46440bf839202fc08a8a4d0ac2081c2bd41ab9cd206aa08ac115148602fc00189c90a6209144b481a90d1a1bb43628a651426297c2ac83ef0a8a24822acc571129e06aa2a2c003139214c41ed83ed14ae08a42ca42458006272405f8115148639d421d851d0a8a194c52b83db048a248400b82291c9a0abc346894d0cce27a2122c0bf022a337452141a98006272400d86190c2e06a412282871cae298205fc1151486072400189c9017e293402381691d62297c1fb89211d3215bc4f3824110ea03244d843f781a2291a145c0c510e902fe2b08a19022a290c0e4800313920cfc265834d09b2011c1038e931bee25a41568a61089a02fa08ac6c509a61364242828b1432045423e83cd1c56293208ac6c514ca180c08a8a4c85171b14145856107ee2992145c6c514ca0a2c1fbc60314990a2e30d861907ed09d673789e68393280400189c906a2134c1a3834d09b207c40e48041008a011c021894d049e279c518898905b608fc15a855914ca120c22c88b4839328040e48275051616bc00189c903e20cfc2658617069a136435e8a61054e17cc33881ff1d2621ec2268e228be718641a3834d05ba0b6c2af85f28d7b000c30c833f0c2e0d3435e428b8006272430c8617050e0a2c7988a608b5f09d40e48003067e186430b834d0b5e1af629e86bd1e6116be3cf8a65140218045304275949a072413a813f146216bc73483c9143116be5268a010c1629820e4c1c913ce39bc5218a310c3618641e583c7149a28642b183f78a7e14a20e4ca430006272450081f1039226241fb8a311daa1a5434585ae87ef0d1c1a681c305b628544c481c31486000c4e48a0103e2134c26c8a6508fa115c37e82091dd907265218a01039237ec1fb41c99402290c0e486950d16000c4e481f1146216be00189c907960f1c5268a19185e03944908e4d14ad1566001861910de28dc50d43f78c0e29920e4c003139207c430d81c9146200fc49e8b771c6608f452f85af14c9072600189c903e237ec5328559056e25540e483f714bd3d5e011804302ba01927a4c00313923d240f88a009e93078c00189c903ca25144f34049882212b422240298716083c13d82c7132605cc19e8029002201247a44937844624da44cc34906760a9243ac1f304422262046c08701191e1e43a878b05f61e1a43ac301060e21d24a4c9490f913d562a389629aeb1ebc0c6876c8da722fc6ba8e0a8d1f0d5c7c9424b8622092a31bc4591819138e1c6812106221a3a22dc5e709c50cce0588ef6859b179c20784e50a0e1b8438786d30c7618dc22d833305993d16058838f1bad3c761ab82f9072d3c5e280897a9dfb12442834e91893a3c22741c36511f131f64f78d428dff1bfc0f881f303ca31f2732cdc509220fea730c16902be11fa5c0c3511701363604f8d8c9c5f36bc4514e19871a060a6ddc0b1026927fe1a08da88d7b27fc15243a38d7a0e8a6c5c3651b5525ee058897a992f02c47544bb5987230b42fe8c369703000c119495380060d4419f82328d731ae41cb471f8a0e187e30f86e28e1b1b84286462180061c7a198c2fb0b8e0d6c6e286210e1a0cc44a94aef87122bba560cd8b1e412ace1bb83571eaa3d5a504c3410d05281622c8bb493eb13e422349f184f60c341c282da93df37f428349eb8e862e0a25fc279097d27860f981e5192526a627e847a932f16b4129426f844209bc77345358a6a3ec234fc38f1ddd02060378221010109be34f826e931f1aec527498584422aca4bdc38f1afd25e61108fb492eb1aec5284959871e060a2c3c18d0ef9160e2c1858704a921ae28e886a92ab0adc12081c89293039c3e84945808a3a4249bc5350dd61a2c2c981a50c3a0a1c2ed4933882236ec275491d82be289a424c4ff0a3110a62ea8428903b009c6c1474b8ae621023a1c7431702115c60a474388aa114c5c446ab888e1aac22446e79832))) (q (ReplayFast.packedGroup 6 0x1a2c3b085350ef2294454080e3043630d41f8886b1b09072e0e58947039a08f456c8b890082377c3b147d58e4214fc01f81e501ca30bc0718a811c9a1a242da8b771c2e30c2390cc2b0ab607940cf81c307920f2c6048c210df21c84013808b149e01043448ad90b6a251a390cc2b033e070c54083c90796302461086f900420fbc049808a8df3156c0f280d1019e2a0456c8221002e251c7d58fb50d2a0f6c604868b1d8637e461546cd8c162fea356c60f17f5160e27485c70df237121f5c3150bed0d561da83b706a70fac1f2842d09c10c2e004800502790a0e0128a5283730e9410081b883a705c4361833c80530e2c107824f03a60c2c6eb82830b5222543e386cd067a0d4c1b2858300520b2409a8ef70f9a1f541bb87e91f1237fa014c20f0f8e1ab43d685830716083c12781d305060c2c366833d06a60d546eb80290f8e1f2417d88431e411ab61c5820f049e074c141830b0d9a0cf41a983650f8e1f322c1c38b041e093c0e9828306161b3419e835306ca375c0ea87c70d5a0b243b5805b0e4208d42c185ac8e4336dc31046ad841e1f1c1c58dd7049e074c356897b1dee13142688db91b6e1c8412a83f508091b361c58dd7041e093c0e9828306161b0c0b8835306ca023c01485a9112a1f1c3ec87cd0f9e1f241bb84ef0d9a18f23b5c76b0f5a062c3e6430b8716083c1278a2b1bad0a0e1c5833905020a0c361830a912b0e2c107824f03a6185c1b688950d8605c47a3489586da185c1c5820f067a37d4185402986d200a2116c4af045922460b78a068a5b14b42ca42ed85da3d6213ac4ad04e90126278804888530dac214487b83f6251243ac4fb1f2121be0e18eec805b3da4016474f83261d3a149c0030525210e7a086b48fd313a43ec47ab882a111a35cc6b90a110f861b6859f07c11e7e17782c08b5f16bc593823f194d1e5630b8f608de31bc479042c184f20b023c2c5ab1865069e00b8e15034d1d4e3a987848f2300f45bb8c311cce309a3c2cacd04822b5a3abc36b12a11cfe25889de8e4f057c0b4847c858b0c3c16246fd89fe060a378c6b51aee1c3c33346db83ca07cc64f44ed89da17142458f9a8d7b13a40c9835b05f62b046e245558aaa29fc113822314e919ae27489f68ccf3c4c76588e08ca71c0c51f45fd895217ce2748508893f127c14645af84860904572457b988207b4630455998da07b4622455798a2088454a4555844e08845ec422d8baa08b22a8c5611d410b160e78df284ab09544b1824e854f02d412a402984f600a430c800317020b141534093801600140494545871223c2269c1f9143d0d46005800506a1132e07b8d7c891f0eec3d5448797f62fcc3018bf489070e3c38244398216124c0bc440d871e02c40bf435189fe26dc0568180869b14f46e742cd890e0b32172c20f05c90c2e1078dd705cb093c6d28f5504610b7e27f86da859f10342244083844e020a154c04d077d0a36272850884eb13f475a42458aaa07ac4aa41d98782148c1ec41af819e26ca0d4c0270765061e76f82df03b102fe469889d0b22233a040c0bf0102259208ac56303fe287a075c15d0bb9020605f81ab01d6020451080031386134c26c81150082033c0c3814302be05a40b2897f08f628d44b080d5078e28341858ef113b615ec18b86f10bee292a0c3c0cf0082000c4e1806b07ee01940f181fb122e001c01389db044228342ad803f0cd50456510800313860d4419f84d3068e24fc01d8115030e034448b8231134635fc11081af0352145c51a83c7141a0c2c4ed824f0af61e142d98a48835f000c4e1815f02ca25fc7948960830f045449f8a2109a60d1c26c818702be05a4797897f146a11ec0d789a2830f045449f800313860d4419f834700d607ec4ed824f047e061c02183f7122e08c479a4187927e134c1a3897f030e31c439f4115822a24fa040c0eb0356091449f8081022b031c4d1408181d606ac122893f1426292400189c306a20d1c73782510af616bc4ed808101a204543ab8a150bd2292a040c557128e1a5433280031386245c00b8080848b134c26c82af0ad63a2c13a847d02d2091213ac15f048b091413a40eb81d602fc15484d309b21b14146815f02d2227a146c351068e284c1288275008e0fdc00182cf1322240c4c68927051a0a2a167c4d3068e185c13a8d7f0122191403e8e1e84eb011c3ca41a99aea1fa208ac04712820c5c1fb40eb817e09d415482e500060d441a3834d03520f2c241825101d627944e389ad14822974247803f0482145c3c2889503361a4a075c0bf069a0aa4172827503520f2c24180eb0bee0454237891308723774021815f004e019208ac4d309b20452075c0bf069a0aa4172827503520f2c24180eb06a20d1c12883cb05ca267c4eb84391476090416788648907186426984d901d629046da8e411d5506a630c84d309b228bc2418db503523aaa241c4831336274c1a884d3068e13641288a290482219416785f709961e440af816908f5132e4cd84d3068e12ac50e851708de22540c1818d10850b3e2698347059e0c4c18b818311221e440c58842869b02fc1a680eb0c062872241c0031376185c1118221144a3b3c487434d817e0f2c1a680eb0873000c4df822309050d361e580bf05520d3413a855105ca000c26589bf0bfa10e2265c0eb017d09d613a80eb1225) (q (ReplayFast.packedGroup 6 0x9c6c4492d82e23a32493c02707e1240e4818089002124861098236922f0dd47a6432386460fcc5f9402f846e08d40178e348f3301dc1ec43f38f320fcc48b479987e60c1c17d8798922f1e7418088c690fb0bdc43e42b986ee1b8415c86e88347131c0d149138976308a481c9030021243e1bb8f1c921738d403d4907843a15e422249039c6a383a469c00f08323c2a467c12904952326374865f1e99224e0938892916b049c023847a8a4f0f6429385230be9228603287630082060244fc501071e35fc0c1812d01692276157872c9127047400848818b9221be6a185e905de222223ec6c508f9214e2f48e451a85141e253850690871b1473647e99bfa3e7a3eac1ad1b2e08d431489948f532704370404f809e093a06ec74d01b91e9e2ce85990a511e8e2f488d88f3717a4440479389e614442c94791808605021efcdaf07bd1de615788b48ec317a445047218bd227e22c1c3010b051c7e38789ec89070e3c2418183023202d237cc3d11c1602942d583ce81bb12d4611404f81ba013a377c5ab1b4504f618386b8809f013c09e46af8b563802335c37f014a3ae21cbc6b50dc21c041cb85f30c1a19aa15dc38302da35dc38782bb0d5d1bae13d830f13951b666a18d690d21025e2fb80968d9b0a746b546c1861a3bfa356c5851b991a662ff86228d13017c7a58059002119fe1ab86908ceb01c402088528c3f187c2844671815a02a4008466f871e02d40bf4613815a3ba2161c5e70c2507160e282c28c270c04309466589ea190428c403f89fa00fa304cdd9002216d61d784468b2b17546cd4593810213822c0c3b5009115ee7e0847a8a73009c29ac04700c914ce2f386d90c7d14be15a8c8a8a570d8c71644d38142027c42644c393c215ea117cf190baa08ba015c02b002112061c581cf04a21bc41a482e713950a3e33f828e88db165c29443f385e60bdc177879a87e32fbc5fa83c917e10cc627a8634855f13a4360428387160c4c3d3427186ee0d6c79c84e9072e181c30687a30f2d090e22b84531725073610a807a839702c412941a797262e642298b94834b034471e419f83f20a0a084c18d0211044627484a70e3d028e03781a6812f17a4014408b8bce00a2041c7350e02014e38787a8807f1044256847c807b13ec31a4033804a0822014c029010630ac0198c090792305402383cd01163082014c083185600cc60483c9182a3ac46188047079a30840cf8bfb007e2f6c01280290d2a1a6437586750c1630e461a866f01c614cc540892501a20fdc0fc8e890ec6050c5f58b3b17120ad401e801d01aa044432880a3043d00a60418c2b006630241e48c15007e2f6c012819f1d62011c1e68c2100a611b45c4879117d615bc7d781f9055e134c2958069049600a477d4053810630ac0198c0907923a2c60a403f833e2fec0198c09010630ac1e48c15012e0f34610803f02c2059c5c48b3b1c221a242da81cd00a500fe0198c09010630ac1e48c15008e0fdc5408083185600cc60483c9182a3ac4618852f007d067e0418c2b006630241e48c151d6230c402383cd184214bc0b483f715020f8c5ed803f8ec200fc110868d17d61a842b78893055e2b6204bc0831856154c02940958c521202045c1f3034a00945ed40838afa1e4c0458bea8067020c6158097012a00cc0418c2b1d1e30840cf844f0e8611fc5c4803f17b62c8c5fd81eb10dd067e0418c2b0117081404540959d36020c615408b807e2f6a041c033088630d43058033088630d40418bdb1a0e10ec045408381062fea045c6091841020e019887b007e2faa029ce6f17d500ce0418bdb0066014c56c819f1856022c7348c35012a06ba0d2c1e303ee069204ac2010d99022e0cf8c2b1842020c5ed8095074a022a04ac2711855022e3048c348107014c56c819f007e2fac61580271422305404a8bfb03f606ba029c05317b600fc5f5819f18562cec00d8083047a090c618819f1856389c5fd808b012b0f2c04a40c5804e0ed2041c28b01062a02045ce6f1829020e013803f17d607cc1f980e30a6a088c34686a104e603045e18fb30a92022a029cb3b0a9a014c00a8bc31501014e2a680331356020c0fc804500a6188460a85690395020e2a6819f18562fac49886950cca03946f68bc301c60f6c54080c500de020a138c6ad1841067e0cf8e9b1829067e0cf8ad9167630bc5408015012e30bc540853f0ab600fc5ed86ef1bda038c1ed82271f56078c70e81cb87f230c20d2c4c317f5067e0cf8bdb006608140d7419f807e025e3388bea8117022c5fd4095984239a4045c60b186900fe01f8c15012a302474d8c2b0a62079475880e51862038c12082230b02022c56c89310d2a1a5c375868b0d4216542c98535034a09c4277801b0661022e01f8c151d6230c404a8c0901ca038c2c08e9b004e011c0f2819f038606bc06782af0412022c0328e8b0a4a14740b2815f1c420ed45c484110f223a7449b8694812b025c56c80cf012e2b6400f803f182a079452a8eb1185602546fc86890b6a1e445c483cd1bd6308204ac21b044608840718a8107e2025204bc01f03962a0401c803f182a079475880d118622ddc34a868b0a6a1de4071821b07e2025a0e5c039007e30540f28ee70d1216d45bb8eb1186100fe390855b007e07943ea8c09003e14e41e38c210df22cac5fd81cb0d2a) (ReplayFast.packedGroup 6 0x1f041ad84e9106929d614e845101bb140c32580dc94bb17dc7638028853b0a7441740dd8dbe037224dc7df1d221f9214ec29d0ff229d446f822d1056297424d4a7594a2161c5288a658da61fe2530c37f13d9277e02d89de94bf13a43e14a5380b6004214ec13d053a207c335c1930f810a764178a51053a19ac51aca35106919ae3fc866b10410a7652887f9053a294c52ec4a9093a1df4116882a94af13944154a5394a6029441284e70e9d294e052874f09ca097441585950fd50a763fc8a5114a612a424e829d0ee9294e7718e0a94a304f43e04a47894e31f246fc50311bd2826504890c86f7043c1bd456f862204a42f882e10ade11fa4f7c9ef0d951ea63d48508948311640144a3d8c9a270209ec13d0ff1276e2928f32827b04f440341e18a3a07823facea31f511f4e3b881970e551ade35b87e68f47291c367c5e70f450a761168818827b04f47ca8405103e0e2428186cf053a0e246b787eb04b61f5a367c3630a062bba35bc25b0fa513b624886b6893713944ed439785ee1b3a14ecd9b0b3e0a747d0413d827a201a179c2f309d90dce2488396827b3e541b98405027a29043f783930a06350c38c86c7147a1fec6d3849b0fe928f66a187190d8e13a428347218bee1c84014413d947a1dbc0cc83930a06369c3fa84e5027a0d6451887da947b1dbc0cc8a3c949b09f407880df1d390dce1b98f948d6309843eb4625892218921b9c3930a06192c1b98a410d6229262fb85b31492292e2d985f71d8e07246b14a498bce291e2d58d62948b124424e88289487139c2488c7c94830e3413d831100c229121b9c3730809279e2f38ec686e70dcc1c985030c960e9c51f43738efa0dcc0cc89e7106928fe12e87ea904722fc71788228d63016c3584a3d946a1fea276c5eb09d928ee248882e946313ec2cf8a309473008472d46b39f1a1acc3704a3788b2305a51ac4e904e1270628184a70972308a2eec0230bb905f61bf817c8c1313dc30442c7871627020e9c617112a0b1c05781d28c5b001407d407989c218b403c46838426138214ec29d0d0528ce2cf808f046a366c1d282b28d633bd407486708b13018473c432f8b1238a2106c35d041a0cba352ca2507810a0614080ef0d4919861c386b083fb36cc0fe81ca866b125419a427f893209fa196c32d0cc128c61b58d949453179446746ad8b361ab2444c3ab195915ee2bd8ef484ff179c4448a3284ab0d2413f8254865f16ac1974993841e28a238fc71f13251e8607487a094530ccc1c78061141927861ca8cde93bf015400847a1841e1e82076c0ed01e600423d0c05913c11e3e18b8f4e836b34346a283cd1aa504ce0da8010825b1c140c28ea7068604cc09689de8e3713c422442f18f1e0bc43d040b981723ea21deca29077918e638d8f23017218e2517c0291b32307c3018c28826311ec23f84171b6a04c231ac36d0b3a14f431a4a2b865225bc1934a29855228962b38e6f04a51e2e3ce82f50f1523fe249837d0bda117425e887686f70dec2f588fe88bb250c086845c94071c5436b8a028b07124c2c14a218952187a50ec2150021134e269875a90a3043408588508eab1fc43aa4a19861a3b8206ec50301b9201640280e71051285610a896e88bb17b422e4a1393de250a508c6c90301160e2f38582941b02c454b840c940f27bc4f1c94314661fba35bc9ef14651a661d58818887317dc04543978bce3e2a1adc37f087109c61ad83771e7209c41cb86b70e1e1c0c34c879693af06644f146e38ca61b8a295c52b048e27c24e6c9d70e5904f61bb813c90c7140c7ad47c7908e164443145ad839e1f1c12982170b5a3ada4c9c70f1aee3c6c3338107139925be1c58e2c8f0f02ac057801085fb0c9c6c08bfc82ab0ca45fe878705fa05522d6c5f10b591b0e4c98d930b1e1674009896f12fa1b0c0578254925b24b40084a01831a1ec24fcc5d708951016281840493ef12a472749ab806226aa4fac1711ec5214e1be8852845f0dac117452b870a14aa2fec18d0bf9243e0cc890e858b0e2c16242939b5a083c1c3833d06ca0a4a4adc95312b510e60c68438854f0e3c153429980360a6228dc1e50a35279e27489e693db02946d849e980f600424f3c35b027b12a409e42138422084c1ec49e58ff6228c3ed49e389520c1c7cb46af89ce1aba4f0c6c31b2d277e361823693b70e042d589ef0c79275e2548c7c93ab175422649d38412009403249cf8ac211e24e5c92b1a6d018e4b1899f00c527261b286d0924314a43d389208beb17d423f454f949e153c12089d487470d941d1462d8c5a16647854293852608c24e3c41113e9270e29d8f3e937f14846de49bb937a3e8a2fac4170be922660d688991b2d26d6208899f12c601924d6c21100f526ae6c484430c69268e314802e933f009c011844692c7010c02384ea8b4308dc4b185a0933739bc36282e0932b30640f68be28c73083c1b286391b91264628e8ed6931b303460c897f879230024b4cdd31c8611fa4b2c093148d258e11b8547046125164a28c2c92c3127440c422d89f208b2016c3b10a9200b24aec07709c10146208847900a239b21c8c2d7072125562b0847e92a309943fc46ad89f6269a082c6ad0209253e6bc8f4c929b13a4410494789ca20624a2c3c9182d24fe68382348af7048c280857b08d524ee783880a926f))))) (q (q (q (ReplayFast.packedGroup 6 0x273208cce0701bb03743e040f19c5e350a06ec0dd050e03c43fc84ed053903c62818175009e064c3bd80f11a861b2c488880b1452206a07cca470ee503c638c86c70a0d0376027858701ba12444f740dd86360a1c77f829c809f0374143804f14a10376143804f053a124407c811901ba013c3fc894d04ba03c208cc287009e0a742488287002a0374027829d08a203e42748d41023103e602780f881bb0a1c00a80dd03be10a402787f9053a114408f825d051e1f7a0efc01501ba140c18d8a0881bb0a1c027829d027a03743fc83730f75037602787f901ba077c272894704ba1f920efc287009e0a742288a4501f329843fc40dd809e295c143829d0ff20dfc06e838504f61144522801506361ea206ec451148a1acc25e84e506f6203a027c0f901ba013c0ef87af06b208b452f82710f8508b600a84290db21ed20efc0f9002a013c46887b682332054147883081f303e408c81d78fd6042613387d681f3042400a80dd11a2075c214894d01f23e3440d40f9802a03e40ebc109002a234408fc80b051e206a084c119002a03741168109106a047c25385f2823f1ba432f87a5060a1f5a084c01501ba2344116894d082212bc07b87e11042047c38586c7002a2344084411f9f02228c2e18e9d11d1046600a80611f2904264a6850a81f3046437040dd809e037442380dd01f203743f284e5002a0e0c43b86b30936179446787e681bb013c3e080dd021220aa06ec11f01ba206208fc4e5002a234400a8961070621dc78481790bca202c083824a823309ec18882c68213139424e837506b214243a786b902f21ba4133809b05ce041c32f87d71e9e1a4440940f9893a1f92078c4e90fd903764688014816b178c2b681de815f09ec09280ed015705cc50a4091881a047c08c833301620e3c02d806101b9013e1c78015009e09ec09084e30622049458a81d51dde361c77b84cf016603b4070866f004a39dc155404f871e0054777852a802b0054143835b1f2a140c02781d30d82191c36089f312bd013e20280ab0122140c3268015050e0d6c7ca804f041e023c6cb83270c222ff43c5827105e102ae00a828706b63e5410783e10809024600a8f95050e0d6c4318eff070e0da410786170d85013e7ca804f0a060a1c1ad8015080a0244321858b06d2083c047833d1b2e08c4001896f14562ff418384a9129a0424405404f8a060a1c1ad8015080a02443218f95050e0d6c02780150b160da4107808f067a365c118800312de0bf2048c20f1462366c2cf86cd1dfd02366ff88771b621a6c0bc4015880a129c04689c10a063e54143835b122610444d884f7184626bc043823d019e034456d8a8300de02440f18057120a034c13e80f11bd611bc2328b3d182e17041e983e5002a3d4c2268bed0bae074429440918afa30b43eb81ed03e62fb40cf8bdc811b140c34e828d050e0d6c7ca804f0a060244253808c81230a3427b850308221ab424286431e3217541f68444810f085405583d5010e01ea046c13b04fa024405a86430bee0d8c1c3823b1dfe3c6443a85c10052163c2cb85290026023407c8295042a004420481d70aba1544124879a811b17dc01485d5027609f404684b90896092453d89290ec208845ea408d9e3208bc04680af04a91ab6143835b0a061ab411d864a8d5b0a1c1ad8503051a013c05a864306c63bfc43a857d0d5a21ec2a8850d0dc235dc387866710811ab62ea8f1909ee0fb46e84409815e1022146c9f7051915b62b6847e851b140c146869d9ada192a146c52b0a06192c32185f5050e0d6c6b6823b009e140c25d857d051a30642a881f3033e2f522a8cebd179d0a362a8828d0dc21c7c42045f58a3a147c356455190fe1e3447d883e8a57092441744098c4e094c0eb8eda861b355c691845917810b960128f66857b07cc43641b38366283a124c4510871037650e8ea8816b369c323404f809e037422889c0809f140c325804f050e08ec1ad404f8a0602d4143835b009e02c4204404f8a06192c1b18643016a024406e8451050e0d6c1c7816f057a0c3475f804f157a22441248f1910d6386c4cb42498a06192c75f80b50492102215ec5030bea192a05ac5030c960a1c1ad823b050e0d6c0b7850301220b9434e852b071e0af427b827d016a03e41d78183099e275432142bd81ba11443a68503096a1a7417285f7170600a422c8c0d1baa15444ca8be3057a220a34ecebf05cb0a1c1ad82e501623e52172c36301ba1144143835b071e140c7ca8d6f05ca35b4321830b009e09242ea8f1911ba1b241564249850e0d6c1c780dd08a235b46b78a0d1dfe07f40e58503096a1d346068f6b15a600ec34e824907f2307234ec0c1072608f45f189950d3917d6143835b06c63caa027c349009d037606e828706b63e5478b8d6d14b9159e2fa847a81bb3e5406e87510a0628f20e5c0b1071e37540e5824f1b7236dc2b38eda85cb02c41c7816f041e0da47a2808f12fa0b923a8c2871e2e0d6a06ecf95050e0d6c78b80dc838b0a743fc813d06b607143a888ff1ada10043b94633821e18ca47fc769038b1d446b68751031a114409d85f70f6a0e0431f85e7021a0bdc38a8b990d520c640e28f868c2313a43bf435b86b61df2147c28f0c210d6e14e835b027a38dc6b688ff0f6929d62818da686e713941b9435b853a1fe409e8a750efa) (q (ReplayFast.packedGroup 6 0x18fa055c369062202ac057827b1dc2049409942a784f21eea14ac29510690a761078638852b1f0437185fc8527158c170428f9e0e20ba0bfc3891cfd01361df8eeb009a05fa146c9b7030109fe073881881670294059425b850204f42c18281027a10141468835103e1fe4176836710261b443eb830104fe170c6cd825b0fd50a3617c835703321bbc3fc408f811e167c1b68da4850302443be40f9880a0244281877b0f6603e40e24279893e13942e48ea5085503e607c8271811e0a4a117c1c50ee10836048876e83bf39943bf41d38b5621320d0c5e70f35046e27c844913561112059c8e511ae23ac1e883fc812302440598f991026046c41a85030c8601b4157831b100d046e04880b314661012059c81f023606843e0822f03421f0408d80b301220db40ef84e7104a023c2cf8da50ff20dd44a78e0a8343068404889930ff202cc28186490b661e120d0c0b30342209404889930d5e1fe208dc0b302360dd451a88070122083441281d30df21fe20e9c4e70122074c40989c5105e1e8413884851e1109c640989c5105e1c7c3708914841b0da4047859f0b2a36943fc8a57041a12444f6411b8122046c3e040b381661012078c0f10c1102ce40f866b07b602ca125c48b08b502be18880ae8327064c15c41c5850e0712106c287053905c60b888d281670834048811b13260d7c27485c70c461c0438780b2841b209441a81a19f1e024208dc993027902463f58f9500c21f5c0278efb009e024408d88070afa068417f8573189e083425384af18c1083641785e707d631ba08dc11b0fd505ee0bd8227151505ee4c28c62824332b46678427169d046e25381210122140c3218f65009e048404885030c8621e408d85a702f61f5c0d0820c82f7171c0bd420d9df631d20bdc82d11022052090c09106ce0484048804f105617244378813062a1b443eb857d03420bfc2b98c4f1e1e335a090c04f100d046e7b7880910060d841fd84888123024440f411982360a02048c119041a0244090817b0da61f6a0bdc25d0ff1048604d837502f635dc35a804f02423d343ee412186ea05ec6bb86b5009e3d341ba817b1aee1ad413383590d0a1c643e4812111c216a424041df83be142a08cc119103d03c60b980f0845f1af441a4119894e083402780910fd6201c08c850c841b064c048c0910f81077e1ba88c882431a443fe41198dc21ba46bb865f1ace19fc133810701ba04643c78812823304243e24105820605c422040f189ee13841ea860881233e5409080f10122041408c825510220ccc0ef41218122083409e8119049604844f1420d866603c404881050fbe189440640f1812203c4157813c83bf1f9c41187f681e3077c048810502320954027840d020e03c4106889a81e3083407888cc83bf02444a187190d8e13a477e40918122046409088128123046412a8091105d0646083820c8123250c389870303be0ac422885f7020a024409e822f04e209e40c889e484f304140ef822f027a0d9c6d582950ff109c641387f306ce0bac6d587ce845f0ac41178816841b0bbc13c885283bf041402783710bda250c38a87170d521974106813d04f20ba415f81df0fb6090411f83ff0fc5077e1c982b103be08be2738491140d08362f6840d020e1b745218800820b0464048813d0242041412a820d049a1de2106c11902420414048845109d208bc38c86c71df9048677b8613024202a41408a52820b0464082820d106209562578254841b024408287fb027a11442fb8271032320843f688150bce0bbc175820d0fb20c7c4fe41058322046404885030b660a34153810512320d9c6d586b6820b192c082828e854f0a3404885b3027a140c228828f06ce36ac409829585d61f5a147c5f70c961e8a146c1190122140c1c9864b051a292c082c61709ee05bc082428d8a060e4c3258451149104162808eef024612bc208847b08d637c419b856b020909c612e87ec84ab10442bd424d917e092e3298712849316ac3ad424788721cca117c8bf13c61fda116c3171a59077e3f9825d102d046608c882a8337227439c411982322464166882e82330b34417869f0231064604887f8823f1c3c6a187ee8233207c06eca3f0ff102ce45f87f8809f013c06e8405016603862c387c081673e5414380dd038a013c08c80e10166141427484bd0a063c5c6b6811f0c2220c422e8814823f103478b85d5097229345134119809e037405984e9023218440cc8820823329d4070c0dd009e02cc14381c50a0a139425e877703323e544a38f171ada20a422e880e81bb3e541438119027a013c05984e509d2037408f80e111be0c6c4ff890c81c3140c070411f94ae02ca06ec5030726064c06e4119809e02cc468809109ca13a428180dd0326251c070cda7129903763e18da70f7502ce059804f01f2207c0cc877c816703740598287012204f2059c04f050e03e40c8813d071e3bbc08c8d8704f63bdc2718311024a048426780b30f0603b40ea8247049a038208cc0f9023e013c1438191027a0e3c7778119105d047e0278287032204f41c78eef1475046602780f91426202c0cd872c81c3038473b82a7004a0aaa07cc2870232071407c8d6d0476037478b840d061617dc1b18f151c62140c0fe86430972129c20285f5037a20bc2f38d3918ce07cc3eb40f9809e04646b680f9032e) (ReplayFast.packedGroup 6 0xb3e0ab8b4d07962d42166cead0a3101fe03f87ea8597166c2364295852a1ee2161c2c3058f074c0c5808e85870b0c0ab814b17650b0e666814d172d0afe3b58307107a1b4c43842bb860e21f2156c2ad04f60c9a121c24319890ae62298455177d0abe6cd8644855713d431a42a78ae61daa0d0c5f7034200a214ac18b102d09362a48330805b100c28b802c82fb19c475340a5917a216c2d583d1014a0f3c0be419d869e1a0a01ec6bf0766360c01e417990ae22e4473840111a90216108808500f60f5c2d0402d82da1df4453802d02131cdc0c7881e805b05b43be811f02f2042404188250962213c016882b0756128467e418980aa016c06880cf1216277a0bcc4f508be020e40f8083105d04263f588251de616940b6877d0212278440f41098fd60c74084881e82db047c0c4873703160672099c4a50499043e24b8ba4810705b408f812b0966020c22887c106de0d4440983bf021d020e099812b08a20e4c041811f0966046407b8f190baa0394225416d82661df2095c82b06ee0eec245840f0a65043e2f58178810720d408f877d01060c1478140838726114408c810f062204ac041882a825711442598e8b092a3b12087c39308a204640b688130256043c2f584f101ee12cc2018825066a125427783d10daa3e6c32b85c3059d04ce14a81330f81039e40380e710550a5608f8295071a1bf41dd810706ee1264782429590260ddc08685e70c7e1c5436b8334852313f42588664851f088c3f540a99dea15ec054841913bd0a060e5847e84f315f4664427188ea149c270424d85ee0932133c0610af9096e5018796849b17a41be85c5072e0e6c19686f4849704740778a1682670dd409988fc845f23bc455422599222e4422c8ca8842f1f1c42e420d8fd63bcc412420b8672296a0fec05500c207720efcc1908aa303a0eac407033b01f440f4015802a06720e5c9bf1b8107164258d84837733240f48c7a8337126468d4199903e062c3e041979a7633f41e48d1a832738d46cb41918c32186c294418d866e08920bfc5570446089c542415580c203447a1411982aa04620bcc5f7091d05561338f02827b1d0c31b8028825720ac17988128233046408fc015106504664038119105e0bec32283770bce18fc125882b0e2a12cc32d8495118a352430a8cd30b8e17dc2b98317111d04663f58807023e20bc09582fb0f8212fc4098119027a1fe444a805b0f0d04f603086b0823f047c095c82f049620aa08fc015132620cc25985b306a20efc1b785f705f6047c0e485f71d8e33840308320823f179c2474117802a100c41941118222272c4958cd70c0e3552088c5c30dca24ac69c860d19b103e61f78d5c81c32ef458d8177184d02c61ef8910812f0f1c65e409189fe120a043c9b315b9013e0e78f50802b3e5400a804f03320a02027c087058e207c04b80910222201c2028271009d024604b8387002a140c26f816f01221f4c027820f1b5a162c4ad8e470809024600a84df050e024400a84df09d218740ef82af0161025e274801501c2063404b8117027a03e208bc11701c2160c12687f71e0e0abc3f74117802a03841268a00812f005407081c50fa6137c048c015032e18740488f07012d03863b7824d045d02c61478772812f160c417409183361caa043c2e9010d023e2d588bc811b0b0c37a86f70e1e1a8c148863a810f20d440f8f9501c2023478b882f1f2a024404680b1080a023c0278f1703960d9c718823d0a06025c04383250bee179c0f184b9162e346401d820703f634e408b8c98810f023404b897b099e3c5c2068405011e013c1b38e31010e13ec04885030da204ac16581bb03fa12e4261899f059a1f42070c0e1011a04f412d8813105e06440bf40e1811a3c1c12d882e811b005404880e0802b02341638014811b201c253808c812f124c140408d82aa02347ca811f012e3c5c3e04097812e1ed478b8439102105560468f9502aa05e447d82ab102905e61c18091023e1dcc308877f0a1237fc6d8835f0dc2064c2d4809b05761dd4105862682ab3e54046815511f6204a0aac405023e023c04887730eda0d7434786610ee902367ca808d02f2024408f850302aa075478b86431381075615587c282f33e54046817501220a540aac6110c3e1dfa046cf95023e05e404687c11e2e20ba046c08d080a05541b38875023e1c341c18617071635dc38788b10c76199c1a4834f042e17940ea89811c123b720bcc11f1f2a023420284fb010e0244281845102f225ec20684cf097217742da812a82f30bac71b87c082ab05e41758f95080a047c04781551b761f9c40d835d06ee275a0aacf950122140c175811f0c9605540e7881f06ae0be437887c082f32acc40f408d85d6047c7ca80910a0603fc106808d0f823c5c40284b5166502367ca820d105e295c1c18091023e140c43b8179011a179408384bb13a108367ca809101fe0bac20284fb023e023c2818451041a0d9c25a8e37054e02c475f86d1166638c42be82cb129206ec261420d85d61434374865f121e09e440c411f85d20ae439482bf04b6083415c82bf095214343fb86e11e0e047a106c20d05730ae4175c2c70ef90ba60608f94858f02447ca42bf94ca1ec415f838114ca074c3f4863c857f29947ca80910ed108361068f9485731fa445f42ab89d22882099c6850e32))) (q (ReplayFast.packedGroup 6 0x18c4287840301d60344067824d02761c140c085b306860e340b0823106121cf40e38d9707e6336c1bc8cc1079232ca00bc0cf023e0294054801709fe1c141c68a10802f02a40528023023e0db420180eb019e03441268935002e00bc3be80b3001a015c02280fb0afa3c6406c82310b9e01e444a823907e20a9c04b8cc880f316cc161807881b315f4107822b0b6601e4153876b058e32740f28c6a81670db40528017005e02a449a802301a201a4059827d032502ce08f840306da029400b802f0efa0bf40758369015224d4068833d019e093430b8f37001e105408d85d11242148c1ec84e10a22036410785b3016606ac03c82c7036902ce2d980b300f230ec0ff82e10ea61c8206cc11f002e0db4052802f1e6e1054068833d0c2e0bf4007840301d60da408d85d11242148c1ec84e10a221df40548935019e09341188309033e0dfc03c80b3047a22542fb83f301b212ac7b9810e81b317dc0c58ce90bce1ef2059c5b3058501e6255898c805f008c068805501ee03bc0178e3502a9005e05280a9126a047c1b6840301d6033c068824d05fa01e42688511135a373431880fd00c201540b2818901da358406980d902aa04641a1820f011e061c2d982db02f202cc1d58cb315462bfc6448cf118ae005c7df40fd86da0bf408f80790a2218c405280a9126a100c07580d1049a1df407f829f054637bc2d982c30392307460383c7182501e60528023023e0bf428c807901fa047c17e85190152029403c83bd0c520db420180eb019e01840b2857d026e04c444a812b07a904c62be813082570f5c130812b118504de126881e826317dc088407981a20cf408f840305fa0db430b800f01b601e2056c023026102a60528023019e034408f840305fa185c27e80a9015a3c9c098c30300d102b6011805502ba035c23d40a9823e0bf427e851906da100c07580d112c601240e989a2814b047c1b6840301d6033c068824d074a0f3c052877d015212ac05681310b66023c60e8cf90d320a52054c11f080602943be83cf06da03ac06780d1015212ac05640a9826e047c17e83cf09fa0e941b68403019e034430b813101520f5402e80570402035c0ce82308263029408f82fd079e13f406780d108060db430b8130826f047c20180a50efa0bf41e784fd06da03ac06780d10c2e128c0568237026322546d28131026e16640b840ad815a1c141a1823107c60dfc167898c846f047c2d98403014a1df4251836d01d6093405481ab131a0b1c14a83ab19f102a608f8403014a1df417e83cf09fa1464068833d019e093430b814f008602a402e87d501ae0f4c23c828507221e52054c11f080602943be836d01d6033c12682bf0afa0b3c1f840a5823e0bf41e784fd0a320e941b6840301d6033c068824d0c2e0184054805b00aa15f406b819d08f211ec11b8d4d05b2041c0af862904a602941ea83d707bf09843fc43d78afe1f3c250839511110f563e88261118102960528824816722ec0598858812f025c6574197892e065a1e9c19d01be38d21e8cd351a220fe458743cf849a020a0a7c5b3029d0ef6068833d023e100c17e836d0c2e0cc411b82131a1606721d2c11f06da100c07580cf01a2093417e83bd0896111c3d589c70a2218a426b81891b4a063411a877d027216cc0c183a5029f0b0c0a740eb804e03aa09cc043144e1c4409c43bd9b9a14640728ed087371e1c129424d823e0db4331824d11e20d0c184c0d1074a08c20e4c30903910e5e004800d00d10c16095830511190e4e19e857d06fe017402b82311c6a084c0b88437096d0e0e3fc86d30f810c0e07f8f7b033a365a15fc2390606225415f41d3867a0bf41b68617001e105403c41c9811e07240e988fd0d0219ec24c830702b50da62e589568613074c08581c8849b047c320806c835b0c24183888681d7362412683b481af135c20c89ad0021021601280470d8a3a2c74d84fd0a2e035c1b481ad00ce01a420180e90022062471a808509ae08dc39386290221035e74c851d004a06fc10085251d1613f40238e9b0d8a0cf41c080eb01ae147429285e1022103ae2788411007e03ac2234381800637b468383e51be1035e1b68025037e0e0431485df046e00fc4e380d71c690e06100811086ff08142be437d928a302a1bdc05d00ae033c06889e886eb1fac164c2bb1512088c55642bb8442089c62f423984720c2418282f50f3908e615d823882770b2408f410f916623641dd813b077a2144087408d860212642f3808c85ef0df417b85e911890dce23184b680ff1cac03f880086e3134428c43679a0e3e121b0c18b0e450d7e1da8f6d076508a60f48e4d04521a34376852c86bb360c2a48e6b087e0f4c1da404f8716013a1adc36314310d665698acf079a2b5217fc2ff100d0d5e12f87ea86a30fc44938d82815b140405689fa869f0e4c08c43499d323982197c301100d085610a85d300f6093c6db8db9065d0cd65128e9882f705ec2aa815702fd0cce74b8db71c2e0704104432d8aaa1faa193c5211f750c9603e811e8163210444580b1111d0bfe2e385c911ed0bf627a811e85f720944368591111d0bce17981f103ee31a2179ccd503e63142176c2ed0b010bc60a28b5284ff09fc3ff42ed809200c46be42eb8bd2203a167c2cf02a2054c6568cc9079232ea167c2cf05d32d845b483c916ad) (q (ReplayFast.packedGroup 6 0x2c42b98d37094220aa025c01d023e057c334831502d20fac025801d02d20fac0af857d1d1602a4417404b8ae6223424a874b0ae618cc44140359d1617dc059401d823e057c0bc857d006a007408f815f02d20594040874b13422cd460c804b013a1254430404b8e96217c21284231852207460140358afa00740e4802702d2039401a84071f66074c1f784cf009608d449f821d036e06e2025c929037900d60e48027035e0394050801d023e05a40b28055022e03440d483b51bda08d42aa80d70a3a152426b841513be00d403d81dd00962f3c1a7886883a70724072801d004e101c7d983ef03a6341c0ef41d382d2047c00e80a10392101c279851902be3a2c41780b307de009c7d980e5075a074c0dc81df846a06f20e9c43103a60c442fb41d3843a0abc0de41c98afa028400e81691d16082a050c57d023e13f400e815f02d205940d1845f0142009c0e480e5022e0fbc7788fb312c622d41db8d07082e14740de81df0c8906f62aa8bcf10d902860b4815f023e068c2be84fd003a0594105804712821b147578e6f1d32384c28e89f50142016c08b80cf03121a943a9886b037a074a107cbcf10c902860b4801d0afa082c73780471d5e05d4353878906b20cd4050420b838e303c60c83c71805077e3d3823483ab308c60583cd185902863a98bcf01421d220e9cbcf0aaa21920e4c02706bd071e0e383cb079a2ffa0e3c97f181906d622f81a3898e068c36289a883172b4c56883c7159d00760c5801d021304243e040e181c21eb20d6c8190f76063c39841938326067625087ba83271284398818f1031044e3a5857301c31c940c787cc81af13c4355401d803a020a05acc6118ba0f1c629401d803a047c0b284fd00aa062c0af8169019e37a43628e6f0d4a384c0d189f50312064c422401d823e016c27e801d0316057c0b4847b08fe135c20c818901a2033c2be89df006a01ec19082190be216c405a884501c2037404740b597ca0f7c3eb401d810603a44ef816900aa0c440af80b5003a047c0b2805b06be13f408980d1019e06ac0c986c5137e11ec2b384d701ae159401a81bd01ba221c04784c301c20f341e58cf0832705a40af811f019e03444ef801d02ca016c1af80551c2611fc1a48189006a3abc28e81bd01ba221c04784c301c20f340f981ed1879044e02a805b0316047c0af8169022613f407489df01a2033c0ce8e130312064a0cec6c508f6135c06b8193806a2112089ce8b062217dc0c5815f02d206ac3a580a90f7903b62648370806b1e1c0e6401d823e100c084818b02d2047c3538035003a057c0b280ed105e3a2c1dd84951552030c58140ed8afa02043a58259013a1eec2508ab101862c3a04ec4fd01da13aa01ac18b0e45007639b802102d200740c7809f006a20bc4d98e8b092a0eec58140358f9a00840af816902ca06ac4a083ef136615cc4998f110942206200ec02102d2062c0af81650286064c0d5894107de26cc03380350e9633d45b48baf161e007406a8d11013a0eec32886730225064e0c5815f02d205944a083ef092a128441789330f75064622a84531791062e0af811f02f305e475389b302be061e08f817909fe060c1c78ea31d4d05e60678ea682ab077c5c2414f8db6156209ec6c50e4d03666678cb5078e330a028c4af00a102a606c80a8826f09fc3ba413185fa260a065c0cb147104ae17e89a6823714fc710410f85fa3dfa07fc19112ed03f6006862c81f70e5c79b40ed89e213f401f84111afa15ac22383c1000a0d72028c41100a239b408e80f081d736a41b180f706360d042c440d985722ebc22c8d38816704f44f540ad9a5e345c5d5847f08ae20ba054cba71a22115c69040a592a2207a050c09f014220e204bc4fd059901e61f48df080af37b47ba89dd0862175c4cf83b4805f031c573402d9c7e0d84397401786da185c08f82fd0806093406880cf002e3a2c02383351d3213f42918171005a14640428235041608c431483430422067471a870500ae277c239802305ca0ca40a7877c805b047c00b8e990a3a1494745804701a20cf420182fd06da185c28b8467096212b431882130bbe36446cb8068802f0db408f8403049a0bf430b80170a2e143c6e686310b3a00bc03c8061096205a4259857d014a025c3a5802d06a20c145f240a580aa016c0aa85df033a106c71a4097823e005c28b807902d201842be8cdb023e005c28b807900c215f42018c2d072a075203cc36d05fa047c00b85170c62143c06884030c2e01e421e8f27015901e61b682fd023e005c28b86310806143c30b8079085e067418480d11b9a16641c9877d005e03ac126809703320fc204bc11f002e01e428b86df065e1df203cc61706da0bf408f840301a2005c28785170c6237342cc83930efa00bc075824d00f2029404b82e7113206b2052c77d033230b204bc4030a1e12dc0b880d10726145c04b83090422015c153837c80af017402b8010812f2264153835080f3185c1b682fd023e100c06880170a1e145c3188dcd0b320e4c2ce80cf00f2083c118819f0bf6094a03cc017012e047c3be802f05fa0db428b8631049a01e204bc36d05fa047c28b86310a1e0934201861706120ca41088213096e017402b892c80f316cc03c8097011e0be44034097986605445bd407986a20b1c671402f85fa0db408f80170a2e) (ReplayFast.packedGroup 6 0x20641d58816806700cc57c8b0307922c3a019c03315ee0f345824033878e0f2c57d402b809e030401580c70192000c019807900fa024e0258021134901f62be8f0d14d501e602680c100061a9a019c0330006030447a4033800600ac0638f5d009e003400280410066040c18d806d0c8215f458f8e9515d900ce023804f1eba000c01985f7105e010c2be8f0d015100ce0938fa4800700cc0018f5d063e01b4320802b0192013c02680c100b208140e580cb007e36fc03c8f57012601ce03e8a9100e62ad203ec5710942203c40182ef00f901e603c8a5508fd01e64178e2b015a027424a80738c022ada01fcda906c60d047be82a501ee0712019c00303fe000c7ae802b018e013c18f81cb00661254417803f00e6181c2ff8af080e72ca43068af2807f072c01f403383962bac5708b17005f0adc4094003863e00ac06480c7009e013406080331d0602f47d6800305660fb4078400380663a0c026802b00f2030405e85b3018e000c5718b1b04821fe2001c03300e63d74026804f00560c7c036876500b23a0c06080bd1f5a13cc0d880030a222f0c1f484e1018e00bc57c83c916060f1458f402f879a183c01740f194ce29a41e68a6a81df02dc5588aab078e2a7a05bc0b7153a0f2455440b787960f3454d4033863e01e401980b7070e08ec47c833b04a20ccc12740b7863e01e402c803300e6000c7ae806d0c821d9401580c7009e013406080ef02d602dc05e8b1f0bee11d474a84fd023a03c406b40b782222bb42fb84750a2214544ae80b681df0c7c039802b018e013c02680c104ae02f4576408b937e044203cc1f900e73d7418f806d0c8200ac064804f009a0304104805f010201cc11d88f903a20cec03c85f7137e3a1404583b705fe03bc0658ab515760f3455240ef818e189c6ac80ee80f33d74039831f00b20824027804d00f20442077cb09163a0f245804093843205aa045ce83063e1d9407a8d7c80f308ec18f806d0c82169c03c8e6f04e901e618f806d0c8208ec2d384f100f2176c2a4808b02d61eac0a0408b810210d4045407981820c7c03686410476169c040841300f2022e0778fad0a2203c203cc8f906760c7c0b581411c4a36e431340739eba0c7c036864114363924039884b13b636a41b180f7137101ce18f804f02210146425811080573d7410a802b009e014418f8073045a00a2039c1cb063e17dc02c8e43137e1d940608a1b006601cc1db8eb3041501ce03984cb038101467ae802b063e1d940368641009e014401485f7137e3a542dc8e8509fa396427884111c1a157c07b844707020822028cf5d00560c7c0368641042a013c06085e5027a00fc028833f06c606f42d34051863e016427e806d0c820e741a381bd109639242a585d9082e0f0423c403f863e01b43208059038a37a413a402b9eba013c03c8029007e0a44015804b043a15dc116403f80f2022c417402b842a06dc7ae84f106ca01e402780c10a5613f401f8411023a012c1ce8343068a0d1c2708051005501e610a81db1eba013c06081b70bee26fc2348a2d052201e40398dcf012615fc18d839905fe30da049c1b706ca012c1ce40738bee0a4427e84f1109e104403984dd12a61e4c74f40799e7a240443940738bee104442784f1052213f4270822b06820d0c1cc824b005601e41f3818c80570d9474f82b3046601cc049802a845717dc20884fd09e2138414889bf1b52396402483e505d90856108804f045608da07ac0f509e20e1c27e8059082213846ec8e0300ee085211bc57f045a072c014422d9b422fe43038c1e84573d74108838711e236a402789db1d0a36fc10ec029090e181c3028c18843335f47bc871a84230c7c02541bd89fa0144203404f823e013c0b481bc8197008402080cb13663a0c725418f903e063c3e0404f834e047c02782110a2e12c441787bf04270eec60b4211896220bc1dd87bf018e145c586404f810201340b0816900b212cc258891b0182144c287804f019237946e38e391c4a138420e85bd0b761484292822d0aea279c5498ac2809f14ac0278b310459077e09f814e83bb1d1c4d982971445074e0e983cb078e34020e9cd39079233ea0e4c31d009506462fb87210052099436741639dde3bd47518f5f066e0d0c0b186750ebd058e777834706863bd409184b109fe010439f8011032201dc6cb81a304aa0412026c04d014a047c1b7804d1232381c334882f020e058c1ab88070f3e22da0dbc1b7112e09a443941b784be098c4364163823e19a40838919105e0e24703836f009a362c1b2839d05ce1fe413188070582220a026c11f03720132048c02704150136048838f1dde20bc026857d0fae15cc1dd8c0e812302440b1805f034d058e34f82df09fe0efc1c7818301220dbc06481b902c617dc013892513ce06da0b1c163037b145c03641b980be02420dbcaa7155e0f1c55b41a7903e09b43eb419180e238e444f80ba82f3009c1da851d1d31053e6ea82e0827b179c41740ad834e02b465d845919a102b622a8242813b027405640b1979a35945be8c7701aa051414c40a1802e191204ec191140a351a03ec80f0b6e20b2025c7d702d2057c08f801d0636012c04e84fd027a007418a816902be047c18d804b013a178c148857d082201f42d382ff0f12053a04ec807052213f42be866909d611fc2d382ff0bca)))) (q (q (ReplayFast.packedGroup 6 0x13f420180af0b4e13d4694808102e2018402d801d02061352057c11f09620204055c0af13b101ee08f84b1025206d2008c0cb08be04a407484b109fa0c444cd847b09ae136426a80f3002211fc2f7856f00f6018420380ab1a821912055c2cb021d01ee13d876713e2191408787a702610046188827b024a24240558011124a06bc03d40af825212c427e8311133611ec26d84d708fe06d4079856f01d20a8473d80af062216cc09a82d505a201140fe8e35073a1d5209acd0513e20d0c322858d0b99040611a87ea81ff12b427e812901f7210c7d240ed896206d2069c3f9180e0f24613409b8086026a056ccdb19720f2466340a78776066a051c3bb1a21026e2788065061612b44da406f83fe094200cc06f0af9000600080190aba01be00f8574803315f4000c0011d62033c03e803b0136028c00c8b1907922c1a00cceb1014e058402180d100320f8c0378ab91a3a25e4634406f879224c4556898f18bd00660b0877d1d62029c02180d1018208fc0568ab91a3a335400c806f0ab607ac1ca81510de63d4c1378b7102ea034c63481011ca6352c237860101c502b675883c9029e34aa053cc9b0792323a051c07d029e342204dc0011d6201f40b0803b01a2033c0608569033e00e4179809b014e2bf45508c550a62088405183db1e5a3422053c19f0ad200e41798eb101a203041e48aad18be0aec65f8a4f072a1a3435082768137047c28b8d4e807307ec70d40019d62034406780c1007201142b486fb00fa00ec053809b16322eec0568143023e018402581fd0a2e287c4f0823d05620002056c0cf1632034455c819f18d21df4794814b16e221ec66a409b8792026a053c045019e1bec0688afd15422e840bb80a7033e315411a8f2904422d6c3c0887b029632c2053c0c10286018402581fd143e029c658409b81822c1c5d481770136050c030804b03fa287c65f80a7847a0ac41ca800081372ab40cf823518be0aec0f98781106e052c0fd8cbe8077301461283c9182100e606880cf015a030403e8039014e00ec1e48b0718222ab46478ba900de154c04d403b82ce03046128ab9163234744718c9b00de156c37981eb03c6079466a8c69053603ea01cc039079200ec58c4039960e00e464740a7818202b40768ab91632326c5dd8b71003201bc11f80d50caa19b461288e3014d03b61e48b07155a2d946478ba91262006403780d50cb102b60608afd154230146778ba1190e33fc037855b013705dc0f686f2810b3a6428e8e8b01a2011c0128ebd037e01a404280e9096203b40c4407d80fa02b407f83cb19dd01f667b8d330792344a039cc650c02319a00fc0730e6e007c06889c300c2081c2a0853b023e145c04d401f81a2270c067801f0a3a3a640ff85410a7e14ec0f1807d06ea0a3c6238a8d15be156c1ee822700323eaa03ec0d10fd6088c1138a86803f147474c853b0a7a047c00f8d2712720f1c69f85171abd007e29d853f040e01cc0ff851d1d32047c00f807d00da145c0d88c43049234f469283c71a0501f60ff82070a8214fc29d80cf01a20184036807d0ef9007e29e853b0a82081c0ff811f003e18bc1558517036e1d54068806101371df40bd87ea803f14ec29f82070a3a3a6408f801f197e32c41e38ccb0a2e337a00fc53b03fe191400f8ca5047a09047288d5a803f14ec29f854103fe147474c81e3194a34246958c73003e24f203ec51702f612ac67b8c631a262c447da8c9480e701cc03e813503fe2b940638bec80e701f409a80c1081614fc28e851703fe3a6404d8073018e2f841e38bde81372b840638be280fb026c103853f0a7614f4036807c8137026c0ff807280ef01dc03883f4803f007c4ba41358386081c2a0853f0a7614f428e813500e63a640f18c4300da01f456d8b0d164a2b7c5938af504460e54349407d8182102c317840709e601040de84ff009a14647d483f71d0e06cc78084b705fe3c1c1f98ce680e714741038e990182102c29f853b0a7a145c28881c1031607140398043031e3a044df856700fa20ba039c53d0a76030420581c1038a14741038e990a2e14fc0c584071886094c0d1807306720cdc702802b05ba0b6c094832680e714f433182070192150429f853b073a1b447be8003137e0fdc4dd80728347068c3f841c5925e0614198864483830304205840709e614fc29d8041037a01343fa80c1040e14ec205853d036206da0dece391bca0fd20dbcc430c8a0cc419b8d9c83630e1c1ce8c431b39068e1558644826b070c11f81a3040e04d46db823f0136070c2a0853b04a6225c1cf80a4826b08fc063809b040e0304205853d0a2e08b401489bf064e16b409a84d28347026c060840b034636dc12941a38436026c06084d3125e1fc20a7c517023d050628a8592825f145c1054015855a0ca2000c17700021a1c00a412785c6053a03dc31104f601ec0e68343067639e40ae8de081ff02b467f40f585460442065c11f0a26047c27884f30352049c3be8d6d1e0e066408f80f5024e047c27882fd04f6133426284c703463a6c0978479019638ec16b85f10bde0d3477280ff124504f61ca8078824f047c2588129034503d628a81d481e303dc4fc40cb898a131c7208478815b0f341e38d1c8153129417b409d87ca10ca03ec07d013a115c22c8b02813b150c562407d96162c5c22a8ac880f3) (q (ReplayFast.packedGroup 6 0x672017c571038e00cc01780a3079a2e7407b8c8081472e9464580f102ee07bc41d402f99560f3465d4021810e032c02581cb01e601240878021004a008c008821502d600bc08f80a3023231241e68c4c823f2d345a58b4f1d360f345a84119814615c408085e308ee04646568603196d04662b883cd17e62a440dd872501861a9c57540a3814611dc09a40a3814632ac74d8cae814715f466480a319b100be079804b021e008c0b58011004a021c06581190bc611dc74d812b026200bc08f8ca103ce1f2c3e882b7084634e208fc1f50fad00be01781f50c1e320c08f8cfa805f34040178c84826304c40fa813d079a2d7408f8b44827b2dbc08f8b4682632dcc5a482b703ce1f2a095c12b167e2d0c1e68b4082573284098813d18a604ac62c413d879a108c63782b7101d04c66308c67025707bc08fc2b70f9504662be80230022021c06580f31e1a33b46888b6308461f4417a880e821f072c079804900cd04066558cbb079a32f2078c52f1749032e0e580f3009206fc2088963133e019a043c1cb01e6012404389631de1021e683811b039603cc02480f1004e012c0658c5d18962f4c008800b1366019c0438893051a01145c68c3f01ef05dc0f78100819703dc1d481cb01e60124078804b01962fc4013800b1366019c449828d15d201145c9817718f203e40f48a8f01861cea07bc11b039603cc02480f1004e03dc6078011001626cc0338893051a2c140228ba702ee32340f38101856a20ea07bc60f0236072c079804901e2009c6888d830c16345a078c027008e019a005c0070016019a075c0eb078e0f345b140eb96b20f2c5aa40d7995a0f2c65540a388460baa042c235065901f60c581731b3d01e60e58019015e273a02dc4110481015e00c80af12a9005e00b8d8f073501561338061009601240c7806d022e01540e583bf098a207c08c805704160e540564051872a2c8454c404980c2012c02d8055022e01e402481af01a237a47378e990d4a021409486ff046a221c439825d10d90126030804b0afa08ac03c811700b601540d780d102f20efc74c86c5010a149428e8129046a0144115804901d6176a03cc32500b6045c06b807d037e01e4098806101e2099c05140f181a2018402580f101ca37b402b817f046a0d3c45240a3872a221c47681f70145035e030804b022e01e40d480f1064a035a078ccbb195a0f2413c40d7822e06a403c813100c2099c1ca80d701ee33d206bc131022e04f203cc0d700c201e40808131072a0c941dd84a1110a23ac17a801111ad035e02d81010262045c03e8395064a125440d407d848610440ae80d680f30404098811700b6018402a80d1006e099c1ca80790252039403e832500c2221a03ec1f703d607c464685470c4101e60808131022e099c1ca80d100c2012c08f807d01e201e408782c903e209340368868821f3bec75e851d0a3e152c09582fb03ee33b45558d1f044e10841174079872a018402582b300f203de0fb888680f301e467640f1822e03441338131072a047c02d8061043203c411a80f70af2043c7d38415031103de0df80f709821eac26b818881e3093477d80f11d79093603e82c903e221a40db82fa83e307c40fb80b4823f37b411a837480f701ec08f4085810a047a0a0c141023d06e60dc811e849718bc08f409b8136047a097c12f023d09263df811e836b06d408f42439f4a047a06bc0d7023d0906764811e82c7058c08f41398272047a04bc097023d08de2a2811e82fb05f408f412d825a047a119c793023d08ae332811e843322bc08f42158e7e047a107c849023d07f613a811e8093012408f41f98cd2047a0f9cf9d023d0796497811e83b71c1408f41d5909e047a0e8c36f023d0736753811e830b061408f41cb89fa047a0e2c50f023d070e256811e838312cc08f41bf89e2047a0dec4ff023d06de320811e8367146408f41a38a2a047a0cdc513023d063e288811e831713cc08f4101823e100c030804b020205ee068817b195603947618ded197a312c0bf8235057905ee1e681358afa32f2080c11f0806018402583cb078e0344080857d195d04060728ded02fe0402098c11f08060184025805b026a05ec5f8813117e505ee08f813508060184025818b01a205ec0728ec31bda1554373823510d9062e08f813508060184068818b02f603947618ded181e0b2411a81f710d9062e08f80d100b6018402583cb02f606a40728ec31bda0ed42788bd70aaa08d42a4805703e2219c614417b8afa082a09ace9b023e100c02d806100aa047c0d780d11d6239bc74c86a5025202143a98555046a083a098c3cb078e2fbc7608bf4825321ac00b8990824b04ec2d9410f823e13c448340ff984a29f41ee8c0281270e146b8870680f710644d44011823e01ec0408093025213f42588515016e266c26a84eb1352008c00884d7020903ee2be8317003e03a2076c0ed023d03ce258811e81d302bc1498574819732f408d8caa816f0c5c02540af8afa007c6e040ab816e2ac2049c11f012623cc07f80aa812701ec04986448157047c25880810156169a049c0cb023e12c403d81290c5218ac20380e9007a02bc0498ef91d3226a201ec0270079024e20c80cb023e12c405789bd0042040c26a8317012503a607f811e8197047c25884fd025203ec08f807b015e169c320811f0962) (ReplayFast.packedGroup 6 0xa201dce69004e050c000814f00d61d8c0f1803b0286009c0008065001a00a471d8b7d028a2f3201dc029029e071420f843b0102298c058854d06a900de2558d39029e355a00bc3e703b1005610d8f1e8003000400a8117004e36dc1da4001802a310c00a803701a2045c41280490076053c7588001002e014403b4017802a034408b8825006e00ec75881250002033c06081690efa005c07f807b079229dc567804b17be389c0cf823d05162f42025c931047e07b434b86a10e8900ee00a803b009604ec6218072809716cc00a403b9d62005201bc015022e04a46f14015806e00ec00a8325103e04ec08b8ded01a203940304015802a005c3be403b806e009c08b80371bda03446c48084807326741e58998802b034408b8055002a03cc1d883b30a42147c004841d009500de01b805d064a3a6401d814f06fa020c1928199006e3a6401d814f019e04ec0e680430ff200e42d7403b806e017419280d104160154067803300e604ec40f81cd030a076c1ca8043068603743fc8379007208c411f83e318fd00de1928117104a0344291805f033607140a7805700d2020401d8deb1cde3a2c02380f308c205c401b877d0096164c0be839b0f3206642d788ad181500ee02f819b022e04a403480d1064a071402b805d104a00ec067807901071df4079808280f30c940a18017096e04ec40f812d01b900ee06880ff0076033c03c807b94f20f745ff40798792034c567406980d2017a03bc0ff182e0f24605406983860c94041405f80be39bc08b851d00ba01a4062807380aa1df41928199041501a602f811700aa04a419280d10276207c0cf8061846a037202fc05f00aa1df4067806080bf033c12987f880bb045c00c81290ac60c9406880cf00be01543be825306fe06ac02e806189563e0a02fc0190ac6033c129811702520c9406881ab029e0dfc2be80610efa16bc02ec235117a225c183817e809707140cd804a80af148c28e83b1076a10b4025c007000a02041ec8be880930c9440f403f802608d201cce5503b5005e1928198802b070402a4013829e00e4203858f002624dc094804900aa1df40c780a1019e3a6400b8141002a161402e83d90b46003c290804b02fa076c09c838d1eed005e00b8049080d005e26d84d7002a053c00b85a5036e101c067803f039a076c02b834306f500fe02a804b0ef900860108100802f005c01cc325080d005e0508406802b15f40a78937080e04a402a80cf1d321df41cb820b002a008c227817d00d201140398017036e012a00bc77d0252169400b8e5d09560f4200ac14f0afa101c49b81291d32082c067803300aa0e5c3be80d1031e017c1e18139004a016c04a803900e604ec0f281851e0e39741bc8015047200840bd8ccc807300fc05a815302a202ac6888cf5199208847da8039192501ce19282a680bf15f410580330302017c0a9814500df2e945cf83c9175d017e2be803f01d61d2c0bb8b2c80af063c00780df1aa20502025c199025d01260948018807b072c0df89b4805b00b4101400b80060ee4079818b001610444cf824303fa020401e403f81d62da2005c00b002300440e580f3009200ac39b4021804233241e38cae80430ee41e480d68017008400880030772072c0798049001606ac08a8057015e01e400c857d02ba010c08e8123012e131c2ae805f080e224c0258029007e01dc32286290459012e00c855d00ae010c0d68193007e15f400c855d00f2131c057837f035601d403b80bd00de19141a083370c520a940908073072a1ffc2e4828916d9002e0e580f30092008400183b90416002c08481cb02460262005c02100060ee4079820b03960124025800b00f61a7c77a8041017501ee1dc81930d4e044c69a83f90065012e00183b9004203cc10581cb0092012c0dc81088097016402f8003077203cc0e580490022012c0ae807b12d2040c3ac8754809700840258003077203cc10581cb00920854084404b80060ee4079820b03960124025805f0146042201fc90304a61d5201ec1cb112611d403e402181e6009c1db8d830236004400183b9137e39840884003839603cc024802100be016400880031e7600f401f831f02360edc6c1808a807b008402c80031e76017c0e580f3009200fc35f80f9127e072c0798049007a008402f805900063cec01f86bf076e147474c80f91a0e0b2408488a90942303201fc1d50822101c1f28232807b000c079891902463bbc2bd81b5066e104401e8644800700fc01080030d8a072c079804901960364043805f01463a64084821d145e072477c40d980be072c0798049063e05ac4498473010201f420340cb80be072c06584d909ae021c26380f3020a11c40b28e6f01ea0822065c15d039603cc23e408781e6072c208824102ba210a001c0210022032c0268003010d032e07981cb00921cda051c89f02c61d52043c03f01e6082c0e58049021100fe0108207003e03cc2ba80af0ac200fc6798cab0c0e33aa01fc021003e15d42b080af03fa157429280f300ae048c0ae81ff040e081400881e30396012404380a3032608ac01f85d901e2181c06580d881e334bc065c0030eb9028e014860717e1021e6458cbb18b62d8468a8d190e821aec122402f8316101a010c021010e032c02580f30086010402380451dea00440178281041600cc5d38d1102ee))) (q (q (ReplayFast.packedGroup 6 0x1044031400380161df400a8001000a000c0a1806b002e003c0fd801b028601ac0f1801d1d62011c1fb801f185a2fb45ee8c330a9e2a0a00fc14514e2032439b401d86fa051402e8b668037008c29a800d007a00d200bc143002a00040028003002e008c29a80ad02960df200bc01b000500560008003002a005c0a1806b040e006e00d814702962cf200dc2f117f9005e005877c802b00743be8001003a01ac103801f00463ea40e6806d002a03a446d40159c3e2ff2002c0010009003e017820100d500160028539001e101c0c581b3039620bc053877c801f03940138003002639a40e285390062092c034801701061df46f683b3105e003c00a810b0746085a00bc0270026071403480311f5214e4734808100060fbc00b801b0042247c4b389af12960514061871c80430f940cd81c500260d4c1b985928037004c01d8bb4802f071400980af023606ac0e183530eca0182001c0031782005c74d8bac802f0ee40018bc1002e004c0578020802f000c5e0801b07b600040258207040a07fc5cd8b8f1722005c5dc83c7174630bc0138a731f52146c565401780062f040258207173600040e28c43171601b45e38395011e256403c4003803600044c3898900062ee400981c51716005c5d683c9174639a401383ed06aa0d4c034804b1796092c016854d05fe0c641d0401780062ee4009801b07b600044c389891d62011c73785351d162f1c1fb8b91000e00940f98a73171e005c1148bc4800700041e683cb17462eb474580030a7100865d68bcd08fe20bc22c84531771003e000882f005a084a006c00f029e0df400780330002004c0168021105e003c0e2801300a200041c68183006e00340128058806f00040274033801e01440a7806d062600862fb800f00261df401b882e801f20bc004c20b0012003c3be81d10042031c0648049006601c40774021805e00841ca800100221cba007c00900021df4008802f001600841ca80450f22003c39780498002031c6bd8032808b0004004877d005e00841ca8011009a1cba004c0450002050c033849700960084174814500de010c0328009123a125c1748143028a01bc0338021061e0c4c1698048808b00740008e87008a20bc0118f5701fa01cc097800d005a27c4042407380e6065c4174073803a1df2033c15702a20ba202ecb5f07922dd202cce5f006d015600884990ef90146009805c807312ac0ad40359e4e3a1a017c15f001500760ae800a8027058400e400b80160ee40018e8a80170014040801d0002004c008818f0346101c005882f006a021c0aa80b3025e00e4017816b016e17da01ac001080e002c008882f003a004c0578109016500be1f284e1013a232a00ec14f0009004e00081bd12b200443aa8013037a0734020818312b2004400280bb011206342cf8644802706f44ac81cd0306001400981a5002206343aa4005803a0014015c1bd12b100160408001003a03b400d818b005600bc0e08169038a00d402a8e210bf2014477880450696001202ac0ed015e3a2c1be40518d123d2c2de807c805f03b44178e8b005e308c60b8455171500be0008034805703b47458011000220bc0848050803b0004017802b00aa004400e80350afa262a02ac02f002200ac07681c10afa015409f83271c4204241be4055805615f4008801d01da20bc02a81df00b10156015857d005e004400e80ed105e25c402a86ff0f120166786830c80ab03840d0402f802200ac0de8183039a0cdc1a181dc805703b4745802f02d2059c0e080ed00560164008882f00aa05d40de81d1030617dc2f38341066e2df46748bcd1a620354033830d079214dc687822503c23882033cce916fa08140ff82a518ee32a41ca8289056a231a02ac0ed005600d60088108805f03b40158011005e083c084402b806a0c5c093803501f600ac18b816b0416110c2bf4035805600d4417402b849200ac0e08073064e38841be402b802203ec0c88246802300440a7816900d9004602a8737002201541088e8b01160e1c1ce833b10aa013404a802b0126073c0338ef10d4e024406380328127004402a821101160e1c026802b01262cc476640958032310c2b18a588117004402a882f009a16cc1bc80bd092a2c4c0638c1c810f0004084400d837a3ea40328181001a04e201bc5e7006d02162fb80498bce0122041c1a9007b070c01e404983a6012467983cd1a4101ee02d80011eae090a039c82f00a301cc0144005801a00141db83b30a420f9402840318c9e00c203cc1ff0172094a03bc1bd1c3101ce51b8b8a80d3009c450406182de0004417802d12d629044cc405f80d6011c7158dd513a5017625b80578382012e000806a806302040cd81c5194600c421d83e506aa164c290804b01b603cc20e4051883a164a027c77d009e1cda025c0311ef500ee0008e1e803700042034015802a2cbc59b814d16d6053c5bc4015828600ec0e1804b170e051c5fb8001035620bc0358c25021a078c0fd820117ce2f646e5801b0d2a1a2c5278df9002a29fa025c03b028a053c5e2403b8076054c0a28bb080772e1c0a48c1a806f12ac01d8049006e053c68783c91a6101260e98d18807700dc2558143004e00ec000806b00ca3ea40f18043008a2c5c5db8c9901ca038c024820118ce088c498823f0d2e1a8413980c7005101262558cd10296) (ReplayFast.packedGroup 5 0x14400d83890da2000419c800d015e07fc16e40058286012c0028007000607e408381e5046e050c00480590476202440181330ff900267838003105e001c0f2814300c6003c013801d00320022003c00303f207940a1802300c600c402583af003a016400680af1ae500160018389000e002c6b780030712010c0fc814300ae0014227870906b60112005c1430096000c11b800703ca06940fc814300a2008c4e483130b4a02fc0308013002a054454a4007800607940d28143000e018c012801700160d9401f8ed2802f000c0f2814300c608ec02a400b800608dc2d385a5017e018417f8abe800f050c02540038286000c010881f060e00c44178033007600e4083802b00c9000e003881f00660c1c0058039020e1914001400b8cf21c0c41587351069001e40f882b004200cc00f8007105e002c2f3801704b5001e0b7861705fa3c1c40985e90052019444f802b000e017200fc0370042007c255802f10321ffc01685c9105e02a449d402f8956050c019802f105e3c1c0a78322805f11440178017001500be01983070076039c0ac402d828620643ff81370bce0c042e4808d06562312010c0110f81007e1b58021005e0e3403b8f07003e0c3c13d81db06ce01d401682c5008100be0a1802f007a061c0838047103e236c4098377007217a433e863a808f00cc40f400b905e279c2fb80290066002c246880a8077014c33b4037903e0e9c01d87ea8023011c01b81750efa004440f808700761fac02787d707062b1c5058812808f011c024881e808f05b40238d770d6a00dc5638813019a16a40ba8383009e017c6e187d6809305b40ba8383006e2b1c409838b043e179406685a905061f5c02487eb0d82016a02fc0dd122e075c375880680272a0c3be84ab029e019c53d400580260012000c00100bd019e00089648043069c010404d809a0082032c0a50041018e0008fa880c3000403f405d802609c202dc0010539016600087f480ab0004751405180023d5a027c26d004101261348020808f25b40104045800216fa021c01319c90106000801312e500f60008064807709ac0104037813e008201ac0c9004100ce0ca8020805f004c020804303010076009802e8033000400c85630afa00443fa82070361003600e800c8063000401e402f85523bac0c0402d815e37ec00640238026000404d402180021cda00fc6170ead00760e1807a8037070c02d4017820e01da00ac5a5041a29b2009c0010e6e00540de80130022381200ac1cb105e07140c78c2300aa004e0de87c100021cdc00981cb1b1a20ba009c001037a0422007c013096d002e0008731032a2062002c001037e)) (q (ReplayFast.packedGroup 1 0x82000c77d00221f040018143046e07e41c48043000a0a1c02883f70002169c07382ff167200d453740018286012c00181f900460c4c0f28063004e) (ReplayFast.packedGroup 0 0x1009a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23692 : (runProg 6 (evenMask 217) (s23692,get4 s23692 0) p23692).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h56 h60 h63 h64 h68 h78 h80 h88 h100 h103 h104 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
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
  have u4 := (R u68 Z141 68)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u17 := (R (R (R (R Z4173 u14 14) u56 56) u78 78) u120 120)
  have u81 := (R (R (R (R Z4174 u14 14) u56 56) u78 78) u120 120)
  have u33 := (R (R (R (R Z4175 u14 14) u56 56) u78 78) u120 120)
  have u97 := (R (R (R (R Z4176 u14 14) u56 56) u78 78) u120 120)
  have u36 := (R (R (R (R (R Z5153 u14 14) u56 56) u78 78) u100 100) u120 120)
  have u39 := (R (R (R (R (R Z5168 u14 14) u56 56) u78 78) u103 103) u120 120)
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have good : Claims4 f s23692 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5118 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1029 68),(R Z6532 u64 64),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R (R (R u39 Z2002 39) u40 40) u47 47),(R Z7446 u80 80),(R (R (R u39 Z2002 39) u40 40) u47 47),(R (R (R u39 Z2002 39) u40 40) u47 47)⟩,(R u60 Z3056 60)⟩,⟨⟨(R Z268 u14 14),Z5357,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u93 Z1292 93),(R Z6944 u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2240,Z7588,Z2240,Z2240⟩,Z3463⟩,⟨⟨Z509,(R Z6042 u80 80),Z509,Z509⟩,⟨(R u60 Z1429 60),Z7134,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2421 109),Z7757,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3873⟩,⟨⟨(R Z772 u80 80),Z6274,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z7298 u80 80),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u49 Z2682 49),Z4922⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5146 u14 14) u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u24 Z1107 24),Z6580,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2150,(R Z7472 u80 80),Z2150,Z2150⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u39 Z310 39),Z5448,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1352,Z6996,Z1352,Z1352⟩,⟨(R u60 (R u36 Z2256 36) 60),Z7621,(R u60 (R u36 Z2256 36) 60),(R u60 (R u36 Z2256 36) 60)⟩,Z3547⟩,⟨⟨Z544,(R Z6100 u64 64),Z544,Z544⟩,⟨(R Z1461 u124 124),Z7163,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u113 Z2508 113),Z7785,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z4745⟩,⟨⟨Z894,(R Z6326 u80 80),Z894,Z894⟩,⟨(R Z1655 u80 80),Z7357,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R Z2781 u120 120),Z5000⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5204 u56 56) u120 120),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u24 Z1155 24),Z6648,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2180,Z7494,Z2180,Z2180⟩,Z3306⟩,⟨⟨Z353,(R (R Z5568 u56 56) u120 120),Z353,Z353⟩,⟨Z1383,Z7029,Z1383,Z1383⟩,⟨(R u45 Z2301 45),Z7701,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3672⟩,⟨⟨Z564,Z6150,Z564,Z564⟩,⟨(R u93 Z1489 93),Z7208,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2552 113),Z7825,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z4772⟩,⟨⟨(R Z934 u81 81),Z6378,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),(R Z7387 u64 64),(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103)⟩,Z2942,(R (R (R (R Z5069 u14 14) u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 Z184 68),(R (R Z5299 u56 56) u120 120),(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u24 Z1206 24),(R Z6708 u64 64),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2217,Z7546,Z2217,Z2217⟩,Z3341⟩,⟨⟨Z455,(R (R Z5694 u56 56) u120 120),Z455,Z455⟩,⟨Z1410,Z7100,Z1410,Z1410⟩,⟨(R u109 Z2328 109),Z7728,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3758⟩,⟨⟨(R u68 Z600 68),Z6212,(R u68 Z600 68),(R u68 Z600 68)⟩,⟨(R u29 Z1509 29),Z7258,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2604 113),(R Z7848 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z4853⟩,⟨⟨(R Z988 u81 81),Z6436,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1946 u40 40),(R Z7414 u80 80),(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z2997,(R (R Z5091 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5125 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1037 u88 88),Z6544,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u120 120),(R Z7451 u80 80),(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R u104 (R Z2080 u103 103) 104) u120 120)⟩,(R u60 Z3066 60)⟩,⟨⟨Z283,(R (R Z5386 u56 56) u120 120),Z283,Z283⟩,⟨Z1321,Z6950,Z1321,Z1321⟩,⟨(R u36 Z2244 36),Z7593,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3488⟩,⟨⟨Z518,Z6062,Z518,Z518⟩,⟨(R u60 Z1433 60),Z7142,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R (R Z2458 u47 47) u64 64),(R Z7762 u64 64),(R (R Z2458 u47 47) u64 64),(R (R Z2458 u47 47) u64 64)⟩,Z3877⟩,⟨⟨Z782,(R Z6292 u64 64),Z782,Z782⟩,⟨(R u93 Z1582 93),(R Z7305 u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2719 113),Z4940⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5172 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,Z6588,Z1114,Z1114⟩,⟨Z2157,(R Z7476 u80 80),Z2157,Z2157⟩,Z3195⟩,⟨⟨Z328,(R (R Z5490 u56 56) u120 120),Z328,Z328⟩,⟨Z1356,Z7002,Z1356,Z1356⟩,⟨(R u60 Z2261 60),(R Z7632 u64 64),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3575⟩,⟨⟨Z548,Z6114,Z548,Z548⟩,⟨(R Z1465 u124 124),Z7170,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7789,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,(R (R Z4754 u14 14) u78 78)⟩,⟨⟨(R Z907 u17 17),(R Z6336 u80 80),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1712,Z7365,Z1712,Z1712⟩,Z2787,(R (R Z5043 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5223,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1187,Z6660,Z1187,Z1187⟩,⟨Z2185,Z7512,Z2185,Z2185⟩,(R (R Z3314 u120 120) u127 127)⟩,⟨⟨(R u24 Z367 24),Z5591,(R u24 Z367 24),(R u24 Z367 24)⟩,⟨Z1389,Z7066,Z1389,Z1389⟩,⟨(R u109 Z2315 109),Z7712,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3680⟩,⟨⟨Z569,Z6164,Z569,Z569⟩,⟨(R u93 Z1493 93),Z7221,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2556 113),(R Z7832 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z4785⟩,⟨⟨(R Z958 u17 17),(R Z6400 u64 64),(R Z958 u17 17),(R Z958 u17 17)⟩,⟨(R u36 Z1821 36),Z7395,(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u60 Z2962 60),(R (R Z5075 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u100 100),Z5316,(R (R u68 Z191 68) u100 100),(R (R u68 Z191 68) u100 100)⟩,⟨(R u24 Z1213 24),Z6894,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2222,Z7552,Z2222,Z2222⟩,Z3378⟩,⟨⟨(R Z481 u14 14),(R (R Z5721 u56 56) u120 120),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1414,Z7119,Z1414,Z1414⟩,⟨(R u45 Z2332 45),(R Z7732 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3764⟩,⟨⟨(R u68 Z611 68),(R Z6232 u64 64),(R u68 Z611 68),(R u68 Z611 68)⟩,⟨(R u93 Z1531 93),Z7272,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2614 113),(R (R Z4904 u14 14) u78 78)⟩,⟨⟨Z993,Z6494,Z993,Z993⟩,⟨(R u104 Z1954 104),(R Z7419 u80 80),(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u63 (R u60 Z3006 60) 63),(R (R Z5097 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5132 u14 14) u78 78),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u93 Z1076 93),Z6554,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2110 109),(R Z7456 u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R Z294 u78 78),Z5420,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1330,Z6985,Z1330,Z1330⟩,⟨(R u60 Z2248 60),(R Z7604 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3495⟩,⟨⟨Z533,Z6074,Z533,Z533⟩,⟨Z1442,Z7153,Z1442,Z1442⟩,⟨(R u104 Z2469 104),Z7776,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3881⟩,⟨⟨Z786,(R Z6300 u80 80),Z786,Z786⟩,⟨(R Z1604 u127 127),(R Z7331 u64 64),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2754,Z4952⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5181 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1142 u88 88),(R Z6600 u64 64),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2170,(R Z7484 u80 80),Z2170,Z2170⟩,Z3207⟩,⟨⟨Z334,(R (R Z5517 u56 56) u120 120),Z334,Z334⟩,⟨Z1360,Z7016,Z1360,Z1360⟩,⟨Z2275,Z7692,Z2275,Z2275⟩,Z3591⟩,⟨⟨Z555,Z6130,Z555,Z555⟩,⟨(R u29 Z1473 29),(R Z7191 u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2526 49),(R Z7796 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R (R Z4761 u14 14) u78 78)⟩,⟨⟨Z922,(R (R Z6348 u64 64) u80 80),Z922,Z922⟩,⟨(R (R Z1759 u97 97) u100 100),Z7378,(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,(R (R Z2836 u103 103) u120 120),(R (R Z5059 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5247,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1196 u88 88),Z6681,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2189,Z7517,Z2189,Z2189⟩,Z3319⟩,⟨⟨(R u104 (R u68 Z392 68) 104),(R (R Z5639 u56 56) u120 120),(R u104 (R u68 Z392 68) 104),(R u104 (R u68 Z392 68) 104)⟩,⟨Z1401,(R Z7073 u80 80),Z1401,Z1401⟩,⟨(R u109 Z2319 109),Z7716,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3710⟩,⟨⟨Z577,Z6182,Z577,Z577⟩,⟨(R u93 Z1497 93),Z7242,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2578 49),Z7838,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z4800⟩,⟨⟨Z969,Z6414,Z969,Z969⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z7401 u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z2989,(R (R Z5081 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5329,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u24 Z1223 24) u56 56),(R Z6916 u64 64),(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨Z2229,Z7559,Z2229,Z2229⟩,Z3422⟩,⟨⟨Z495,(R (R Z5803 u56 56) u120 120),Z495,Z495⟩,⟨Z1418,Z7125,Z1418,Z1418⟩,⟨(R u109 Z2356 109),Z7737,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3830⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6250,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1554 29),Z7278,(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2628,(R (R Z4908 u14 14) u78 78)⟩,⟨⟨(R u24 Z1000 24),Z6508,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u104 Z1966 104),(R Z7435 u80 80),(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z3045,(R (R Z5104 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z5141 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1088 93),(R Z6568 u64 64),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z2122 109),(R Z7468 u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z299 u78 78),Z5436,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1345,(R Z6991 u64 64),Z1345,Z1345⟩,⟨(R u60 Z2252 60),Z7616,(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3503⟩,⟨⟨Z539,Z6082,Z539,Z539⟩,⟨Z1450,Z7158,Z1450,Z1450⟩,⟨(R Z2484 u80 80),Z7780,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3885⟩,⟨⟨Z796,(R Z6314 u80 80),Z796,Z796⟩,⟨Z1639,Z7351,Z1639,Z1639⟩,Z2769,Z4979⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5194,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1146,Z6636,Z1146,Z1146⟩,⟨Z2176,(R (R Z7488 u64 64) u80 80),Z2176,Z2176⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R Z348 u103 103),Z5533,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1370,Z7022,Z1370,Z1370⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z7696 u64 64),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3618⟩,⟨⟨Z560,Z6142,Z560,Z560⟩,⟨(R u93 Z1485 93),(R Z7199 u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2532 49),Z7821,(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R (R Z4766 u14 14) u78 78)⟩,⟨⟨(R Z930 u81 81),Z6366,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1765,(R Z7382 u64 64),Z1765,Z1765⟩,(R u113 Z2921 113),(R (R Z5064 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z175 68),Z5261,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨Z1200,Z6693,Z1200,Z1200⟩,⟨Z2209,Z7529,Z2209,Z2209⟩,Z3325⟩,⟨⟨(R u65 Z440 65),Z5657,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1406,(R Z7080 u80 80),Z1406,Z1406⟩,⟨(R u109 Z2323 109),Z7721,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3722⟩,⟨⟨Z588,Z6200,Z588,Z588⟩,⟨(R u29 Z1502 29),Z7251,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2590 49),Z7844,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z4815⟩,⟨⟨(R Z983 u81 81),Z6426,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z7406 u80 80),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R Z2993 u124 124),(R (R Z5086 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5348 u56 56) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 Z1255 29),(R Z6937 u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2236,Z7579,Z2236,Z2236⟩,Z3433⟩,⟨⟨Z505,(R (R Z5858 u56 56) u120 120),Z505,Z505⟩,⟨Z1425,Z7130,Z1425,Z1425⟩,⟨(R u109 Z2361 109),Z7750,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3860⟩,⟨⟨(R Z747 u47 47),Z6260,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u29 Z1564 29),(R Z7286 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R (R Z2677 u100 100) u120 120),(R (R Z4915 u14 14) u78 78)⟩,⟨⟨(R u68 Z1018 68),Z6516,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u39 Z1996 39),(R Z7441 u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R Z3049 u124 124),(R (R (R (R Z5111 u14 14) u56 56) u78 78) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5120 u14 14) u78 78),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1030,Z6534,Z1030,Z1030⟩,⟨(R u104 Z2071 104),(R Z7447 u80 80),(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R u60 Z3060 60)⟩,⟨⟨Z270,(R (R Z5359 u56 56) u120 120),Z270,Z270⟩,⟨(R u93 Z1293 93),(R (R Z6945 u64 64) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2241,Z7590,Z2241,Z2241⟩,Z3464⟩,⟨⟨(R Z510 u78 78),(R Z6044 u80 80),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1430,Z7138,Z1430,Z1430⟩,⟨Z2435,Z7759,Z2435,Z2435⟩,Z3874⟩,⟨⟨(R Z773 u80 80),Z6278,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z7300 u80 80),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u113 Z2708 113),Z4931⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5159 u14 14) u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u24 Z1108 24),Z6582,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2151,(R (R Z7473 u64 64) u80 80),Z2151,Z2151⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R u39 Z315 39),(R (R Z5450 u56 56) u120 120),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1353,Z6997,Z1353,Z1353⟩,⟨(R u36 Z2257 36),Z7625,(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3564⟩,⟨⟨Z545,Z6106,Z545,Z545⟩,⟨(R Z1462 u124 124),Z7165,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u113 Z2511 113),(R Z7786 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R (R Z4751 u14 14) u78 78)⟩,⟨⟨(R Z904 u17 17),(R Z6328 u80 80),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z7361 u64 64),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R Z2783 u120 120),(R (R Z5025 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5208,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u24 Z1158 24),(R Z6652 u64 64),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2182,Z7495,Z2182,Z2182⟩,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨Z355,(R (R Z5573 u56 56) u120 120),Z355,Z355⟩,⟨Z1384,Z7034,Z1384,Z1384⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z7702,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,Z3674⟩,⟨⟨Z565,Z6154,Z565,Z565⟩,⟨(R u93 Z1490 93),Z7209,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2553 113),(R Z7826 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z4773⟩,⟨⟨Z936,Z6380,Z936,Z936⟩,⟨(R (R Z1815 u97 97) u100 100),Z7390,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,Z2946,(R (R Z5071 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z188 68),(R (R Z5308 u56 56) u120 120),(R u68 Z188 68),(R u68 Z188 68)⟩,⟨(R u24 Z1207 24),(R Z6710 u64 64),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2218,Z7547,Z2218,Z2218⟩,Z3372⟩,⟨⟨Z459,(R (R Z5703 u56 56) u120 120),Z459,Z459⟩,⟨Z1411,Z7101,Z1411,Z1411⟩,⟨Z2329,(R Z7729 u64 64),Z2329,Z2329⟩,Z3759⟩,⟨⟨Z601,Z6214,Z601,Z601⟩,⟨(R u93 Z1527 93),Z7259,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2605 113),(R Z7851 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4854⟩,⟨⟨Z989,Z6440,Z989,Z989⟩,⟨(R Z1948 u40 40),(R Z7416 u80 80),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R Z2998 u124 124),(R (R Z5093 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5127 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1042,Z6546,Z1042,Z1042⟩,⟨(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120),(R (R Z7452 u64 64) u80 80),(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120)⟩,(R u60 Z3067 60)⟩,⟨⟨Z285,(R (R Z5399 u56 56) u120 120),Z285,Z285⟩,⟨Z1322,Z6952,Z1322,Z1322⟩,⟨(R u60 Z2245 60),Z7598,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3489⟩,⟨⟨Z519,Z6064,Z519,Z519⟩,⟨Z1434,Z7143,Z1434,Z1434⟩,⟨(R (R (R Z2459 u40 40) u47 47) u64 64),Z7764,(R (R (R Z2459 u40 40) u47 47) u64 64),(R (R (R Z2459 u40 40) u47 47) u64 64)⟩,Z3878⟩,⟨⟨Z783,(R Z6294 u80 80),Z783,Z783⟩,⟨(R u93 Z1590 93),(R (R Z7306 u64 64) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2726 113),Z4941⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z5174 u14 14) u56 56) u78 78) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1128,Z6592,Z1128,Z1128⟩,⟨Z2159,(R Z7477 u80 80),Z2159,Z2159⟩,Z3197⟩,⟨⟨Z329,Z5492,Z329,Z329⟩,⟨Z1357,Z7003,Z1357,Z1357⟩,⟨(R u60 (R u36 Z2262 36) 60),Z7688,(R u60 (R u36 Z2262 36) 60),(R u60 (R u36 Z2262 36) 60)⟩,Z3578⟩,⟨⟨Z550,Z6118,Z550,Z550⟩,⟨(R u29 Z1468 29),(R Z7173 u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2522,(R Z7790 u64 64),Z2522,Z2522⟩,(R (R Z4755 u14 14) u78 78)⟩,⟨⟨(R Z908 u17 17),(R Z6342 u80 80),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u36 Z1723 36),Z7367,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u63 (R u39 Z2807 39) 63),(R (R Z5052 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5224,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1192,Z6668,Z1192,Z1192⟩,⟨Z2186,Z7513,Z2186,Z2186⟩,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨(R u68 Z380 68),(R (R Z5594 u56 56) u120 120),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1394,(R Z7067 u64 64),Z1394,Z1394⟩,⟨(R u109 Z2316 109),Z7713,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3682⟩,⟨⟨Z571,(R Z6166 u64 64),Z571,Z571⟩,⟨(R u93 Z1494 93),Z7238,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2557 113),Z7834,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z4787⟩,⟨⟨(R Z959 u17 17),Z6406,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u36 Z1826 36),(R Z7396 u64 64),(R u36 Z1826 36),(R u36 Z1826 36)⟩,Z2978,(R (R Z5076 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u100 100),Z5318,(R (R u68 Z192 68) u100 100),(R (R u68 Z192 68) u100 100)⟩,⟨(R u24 Z1215 24),Z6895,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2223,Z7553,Z2223,Z2223⟩,Z3382⟩,⟨⟨Z483,Z5732,Z483,Z483⟩,⟨Z1415,Z7121,Z1415,Z1415⟩,⟨(R u45 Z2334 45),Z7734,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3811⟩,⟨⟨(R Z614 u80 80),(R Z6234 u80 80),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1533 93),Z7273,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2615 113),(R (R Z4905 u14 14) u78 78)⟩,⟨⟨(R u24 Z994 24),Z6496,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u104 Z1961 104),(R Z7421 u80 80),(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u60 Z3009 60),(R (R (R (R Z5098 u14 14) u56 56) u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R (R Z5134 u14 14) u56 56) u78 78) u120 120),Z35,Z35⟩,⟨(R u93 Z1077 93),Z6560,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2115 109),(R Z7457 u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R Z295 u78 78),Z5422,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1335,Z6986,Z1335,Z1335⟩,⟨Z2249,Z7612,Z2249,Z2249⟩,Z3498⟩,⟨⟨Z534,Z6076,Z534,Z534⟩,⟨Z1444,Z7154,Z1444,Z1444⟩,⟨(R u104 Z2472 104),Z7777,(R u104 Z2472 104),(R u104 Z2472 104)⟩,Z3882⟩,⟨⟨Z787,(R Z6306 u80 80),Z787,Z787⟩,⟨Z1606,Z7344,Z1606,Z1606⟩,(R Z2756 u56 56),Z4960⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z5183 u14 14) u56 56) u78 78) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1143 u88 88),Z6630,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2171,(R (R Z7485 u64 64) u80 80),Z2171,Z2171⟩,Z3208⟩,⟨⟨Z340,Z5521,Z340,Z340⟩,⟨Z1363,Z7017,Z1363,Z1363⟩,⟨Z2281,Z7693,Z2281,Z2281⟩,Z3596⟩,⟨⟨Z556,Z6132,Z556,Z556⟩,⟨(R u29 Z1475 29),(R Z7195 u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2528 49),Z7818,(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R (R Z4762 u14 14) u78 78)⟩,⟨⟨Z923,Z6350,Z923,Z923⟩,⟨(R (R Z1760 u97 97) u100 100),Z7379,(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z5060 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5252,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1197 u88 88),Z6682,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2197,Z7525,Z2197,Z2197⟩,Z3320⟩,⟨⟨Z406,(R (R Z5648 u56 56) u120 120),Z406,Z406⟩,⟨Z1402,(R Z7075 u80 80),Z1402,Z1402⟩,⟨(R u109 Z2320 109),(R Z7717 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3716⟩,⟨⟨Z578,Z6194,Z578,Z578⟩,⟨(R u93 Z1499 93),(R Z7247 u64 64),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2579 49),(R Z7839 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z4802⟩,⟨⟨Z979,Z6416,Z979,Z979⟩,⟨(R u109 Z1905 109),(R Z7402 u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2990,(R (R Z5082 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5336 u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u24 Z1224 24) u56 56),(R Z6931 u64 64),(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨Z2230,(R Z7560 u64 64),Z2230,Z2230⟩,Z3424⟩,⟨⟨Z499,(R (R Z5812 u56 56) u120 120),Z499,Z499⟩,⟨(R u60 Z1420 60),Z7126,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2357 109),Z7739,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3854⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6254,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1555 29),Z7281,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u60 (R u36 Z2648 36) 60),(R (R Z4909 u14 14) u78 78)⟩,⟨⟨(R u24 Z1002 24),Z6510,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1969,(R Z7437 u80 80),Z1969,Z1969⟩,(R (R Z3046 u124 124) u127 127),(R (R Z5106 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z5142 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1095,Z6574,Z1095,Z1095⟩,⟨(R u109 Z2128 109),(R Z7469 u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z300,Z5437,Z300,Z300⟩,⟨Z1347,Z6992,Z1347,Z1347⟩,⟨(R u36 Z2253 36),Z7618,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3505⟩,⟨⟨Z541,Z6086,Z541,Z541⟩,⟨Z1451,Z7159,Z1451,Z1451⟩,⟨(R u49 Z2490 49),(R Z7781 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3886⟩,⟨⟨Z797,(R Z6316 u80 80),Z797,Z797⟩,⟨Z1645,(R Z7352 u64 64),Z1645,Z1645⟩,Z2777,Z4980⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5196,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1147 u88 88),Z6640,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2177,Z7490,Z2177,Z2177⟩,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩,⟨⟨(R Z349 u103 103),Z5535,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1376,Z7024,Z1376,Z1376⟩,⟨(R (R Z2294 u100 100) u124 124),Z7698,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3619⟩,⟨⟨Z561,Z6144,Z561,Z561⟩,⟨(R u93 Z1486 93),(R Z7200 u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2549 113),(R Z7822 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z4768⟩,⟨⟨(R Z931 u81 81),Z6368,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u39 (R u36 Z1770 36) 39),Z7383,(R u39 (R u36 Z1770 36) 39),(R u39 (R u36 Z1770 36) 39)⟩,(R u113 Z2927 113),(R (R Z5066 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z178 68),(R (R Z5264 u56 56) u120 120),(R u68 Z178 68),(R u68 Z178 68)⟩,⟨(R u24 Z1202 24),Z6694,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2210 u47 47),Z7532,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3333⟩,⟨⟨(R u65 Z441 65),(R (R Z5659 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1407,(R (R Z7081 u64 64) u80 80),Z1407,Z1407⟩,⟨(R u109 Z2324 109),(R Z7722 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3733⟩,⟨⟨(R Z590 u4 4),Z6206,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u29 Z1504 29),Z7252,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2591 49),(R Z7845 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R (R Z4822 u56 56) u120 120)⟩,⟨⟨(R Z984 u81 81),Z6428,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1924,(R Z7409 u80 80),Z1924,Z1924⟩,(R Z2994 u124 124),(R (R Z5088 u14 14) u78 78)⟩⟩,⟨⟨⟨Z244,Z5350,Z244,Z244⟩,⟨(R u93 Z1281 93),(R Z6939 u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2237,Z7581,Z2237,Z2237⟩,Z3434⟩,⟨⟨(R Z506 u78 78),Z6030,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u60 Z1426 60),Z7131,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2363 109),Z7752,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3861⟩,⟨⟨(R Z748 u47 47),Z6268,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R u29 Z1565 29),(R Z7289 u64 64),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R (R Z2678 u100 100) u124 124),(R (R Z4916 u14 14) u78 78)⟩,⟨⟨(R u68 Z1023 68),Z6518,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R (R (R u39 Z1998 39) u40 40) u47 47),(R Z7442 u80 80),(R (R (R u39 Z1998 39) u40 40) u47 47),(R (R (R u39 Z1998 39) u40 40) u47 47)⟩,(R (R Z3050 u124 124) u127 127),(R (R Z5113 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5121 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u68 Z1031 68),Z6536,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120),(R Z7448 u80 80),(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120)⟩,(R u60 Z3061 60)⟩,⟨⟨Z276,Z5366,Z276,Z276⟩,⟨(R Z1304 u81 81),Z6948,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2242,Z7591,Z2242,Z2242⟩,Z3465⟩,⟨⟨(R Z511 u78 78),Z6046,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u60 Z1431 60),Z7139,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2448,Z7760,Z2448,Z2448⟩,Z3875⟩,⟨⟨(R Z774 u80 80),Z6284,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1580 93),(R Z7301 u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2713 113),Z4938⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R (R Z5161 u14 14) u56 56) u78 78) u120 120),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u24 Z1109 24),Z6584,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z2152,(R Z7474 u80 80),Z2152,Z2152⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u39 Z320 39),(R (R Z5460 u56 56) u120 120),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1354,Z6998,Z1354,Z1354⟩,⟨(R u60 Z2258 60),(R Z7626 u64 64),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3566⟩,⟨⟨Z546,(R Z6110 u80 80),Z546,Z546⟩,⟨(R Z1463 u124 124),(R Z7166 u64 64),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u113 Z2512 113),Z7787,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R (R Z4752 u14 14) u78 78)⟩,⟨⟨(R Z905 u17 17),(R Z6330 u80 80),(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R (R Z1657 u80 80) u88 88),Z7363,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R Z2784 u120 120),Z5036⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5211,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1167,Z6654,Z1167,Z1167⟩,⟨Z2183,Z7498,Z2183,Z2183⟩,(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨⟨(R u24 Z356 24),(R (R Z5582 u56 56) u120 120),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1385,Z7059,Z1385,Z1385⟩,⟨(R u109 Z2313 109),Z7703,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3675⟩,⟨⟨Z566,Z6156,Z566,Z566⟩,⟨(R u93 Z1491 93),Z7217,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2554 113),(R Z7829 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z4778⟩,⟨⟨Z941,Z6382,Z941,Z941⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z7391 u64 64),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u60 Z2958 60),(R (R Z5073 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u100 100),Z5313,(R (R u68 Z189 68) u100 100),(R (R u68 Z189 68) u100 100)⟩,⟨(R u24 Z1209 24),(R Z6712 u64 64),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2219,Z7549,Z2219,Z2219⟩,Z3373⟩,⟨⟨Z462,Z5718,Z462,Z462⟩,⟨Z1412,(R Z7106 u64 64),Z1412,Z1412⟩,⟨(R u45 Z2330 45),Z7730,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3762⟩,⟨⟨(R u68 Z605 68),Z6224,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u93 Z1528 93),Z7260,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2612 113),(R Z7852 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R (R Z4855 u56 56) u120 120)⟩,⟨⟨(R u24 Z990 24),Z6444,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u104 Z1951 104),(R Z7417 u80 80),(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z2999,(R (R Z5095 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5129 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1044 29),Z6548,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2083,(R Z7454 u80 80),Z2083,Z2083⟩,(R u60 Z3068 60)⟩,⟨⟨Z286,(R (R Z5404 u56 56) u120 120),Z286,Z286⟩,⟨Z1327,(R Z6958 u64 64),Z1327,Z1327⟩,⟨Z2246,Z7599,Z2246,Z2246⟩,Z3491⟩,⟨⟨Z522,Z6066,Z522,Z522⟩,⟨Z1440,(R Z7144 u64 64),Z1440,Z1440⟩,⟨(R (R (R Z2460 u40 40) u47 47) u64 64),(R Z7765 u64 64),(R (R (R Z2460 u40 40) u47 47) u64 64),(R (R (R Z2460 u40 40) u47 47) u64 64)⟩,Z3879⟩,⟨⟨Z784,(R Z6296 u80 80),Z784,Z784⟩,⟨(R u93 Z1591 93),Z7311,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2731,Z4945⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5176 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1138,Z6594,Z1138,Z1138⟩,⟨Z2164,(R (R Z7478 u64 64) u80 80),Z2164,Z2164⟩,Z3198⟩,⟨⟨Z331,(R (R Z5495 u56 56) u120 120),Z331,Z331⟩,⟨Z1358,Z7004,Z1358,Z1358⟩,⟨Z2269,Z7690,Z2269,Z2269⟩,Z3585⟩,⟨⟨Z551,Z6120,Z551,Z551⟩,⟨(R u29 Z1469 29),Z7181,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2523 49),Z7792,(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R (R Z4756 u14 14) u78 78)⟩,⟨⟨Z920,(R Z6344 u80 80),Z920,Z920⟩,⟨Z1755,(R Z7369 u64 64),Z1755,Z1755⟩,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z5057 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5231 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1193,(R Z6672 u64 64),Z1193,Z1193⟩,⟨Z2187,Z7515,Z2187,Z2187⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨(R u104 Z383 104),Z5619,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1395,(R Z7069 u80 80),Z1395,Z1395⟩,⟨(R u109 Z2317 109),Z7714,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3684⟩,⟨⟨Z572,(R Z6168 u64 64),Z572,Z572⟩,⟨(R u93 Z1495 93),Z7239,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2558 113),Z7835,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z4788⟩,⟨⟨(R Z960 u17 17),Z6410,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u36 Z1832 36),(R Z7397 u64 64),(R u36 Z1832 36),(R u36 Z1832 36)⟩,Z2979,(R (R Z5077 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u100 100),(R (R Z5323 u56 56) u120 120),(R (R u68 Z193 68) u100 100),(R (R u68 Z193 68) u100 100)⟩,⟨(R u24 Z1218 24),Z6912,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2224,Z7554,Z2224,Z2224⟩,Z3385⟩,⟨⟨Z488,(R (R Z5739 u56 56) u120 120),Z488,Z488⟩,⟨Z1416,Z7122,Z1416,Z1416⟩,⟨(R u45 Z2335 45),Z7735,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3813⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6238,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1535 93),Z7275,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2616 113),(R (R Z4906 u14 14) u78 78)⟩,⟨⟨(R u24 Z996 24),Z6498,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u104 Z1962 104),(R (R Z7422 u64 64) u80 80),(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u63 Z3018 63),(R (R Z5100 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5136 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1082 93),Z6564,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2116 109),(R Z7459 u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z296,Z5426,Z296,Z296⟩,⟨Z1336,Z6987,Z1336,Z1336⟩,⟨(R u60 (R u36 Z2250 36) 60),Z7613,(R u60 (R u36 Z2250 36) 60),(R u60 (R u36 Z2250 36) 60)⟩,Z3500⟩,⟨⟨Z536,Z6078,Z536,Z536⟩,⟨Z1445,Z7155,Z1445,Z1445⟩,⟨(R u104 Z2475 104),Z7778,(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3883⟩,⟨⟨Z794,(R Z6310 u80 80),Z794,Z794⟩,⟨(R u24 Z1623 24),Z7346,(R u24 Z1623 24),(R u24 Z1623 24)⟩,(R Z2757 u56 56),Z4961⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z5188 u14 14) u56 56) u78 78) u120 120),Z88,Z88⟩,⟨(R Z1144 u88 88),Z6632,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2172,(R Z7486 u80 80),Z2172,Z2172⟩,Z3209⟩,⟨⟨Z343,Z5526,Z343,Z343⟩,⟨Z1368,Z7019,Z1368,Z1368⟩,⟨(R Z2291 u124 124),Z7694,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3614⟩,⟨⟨Z557,Z6134,Z557,Z557⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z7196 u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u49 Z2529 49),Z7819,(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R (R Z4763 u14 14) u78 78)⟩,⟨⟨Z926,Z6352,Z926,Z926⟩,⟨(R (R Z1761 u97 97) u100 100),Z7380,(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R Z5061 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5254 u56 56) u120 120),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1198 u88 88),Z6684,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2198,Z7526,Z2198,Z2198⟩,Z3321⟩,⟨⟨(R u1 Z408 1),Z5654,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1404,(R Z7076 u80 80),Z1404,Z1404⟩,⟨(R u109 Z2321 109),Z7718,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3718⟩,⟨⟨Z581,Z6196,Z581,Z581⟩,⟨Z1500,Z7248,Z1500,Z1500⟩,⟨(R u49 Z2586 49),Z7840,(R u49 Z2586 49),(R u49 Z2586 49)⟩,(R (R Z4809 u56 56) u120 120)⟩,⟨⟨Z980,Z6422,Z980,Z980⟩,⟨(R u109 Z1906 109),(R Z7404 u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2991,(R (R Z5083 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5341,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u24 Z1226 24) u56 56),(R Z6932 u80 80),(R (R u24 Z1226 24) u56 56),(R (R u24 Z1226 24) u56 56)⟩,⟨Z2231,(R Z7565 u64 64),Z2231,Z2231⟩,Z3427⟩,⟨⟨Z500,(R (R Z5839 u56 56) u120 120),Z500,Z500⟩,⟨(R u60 Z1422 60),(R Z7127 u64 64),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2358 109),Z7748,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3858⟩,⟨⟨Z724,Z6256,Z724,Z724⟩,⟨(R u29 Z1556 29),(R Z7282 u64 64),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R Z4910 u14 14) u78 78)⟩,⟨⟨Z1004,Z6512,Z1004,Z1004⟩,⟨Z1975,(R Z7438 u80 80),Z1975,Z1975⟩,(R (R Z3047 u124 124) u127 127),(R (R Z5108 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z5143 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1098 24),Z6576,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R Z2133 u97 97),(R Z7470 u80 80),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3158⟩,⟨⟨(R u39 Z304 39),(R (R Z5439 u56 56) u120 120),(R u39 Z304 39),(R u39 Z304 39)⟩,⟨Z1348,Z6994,Z1348,Z1348⟩,⟨(R u60 Z2254 60),Z7619,(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3545⟩,⟨⟨Z542,Z6090,Z542,Z542⟩,⟨Z1453,Z7160,Z1453,Z1453⟩,⟨(R u113 Z2506 113),Z7782,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R (R Z4733 u14 14) u78 78)⟩,⟨⟨Z802,(R Z6322 u80 80),Z802,Z802⟩,⟨(R (R Z1653 u80 80) u88 88),Z7353,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z2778,Z4991⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5197,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1148,Z6644,Z1148,Z1148⟩,⟨Z2178,Z7491,Z2178,Z2178⟩,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩,⟨⟨(R Z351 u103 103),(R (R Z5538 u56 56) u120 120),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1380,Z7025,Z1380,Z1380⟩,⟨(R u45 Z2298 45),Z7699,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3620⟩,⟨⟨Z562,Z6146,Z562,Z562⟩,⟨(R u93 Z1487 93),(R (R Z7201 u64 64) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2550 113),Z7823,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z4769⟩,⟨⟨(R Z932 u81 81),Z6374,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),Z7384,(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩,(R u113 Z2933 113),(R (R Z5067 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z179 68),(R (R Z5281 u56 56) u120 120),(R u68 Z179 68),(R u68 Z179 68)⟩,⟨(R u24 Z1203 24),Z6696,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2212 u47 47),Z7533,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3335⟩,⟨⟨(R u65 Z446 65),(R (R Z5676 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1408,Z7086,Z1408,Z1408⟩,⟨(R u109 Z2325 109),Z7725,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3735⟩,⟨⟨(R u68 Z593 68),Z6208,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u29 Z1505 29),Z7255,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2602 113),Z7846,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z4831⟩,⟨⟨(R Z985 u81 81),Z6430,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1943,(R (R Z7410 u64 64) u80 80),Z1943,Z1943⟩,(R Z2995 u124 124),(R (R Z5089 u14 14) u78 78)⟩⟩,⟨⟨⟨Z247,Z5352,Z247,Z247⟩,⟨(R u93 Z1286 93),(R Z6940 u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2238,Z7582,Z2238,Z2238⟩,Z3437⟩,⟨⟨(R Z507 u78 78),Z6034,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1427,Z7132,Z1427,Z1427⟩,⟨(R u109 Z2409 109),(R Z7753 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3866⟩,⟨⟨(R Z750 u47 47),Z6270,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z7292 u64 64),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R (R Z4917 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨Z1024,Z6525,Z1024,Z1024⟩,⟨(R (R (R u39 Z1999 39) u40 40) u47 47),(R (R Z7443 u64 64) u80 80),(R (R (R u39 Z1999 39) u40 40) u47 47),(R (R (R u39 Z1999 39) u40 40) u47 47)⟩,(R u60 Z3054 60),(R (R Z5115 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z5123 u14 14) u56 56) u78 78) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1035 68),Z6542,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120),(R Z7449 u80 80),(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120)⟩,(R u60 Z3062 60)⟩,⟨⟨Z277,(R (R Z5369 u56 56) u120 120),Z277,Z277⟩,⟨Z1307,Z6949,Z1307,Z1307⟩,⟨Z2243,Z7592,Z2243,Z2243⟩,Z3469⟩,⟨⟨Z512,Z6050,Z512,Z512⟩,⟨(R u60 Z1432 60),Z7140,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R (R Z2456 u40 40) u47 47) u64 64),Z7761,(R (R (R Z2456 u40 40) u47 47) u64 64),(R (R (R Z2456 u40 40) u47 47) u64 64)⟩,Z3876⟩,⟨⟨Z776,(R Z6290 u64 64),Z776,Z776⟩,⟨(R u93 Z1581 93),(R Z7302 u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2714 113),Z4939⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5163 u14 14) u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u24 Z1111 24),Z6586,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2156,(R Z7475 u80 80),Z2156,Z2156⟩,(R Z3183 u61 61)⟩,⟨⟨Z321,(R (R Z5477 u56 56) u120 120),Z321,Z321⟩,⟨Z1355,Z6999,Z1355,Z1355⟩,⟨(R u60 (R u36 Z2259 36) 60),(R Z7629 u64 64),(R u60 (R u36 Z2259 36) 60),(R u60 (R u36 Z2259 36) 60)⟩,Z3572⟩,⟨⟨Z547,(R Z6112 u80 80),Z547,Z547⟩,⟨(R Z1464 u124 124),(R Z7169 u64 64),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u113 Z2515 113),Z7788,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R (R Z4753 u14 14) u78 78)⟩,⟨⟨(R Z906 u17 17),(R Z6334 u80 80),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R (R Z1658 u80 80) u88 88),Z7364,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R Z2786 u120 120),(R (R Z5038 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5218 u56 56) u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1186,Z6658,Z1186,Z1186⟩,⟨Z2184,(R Z7500 u64 64),Z2184,Z2184⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨(R u24 Z361 24),Z5587,(R u24 Z361 24),(R u24 Z361 24)⟩,⟨Z1388,Z7061,Z1388,Z1388⟩,⟨(R u109 Z2314 109),(R Z7704 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3677⟩,⟨⟨Z568,Z6162,Z568,Z568⟩,⟨(R u93 Z1492 93),Z7220,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2555 113),Z7830,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z4784⟩,⟨⟨(R Z957 u17 17),Z6396,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u36 Z1820 36),(R Z7394 u64 64),(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R u60 Z2959 60),(R (R Z5074 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),Z5314,(R (R u68 Z190 68) u100 100),(R (R u68 Z190 68) u100 100)⟩,⟨(R u24 Z1212 24),Z6891,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2220,Z7550,Z2220,Z2220⟩,Z3375⟩,⟨⟨Z475,Z5719,Z475,Z475⟩,⟨Z1413,Z7118,Z1413,Z1413⟩,⟨(R u45 Z2331 45),(R Z7731 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3763⟩,⟨⟨(R u68 Z606 68),(R Z6230 u64 64),(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u93 Z1530 93),(R Z7264 u64 64),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2613 113),Z4887⟩,⟨⟨Z991,(R Z6448 u64 64),Z991,Z991⟩,⟨(R u104 Z1953 104),(R Z7418 u80 80),(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R u63 (R u60 Z3005 60) 63),(R (R Z5096 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5131 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1070 93),Z6550,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z2084 45),(R Z7455 u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u60 Z3072 60)⟩,⟨⟨Z289,(R (R Z5413 u56 56) u120 120),Z289,Z289⟩,⟨Z1329,Z6983,Z1329,Z1329⟩,⟨(R u36 Z2247 36),Z7600,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3493⟩,⟨⟨Z531,Z6068,Z531,Z531⟩,⟨Z1441,Z7152,Z1441,Z1441⟩,⟨(R u104 Z2466 104),(R Z7768 u64 64),(R u104 Z2466 104),(R u104 Z2466 104)⟩,Z3880⟩,⟨⟨Z785,(R Z6298 u80 80),Z785,Z785⟩,⟨(R u93 Z1593 93),(R Z7319 u64 64),(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2734,Z4950⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z5179 u14 14) u56 56) u78 78) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1140,Z6596,Z1140,Z1140⟩,⟨Z2165,(R Z7481 u80 80),Z2165,Z2165⟩,Z3205⟩,⟨⟨Z332,(R (R Z5504 u56 56) u120 120),Z332,Z332⟩,⟨Z1359,Z7007,Z1359,Z1359⟩,⟨Z2272,Z7691,Z2272,Z2272⟩,Z3589⟩,⟨⟨Z554,Z6126,Z554,Z554⟩,⟨(R u29 Z1471 29),Z7183,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2525 49),Z7794,(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R (R Z4757 u14 14) u78 78)⟩,⟨⟨Z921,(R (R Z6346 u64 64) u80 80),Z921,Z921⟩,⟨Z1756,Z7377,Z1756,Z1756⟩,(R (R Z2835 u120 120) u127 127),(R (R Z5058 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5243 u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1195 u88 88),Z6674,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2188,Z7516,Z2188,Z2188⟩,Z3317⟩,⟨⟨(R u104 (R u68 Z386 68) 104),(R (R Z5621 u56 56) u120 120),(R u104 (R u68 Z386 68) 104),(R u104 (R u68 Z386 68) 104)⟩,⟨Z1396,(R Z7072 u80 80),Z1396,Z1396⟩,⟨(R u109 Z2318 109),Z7715,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3708⟩,⟨⟨Z575,Z6178,Z575,Z575⟩,⟨(R u93 Z1496 93),Z7241,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2576 49),(R Z7836 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z4799⟩,⟨⟨Z967,Z6412,Z967,Z967⟩,⟨Z1871,(R Z7398 u80 80),Z1871,Z1871⟩,Z2982,(R (R Z5079 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5328,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1222 24),Z6914,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2225,Z7555,Z2225,Z2225⟩,Z3417⟩,⟨⟨Z489,(R (R Z5798 u56 56) u120 120),Z489,Z489⟩,⟨(R u60 Z1417 60),Z7124,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2337 45),Z7736,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3823⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6242,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1553,Z7276,Z1553,Z1553⟩,(R u113 Z2617 113),(R (R Z4907 u14 14) u78 78)⟩,⟨⟨Z998,Z6500,Z998,Z998⟩,⟨(R u104 Z1963 104),(R Z7434 u80 80),(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3041,(R (R Z5103 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5139 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1083 93),(R Z6566 u64 64),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2121 109),(R (R Z7460 u64 64) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z297 u78 78),(R (R Z5427 u56 56) u120 120),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1344,Z6990,Z1344,Z1344⟩,⟨(R u36 Z2251 36),Z7614,(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3501⟩,⟨⟨Z537,Z6080,Z537,Z537⟩,⟨Z1447,Z7156,Z1447,Z1447⟩,⟨(R u104 Z2478 104),Z7779,(R u104 Z2478 104),(R u104 Z2478 104)⟩,Z3884⟩,⟨⟨Z795,(R Z6312 u80 80),Z795,Z795⟩,⟨(R Z1629 u64 64),Z7349,(R Z1629 u64 64),(R Z1629 u64 64)⟩,Z2768,(R (R Z4962 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5193,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1145 u88 88),Z6634,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2174,(R (R Z7487 u64 64) u80 80),Z2174,Z2174⟩,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z347,(R (R Z5528 u56 56) u120 120),Z347,Z347⟩,⟨Z1369,Z7020,Z1369,Z1369⟩,⟨(R (R Z2292 u100 100) u124 124),Z7695,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3615⟩,⟨⟨Z559,Z6136,Z559,Z559⟩,⟨(R u93 Z1484 93),(R Z7197 u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2531 49),Z7820,(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R (R (R (R Z4764 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨Z927,Z6362,Z927,Z927⟩,⟨(R (R Z1762 u97 97) u100 100),Z7381,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,(R (R Z2839 u103 103) u127 127),(R (R Z5062 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5259,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1199 u88 88),(R Z6688 u64 64),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2199,Z7527,Z2199,Z2199⟩,Z3323⟩,⟨⟨(R u65 Z434 65),Z5656,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1405,(R Z7078 u80 80),Z1405,Z1405⟩,⟨(R u109 Z2322 109),Z7720,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3719⟩,⟨⟨Z584,Z6198,Z584,Z584⟩,⟨(R u29 Z1501 29),Z7250,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2588 49),(R Z7842 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z4814⟩,⟨⟨Z981,Z6424,Z981,Z981⟩,⟨(R u109 Z1917 109),(R Z7405 u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2992,(R (R (R (R Z5084 u14 14) u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5345,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u24 Z1227 24) u56 56),(R Z6936 u80 80),(R (R u24 Z1227 24) u56 56),(R (R u24 Z1227 24) u56 56)⟩,⟨Z2235,(R Z7566 u64 64),Z2235,Z2235⟩,Z3432⟩,⟨⟨Z501,(R (R Z5848 u56 56) u120 120),Z501,Z501⟩,⟨(R u60 Z1423 60),Z7128,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2360 109),Z7749,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3859⟩,⟨⟨Z729,Z6258,Z729,Z729⟩,⟨(R u63 (R u29 Z1557 29) 63),Z7285,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R (R Z2676 u120 120) u124 124),(R (R Z4914 u14 14) u78 78)⟩,⟨⟨(R u24 Z1007 24),Z6514,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u39 Z1989 39),(R Z7439 u80 80),(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R (R Z3048 u124 124) u127 127),(R (R Z5109 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z5144 u14 14) u56 56) u78 78) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1102,Z6578,Z1102,Z1102⟩,⟨Z2136,(R Z7471 u80 80),Z2136,Z2136⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨(R u39 Z309 39),Z5443,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1349,Z6995,Z1349,Z1349⟩,⟨Z2255,Z7620,Z2255,Z2255⟩,Z3546⟩,⟨⟨Z543,(R Z6098 u64 64),Z543,Z543⟩,⟨Z1456,Z7161,Z1456,Z1456⟩,⟨(R u113 Z2507 113),Z7784,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z4736⟩,⟨⟨Z883,(R Z6324 u80 80),Z883,Z883⟩,⟨(R Z1654 u88 88),Z7355,(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2780,Z4997⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5201,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1154 24),Z6645,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2179,Z7492,Z2179,Z2179⟩,(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩,⟨⟨(R Z352 u103 103),(R (R Z5555 u56 56) u120 120),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1382,Z7028,Z1382,Z1382⟩,⟨(R u45 Z2299 45),Z7700,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3671⟩,⟨⟨Z563,Z6148,Z563,Z563⟩,⟨(R u93 Z1488 93),Z7205,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2551 113),Z7824,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z4770⟩,⟨⟨(R Z933 u81 81),Z6376,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),Z7386,(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,(R u113 Z2934 113),(R (R Z5068 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z181 68),(R (R Z5294 u56 56) u120 120),(R u68 Z181 68),(R u68 Z181 68)⟩,⟨(R u24 Z1204 24),(R Z6700 u64 64),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z2214 u47 47),Z7534,(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3339⟩,⟨⟨(R u65 Z447 65),(R (R Z5689 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1409,(R Z7094 u64 64),Z1409,Z1409⟩,⟨(R u109 Z2326 109),(R Z7726 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3756⟩,⟨⟨(R u68 Z599 68),Z6210,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u29 Z1507 29),(R Z7256 u64 64),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2603 113),(R Z7847 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z4836⟩,⟨⟨(R Z986 u81 81),Z6434,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1945 u40 40),(R Z7413 u80 80),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R Z2996 u124 124),(R (R Z5090 u14 14) u78 78)⟩⟩,⟨⟨⟨Z263,Z5356,Z263,Z263⟩,⟨(R u93 Z1287 93),(R Z6941 u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2239,Z7584,Z2239,Z2239⟩,Z3460⟩,⟨⟨(R Z508 u78 78),Z6038,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u60 Z1428 60),Z7133,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2412 109),Z7754,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3868⟩,⟨⟨(R Z771 u80 80),Z6272,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1567 29),(R Z7296 u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R Z4919 u14 14) u78 78)⟩,⟨⟨(R u68 Z1025 68),Z6528,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R (R (R u39 Z2001 39) u40 40) u47 47),(R Z7444 u80 80),(R (R (R u39 Z2001 39) u40 40) u47 47),(R (R (R u39 Z2001 39) u40 40) u47 47)⟩,(R u60 Z3055 60),(R (R Z5116 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23692 ok23692)
