import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s33532 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3375485) (lf 548869) (lf 548869)) (node (lf 3288637449) (lf 139648178307096) (lf 3288637449) (lf 3288637449)) (node (lf 127007083520135) (lf 117659824472116) (lf 127007083520135) (lf 127007083520135)) (node (lf 7315742797) (lf 96768163708966) (lf 7315742797) (lf 7315742797))) (node (node (lf 2885787659) (lf 954870333990141982) (lf 2885787659) (lf 2885787659)) (node (lf 8781442908838841073806) (lf 8855355975473992138780) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306155323589) (lf 9371909871923351961676) (lf 130306155323589) (lf 130306155323589)) (node (lf 8892402629997261095088) (lf 8560081975002093977638) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1220629) (lf 954873085252239432) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 9371864810638310735902) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426781003847) (lf 90169080578056) (lf 65426781003847) (lf 65426781003847)) (lf 210015244632126)) (node (node (lf 101715094462601) (lf 9371648634557661675544) (lf 101715094462601) (lf 101715094462601)) (node (lf 864795044384964764) (lf 8855401020266358947884) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1876163) (lf 129751768203276) (lf 1876163) (lf 1876163)) (lf 3260741))) (node (node (node (lf 1597579) (lf 783709901133471768) (lf 1597579) (lf 1597579)) (node (lf 11611234443) (lf 7895918118056491204636) (lf 11611234443) (lf 11611234443)) (node (lf 4899528713) (lf 8855337980866691924032) (lf 4899528713) (lf 4899528713)) (node (lf 130307497500845) (lf 127555697705016) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 95118293049483) (lf 954857684640227372) (lf 95118293049483) (lf 95118293049483)) (node (lf 7583703085) (lf 9372026939125384740892) (lf 7583703085) (lf 7583703085)) (node (lf 6510223437) (lf 9371909876321398472788) (lf 6510223437) (lf 6510223437)) (node (lf 7852679221) (lf 7231952435987167510576) (lf 7852679221) (lf 7852679221))) (node (node (lf 117108525703317) (lf 1080976068271767619) (lf 117108525703317) (lf 117108525703317)) (node (lf 1107986675349635222) (lf 7084333445201925619756) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 6510272537) (lf 7674674271766769500168) (lf 6510272537) (lf 6510272537)) (lf 3457297)) (node (node (lf 990895282651824268) (lf 7527046284777389129752) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 17114325167) (lf 8265006131814288850990) (lf 17114325167) (lf 17114325167)) (node (lf 15906709733) (lf 8560036925811680657422) (lf 15906709733) (lf 15906709733)) (lf 3277145))) (node (node (node (lf 13221666949) (lf 1143997876692082712) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577771) (lf 95667980976156) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912455614601) (lf 8265105220901695832128) (lf 114912455614601) (lf 114912455614601)) (node (lf 140203907735783) (lf 129756331606096) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 25840603750407) (lf 900818886352863267) (lf 25840603750407) (lf 25840603750407)) (node (lf 131954281685164) (lf 7895990176750040891422) (lf 131954281685164) (lf 131954281685164)) (node (lf 1728595) (lf 8559928836122088685576) (lf 1728595) (lf 1728595)) (node (lf 1684411689229664342) (lf 8707746009480191049784) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 47830836371475) (lf 16107044931) (lf 47830836371475) (lf 47830836371475)) (node (lf 12416622745) (lf 8855247897879028072492) (lf 12416622745) (lf 12416622745)) (node (lf 1728715) (lf 114358336749576) (lf 1728715) (lf 1728715)) (lf 3178789)) (node (node (lf 1368227) (lf 7084360455804573614104) (lf 1368227) (lf 1368227)) (node (lf 581699) (lf 123156980039726) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 1212436) (lf 16040927463) (lf 16040927463)) (lf 3228003))) (node (node (node (lf 7305658333200028598407) (lf 963856087936163868) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8707709976289488437388) (lf 7822284264148849655836) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1053954476615417994) (lf 9371900862525073948744) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 62129722499121) (lf 8707655926492527198244) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5436219405) (lf 900827140743299136) (lf 5436219405) (lf 5436219405)) (node (lf 64325255864357) (lf 7822284265248361283614) (lf 64325255864357) (lf 64325255864357)) (node (lf 117112149942421) (lf 90169080578056) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577798329) (lf 127556503011396) (lf 16577798329) (lf 16577798329))) (node (node (lf 118208171532423) (lf 1144031961552699459) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575925) (lf 112161729380396) (lf 4362575925) (lf 4362575925)) (node (lf 123709958095056) (lf 107761535320076) (lf 123709958095056) (lf 123709958095056)) (lf 3424565)) (node (node (lf 56628003266567) (lf 109961363914776) (lf 56628003266567) (lf 56628003266567)) (node (lf 125908377215173) (lf 8265006135112823734324) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257865) (lf 6789149499130388987926) (lf 15638257865) (lf 15638257865)) (lf 3375473)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046733833) (lf 8855401009271242670104) (lf 7046733833) (lf 7046733833)) (node (lf 1035937878814244998) (lf 7896161325630509187124) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7584194605) (lf 127554489745446) (lf 7584194605) (lf 7584194605))) (node (node (lf 11476770955) (lf 1144021518340046878) (lf 11476770955) (lf 11476770955)) (node (lf 1450033) (lf 123155772080156) (lf 1450033) (lf 1450033)) (node (lf 121509793800333) (lf 117661971955796) (lf 121509793800333) (lf 121509793800333)) (node (lf 1990771) (lf 8560118003799113007142) (lf 1990771) (lf 1990771))) (node (node (lf 46732801155093) (lf 1080973874818842696) (lf 46732801155093) (lf 46732801155093)) (node (lf 16577405107) (lf 131951999451166) (lf 16577405107) (lf 16577405107)) (node (lf 135804653068487) (lf 7674593206973476683784) (lf 135804653068487) (lf 135804653068487)) (lf 140203706269886)) (node (node (lf 828746454143238280) (lf 7084261376612771282968) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8523358271) (lf 9372026947921477763116) (lf 8523358271) (lf 8523358271)) (node (lf 1892547) (lf 96766553096206) (lf 1892547) (lf 1892547)) (lf 3244363))) (node (node (node (lf 1409392645) (lf 918817891967852568) (lf 1409392645) (lf 1409392645)) (node (lf 8633859947400709554314) (lf 6420241642551826022428) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120437257) (lf 8265060184905422045248) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080994218401956012) (lf 108864805060676) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 112710479093893) (lf 1080971124496269356) (lf 112710479093893) (lf 112710479093893)) (node (lf 532529) (lf 7527046288075924013086) (lf 532529) (lf 532529)) (node (lf 7583965257) (lf 9371954913417183887446) (lf 7583965257) (lf 7583965257)) (node (lf 16443662549) (lf 7674728336952530599984) (lf 16443662549) (lf 16443662549))) (node (node (lf 99516339626117) (lf 1144026468625399884) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362543157) (lf 7822203208151649861676) (lf 4362543157) (lf 4362543157)) (node (lf 5704851481) (lf 101164197019656) (lf 5704851481) (lf 5704851481)) (lf 3424537)) (node (node (lf 157234323775502) (lf 8264916047727113371672) (lf 157234323775502) (lf 157234323775502)) (node (lf 11806208975238779568176) (lf 109962840309806) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443613413) (lf 107761669537806) (lf 16443613413) (lf 16443613413)) (lf 3473755))) (node (node (node (lf 4765048839) (lf 878296495806578716) (lf 4765048839) (lf 4765048839)) (node (lf 130304007577765) (lf 8855220867485170778140) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595131529) (lf 9371954901322555981888) (lf 128106595131529) (lf 128106595131529)) (node (lf 140203773452463) (lf 135255768875116) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 86871016292486) (lf 918841538447507508) (lf 86871016292486) (lf 86871016292486)) (node (lf 12148170899) (lf 7084360459103108497438) (lf 12148170899) (lf 12148170899)) (node (lf 16309199059) (lf 7305577260705321746440) (lf 16309199059) (lf 16309199059)) (node (lf 2023667) (lf 108863999754296) (lf 2023667) (lf 2023667))) (node (node (lf 10268893331) (lf 963886874261880867) (lf 10268893331) (lf 10268893331)) (node (lf 516147) (lf 7822284272944942678060) (lf 516147) (lf 516147)) (node (lf 15101304989) (lf 130851011411976) (lf 15101304989) (lf 15101304989)) (lf 3457321)) (node (node (lf 3557138469) (lf 8264952076524132401176) (lf 3557138469) (lf 3557138469)) (node (lf 1630403) (lf 8855392014166615818286) (lf 1630403) (lf 1630403)) (node (lf 16577847527) (lf 96766955749396) (lf 16577847527) (lf 16577847527)) (lf 3228009))) (node (node (node (lf 4899151881) (lf 1144021518205829148) (lf 4899151881) (lf 4899151881)) (node (lf 91276186993368266130636814) (lf 9371810766343270563868) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928551710733) (lf 9372026963314640552008) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507192107241) (lf 8707691955289546227748) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10035389090457404407816) (lf 13087801408) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 93091568025196665124454420) (lf 9371810767442782191646) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1098999269653364932) (lf 107761266884616) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16510779576) (lf 8560226107782356140102) (lf 16510779576) (lf 16510779576))) (node (node (lf 1253401) (lf 5829873772398985314328) (lf 1253401) (lf 1253401)) (node (lf 4094074925) (lf 8855355984270085161004) (lf 4094074925) (lf 4094074925)) (node (lf 15101313232) (lf 129751768203276) (lf 15101313232) (lf 15101313232)) (lf 3506491)) (node (node (lf 1035923583015338118) (lf 8855337958876459368472) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8412670172896167502018) (lf 109963242962996) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16175145161) (lf 8560117995003019984918) (lf 16175145161) (lf 16175145161)) (lf 3228021)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 7046897673) (lf 6346391615862070296604) (lf 7046897673) (lf 7046897673)) (node (lf 44535120453701) (lf 8855401024664405458996) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315497005) (lf 108863462883376) (lf 7315497005) (lf 7315497005))) (node (node (lf 909820592747806859) (lf 878307491996762156) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 62125695688749) (lf 8265096193911231774748) (lf 62125695688749) (lf 62125695688749)) (node (lf 8707800064226900869260) (lf 123159664394326) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7718199347) (lf 107763280150566) (lf 7718199347) (lf 7718199347))) (node (node (lf 86321931657363) (lf 13690830915) (lf 86321931657363) (lf 86321931657363)) (node (lf 12416508055) (lf 8855392005370522796062) (lf 12416508055) (lf 12416508055)) (node (lf 1108007568553951382) (lf 9076545756577952743432) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3227907)) (node (node (lf 156134677913620) (lf 7822131139562495524888) (lf 156134677913620) (lf 156134677913620)) (node (lf 1581247) (lf 7896017207143898185774) (lf 1581247) (lf 1581247)) (node (lf 1990851) (lf 127552879132686) (lf 1990851) (lf 1990851)) (lf 3490125))) (node (node (node (lf 9463472261) (lf 13087473688) (lf 9463472261) (lf 9463472261)) (node (lf 59926403915789) (lf 94568469331996) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047094345) (lf 117660629778496) (lf 7047094345) (lf 7047094345)) (node (lf 69826572574827) (lf 134153572876356) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 918820095354028164) (lf 900815587817930787) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 106114751783085) (lf 8264916051025648255006) (lf 106114751783085) (lf 106114751783085)) (node (lf 132505178579145) (lf 76974940848136) (lf 132505178579145) (lf 132505178579145)) (node (lf 16443416757) (lf 9076689893756261417008) (lf 16443416757) (lf 16443416757))) (node (node (lf 6641530511650192507012) (lf 14362001443) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953526453) (lf 9371729710346070769708) (lf 12953526453) (lf 12953526453)) (node (lf 1549291054145536024) (lf 9076680864566774104072) (lf 1549291054145536024) (lf 1549291054145536024)) (lf 3473693)) (node (node (lf 122058542669974) (lf 7084333434206809341976) (lf 122058542669974) (lf 122058542669974)) (node (lf 1441187618913452080) (lf 112161863598126) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16443547813) (lf 96766955749396) (lf 16443547813) (lf 16443547813)) (lf 3375457))) (node (node (node (lf 11208302727) (lf 900805692213452828) (lf 11208302727) (lf 11208302727)) (node (lf 103915460010125) (lf 98966515908636) (lf 103915460010125) (lf 103915460010125)) (node (lf 8560226109437932765320) (lf 8855355999663247949896) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1144046262788374702) (lf 2015350) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1006739465) (lf 954862082686738484) (lf 1006739465) (lf 1006739465)) (node (lf 1482805) (lf 7822230222052832739358) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 82472499068936) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 129754720993336) (lf 16577781975) (lf 16577781975))) (node (node (lf 118208171548823) (lf 1080980466318344259) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564861) (lf 9371810775139363586092) (lf 1564861) (lf 1564861)) (node (lf 15101321431) (lf 6789068428839538032652) (lf 15101321431) (lf 15101321431)) (lf 3391789)) (node (node (lf 125906229502117) (lf 7527136356769936703512) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412161093) (lf 9371909855430677545006) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781927) (lf 101165136543766) (lf 16577781927) (lf 16577781927)) (lf 3260781))) (node (node (node (lf 110511187370117) (lf 878300893987373086) (lf 110511187370117) (lf 110511187370117)) (node (lf 105015240155303) (lf 7896107269240841109532) (lf 105015240155303) (lf 105015240155303)) (node (lf 59928551661581) (lf 131955086458956) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192074417) (lf 107763145932836) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1543675923) (lf 1080969471201927232) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025317) (lf 7896107270340352737310) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002017000365523092) (lf 130851011411976) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 25502318700) (lf 129755660517446) (lf 25502318700) (lf 25502318700))) (node (node (lf 1677910025) (lf 7084252369413516525592) (lf 1677910025) (lf 1677910025)) (node (lf 499757) (lf 123156845821996) (lf 499757) (lf 499757)) (node (lf 942183) (lf 90169349013516) (lf 942183) (lf 942183)) (lf 3408193)) (node (node (lf 7046750245) (lf 7896125281440327368728) (lf 7046750245) (lf 7046750245)) (node (lf 8412670172895966150788) (lf 8855337974269622157364) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315742763) (lf 96768029491236) (lf 7315742763) (lf 7315742763)) (lf 3228023)))) (node (node (node (node (lf 1335431) (lf 702645109250031640) (lf 1335431) (lf 1335431)) (node (lf 3154485291) (lf 7379409283991684235292) (lf 3154485291) (lf 3154485291)) (node (lf 5436416071) (lf 9372026952319524274228) (lf 5436416071) (lf 5436416071)) (node (lf 130307900154029) (lf 1441840) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3020136461) (lf 918841537910636588) (lf 3020136461) (lf 3020136461)) (node (lf 62126769446959) (lf 8855401011470265925660) (lf 62126769446959) (lf 62126769446959)) (node (lf 1712209) (lf 139653010145376) (lf 1712209) (lf 1712209)) (node (lf 16577880243) (lf 8707908129171172032550) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108525670547) (lf 954875284275494988) (lf 117108525670547) (lf 117108525670547)) (node (lf 16577257623) (lf 9371909846634584522782) (lf 16577257623) (lf 16577257623)) (node (lf 6510272597) (lf 7674638242969750470664) (lf 6510272597) (lf 6510272597)) (lf 3514795)) (node (node (lf 103364630315148) (lf 6420241640352802766872) (lf 103364630315148) (lf 103364630315148)) (node (lf 1564847) (lf 7527136368864564609070) (lf 1564847) (lf 1564847)) (node (lf 7047258149) (lf 6493992582353198022670) (lf 7047258149) (lf 7047258149)) (lf 3391829))) (node (node (node (lf 10000375941) (lf 1080947480969109528) (lf 10000375941) (lf 10000375941)) (node (lf 90673421238059478307651596) (lf 9371720694350722990108) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912455614661) (lf 7896161332227578953792) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826438291503) (lf 130855172161606) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1171471) (lf 954858784151683107) (lf 1171471) (lf 1171471)) (node (lf 105564995961004) (lf 7379481342685233922078) (lf 105564995961004) (lf 105564995961004)) (node (lf 131955422757064) (lf 78074452492296) (lf 131955422757064) (lf 131955422757064)) (node (lf 69826975260759) (lf 9003074054247129382960) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 7822230220957683957892) (lf 15033172035) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1581241) (lf 98967589650476) (lf 1581241) (lf 1581241)) (node (lf 1810643) (lf 9002902895471056437256) (lf 1810643) (lf 1810643)) (lf 3408159)) (node (node (lf 319523) (lf 7822203197156533583896) (lf 319523) (lf 319523)) (node (lf 106115624304816) (lf 8855355985369596788782) (lf 106115624304816) (lf 106115624304816)) (node (lf 7986864231) (lf 114359142055956) (lf 7986864231) (lf 7986864231)) (lf 3514795))) (node (node (node (lf 13355835527) (lf 10469531676) (lf 13355835527) (lf 13355835527)) (node (lf 8707709976289488486564) (lf 9371756723147742019612) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1663051) (lf 123158724870216) (lf 1663051) (lf 1663051)) (node (lf 62129856946281) (lf 8707610890496253411364) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5435940873) (lf 1080971125033140276) (lf 5435940873) (lf 5435940873)) (node (lf 29140480991253) (lf 9371756724247253647390) (lf 29140480991253) (lf 29140480991253)) (node (lf 7852433429) (lf 7231799291609604079624) (lf 7852433429) (lf 7852433429)) (node (lf 140204310323415) (lf 108864805060676) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10671546515) (lf 1144030866671910996) (lf 10671546515) (lf 10671546515)) (node (lf 1564843) (lf 7896107278036934131756) (lf 1564843) (lf 1564843)) (node (lf 14967038111) (lf 90169349013516) (lf 14967038111) (lf 14967038111)) (lf 3506479)) (node (node (lf 1026915284114751620) (lf 8265006119719660945432) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681115943859833552900) (lf 7379562419573154644020) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7584161865) (lf 1228822) (lf 7584161865) (lf 7584161865)) (lf 3244399))) (node (node (node (lf 900803497552822404) (lf 918841536971112478) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 96218744414351) (lf 112160655638556) (lf 96218744414351) (lf 96218744414351)) (node (lf 12249124497688531337228) (lf 8855392030659290234956) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 132507057660081) (lf 127554355527716) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14161191059) (lf 918844288233209928) (lf 14161191059) (lf 14161191059)) (node (lf 134702322458773) (lf 7822338308443889827870) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839151127) (lf 6789140484234552836104) (lf 5839151127) (lf 5839151127)) (node (lf 208914994790460) (lf 134156257230956) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 3825410057) (lf 7822122132363240767512) (lf 3825410057) (lf 3825410057)) (node (lf 12953559197) (lf 8265096202707324796972) (lf 12953559197) (lf 12953559197)) (node (lf 942147) (lf 101164465455116) (lf 942147) (lf 942147)) (lf 3522881)) (node (node (lf 3825524745) (lf 116558433779736) (lf 3825524745) (lf 3825524745)) (node (lf 12027736542807803314182) (lf 8265060178308352278580) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040943787) (lf 114360215797796) (lf 16040943787) (lf 16040943787)) (lf 3342711))))) (node (node (node (node (node (lf 548871) (lf 3391869) (lf 548871) (lf 548871)) (node (lf 7046832165) (lf 8265096191712208519192) (lf 7046832165) (lf 7046832165)) (node (lf 127008023044231) (lf 123157382692916) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315742765) (lf 101166210285606) (lf 7315742765) (lf 7315742765))) (node (node (lf 2885804043) (lf 963857187447791646) (lf 2885804043) (lf 2885804043)) (node (lf 8781505959783715651726) (lf 9371864809538799108124) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912724033677) (lf 8855446073854818779212) (lf 114912724033677) (lf 114912724033677)) (node (lf 1085498367919390896) (lf 96768163708966) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 29139004465171) (lf 963880277192015939) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857885867424645268) (lf 116558836432926) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426781003799) (lf 6494001586253917896712) (lf 65426781003799) (lf 65426781003799)) (lf 140204243271902)) (node (node (lf 828746454143238280) (lf 6346391613663047041048) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564735) (lf 9371909854331165917228) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 82472901722126) (lf 1876131) (lf 1876131)) (lf 3293509))) (node (node (node (lf 1335443) (lf 864774695835664408) (lf 1335443) (lf 1335443)) (node (lf 15772000427) (lf 8264852999531353325596) (lf 15772000427) (lf 15772000427)) (node (lf 57729259986953) (lf 9371846814931498893376) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080994218402152652) (lf 129754720993336) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 112710479093899) (lf 954870334929666092) (lf 112710479093899) (lf 112710479093899)) (node (lf 4362477613) (lf 6420241643651337650206) (lf 4362477613) (lf 4362477613)) (node (lf 7583965261) (lf 8855446078252865290324) (lf 7583965261) (lf 7583965261)) (node (lf 7852564533) (lf 7674674293757002055728) (lf 7852564533) (lf 7852564533))) (node (node (lf 99516071190661) (lf 1080976073842098252) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107989974287171734) (lf 7379481350381815316524) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 5839069209) (lf 8560117987306438590472) (lf 5839069209) (lf 5839069209)) (lf 3277077)) (node (node (lf 1302559) (lf 94568200896536) (lf 1302559) (lf 1302559)) (node (lf 17114325151) (lf 8855301942174068244526) (lf 17114325151) (lf 17114325151)) (node (lf 16443580645) (lf 8560081961807954444302) (lf 16443580645) (lf 16443580645)) (lf 3293529))) (node (node (node (lf 13221798021) (lf 1144021517937393688) (lf 13221798021) (lf 13221798021)) (node (lf 130303739125925) (lf 7822203199355556839452) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147913) (lf 8855401031261475225664) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507192058031) (lf 130855843250256) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 96217938911371) (lf 900818886352986164) (lf 96217938911371) (lf 96217938911371)) (node (lf 1466419) (lf 8264925058224903012382) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 78074452492296) (lf 5839167571) (lf 5839167571)) (node (lf 1684415537855905878) (lf 9002893914660080746552) (lf 1684415537855905878) (lf 1684415537855905878))) (node (node (lf 47830836371463) (lf 16107724912) (lf 47830836371463) (lf 47830836371463)) (node (lf 12953526425) (lf 9371756731943835041836) (lf 12953526425) (lf 12953526425)) (node (lf 122060556353738) (lf 9076842994153359736840) (lf 122060556353738) (lf 122060556353738)) (lf 3195173)) (node (node (lf 1400995) (lf 7379508360984463310872) (lf 1400995) (lf 1400995)) (node (lf 614467) (lf 131953073193006) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 6789194534027151147028) (lf 16577798375) (lf 16577798375)) (lf 3260771))) (node (node (node (lf 1122313) (lf 963877533110681628) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 7896071240443822080028) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 8855401035659521736776) (lf 1679437) (lf 1679437)) (node (lf 13577312605488510992432) (lf 96768029491236) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5436219401) (lf 918839882200670272) (lf 5436219401) (lf 5436219401)) (node (lf 64325255864341) (lf 7896071241543333707806) (lf 64325255864341) (lf 64325255864341)) (node (lf 134705007206597) (lf 91268592222216) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443580601) (lf 129755526299716) (lf 16443580601) (lf 16443580601))) (node (node (lf 14429708439) (lf 1144031966183538774) (lf 14429708439) (lf 14429708439)) (node (lf 4362575917) (lf 7822338316140471222316) (lf 4362575917) (lf 4362575917)) (node (lf 123709958095056) (lf 108861046964236) (lf 123709958095056) (lf 123709958095056)) (lf 3359035)) (node (node (lf 10847144907794593103878) (lf 7822320290746845429784) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117111478853765) (lf 8855301945472603127860) (lf 117111478853765) (lf 117111478853765)) (node (lf 16175145189) (lf 8560036930209727168534) (lf 16175145189) (lf 16175145189)) (lf 3408241)))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 1106053) (lf 1106053)) (node (lf 3825606665) (lf 9371909843336049639448) (lf 3825606665) (lf 3825606665)) (node (lf 8486466154191170060422) (lf 8855392017465150701620) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129722466349) (lf 1359910) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13624254603) (lf 810742495423397932) (lf 13624254603) (lf 13624254603)) (node (lf 3288719405) (lf 131951865233436) (lf 3288719405) (lf 3288719405)) (node (lf 130305886822541) (lf 123159530176596) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986913395) (lf 8707691956389057855526) (lf 7986913395) (lf 7986913395))) (node (node (lf 29139004465157) (lf 1144024264971190307) (lf 29139004465157) (lf 29139004465157)) (node (lf 12819308711) (lf 139648580960286) (lf 12819308711) (lf 12819308711)) (node (lf 135804116066455) (lf 8560036922513145774088) (lf 135804116066455) (lf 135804116066455)) (lf 1148553160883421374)) (node (node (lf 101165338640520) (lf 7379409281792660979736) (lf 101165338640520) (lf 101165338640520)) (node (lf 4228243487) (lf 7084360467899201519662) (lf 4228243487) (lf 4228243487)) (node (lf 1892515) (lf 101164599672846) (lf 1892515) (lf 1892515)) (lf 3293515))) (node (node (node (lf 2483134469) (lf 918817891968114712) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 6641602571436743295004) (lf 1417261) (lf 1417261)) (node (lf 7047028805) (lf 8855355995265201438784) (lf 7047028805) (lf 7047028805)) (node (lf 1067481769849749676) (lf 114362363281476) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 112711552835717) (lf 1144008871808360492) (lf 112711552835717) (lf 112711552835717)) (node (lf 7583834161) (lf 94568603549726) (lf 7583834161) (lf 7583834161)) (node (lf 7584096337) (lf 9372026971011221946454) (lf 7584096337) (lf 7584096337)) (node (lf 16443662517) (lf 107763951239216) (lf 16443662517) (lf 16443662517))) (node (node (lf 117108525670533) (lf 14227767331) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953542169) (lf 7895990184446622285868) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510157849) (lf 7305793433487435923464) (lf 6510157849) (lf 6510157849)) (lf 3375389)) (node (node (lf 1288063580368977934) (lf 8855211858086892765208) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1441187619047702584) (lf 7822320302841473335342) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906676933) (lf 82473304375316) (lf 15906676933) (lf 15906676933)) (lf 3490139))) (node (node (node (lf 79187223900077411688054791) (lf 878297595318222876) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 103915728511117) (lf 9371729701549977747484) (lf 103915728511117) (lf 103915728511117)) (node (lf 128107132035209) (lf 112163608428616) (lf 128107132035209) (lf 128107132035209)) (node (lf 1144046262788374758) (lf 1933420) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 95667109314694) (lf 12080021539) (lf 95667109314694) (lf 95667109314694)) (node (lf 16308936883) (lf 7379508364282998194206) (lf 16308936883) (lf 16308936883)) (node (lf 14295916691) (lf 8559955857719852957704) (lf 14295916691) (lf 14295916691)) (node (lf 17114783975) (lf 8560226100085774745656) (lf 17114783975) (lf 17114783975))) (node (node (lf 118207768879251) (lf 963886874261880899) (lf 118207768879251) (lf 118207768879251)) (node (lf 516139) (lf 7896071249239915102252) (lf 516139) (lf 516139)) (node (lf 14832804045) (lf 134149546344456) (lf 14832804045) (lf 14832804045)) (lf 3309867)) (node (node (lf 3557072901) (lf 8855247886883911794712) (lf 3557072901) (lf 3557072901)) (node (lf 1663171) (lf 9371900848231422787630) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 8707691946493453205524) (lf 16040911047) (lf 16040911047)) (lf 3178861))) (node (node (node (lf 598025) (lf 774706001822973982) (lf 598025) (lf 598025)) (node (lf 91277957943850287122169870) (lf 7527172387765978988572) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928820162629) (lf 116561923440716) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507192107217) (lf 101166076067876) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1225023082331226124) (lf 954868679756480547) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 101716973740181) (lf 7527172388865490616350) (lf 101716973740181) (lf 101716973740181)) (node (lf 990909030104334484) (lf 108860778528776) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 135256306679992) (lf 8707800060372300988486) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 13745439023113) (lf 6346382606463792283672) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094074909) (lf 9371864818334892130348) (lf 4094074909) (lf 4094074909)) (node (lf 15101296848) (lf 1146892) (lf 15101296848) (lf 15101296848)) (lf 3522875)) (node (node (lf 3288653861) (lf 9371846792941266337816) (lf 3288653861) (lf 3288653861)) (node (lf 7822338331541218279556) (lf 7822320306140008218676) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1080992019110461640) (lf 101165136543766) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3277173)))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (node (lf 10920724719606016802824) (lf 6420178592157042720796) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 4899528773) (lf 9371909858729212428340) (lf 4899528773) (lf 4899528773)) (node (lf 110016382146554406048989228) (lf 114361021104176) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1155085) (lf 900814488306475052) (lf 1155085) (lf 1155085)) (node (lf 4362477615) (lf 8855392004271011168284) (lf 4362477615) (lf 4362477615)) (node (lf 8707854109071898132620) (lf 131955757547606) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577896691) (lf 108862791794726) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516071190675) (lf 13691805772) (lf 99516071190675) (lf 99516071190675)) (node (lf 16577405095) (lf 9371900839435329765406) (lf 16577405095) (lf 16577405095)) (node (lf 1108003719927611542) (lf 91268592222216) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3260675)) (node (node (lf 156134677913612) (lf 7895918115857467949080) (lf 156134677913612) (lf 156134677913612)) (node (lf 12953575599) (lf 8264952088618760306734) (lf 12953575599) (lf 12953575599)) (node (lf 8929278100447367282850) (lf 130851414065166) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3539277))) (node (node (node (lf 10000343173) (lf 954846689523949592) (lf 10000343173) (lf 10000343173)) (node (lf 90671650296583557193433100) (lf 7822194192156302082076) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5436416009) (lf 123158187999296) (lf 5436416009) (lf 5436416009)) (node (lf 69826572574823) (lf 1605700) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 918828891447050372) (lf 918829986596020270) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 132503030849709) (lf 8855211861385427648542) (lf 132503030849709) (lf 132503030849709)) (node (lf 132506252353741) (lf 6124949611188743929864) (lf 132506252353741) (lf 132506252353741)) (node (lf 134705544077493) (lf 108863462883376) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7822122132367603810436) (lf 14362001475) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416622745) (lf 7084360466799689891884) (lf 12416622745) (lf 12416622745)) (node (lf 1549291054011318296) (lf 107761266884616) (lf 1549291054011318296) (lf 1549291054011318296)) (lf 3490077)) (node (node (lf 122058542669966) (lf 7379481339386699038744) (lf 122058542669966) (lf 122058542669966)) (node (lf 869299194305118384) (lf 7822338317239982850094) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15369543845) (lf 101165002326036) (lf 15369543845) (lf 15369543845)) (lf 3408225))) (node (node (node (lf 13355786375) (lf 900827138327379996) (lf 13355786375) (lf 13355786375)) (node (lf 130304812884133) (lf 7822230220953321111580) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044945627757707400) (lf 9371864833728054919240) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1144046262788341934) (lf 6494001601647080685604) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 3288457229) (lf 963869282075697204) (lf 3288457229) (lf 3288457229)) (node (lf 31339638579237) (lf 7896017198347805163550) (lf 31339638579237) (lf 31339638579237)) (node (lf 7852433491) (lf 6051207670890045292552) (lf 7852433491) (lf 7852433491)) (node (lf 2023655) (lf 134152767569976) (lf 2023655) (lf 2023655))) (node (node (lf 10268893319) (lf 1080980471888609364) (lf 10268893319) (lf 10268893319)) (node (lf 1548467) (lf 7527172396562072010796) (lf 1548467) (lf 1548467)) (node (lf 17114603743) (lf 8707529812508821061644) (lf 17114603743) (lf 17114603743)) (lf 3457325)) (node (node (lf 125906229436549) (lf 105563317338136) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681115943860034904130) (lf 8855446057362144362542) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15503777959) (lf 108861718052886) (lf 15503777959) (lf 15503777959)) (lf 3342701))) (node (node (node (lf 83572078723204) (lf 864777994370547742) (lf 83572078723204) (lf 83572078723204)) (node (lf 97318524477583) (lf 8265042150715703230492) (lf 97318524477583) (lf 97318524477583)) (node (lf 12249124497688531386436) (lf 139651667968076) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132507191877809) (lf 108862657576996) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3422740499) (lf 1144019866924638272) (lf 3422740499) (lf 3422740499)) (node (lf 134702591025301) (lf 8855337962174994251806) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098999269653250196) (lf 1114120) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 208914994790460) (lf 134153707094086) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 3825410071) (lf 7379400274593406222360) (lf 3825410071) (lf 3825410071)) (node (lf 499741) (lf 131952938975276) (lf 499741) (lf 499741)) (node (lf 843843) (lf 8560036924712169029644) (lf 843843) (lf 843843)) (lf 3440961)) (node (node (lf 3825606695) (lf 8265060162915189489688) (lf 3825606695) (lf 3825606695)) (node (lf 1630279) (lf 9371846808334429126708) (lf 1630279) (lf 1630279)) (node (lf 7449960523) (lf 101166076067876) (lf 7449960523) (lf 7449960523)) (lf 3252619)))) (node (node (node (node (lf 1597575) (lf 711652308504789016) (lf 1597575) (lf 1597575)) (node (lf 7181033515) (lf 7526983236581629083676) (lf 7181033515) (lf 7181033515)) (node (lf 57729796874311) (lf 109964048269376) (lf 57729796874311) (lf 57729796874311)) (node (lf 132507057823949) (lf 107764488110136) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5167620109) (lf 11543273516) (lf 5167620109) (lf 5167620109)) (node (lf 7583703087) (lf 9371909845535072895004) (lf 7583703087) (lf 7583703087)) (node (lf 53331750395977) (lf 139654083887216) (lf 53331750395977) (lf 53331750395977)) (node (lf 1108019665060905138) (lf 9076843010646034153510) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 117110136283283) (lf 963882476215304227) (lf 117110136283283) (lf 117110136283283)) (node (lf 855785096216887446) (lf 8855446048566051340318) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 5839167561) (lf 8560081958509419560968) (lf 5839167561) (lf 5839167561)) (lf 3547567)) (node (node (lf 120956816359564) (lf 6641602569237720039448) (lf 120956816359564) (lf 120956816359564)) (node (lf 1564831) (lf 105564793733166) (lf 1564831) (lf 1564831)) (node (lf 7852630117) (lf 7305649321597894688782) (lf 7852630117) (lf 7852630117)) (lf 3424597))) (node (node (node (lf 11074117765) (lf 1080947480969371672) (lf 11074117765) (lf 11074117765)) (node (lf 90673421238059478307602444) (lf 7084333436405832597532) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128106595147973) (lf 8265096213702441074752) (lf 128106595147973) (lf 128106595147973)) (node (lf 13503521126143666995246) (lf 135253218738246) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 2080497675) (lf 954870335063883822) (lf 2080497675) (lf 2080497675)) (node (lf 131953275027628) (lf 7527055295275178770462) (lf 131953275027628) (lf 131953275027628)) (node (lf 131956429430988) (lf 6051171642093026263048) (lf 131956429430988) (lf 131956429430988)) (node (lf 69826975162455) (lf 129754184122416) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 7822230220957885309060) (lf 15033983072) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515673) (lf 7822230229749414133804) (lf 1515673) (lf 1515673)) (node (lf 1810635) (lf 108860778528776) (lf 1810635) (lf 1810635)) (lf 3473695)) (node (node (lf 352291) (lf 7895990173451506008088) (lf 352291) (lf 352291)) (node (lf 106115624272048) (lf 9371864819434403758126) (lf 106115624272048) (lf 106115624272048)) (node (lf 7449927751) (lf 127553281785876) (lf 7449927751) (lf 7449927751)) (lf 3539297))) (node (node (node (lf 11208417415) (lf 13087506460) (lf 11208417415) (lf 11208417415)) (node (lf 8707655931444491223180) (lf 7379562406379015110684) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12175328511995280900106) (lf 131954818023496) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 62129856946257) (lf 91270471270436) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5436219407) (lf 1144013269854871604) (lf 5436219407) (lf 5436219407)) (node (lf 64324987412517) (lf 7379562407478526738462) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135043605) (lf 8559964864919107715080) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783959) (lf 8560226106682844512324) (lf 17114783959) (lf 17114783959))) (node (node (lf 118208171532435) (lf 1080981565829988387) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466539) (lf 8265042159511796252716) (lf 1466539) (lf 1466539)) (node (lf 17114587295) (lf 91268860657676) (lf 17114587295) (lf 17114587295)) (lf 3195187)) (node (node (lf 1026919682161262724) (lf 8855301930079440338968) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111747322053) (lf 7527136372163099492404) (lf 117111747322053) (lf 117111747322053)) (node (lf 13282160193960349040712) (lf 6125057705276382412822) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3260783))) (node (node (node (lf 109961364447366) (lf 10603749406) (lf 109961364447366) (lf 109961364447366)) (node (lf 131403384938639) (lf 7822338307344378200092) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082885) (lf 9371900864724097204300) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789224625) (lf 129753378816036) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12013723795) (lf 13422362691) (lf 12013723795) (lf 12013723795)) (node (lf 6936804533563976614036) (lf 7896125284738862252062) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7986667591) (lf 8560027915313891016712) (lf 7986667591) (lf 7986667591)) (lf 2089087)) (node (node (lf 10330428896601853558792) (lf 7895909108658213191704) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12685058221) (lf 8855392013067104190508) (lf 12685058221) (lf 12685058221)) (node (lf 106994141370981130044981282) (lf 107761535320076) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3547567)) (node (node (lf 7046897703) (lf 117657945423896) (lf 7046897703) (lf 7046897703)) (node (lf 12027736550504384708614) (lf 8855355988668131672116) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1071986469458493610) (lf 127554355527716) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3449251))))) (node (node (node (node (node (lf 286739) (lf 3416479) (lf 286739) (lf 286739)) (node (lf 3825508361) (lf 8855392002071987912728) (lf 3825508361) (lf 3825508361)) (node (lf 1035945575462789314) (lf 131953475846196) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7584194661) (lf 108862791794726) (lf 7584194661) (lf 7584194661))) (node (node (lf 5033287691) (lf 963877533244899358) (lf 5033287691) (lf 5033287691)) (node (lf 8781505959783715618958) (lf 116558702215196) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306155323533) (lf 9371954907919625748556) (lf 130306155323533) (lf 130306155323533)) (node (lf 1085498367650955440) (lf 7231952430489609371686) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 29139004497941) (lf 963880284506996808) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416606375) (lf 117658348077086) (lf 12416606375) (lf 12416606375)) (node (lf 135804116164807) (lf 6789149491433807593480) (lf 135804116164807) (lf 135804116164807)) (lf 140204243271870)) (node (node (lf 84122707067016) (lf 6420178589958019465240) (lf 84122707067016) (lf 84122707067016)) (node (lf 4362592303) (lf 8855446056262632734764) (lf 4362592303) (lf 4362592303)) (node (lf 1925351) (lf 90169483231246) (lf 1925351) (lf 1925351)) (lf 3162439))) (node (node (node (lf 1597587) (lf 900803493190197272) (lf 1597587) (lf 1597587)) (node (lf 11745452171) (lf 8855148809891132719132) (lf 11745452171) (lf 11745452171)) (node (lf 5436416069) (lf 112163071557696) (lf 5436416069) (lf 5436416069)) (node (lf 1080994218402152620) (lf 135252279214136) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 112711552835723) (lf 963864884029186092) (lf 112711552835723) (lf 112711552835723)) (node (lf 62126769446957) (lf 7084324430306089467934) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192777) (lf 9372026969911710318676) (lf 62128917192777) (lf 62128917192777)) (node (lf 7852433461) (lf 8560118009296671146032) (lf 7852433461) (lf 7852433461))) (node (node (lf 117108257235077) (lf 1144026463994478627) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107989973884518550) (lf 7527055302971760164908) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 6510256201) (lf 8707691939896383438856) (lf 6510256201) (lf 6510256201)) (lf 3211543)) (node (node (lf 1288063580368977934) (lf 7822194189957278826520) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1581121) (lf 9371810776238875213870) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 8781442890692871716878) (lf 15638241477) (lf 15638241477)) (lf 3359067))) (node (node (node (lf 1543626759) (lf 711654507528044572) (lf 1543626759) (lf 1543626759)) (node (lf 103915728511141) (lf 7895990175650529263644) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107132035269) (lf 9371909865326282195008) (lf 128107132035269) (lf 128107132035269)) (node (lf 140203907735727) (lf 1704016) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 96217938911367) (lf 900827139937992756) (lf 96217938911367) (lf 96217938911367)) (node (lf 11289920812058490978322) (lf 8855220868584682405918) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 5839151123) (lf 5534689829625983565832) (lf 5839151123) (lf 5839151123)) (node (lf 17114783987) (lf 107764488110136) (lf 17114783987) (lf 17114783987))) (node (node (lf 10256777027746147745798) (lf 17046683715) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 516157) (lf 7527136367765052981292) (lf 516157) (lf 516157)) (node (lf 15101305045) (lf 127552476479496) (lf 15101305045) (lf 15101305045)) (lf 3309861)) (node (node (lf 1466531) (lf 7527082313574408159256) (lf 1466531) (lf 1466531)) (node (lf 680003) (lf 139649654702126) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 7674638249566820237332) (lf 15638257863) (lf 15638257863)) (lf 3309923))) (node (node (node (lf 73735) (lf 1008913529384468508) (lf 73735) (lf 73735)) (node (lf 26941189349391) (lf 8265006121918684200988) (lf 26941189349391) (lf 26941189349391)) (node (lf 59928820162635) (lf 9371909869724328706120) (lf 59928820162635) (lf 59928820162635)) (node (lf 13577312605488510795824) (lf 7305739405685070168100) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1225005487863463944) (lf 12885426211) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 64324987297813) (lf 8265006123018195828766) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510330671253) (lf 96766150443016) (lf 121510330671253) (lf 121510330671253)) (node (lf 16510779624) (lf 130855037943876) (lf 16510779624) (lf 16510779624))) (node (node (lf 14429642887) (lf 1144046255204073539) (lf 14429642887) (lf 14429642887)) (node (lf 4362575901) (lf 7896125292435443646508) (lf 4362575901) (lf 4362575901)) (node (lf 15101313244) (lf 114358605185036) (lf 15101313244) (lf 15101313244)) (lf 3391803)) (node (node (lf 11745419399) (lf 7896107267041817853976) (lf 11745419399) (lf 11745419399)) (node (lf 125908377247941) (lf 9371810779537410097204) (lf 125908377247941) (lf 125908377247941)) (node (lf 132506789388489) (lf 7305703369191469744150) (lf 132506789388489) (lf 132506789388489)) (lf 3482023)))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1138821) (lf 1138821)) (node (lf 7046897713) (lf 9371954879332323426328) (lf 7046897713) (lf 7046897713)) (node (lf 1035945575395639430) (lf 9371900851529957670964) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693645) (lf 101166881374256) (lf 7315693645) (lf 7315693645))) (node (node (lf 11476787339) (lf 878300894926897196) (lf 11476787339) (lf 11476787339)) (node (lf 35737416622125) (lf 139648446742556) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854109071898132676) (lf 131955623329876) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7852679219) (lf 101166210285606) (lf 7852679219) (lf 7852679219))) (node (node (lf 46732801187861) (lf 1144024264971190339) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819308695) (lf 7896161313535881281566) (lf 12819308695) (lf 12819308695)) (node (lf 1108007568553951430) (lf 8707610875103090622472) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3162371)) (node (node (lf 101165338624136) (lf 7526983234382605828120) (lf 101165338624136) (lf 101165338624136)) (node (lf 8523341871) (lf 7527082325669036064814) (lf 8523341871) (lf 8523341871)) (node (lf 1990891) (lf 108861181181966) (lf 1990891) (lf 1990891)) (lf 3375437))) (node (node (node (lf 4630683653) (lf 10200834072) (lf 4630683653) (lf 4630683653)) (node (lf 24741897609229) (lf 7084324429206577840156) (lf 24741897609229) (lf 24741897609229)) (node (lf 4899512329) (lf 9371864829330008408128) (lf 4899512329) (lf 4899512329)) (node (lf 1080994217999302828) (lf 127556503011396) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 112711552966797) (lf 1144021519279570988) (lf 112711552966797) (lf 112711552966797)) (node (lf 925745) (lf 7822194193255813709854) (lf 925745) (lf 925745)) (node (lf 12396716473473078755400) (lf 9372026976508780085344) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16443547861) (lf 7674737344151785357360) (lf 16443547861) (lf 16443547861))) (node (node (lf 117110136348821) (lf 14227767363) (lf 117110136348821) (lf 117110136348821)) (node (lf 3825639449) (lf 8264925065921484406828) (lf 3825639449) (lf 3825639449)) (node (lf 1549291054145634376) (lf 7674728314962298044424) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 3391773)) (node (node (lf 104464276177038) (lf 9371720692151699734552) (lf 104464276177038) (lf 104464276177038)) (node (lf 1441187619047702576) (lf 7896107279136445759534) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906676901) (lf 6789077440436839301140) (lf 15906676901) (lf 15906676901)) (lf 3539291))) (node (node (node (lf 9597689991) (lf 878300893853155356) (lf 9597689991) (lf 9597689991)) (node (lf 130304812916909) (lf 7084360458003596869660) (lf 130304812916909) (lf 130304812916909)) (node (lf 1044949476249747652) (lf 7822338331533634011208) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9372026984762366017710) (lf 1949806) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 95668115988618) (lf 12080144436) (lf 95668115988618) (lf 95668115988618)) (node (lf 1466515) (lf 7527082316872943042590) (lf 1466515) (lf 1466515)) (node (lf 16309215443) (lf 9002677715489687502856) (lf 16309215443) (lf 16309215443)) (node (lf 17114783959) (lf 114361557975096) (lf 17114783959) (lf 17114783959))) (node (node (lf 87421443301511) (lf 963886881576763476) (lf 87421443301511) (lf 87421443301511)) (node (lf 417835) (lf 8265006130714777223212) (lf 417835) (lf 417835)) (node (lf 14832803997) (lf 78074720927756) (lf 14832803997) (lf 14832803997)) (lf 3326251)) (node (node (lf 88255274414894044026257412) (lf 9371756720948718764056) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1728707) (lf 8265105211006091182126) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 101165002326036) (lf 16040911015) (lf 16040911015)) (lf 3195245))) (node (node (node (lf 4899151881) (lf 878296495940796446) (lf 4899151881) (lf 4899151881)) (node (lf 97318524510375) (lf 109961632350236) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535388872717) (lf 117661435084876) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192107185) (lf 7305793448880598712356) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1225023082331226120) (lf 954868679756505152) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 99517816152213) (lf 109961766567966) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269653364884) (lf 114358336749576) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16510681272) (lf 114362497499206) (lf 16510681272) (lf 16510681272))) (node (node (lf 31337759301653) (lf 6420169582758764707864) (lf 31337759301653) (lf 31337759301653)) (node (lf 499765) (lf 116559775957036) (lf 499765) (lf 499765)) (node (lf 827459) (lf 6789140486433576091660) (lf 827459) (lf 827459)) (lf 3350935)) (node (node (lf 3825524773) (lf 112160387203096) (lf 3825524773) (lf 3825524773)) (node (lf 8412634141899923931268) (lf 7896107282434980642868) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449976939) (lf 107762206408726) (lf 7449976939) (lf 7449976939)) (lf 3162487)))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 1138823) (lf 1138823)) (node (lf 10920940896786848202760) (lf 6641539521041959993372) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 57729259987013) (lf 8855446060660679245876) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507057873101) (lf 127555160834096) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1946263563) (lf 900827139401121836) (lf 1946263563) (lf 1946263563)) (node (lf 401455) (lf 9371900838335818137628) (lf 401455) (lf 401455)) (node (lf 8707854107422429315212) (lf 139652339056726) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443662547) (lf 8560226090190170095654) (lf 16443662547) (lf 16443662547))) (node (node (lf 117108257235091) (lf 954875276826345507) (lf 117108257235091) (lf 117108257235091)) (node (lf 16577405079) (lf 8265105202209998159902) (lf 16577405079) (lf 16577405079)) (node (lf 1108007568553853078) (lf 6789194527430081380360) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3293443)) (node (node (lf 1279055281468375052) (lf 8855148807692109463576) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 12953575583) (lf 9371756733043346669614) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 1163278) (lf 1876069) (lf 1876069)) (lf 3244369))) (node (node (node (lf 11074084997) (lf 963853888912908312) (lf 11074084997) (lf 11074084997)) (node (lf 90673421238059478307651620) (lf 7895981168451274506268) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729796874249) (lf 131954281152576) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826572574767) (lf 114362497499206) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 918828892453707914) (lf 11677319203) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 132504104607919) (lf 9371720695450234617886) (lf 132504104607919) (lf 132504104607919)) (node (lf 132506252353737) (lf 8559919828922833928200) (lf 132506252353737) (lf 132506252353737)) (node (lf 1103514964915290292) (lf 8560226095687728234544) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7822230220957885309074) (lf 14362894422) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1515701) (lf 7379508371979579588652) (lf 1515701) (lf 1515701)) (node (lf 23220338762) (lf 7674737322161552801800) (lf 23220338762) (lf 23220338762)) (lf 3522845)) (node (node (lf 999903581552427150) (lf 7527055291976643887128) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 869299194305118384) (lf 7896125293534955274286) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9003074085041038983332) (lf 107762072190996) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3473761))) (node (node (node (lf 10134610055) (lf 918841536836894748) (lf 10134610055) (lf 10134610055)) (node (lf 130303739076749) (lf 8264952078723155656732) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044949476249747592) (lf 116561655005256) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1144045712696983726) (lf 6789149506826970382372) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5435940877) (lf 1008913530995081268) (lf 5435940877) (lf 5435940877)) (node (lf 31339638579221) (lf 8264952079822667284510) (lf 31339638579221) (lf 31339638579221)) (node (lf 7852433477) (lf 6124994647185017716744) (lf 7852433477) (lf 7852433477)) (node (lf 2023639) (lf 7674737355146901635140) (lf 2023639) (lf 2023639))) (node (node (lf 118207768879239) (lf 1144030862041055267) (lf 118207768879239) (lf 118207768879239)) (node (lf 1548459) (lf 109962706092076) (lf 1548459) (lf 1548459)) (node (lf 15101321375) (lf 82472767504396) (lf 15101321375) (lf 15101321375)) (lf 3359023)) (node (node (lf 810742502000967812) (lf 7822284261949826400280) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926681079912863791333380) (lf 9371954891426951331886) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266164902) (lf 127553416003606) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162479))) (node (node (node (lf 900803497552822404) (lf 900806791725080606) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131403519221927) (lf 8855337961075482624028) (lf 131403519221927) (lf 131403519221927)) (node (lf 12248998395249496195084) (lf 7896161338824648720460) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 132507057856721) (lf 8707908128071660404772) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10134659219) (lf 1144021520621748288) (lf 10134659219) (lf 10134659219)) (node (lf 103915996881045) (lf 9371846796239801221150) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 6125057697579801018376) (lf 1761367) (lf 1761367)) (node (lf 25502318652) (lf 127557308317776) (lf 25502318652) (lf 25502318652))) (node (node (lf 1677893641) (lf 7526974227183351070744) (lf 1677893641) (lf 1677893641)) (node (lf 12953559221) (lf 139649520484396) (lf 12953559221) (lf 12953559221)) (node (lf 843811) (lf 8560117989505461846028) (lf 843811) (lf 843811)) (lf 3473729)) (node (node (lf 3288653833) (lf 8855355973274968883224) (lf 3288653833) (lf 3288653833)) (node (lf 56630687899719) (lf 112162266251316) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040960235) (lf 107763145932836) (lf 16040960235) (lf 16040960235)) (lf 3277175)))) (node (node (node (node (lf 1204363) (lf 878288798956634136) (lf 1204363) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 86871887822876) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120453641) (lf 7822320312737077985344) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507057823917) (lf 108863999754296) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5167751181) (lf 13087637548) (lf 5167751181) (lf 5167751181)) (node (lf 4362477613) (lf 8855446047466539712540) (lf 4362477613) (lf 4362477613)) (node (lf 5436448841) (lf 8265105231896812109908) (lf 5436448841) (lf 5436448841)) (node (lf 2007157) (lf 127554489745446) (lf 2007157) (lf 2007157))) (node (node (lf 86321931657349) (lf 963882476215304259) (lf 86321931657349) (lf 86321931657349)) (node (lf 1107989974287270054) (lf 9371954882630858309662) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 5839167513) (lf 96766150443016) (lf 5839167513) (lf 5839167513)) (lf 3358983)) (node (node (lf 120958896808084) (lf 7084324427007554584600) (lf 120958896808084) (lf 120958896808084)) (node (lf 2089151) (lf 7822284274044454305838) (lf 2089151) (lf 2089151)) (node (lf 7852564549) (lf 8560027918612425900046) (lf 7852564549) (lf 7852564549)) (lf 3178841))) (node (node (node (lf 13221601413) (lf 1080971123154092056) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292645) (lf 7379481341585722294300) (lf 97318390292645) (lf 97318390292645)) (node (lf 110514274869385) (lf 8855392024062220468288) (lf 110514274869385) (lf 110514274869385)) (node (lf 140203907735787) (lf 1622086) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 2080497671) (lf 1144021519413788718) (lf 2080497671) (lf 2080497671)) (node (lf 1080969475564880044) (lf 95668115193886) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 131956429430984) (lf 6124958618387998687240) (lf 131956429430984) (lf 131956429430984)) (node (lf 13798732086116386390102) (lf 130853695766576) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1237015) (lf 16107044899) (lf 1237015) (lf 1237015)) (node (lf 106115288703129) (lf 7896017206044386557996) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827027) (lf 8560226073697495678984) (lf 1827027) (lf 1827027)) (lf 3490079)) (node (node (lf 417827) (lf 8855220865286147522584) (lf 417827) (lf 417827)) (node (lf 106115490054320) (lf 116559910174766) (lf 106115490054320) (lf 106115490054320)) (node (lf 7986798631) (lf 130851816718356) (lf 7986798631) (lf 7986798631)) (lf 3162467))) (node (node (node (lf 13355901063) (lf 954848888547205148) (lf 13355901063) (lf 13355901063)) (node (lf 8707709976289488486540) (lf 7527136358968959959068) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15772262603) (lf 139651399532616) (lf 15772262603) (lf 15772262603)) (node (lf 62129856946225) (lf 6789194542823244169252) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3288440841) (lf 1144021519816441908) (lf 3288440841) (lf 3288440841)) (node (lf 64324987412501) (lf 7527136360068471586846) (lf 64324987412501) (lf 64324987412501)) (node (lf 12544308434414017740820) (lf 9002686722688942260232) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577896681) (lf 8707800059272789360708) (lf 16577896681) (lf 16577896681))) (node (node (lf 14429642899) (lf 1080981565829988419) (lf 14429642899) (lf 14429642899)) (node (lf 104466222563498) (lf 8855337969871575646252) (lf 104466222563498) (lf 104466222563498)) (node (lf 1843297) (lf 96766418878476) (lf 1843297) (lf 1843297)) (lf 3277107)) (node (node (lf 8412526040113556504708) (lf 9371810764144247308312) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840344261) (lf 105565196386356) (lf 125907840344261) (lf 125907840344261)) (node (lf 16175145191) (lf 6789140491931134230550) (lf 16175145191) (lf 16175145191)) (lf 3285391))) (node (node (node (lf 109961364447364) (lf 13087522846) (lf 109961364447364) (lf 109961364447364)) (node (lf 7010555477762724118670) (lf 7896125283639350624284) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130305886871749) (lf 8265105227498765598796) (lf 130305886871749) (lf 130305886871749)) (node (lf 1085498367919587536) (lf 134151425392676) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14161207443) (lf 13423370312) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 8265060166213724373022) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839052823) (lf 8707601867903835865096) (lf 5839052823) (lf 5839052823)) (lf 210015244697710)) (node (node (lf 84122774184073) (lf 8264843990133075312664) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685058205) (lf 9371900847131911159852) (lf 12685058205) (lf 12685058205)) (node (lf 1892581) (lf 8707754992490189996044) (lf 1892581) (lf 1892581)) (lf 3178821)) (node (node (lf 7046750217) (lf 123155503644696) (lf 7046750217) (lf 7046750217)) (node (lf 127008023060679) (lf 9371864822732938641460) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941613) (lf 129753378816036) (lf 1941613) (lf 1941613)) (lf 3187075))))) (node (node (node (node (node (lf 548883) (lf 3441021) (lf 548883) (lf 548883)) (node (lf 7046897701) (lf 9371900836136794882072) (lf 7046897701) (lf 7046897701)) (node (lf 963880284776317062) (lf 139650057355316) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7584194637) (lf 114360350015526) (lf 7584194637) (lf 7584194637))) (node (node (lf 9597722763) (lf 1144001175226966046) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 117658213859356) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306960629957) (lf 9372026965513663807564) (lf 130306960629957) (lf 130306960629957)) (node (lf 1085497268139327664) (lf 7305739406784581795878) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 46731190542357) (lf 1080973869248479299) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416606359) (lf 123155906297886) (lf 12416606359) (lf 12416606359)) (node (lf 118211661586583) (lf 7231871349203642138632) (lf 118211661586583) (lf 118211661586583)) (lf 140204243140798)) (node (node (lf 101165338640532) (lf 6641539518842936737816) (lf 101165338640532) (lf 101165338640532)) (node (lf 4362592287) (lf 9371954890327439704108) (lf 4362592287) (lf 4362592287)) (node (lf 1990887) (lf 91268994875406) (lf 1990887) (lf 1990887)) (lf 3162443))) (node (node (node (lf 7158066364012550996100) (lf 900827138058944536) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15772016811) (lf 9371657643955939688476) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874309) (lf 7822338327135587500096) (lf 57729796874309) (lf 57729796874309)) (node (lf 8855504637150434525356) (lf 1507384) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 95118293049477) (lf 1080958476085649452) (lf 95118293049477) (lf 95118293049477)) (node (lf 7583703085) (lf 7379472335485979164702) (lf 7583703085) (lf 7583703085)) (node (lf 6510223433) (lf 8855446079352376918102) (lf 6510223433) (lf 6510223433)) (node (lf 13724904574675183108148) (lf 101166881374256) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117110136316053) (lf 1144026463994478659) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515577) (lf 95669054717996) (lf 1515577) (lf 1515577)) (node (lf 6510256153) (lf 9002839845076273135624) (lf 6510256153) (lf 6510256153)) (lf 3326231)) (node (node (lf 157234323775510) (lf 7895981166252251250712) (lf 157234323775510) (lf 157234323775510)) (node (lf 11806208975238779568176) (lf 7527172397661583638574) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241445) (lf 96766553096206) (lf 15638241445) (lf 15638241445)) (lf 3391835))) (node (node (node (lf 2617368583) (lf 878288799225069596) (lf 2617368583) (lf 2617368583)) (node (lf 97318390243469) (lf 8264925057125391384604) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455598217) (lf 8855446067257749012544) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203773485231) (lf 1900648) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 783713206178758790) (lf 918833285130903604) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1482931) (lf 9371729702649489375262) (lf 1482931) (lf 1482931)) (node (lf 14430150867) (lf 81372987424776) (lf 14430150867) (lf 14430150867)) (node (lf 16577880279) (lf 8560181064089500958776) (lf 16577880279) (lf 16577880279))) (node (node (lf 87421443301523) (lf 17047249022) (lf 87421443301523) (lf 87421443301523)) (node (lf 499755) (lf 105564659515436) (lf 499755) (lf 499755)) (node (lf 15101305037) (lf 129751499767816) (lf 15101305037) (lf 15101305037)) (lf 3260711)) (node (node (lf 1351717) (lf 98966247473176) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 7896161322331974303790) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 8707655917696434176020) (lf 15638257831) (lf 15638257831)) (lf 3211625))) (node (node (node (lf 204809) (lf 1080971123422527516) (lf 204809) (lf 204809)) (node (lf 61026184060943) (lf 8855301932278463594524) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928551710789) (lf 8855446071655795523656) (lf 59928551710789) (lf 59928551710789)) (node (lf 13577312604388730732592) (lf 8560118002699601379364) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1225023080049508360) (lf 12885450816) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 93091568025198314593337364) (lf 8855301933377975222302) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470204565) (lf 101164197019656) (lf 134704470204565) (lf 134704470204565)) (node (lf 135256306679992) (lf 134153572876356) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 7895918115861830975622) (lf 1144046259834699888) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 532541) (lf 8265060173910305767468) (lf 532541) (lf 532541)) (node (lf 123709958095056) (lf 127552744914956) (lf 123709958095056) (lf 123709958095056)) (lf 3473723)) (node (node (lf 15503581351) (lf 8265042148516679974936) (lf 15503581351) (lf 15503581351)) (node (lf 117111747289221) (lf 7527172400960118521908) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241481) (lf 9076590800270807924758) (lf 15638241481) (lf 15638241481)) (lf 3178869)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 7046832137) (lf 9372026936926361485336) (lf 7046832137) (lf 7046832137)) (node (lf 1646665) (lf 8265105214304626065460) (lf 1646665) (lf 1646665)) (node (lf 7315693613) (lf 107763951239216) (lf 7315693613) (lf 7315693613))) (node (node (lf 13624270987) (lf 864785690951942188) (lf 13624270987) (lf 13624270987)) (node (lf 3288719405) (lf 7896161312436369653788) (lf 3288719405) (lf 3288719405)) (node (lf 8117504253868195217548) (lf 139652204838996) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7986896947) (lf 9002893904764476096550) (lf 7986896947) (lf 7986896947))) (node (node (lf 83418980840614172431630340) (lf 1144024269602144328) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16577454265) (lf 8265096195010743402526) (lf 16577454265) (lf 16577454265)) (node (lf 999917328870719638) (lf 9002758780282980319240) (lf 999917328870719638) (lf 999917328870719638)) (lf 3187075)) (node (node (lf 1286173) (lf 86871619387416) (lf 1286173) (lf 1286173)) (node (lf 8523341855) (lf 98967723868206) (lf 8523341855) (lf 8523341855)) (node (lf 1925315) (lf 114358739402766) (lf 1925315) (lf 1925315)) (lf 3457357))) (node (node (node (lf 4630814725) (lf 10201096216) (lf 4630814725) (lf 4630814725)) (node (lf 59926672416781) (lf 7379472334386467536924) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259970569) (lf 116561118134336) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 129755526299716) (lf 1957999) (lf 1957999))) (node (node (lf 774704907278172292) (lf 878300895061114926) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7583834161) (lf 7895981169550786134046) (lf 7583834161) (lf 7583834161)) (node (lf 123709085556937) (lf 5460866824533992112136) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443547829) (lf 8560181059691454447664) (lf 16443547829) (lf 16443547829))) (node (node (lf 117110136283269) (lf 14228676692) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362543129) (lf 8855220876281263800364) (lf 4362543129) (lf 4362543129)) (node (lf 1549285556453179416) (lf 8560172030501967134728) (lf 1549285556453179416) (lf 1549285556453179416)) (lf 3440925)) (node (node (lf 122056462221454) (lf 6641611576436974796824) (lf 122056462221454) (lf 122056462221454)) (node (lf 1441187619047669808) (lf 9371846805035894243374) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16443547845) (lf 90169885884436) (lf 16443547845) (lf 16443547845)) (lf 3318163))) (node (node (node (lf 10134560903) (lf 878307490923020316) (lf 10134560903) (lf 10134560903)) (node (lf 130304007577741) (lf 7379508363183486566428) (lf 130304007577741) (lf 130304007577741)) (node (lf 936859236700815496) (lf 7896125307828606435400) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1080995317913796782) (lf 1998964) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 95668115988614) (lf 13087703092) (lf 95668115988614) (lf 95668115988614)) (node (lf 1990835) (lf 98966650126366) (lf 1990835) (lf 1990835)) (node (lf 14430134419) (lf 81372987424776) (lf 14430134419) (lf 14430134419)) (node (lf 2089207) (lf 8707908139066776682552) (lf 2089207) (lf 2089207))) (node (node (lf 10671562903) (lf 1008922877850550356) (lf 10671562903) (lf 10671562903)) (node (lf 1414164371881738282) (lf 8855301941074556616748) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 14832738461) (lf 81373255860236) (lf 14832738461) (lf 14832738461)) (lf 3375405)) (node (node (lf 99517413499013) (lf 7379562404179991855128) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 8855401021365870575662) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 90170020102166) (lf 16577781959) (lf 16577781959)) (lf 3244397))) (node (node (node (lf 110511187370119) (lf 810734798842003486) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318524510351) (lf 7822320292945868685340) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928820162573) (lf 123158993305676) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507192074449) (lf 9002893903664964468772) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1225023082331209736) (lf 963875879145463872) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 101716973625493) (lf 7822320294045380313118) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098995421161226388) (lf 127552476479496) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16376463544) (lf 127556637229126) (lf 16376463544) (lf 16376463544))) (node (node (lf 1677910037) (lf 6641530511643681980440) (lf 1677910037) (lf 1677910037)) (node (lf 4094009373) (lf 117659287601196) (lf 4094009373) (lf 4094009373)) (node (lf 876647) (lf 8560027917512914272268) (lf 876647) (lf 876647)) (lf 3375425)) (node (node (lf 2617548809) (lf 7822338305145354944536) (lf 2617548809) (lf 2617548809)) (node (lf 8412670170696942895236) (lf 8265042163909842763828) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315742795) (lf 91270471270436) (lf 7315742795) (lf 7315742795)) (lf 3211639)))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 7084261378811794538524) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 9371954894725486215220) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507057873069) (lf 130853695766576) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1946263557) (lf 918828887084392492) (lf 1946263557) (lf 1946263557)) (node (lf 4362477615) (lf 8265105201110486532124) (lf 4362477615) (lf 4362477615)) (node (lf 8707854109071898083468) (lf 131956428636256) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577880275) (lf 114360350015526) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516339626131) (lf 954875276826345539) (lf 99516339626131) (lf 99516339626131)) (node (lf 16577355927) (lf 8855401012569777553438) (lf 16577355927) (lf 16577355927)) (node (lf 9076798001593970114710) (lf 7305703361494888349704) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3482023)) (node (node (lf 103914386137229) (lf 9371657641756916432920) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114341567) (lf 7379562416274619760686) (lf 17114341567) (lf 17114341567)) (node (lf 7047258181) (lf 6125057700878335901710) (lf 7047258181) (lf 7047258181)) (lf 3375445))) (node (node (node (lf 13221568645) (lf 1008913529116033048) (lf 13221568645) (lf 13221568645)) (node (lf 90673421184014633310388236) (lf 8855211860285916020764) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7047028745) (lf 139650862661696) (lf 7047028745) (lf 7047028745)) (node (lf 69826438324271) (lf 127556637229126) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 918828892453707908) (lf 13087653934) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 132504104607917) (lf 7084333437505344225310) (lf 132504104607917) (lf 132504104607917)) (node (lf 123159329734856) (lf 76974940848136) (lf 123159329734856) (lf 123159329734856)) (node (lf 2023543) (lf 114361021104176) (lf 2023543) (lf 2023543))) (node (node (lf 7822230218758660702340) (lf 15033172003) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953526425) (lf 7527082324569524437036) (lf 12953526425) (lf 12953526425)) (node (lf 1827037) (lf 8560181037701221892104) (lf 1827037) (lf 1827037)) (lf 3359007)) (node (node (lf 303139) (lf 95667712540696) (lf 303139) (lf 303139)) (node (lf 106115624304824) (lf 8265060175009817395246) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047274567) (lf 108861583835156) (lf 7047274567) (lf 7047274567)) (lf 3490145))) (node (node (node (lf 11208351879) (lf 10469269532) (lf 11208351879) (lf 11208351879)) (node (lf 6936768500368374268044) (lf 8855247889082935050268) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1044949476249731208) (lf 117661166649416) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1974385) (lf 8560036937906308562980) (lf 1974385) (lf 1974385))) (node (node (lf 3288457225) (lf 1080962874132160564) (lf 3288457225) (lf 3288457225)) (node (lf 64325255864371) (lf 8855247890182446678046) (lf 64325255864371) (lf 64325255864371)) (node (lf 5704818709) (lf 6789077433839769534472) (lf 5704818709) (lf 5704818709)) (node (lf 140204310421719) (lf 8560181070686570725444) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 14429659287) (lf 1144030862041055299) (lf 14429659287) (lf 14429659287)) (node (lf 1564851) (lf 7822320301741961707564) (lf 1564851) (lf 1564851)) (node (lf 17114587351) (lf 8707538819708075819020) (lf 17114587351) (lf 17114587351)) (lf 3457327)) (node (node (lf 1026919682631049378) (lf 7896071238244798824472) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 97926681115941660810297348) (lf 9372026949020989390894) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908841) (lf 135249997512726) (lf 1908841) (lf 1908841)) (lf 3211631))) (node (node (node (lf 109960357789828) (lf 918821190502998046) (lf 109960357789828) (lf 109960357789828)) (node (lf 131403519221903) (lf 9371846795140289593372) (lf 131403519221903) (lf 131403519221903)) (node (lf 12249124496039062568972) (lf 8265096220299510841420) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132507057856689) (lf 9076843009546522525732) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12013707411) (lf 918844280247222339) (lf 12013707411) (lf 12013707411)) (node (lf 134702859460773) (lf 112160789856286) (lf 134702859460773) (lf 134702859460773)) (node (lf 7986667603) (lf 6493992579054663139336) (lf 7986667603) (lf 7986667603)) (node (lf 25502253116) (lf 134154378182736) (lf 25502253116) (lf 25502253116))) (node (node (lf 3825410069) (lf 85772107743256) (lf 3825410069) (lf 3825410069)) (node (lf 12953559213) (lf 7896161321232462676012) (lf 12953559213) (lf 12953559213)) (node (lf 876611) (lf 8707691942095406694412) (lf 876611) (lf 876611)) (lf 3506497)) (node (node (lf 7046832167) (lf 9371864807339775852568) (lf 7046832167) (lf 7046832167)) (node (lf 56630687883271) (lf 7896125296833490157620) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040943819) (lf 108862657576996) (lf 16040943819) (lf 16040943819)) (lf 3309943)))) (node (node (node (node (lf 1335435) (lf 774702703288090648) (lf 1335435) (lf 1335435)) (node (lf 11745468587) (lf 7822131141761518780444) (lf 11745468587) (lf 11745468587)) (node (lf 7047028807) (lf 7896107289032050409536) (lf 7047028807) (lf 7047028807)) (node (lf 132507057627309) (lf 114361557975096) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 42334217805837) (lf 954857684640038947) (lf 42334217805837) (lf 42334217805837)) (node (lf 401453) (lf 9371954881531346681884) (lf 401453) (lf 401453)) (node (lf 62128917192781) (lf 8855401042256591503444) (lf 62128917192781) (lf 62128917192781)) (node (lf 7852679253) (lf 129753513033766) (lf 7852679253) (lf 7852679253))) (node (node (lf 99516339658901) (lf 1080976068271767587) (lf 99516339658901) (lf 99516339658901)) (node (lf 1107989974287270038) (lf 9372026940224896368670) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 6510272585) (lf 7231952413996934955016) (lf 6510272585) (lf 6510272585)) (lf 3408145)) (node (node (lf 120958896808076) (lf 7379472332187444281368) (lf 120958896808076) (lf 120958896808076)) (node (lf 12819226783) (lf 7896071250339426730030) (lf 12819226783) (lf 12819226783)) (node (lf 6778560549) (lf 6494001589552452780046) (lf 6778560549) (lf 6778560549)) (lf 3211609))) (node (node (node (lf 11074183301) (lf 1143997876691820568) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292621) (lf 7527055294175667142684) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107132035271) (lf 9371900858127027437632) (lf 128107132035271) (lf 128107132035271)) (node (lf 132507192090799) (lf 127557308317776) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3154370575) (lf 864790088998453300) (lf 3154370575) (lf 3154370575)) (node (lf 131954281685166) (lf 7822203200455068467230) (lf 131954281685166) (lf 131954281685166)) (node (lf 1080987069898653896) (lf 6493893499862860808200) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1684415537856004182) (lf 7305793459875714990136) (lf 1684415537856004182) (lf 1684415537856004182))) (node (node (lf 47830836387863) (lf 16107462768) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953526453) (lf 8264952087519248678956) (lf 12953526453) (lf 12953526453)) (node (lf 1827019) (lf 8707800026287440527368) (lf 1827019) (lf 1827019)) (lf 3522847)) (node (node (lf 1351843) (lf 9371729699350954491928) (lf 1351843) (lf 1351843)) (node (lf 565315) (lf 117659421818926) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 134150351650836) (lf 6912794663) (lf 6912794663)) (lf 3195235))) (node (node (node (lf 13356032135) (lf 954870333855924252) (lf 13356032135) (lf 13356032135)) (node (lf 8707709974640019669132) (lf 105563585773596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980235) (lf 8855392028460266979400) (lf 13758980235) (lf 13758980235)) (node (lf 62129856913489) (lf 8560081973902582349860) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5435924489) (lf 900825483422752832) (lf 5435924489) (lf 5435924489)) (node (lf 31339638464533) (lf 105563719991326) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470319301) (lf 82472499068936) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577896633) (lf 114362363281476) (lf 16577896633) (lf 16577896633))) (node (node (lf 10671546503) (lf 1080981571400237142) (lf 10671546503) (lf 10671546503)) (node (lf 1548349) (lf 9371846803936382615596) (lf 1548349) (lf 1548349)) (node (lf 23623114832) (lf 101164465455116) (lf 23623114832) (lf 23623114832)) (lf 3391797)) (node (node (lf 1368103) (lf 7527172385566955733016) (lf 1368103) (lf 1368103)) (node (lf 112713432342661) (lf 7822284277342989189172) (lf 112713432342661) (lf 112713432342661)) (node (lf 132506789404873) (lf 8560027923010472411158) (lf 132506789404873) (lf 132506789404873)) (lf 3309935))) (node (node (node (lf 1006739467) (lf 954849988058832926) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959783715651750) (lf 8265060165114212745244) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 112713566560397) (lf 8855401037858544992332) (lf 112713566560397) (lf 112713566560397)) (node (lf 1085498367919587504) (lf 6789194543922755797030) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 945853788350218387) (lf 954873077803057219) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9002857885867424759956) (lf 8855355976573503766558) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7986667543) (lf 9076536749378697986056) (lf 7986667543) (lf 7986667543)) (lf 210015244697662)) (node (node (lf 101715094462613) (lf 8855139800492854706200) (lf 101715094462613) (lf 101715094462613)) (node (lf 12684992669) (lf 8265105209906579554348) (lf 12684992669) (lf 12684992669)) (node (lf 1925349) (lf 8707800028486463782924) (lf 1925349) (lf 1925349)) (lf 3195205)) (node (node (lf 3825606693) (lf 131951596797976) (lf 3825606693) (lf 3825606693)) (node (lf 118210990497927) (lf 116560312827956) (lf 118210990497927) (lf 118210990497927)) (node (lf 7584194667) (lf 1343524) (lf 7584194667) (lf 7584194667)) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p33532 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41e62e284098792014c20447db8fea1f743ed40058b7217b436087ef0ff21ffc3b687bf0e4e15ec00281448f9b1ffc3e647d98fe61f6283bc5530acd1d8e4088763069d41d61cb83b8a0e71db43935071879217142218408a0df1b5419044f3806601ca277c4ef0a7213ca836c03300f141ae36a851287df0f1c1f750698a9a066a833c57f0c9d41961ad827ca0c70d5413e477f87220c6c1a983b289170f1c01e848a8a671dfc26b87ff0f3e14ca187c5ed0c250c26184830f20a941861398fc28917122c1f64489891211fc2a145058a0a150a362c6c50b25417e3b687f8a0bb1ffc3df857a8fcf1f9c3f6c7fd0fd9416e2fa864ea0b31cb439c46c3844e0d7235fc197027115c636185710d7d415e1d1855b03614156125823f06b9145629f848c87af0efc2ce84d507ad144e289853d0a293e6602f8f98a0a7131c288465189ae0f5a191c3c70ca10c861908357064541460058166880b0f24202430380b21022180c30306a60c02827c38f209b1bfc825cf17034d41262a290478aa2158a822c1510ab21442821c1210a9a13b2820c36706e22cca81fc537207b0e74383503b82f205d46d94fc58d9e3f1281cd039207637ec1028e20a07708241088df2a07333bc673820719c1393e7278dff05ca370281bc1bf0076075281ad0351b6605cc6d5503582ee05bc6e8503381ea04c2818c4b50ad118b600e80a31e6118a6316857f0c5140be04e8fe30c2208e4816c8090ea71f943a9502b833603d4798502993fe128c4f65027843209aa812c5b303b9408e2708542a043021c057501f8aaa06ca80ec30f06120d726bfc09d1afd406e1cc831aa03303d40b350178956128c637501581ea04da809c0870195404604380b2a01f04648074fd987263f622b5c3c70a8a151c1f845698ad614dc2b4476b869e1dec3b5500f8a9a0672806c5550ac5402e04380b0a013132434d5007810e0322175c2eb026140160e18221004d400e1c983b28b7f00642c943f98b7e0f041fc500184ea193a3f5c7dd0fd53ffe163835c9ffb07042e685929ff7005c00e80c89ff3087c13e4ff7900e1e6e3fd879a8e8b06dc3a281cc9feb0e141d443d5877e0f523c2c7fd0f093fce02780749fe30db43794fef8d2a150a7f6cfed01c2034c6c74fed9a9a036c6b24feb81ea04ca05bc55b07461c2205ac0b5001a02da329c39b0ca53fa62a583db091d3f9e2ab86db0e0d3f962f484b10d0d3ede1c28fb69fc70dc430886f69fc30d9c7efc55f075a3f763db87b90eed3f6e2a983bc9fb3087c15882829e4f181c79343bd872e1c221ddc4d9032104ee15a867e826b04d4007813a80fb0ef41a883ba80f701f4005807a9faf01041f544618bee1182206c05d08193f5636287070a7a1a6a7e9c55f0e023f4678a87b09ec70ac47b147298ff61ca2206c3c90a16173c2064fcf87421c2a7e6c5a507d13f2e2d385ea83d307040f44fc98382174c0f44fc786761bb27e2c39d0e09138e33980ce89bf137c27185429f8707042e381e89f830b3c1ae4fbf8a96124a7dec6b10dd53eee163831c9f73010409b4fb786ce0eb27dac4c70a853ece21d8fae8fab1ff43ea4fb18b66010c1f647438ffe1d0a7d7c5c51f4d3eb626b89e29f5703dc1ae4fa984e209b41ae47a18fba1e82203c3c9080d3e9e1e484089f43172c2e9827e9f330f247d0471b8e7e157c38d87ba8e6f3e6439b4fa58c5e0a0a7d1c5f50c953e862e984089f3f12bc2b14f9d8a923c127cdc37f07613e6640887b09f2f04ac08c80269f2b045409280269f27087c14143b18a9a0ec27c8c54b09d53e3e2e78f8d879210327c5cf7f0abd3e261e485d308193e1e2a384af091d3e161bb83b68e471f7439147cf8fe61f3a7c1c547091d3e0639687b28ea320143a84f7f90061eca7bec54f0f070de40cf47458f061ebc3a24f7b86ee3d627bcc77f0ffe1e7a783c54f1e0d3c362bd8f0d0f953dde2fa86248fc31f843324f758ec21fec4034f73843e09fa7b8c5870b1a192a7b7c57d0afe192a7b6c7191015203e04985fd1eb11f8640788110fc13dae0338ce49ed304bc1f384f29ecf0dbc79f4f659e2a20027b1c37707653d861928f5f86b60a1a7aec0a9033d3d6e0e181c506b93d6610f825c9eaf0d541434f5586aa09fa7a9c04d00ee00340644f5180aa03227a7cf3907551c5e38b872101d53d363b8872d900a1cb27a5cf3907513d2606281b28ebf20143af47e387960f342a146678fc6199a7a3c2af07593d16080869d09d93d0e1e485cb00ba10227a0c60904713cfe30486f69e7b0b1c79dc21f06f60d7279cc8030ee13cde1be811f03393cd61bd8f33857e0972798c19f03360df409b47bd824e0632329c14f036119462d783ee819f19442c28652819b033400a80ce8ef31c6c3bc470f8e1e1ef42bd4f2f82a6062a3abc7e50ead3cb613587e10eab20443aa4f2b81ea009a794c4c709d93c9e3328f258dee1f8e3f18803900a200a791c04d01913c861578f1f870e0eb478ec1a91e371dbc78cc8110e6d3c5e40a873d8f721cf278ac811101d3c4e049825c9e230d4c18e4f0f86ea0eca786c7fd0f793c2e1d68f09901e20443b74f07815a3c161bf819e9e070e141b2828d075a02643bb81930e331c643994f0181d61c7e39688050e3d0ec6090819c875f0ec41a283ae9dff0d940c84efd870e069a77dc45d0919) (ReplayFast.packedGroup 6 0x46b630886f8a35719147e2501b83ca406a30bc61d0c2e164a8d4c69d2129469e1c486fea34b0ca47fa51a3872243128d0c36d0d4a1bd28cfc6351e4d467615b9074a3370ca415583a8a33318d43805197858e0bfa8cac53f0925464e79c86f4a3231d9c405518f9e961bd28c6c6b7027a0c828c5cf390ded46263b68472a30f049c27651838a92460a8c2c5530ac9460e7ce819d0072028408880269eeb0db47ba86f4a30316bc1f6517f899603fa8bec1ef1d0145ee1bb9124a2f316b40ed517786e617f437b5175823e0bfa8a4c377056245228b9c4c70a1d45c634e82fea2df0adc8b54f419e82124a8b6c12705fd1f8631a87e0a2d70d0c03e5169897215a28b3c4a31e4d4596177803f03b51f863f08700a2c70e4419c83b2a2c31554329515f87220ce41db515d871a0e3c55c515b871e1bfc8accf170351455e2e78404a2ab04140c84f759eea0b9a8a9c3b306b209628a8c5532281453e096819ca29b18445b9514b8ece20528a4c3930771451e2a4909aa28b15442b2513fa27e11d28a1c369013e04340ca51418a8a1592888cf6f222144fe3c78730a27b173c204476d8eda202a89dc3911e1f0cc47875139807e075289bc33900f944d609e91338d6e0c7a6c0c6111b0144c62d381d6a25f15243c1512d83ae07542be800b03d144ae2a4819ea253017420351278722449619b83b6a2471c8439d512182fa406288fc5a70fff00d40ec444388861ffa795c0551e5544762a98706a2370164842427b80ae09ea88cc7630e9e08e288bc66f0bd5445601d81d8a22716c40eb51118b8217aa882c5b32209443e2ac81b28d7f00e435f510d8b66010c87042f9807e16c417c81daa21700f41f551098b66010c1f8510784e60aea178c2f103b5441602183eea20710e43d351018b4a11143d34811808220423d3c03d0f4d1e1e3c78786a1eb169487a4fb380be3eca87fc05d1f5d167e2cf83d4a1fb19ec22285eaa1f711742fd50f98b8a17aa87bc2c7063d43d621d83eca1e716c40ed50f1858e0e6418f50ef8a6e1442876c37b1eb143ae0a580fea1d3169c0ec50e78a7a158a872c6b109dd438e0be8072a1c307a40ed8f3d03b1437e2d981daa1bb0d6412e50db8896436633d85eaa1af00dc2238076a1ab16cc0ec50d3848e07620c0c04f030201ca868c03503a9433e0288072a19b014c2218076a0e3014c83850cb806e112403b50c9823e125e1be854f03391246248853b092d1f0630f868084f709ec3e050c787360c7a862c3370765430e27e8ddc8e9b1d4c3a650c18eca1eca85fc2c705f542f62e881e8a177089c2c950b989fe1b0285bc6b10d5e0fc285ac4e707e142ce2558c92a163161431140898bf2022411450af872a0ee2856c6b109d142ae0298072a1530e741ae45978ed21caa299c5330b2d429e2e58f8ca14b151427550a382821c32024c77d0f0a0122850c3a30ab606ca7bccf7907a5427e08d80fea13b00dc2d283eca1370de40ce5099872a06b2848c05100ed40be0e080271ed30b3407f4f618a9e066a7aec54b1e9313ac2a0848e9e8314fc2b147c380a21f0a6e7cdf709fa373a408c4e70645201602984068fff014c3d647fd8ab606d23fdc45f012111fe1cc8f6088c3022c23f84608feb013c03b47f38dde1a4c37647e58a92066a3eec5530a8e159a3e2c53d09d91f0e13a87c18b9a07a23dcc72300111ede3ec863a8f5f174c20547ad8b8a102a3d5c371205d1ea61b88f408f4f0f1c84842eb806201ca07bc0f705d50f662a58f68839b153c7ae41b7836e07321e9c3bf07a5078e1df83d8837306e40f1477b873e3d221fdc3c107f5165e21585968e7f1dec39f47358ef61cd23b3c7b90ecd1e463dc87b68edb1ee43c847138eda1c4a3adc7af0eb51c563d787148f471ebc3d1478f8fca1e3a3a4c7e50e911c863f287208ec31fec3b04765900a1d923a5c8050e951da6408876880972044025471d8fba1c723d2c7dd0fe9116e3f9845a8f2b1fcc3ca42c58ffe0b123aec7fd0eb91c363fe870c8af71f142bd478b8f8615ea3c4c7c10af514d63d685348f0f1ea429a47698f4a14d23b3c7ab0a691d963d3853488b71e2422d475d8f0e116a3adc78b08b50d3e3b4834e8e9b1d9c1a7474b8eca0d3a162c75b05891c763ae82c4843b1d2c10e47138e9a0872025c71d0095002638980088e231c44004470d8e1a002238ac7150011425e2e58404a04b1524806430387920c0a1fcc1bf2049012602483f888c30f2c2304fd7878e3f5a7b1c3931ec53f361e38fcc9f97171c7e54229838608a20eec1bf03b9076e0df81da83af06fc0eb41d9837e07621f5c3c707d50fc61e383f088170f2420541d5837e075284ac3730de90fb61e383ec87d30f1c1f4450b8b9e142a830c05720c1424e1ce8fe69f630f1c7d8509189060fb2847c4c70a1942360a3802684c3153409b425b84b60d54130508b8daa1baa844c0531f19165e0168596a10f007405750858b963e9a841c5f50c45122e2d5848a9e7b0e6479e47338e660d3c3dc8768860b0c141ae4fcf8aae3f3a82fc5c90bea164a393d05f0e4d1e66039800d019518b62a7862c8ca320143cc4597877e165c32850239e9a0e9a7c4c05f1f1113962729022a103022c2a1507f80b23e32282c5090a09142e1e4805d0a16102a83ec5ed0f7f18ec2bd87d70ffe1efa83dc54b09d9)) (q (ReplayFast.packedGroup 6 0x1bd2995c319050d3f3e3668fcea6530b2401353278552386296fc4bb25be325a992ce47040e37fa991c6af0dcd4c8649d8592a63f152c1ed92b709d14c761b891f71eda1bda98dc54f03414c663b893178e5a47da8a7c54f06fa453c0e6819d0ef618b498ac117004d4c4e71f8df903e2381a6c3cd871b0a07c46c8530b833a4c2c0cf50bb9eb642ec1ae5311866a300a987c29705462cb2986c05908a54c2e01c80b2a613067c0ce803920214c1e7a683aea60b0a8c3d54fed9fda357470980d51b114c0e06f8d5ca603156c1d181b325e63d6c010808d0b264bfe165835ca5fb0f1c1e4844ca5f702fc0d452f986ba3d6c97bc2230b254bd65e080bf160d4bce0d881b300aa032a978cf1b074d1a5e34b8592a5df12ec72252ed8c0e392a844c45721121132975d18b075d4ba640186f6a5cf0af470c52e587b61232971c2c11c314b8615782a317094b7e80b8e44a5bb156c1d1870aa5b71a9c3f5878aa5b304b40d052d78c92164a96ac2971f6d4a062a69280a53b184494e52d3844643ea968c77907554b3e84a92cd82021a7427752cb870e06a2964c37f015a0972963c2bf1c314b1632390faa5874aa454f47ab86ce3f8c3d5880d06961de41d652c187360d7295fc13d030d4af611185faa1a700ec86952bb86fa453a95cc6070946199c95852b78a82123295ac3db0322040427752b386f604b405681a0a563181c37b52af824e13ba956c3dd0b694aae1ed84eea5533d9c7b691f6a54f0cbc1d752a58b264a7c0f3831ca547182472552a184b6097c10f82bea53f1b243698592a53b027411c50c7858e431a94dc37d03394a661bd82b303a2087c12c5297813a482a94ac63f0c86164a7aac3931ea93eb62168fac9e9f0d9c7a74533885614ca316c00d0c5946661c69198a4e31534938510d80be44328e3c39d238d4a4e26391eaa2eb0df48ba515586d6455287ec5a521f91c760de871c858b06f4162421d83760872389c1bb0e25116e1e1845a8eb70f0c3ad475d87861d7290ec36f24394a461b98192a16b014c85a459f805e167a890c04f224146b61b891aca29f15348a7528f872a407a946c379076141e62d79078a1ab010c86a509d889242723d7c05f0f5d0fe602183f8a0bf0e5c1de905f0e0d4a261c78f191e2a4a22945c39524054a2693e81a70d6e04f42885287893e157a942c5550ac94a0e1d58f4d24394a060ce819f010e3e5a93fc12b034149f61c786fea2e30dcc3968803032245c484a527b820e49e61b98190a4ef1b24369921aa07b154c81e52758a8e49ce2598560a4e304b435884eca3070dfc8c1526f87360b1c0a7833324db1b3c18f526b8c8a02da891c1a9224603b23dcc07f00521ee2934c13f034d3d5615a8f550769499e2af8fd30f6218bc78c8fd9017206a2932cfd10dfd498e2ad83a30e0d498629b853d230f1ac48c34fdd9fba157a92fc14f07360c6a92ec6cd0dd1496e04d8192a4b30e8432287048d8b1b2c36252578746156c05b87070c821b123fec3a30ff9121e23e84870a8544362e98f8d0ab20e6c0d850b58882490283cc0412169368e22490789b3f01442e8910c997f32fc6d1820f03fa367a6d1cda303ea368265fccbd197e07dc6605255997a07ac65d4d999b32367c0f78cbea4a7002c7d3525187b6115a911c5a12445493e02b90068b7f006c2df5229888a48a27d6c1751f5949367c586f684ab00ec12a51bd808646f2925c7eb0d4d49260ab818684ab16b412a81d8a48f19dc2d090f8a48b172432751bd849246f2178c5b105e143662d390d8a48719ec25c5241806201da91fc277019948f61b986f6a4773c6c1d54fc980be3f2291cc7530ee91ee63dc810ea46f16842f552358d9a1432913c5ab006e111c91352338676055c36a831ea46300cc0c3522f8026164a916c04120653ff62fa8ffca4570f1c1e48452a45316ac913c48107d948962e385eaa44719d42f543d58e8a0f52910ca2f16a7026c5a9521f870e0eaa90ec09f0325486e30a861b0b2548661e683c90a1d485e2d585a909d13d3e7a786f6a42b156436a81630a2117de2fb8542a42715340478542a1cb04bc872521182b60584013520f844a0a0a906c3c707961232905c29f00ce03ba904c39b0ab2058c0d852078736053c0d652058ab205440d752038ab205440d852018736057c0d651ffa3ee47f67c0855ea3f7177c1fe844ca3f302a40d0423b8a8214fc288423784760d1c11b51f786de02640c951f5897a12428f9cedb1a7a105c77451f1823e0c022c6c5a90c4a163435a41dd8b620772142c3a11fcd0a061428359050147be0909068a37f0df48df51e38c8a478a8f6d1910ded471e36d91c6a3d7048427551e982aa062a8f3c7790a6947962a991e387421c228f0c5491e6d3c2678486fea3bf0e5c8e451dd84320a3c3d551db872e0eca8ecc11123af133c07f51d587260aea8e9c03300ed47461c991cf868646ca8e6c28922d5472e29c8510a3930dd419e83b6a38f055c18f51c5871e1c028e1c397076d47060498232a37f047c0cc51bd8b5a07628b8c10122e1450e1b791430d4a1cd440691aca233086488c4fa581723e923a7c7630e9e08d23acc75904d546ee19f83b69d77398c75d91b98b5a075a3acc73d0eb146de1bc915e8fbb12cc3ee51b58a8a45128d9c379076d46c61c982b5077146be10c82910471) (q (ReplayFast.packedGroup 6 0x6629e1c07305d600cc0cc53c18a7a06c2809d01303594c069808d129d1b0cd474652b38a9a4aca8e0c5d123814ef602693bd00e54efe0268077277b003406353bb809a404a9dcd2910e3e03929d0c38b27414ede9db820503f237ba9dbcce3275f07b467053a7a74e07ec0fc8ceea74f38241088ce29d1b4e9c9d742ed85da0d723ccc04d0f31396e7468d13040a396a9dac2071bdd4ece38c9290a7630b1c367831ca75f084c61953ad8062095a9d5c391076d3c5e10f827d1ee602e43178f1703514ea60f3827ea6bf156c9af53a786f60eda9d2c01501614e8e0198300a74318d497d8f179e2e4712109c3a504254e7e26a8ec4a69b019c67942139e7a084c9a6539d873e3cea94cc61d2531084e1548cad04254dfe0538256a5eb1b540b1831e8fab1f543e5421381020aa497a833506f60d9c1c483ad0ee61ca43ba87490ee2200c3b78f15058e4cb417e82ff038e04044fe8067065e084c0bd81df027a4dfc19052d98a9a4b629cdc46f0ded4c0668081f11a894bd664c808126020b44988807b019a4bd465c939980ce01ac4f3539780ce339a9cac3670de91b6e36d870aa7271d4c39d5391819e39326d3c0d11b4d4e3e25d8ecca71b1ac40938300a4af02dc31e9256a717128c63e53898e724db29c3d35724b54e160e382fca663026c78052c386b2097a8bac1df017209a281fc36524b502061a080809e6714e42874cad85663862044c04d00aa0612040ccad0102022497083671e660e2481f4f3385a24c44656808101120b0425e8f32a07f0eb43b8880316e23f8c8648c6e9e674b848649331202e384a656c08101124b841b3903f0102022416082d12622020404492e1097a45d4799938524de4b0c656538596364aa45114f3386ce0e1c7995175970a2d6c2548e12a07f0e247994089a07e02241c482c722ea1a741b382a923254e0e9688816a6eb05541ff8512a68b20248d65135a4fa44d40d3503f81020224154903ea68314e42a08494a07f0e2481f53298e5a0a8c987c771075946560e293289f4b47147d281a89b230e842ad80b704ee06ca5e9cf6d2521020679e8080953f04f418f4a7390061cb494886f7012617f48764a478a6e4652044cc9923560206040934525ce02049a2836706f602241c483ad0ee2200c6c88bd325622edc5398a9f148d29ce401872d06f645c494886f706b629ca6c8c081268a0d9c0448389075a1dc44019341237e3864123932d23e12a7e08f8d8c8113022464c40818112020498782c706ce2a7c1c483ad0ee21cb49ba930f06ce0e241d6877110060b1c6c88389261e0d9c1d6876f1e324bec3b8872d26fa4c3c1b38389075a1dbc78a82c70736053c18f937f8d6e1bfa8e0c05703d12a7e987836717aa2e1c7db87ab04321dc4642872d0ea22a7c1be811f238102061638089010245d434e82a906ce4dfc1c49193a3260eb29bfc36717aa464c7db40818cae02241b3934117aa291c1c480808447088c1ae537986f6074435782fca6830e1414b837b058e0d9c1d693410ee14dd659687ab23ee2edc8648a46a6d718bc3404a9f970e47dc54f531b8bd21baa846c14d2119020604085f185520eb2040c37b04561dc49ba872d10064a4492d90950dee02042cd85f0a38f1adc37447f5809a01da044c0890fea0b1c9a2836726c24d441d68771100636443b8872d26fe471c59692a9148d471e5c291f7153940fe1b38f33a6d60eb23fac089268a4e0c163935106f60d9c1d6876f0ee23c6440191710fea364699691748feb1fd45234d8d815a4c6a539c0930bfa3cca3acd357032102265e08fc505a21bec988875926f2033497a8641058e471c202839d261e18f4539837d023e45d41ae8f5b05f6022411485b103420084362903e94e736246c686730ce22c1c6c78d9126da106c5398738a6f30e74163814f24d929ce3968a72a6d71dc439693788eb33f14317837b058e0e749b5935125ea2f0414b835d160e085c3ac936ca6ff1dbc3b88f190e5a4dfa9c1c37b058e4daa8e0c2fb0a9e071c8e081a08e2f1c5c39d5381819a0ae46c4537fa6da4df655891f714454dee0a3917ea6f32dc48fb8a8894e729cc8fb8b5a8de71a742fe86f2a6ef3c6c0d347f5a6da288a3e9c18d0fea061a389c4c7208517c62f887130fa6184a9bac7710ede45c41618762a6e70b2479d537186e64da40c8536f8bce4c8a99cc0c5267147e609491f8a6db02fc1c581a8a6d70e7492f814f06ba1ff4110805701954da67b69094a6cf1d4c398535da6ca46fa9acc4b10f814cde11e82fca60302dc1d1855b26ba4c02988cc9926224d6499b53658366021c97953018c8218f41bd83a30ab606cc9799301010e4d8e1bd861d03a2097a9b0c55b0ca54c5e98b8738a6bf0d749aec1b3011a4bca9adc1170252009a9acc5e90d9e1bb29abcf4d07594d5678d83aca6a70f6c2485351870a0e1c561534f88be4bca915c07324554d369639345852e0abc5e950678afa419a99bd33726894d2e0499290a69317349a3c05b03d14ab631092aca68b0afc993464f86ba088c32753438d9e498a32cce4d1c8e19647255337a66e300a9a0d17115114cfe1ad835521754cf60648286a6770d6c1aa82fca673030c01353379e7a4b8497142cb85961a6a99ac2fd05fe00fc0ec53338c122d9a998d2e119061eac5c2532f85961aac7ea532d8d3a) (ReplayFast.packedGroup 6 0x3862a5bd07b0a8252baa5ac08f295d516ea2d8190a95f152c24a94af0925007e00f8019018d52ce00e8017019552c63669052a95f0f6c25e54ad86ee457aa55c5fd04b551461b99450a95300e409854a7a8c20eaaa52c0d30ed9528e167831ca9430e647b9538387124e0aa4fc44100e952769488a54a93752343805499897a3912a4bc01d001e02c27d2cf191e2a3e927bac6a502123dd2a4ac365270d51f60c89095020251f2548c1091521524e84a86b728c55246a2b8f6d234152361b9948ca91f0cac9f19154a91b204c40b92d1a8c24b42a45c6d50dd952261ca8f84a18b0e54862464d8afa1932a43c2cd063d52161bb83b8a9070d548265481821a353a843c0cd1a991b6e1ce86da8e9b0e6c88742d585be0b543a682328d7f00e484386be869b0da41a6547f820a043450142d985b208caa3ec69d1e5151861b99460a8f709dc15e434d8e561cc43b18753069a0b4c119477f829e1dfa9e4c76b27914706903814f2382497aa3cc69d0dcd51de10f8f5904b200eca3ac5a703b551ce16790098d524022a38c03503b551be78c8f15226a0d6c7d2546d843e203c40987391f4951ae36a815720de3f2428954698b4e096aa33c65b0ded4d4e2589352a8cb50dc2a08fe8a8c71a7437454618e5a200c0c882e32129517e35686a925ad51762d186b4a8b70b9484a54598d5a1bbaa2bc36b021a0642407c3730e5a200c4074fa5871e3e92a29c033026151469e88f6d2561203e948880f0ded4ad66198c6f19160e9c3b886e90dde1cb42e185a7256a17aaa26c04321bd512e15a9002a87f0204601541d809a032a9f9c00f002e01ca9f7c6ad0b254f7e1b993ef25214f6e12e8259007643ca9c2d3db1c414df61e683c709d14c6606c8ce4a5af191c96b531586c608e2988c00b02654b867f59432a49f0bfc01f82fca09b0a0c927827e95cb005400580b293e7008400980ae906f0e3c0d347ab806242423b6c38f0351020619a8080842f0e7c57242138a9612542a084f08103020410b821305a251343d592e10eda1bec85089f3262212f441b8e13192f325c2548c58906f0e7c13993b08f57020410b926b0edb0204163821702be0e7c82693f30eda0df44f982a327863d6c3d58837065e4e5a3b6d3f3209a51344f982a30eda0cbc71349f3a89a30ca41bc837262a27ca826d44d27bd2b969e180c5009e06b210bd45128960cd404091ab28a651440408399058e084ca1f8c9926320df48268ab115ca0dc4a0587ab0ee21d44401835d042e4e12826c081058e0e6464c8213287e515c1b8837d042650fc0408399058e413489a81e50ede4f0ca05941d1f52339298cd45915622b949be837126315166a2b913506e21cac3b791f728162992a2bcb4d170e0d9c1c383ad28ab44d43b75453a7be5146040839906ea46eaa27c11f222a46faa25c2130582512a98ccf4d28151db61b889d912fa283498c940a88f311e43b68fe2a89b02041ba8393076d405e80b8c96a8974b8470c544990024252a23c6111905511611280a30ff5510e35b931aa883169c2d18300a8532dc4a148a88a5c34b845a682a7188d50fe154943d853e2d32a1dc62f01720a02a1cc4c7286f0f6c7c8415f82be406aa1ac5a90c49074e09481d306014e0e9c187008387070c0e0827ea2b347141c79158a8670beca0481d8a8630134803542fa7ea1c02a16c2c70d5e1aac952542b898e152c1ed84e8a8534aa464b542782be056401354258a963ca2a11c03900760c02a10c29f055a2e127dac54b1f69507e1d19364965b002c06540818102084c59682b91c31507603389d8a8370bac0188015015d020619f8080a3f3153c1be91f8a8330d8c1d65315a5760df42a790c9039a18b498a929aa5eb0e6c97a412d8d6215340965115a812445417d538586fa2bf42a786f5033e1a740499384a26b0e3c78c8f152269502617d85b105fd4eae24e8c5881034eaca0480811c4e0cbc4fe5409a75630ca960c2c7258104b60968f28a75750241be93aa846f02743088236a82f1d4c40486f8a82b019c076541380ce0392a08c28f27ef08649fb540fa6ce08e2a06c1df06395026544940917823c0c9f9540b87120eb2a04d4051865501e10c8232a70b4e14119540586ea457aa01c5e90ddd5006401932ca7ff3ce484a53fd88d6167a9fdc39503654fe62a5848ca7ef0dc48d6902d25394fd638c8814a7e7084c5b85369a6d247da9f8d36704654fbe39a93c8a7db02649dc51c1a3820c7a9f5cd0519ea081c68553e98e560e3478c92faa7cf4e9c6738e0303fa3882596c295053e2cb29f2c72101dd4f8e7a683aaa7c3128c3f0c29b071a1f829d2c71f01dd45f61b281929cbf0aa41568c469ca70bac01893a499ef33dc72f917d1a3533de67b81fd0412394a9efc08118654f760838190a7b707c470153d9809a014413e53d782a6406a741c2a9052a2e82731cd1d1d0607bc7314cf799ee07c4681537f86f6073c9bf53d5872a0eda9e5c0d11abd05862ac8161036941361c782c7063a4f2c35b813d20994f4e29f80a101214f461b9925a9d1b082c10781f51d11341e0f98d068427084c7468c32a79f177437642cb899a1b1c35582ca9d1b0e44746504b871e412c8e253cd882a34d278bc38f1e2d29ce1b98a72a7970b1c18d53b381264eca9e4c80d0df14f1e0d8805503654f161bd8129014e)))) (q (q (ReplayFast.packedGroup 6 0x12842538a6a8593003c164811b28654b661be92d8a13f132c84f54fba6b60672740c71b0ed9348e6918e80a45f0aa491754f986ce502aa7bd423202153d609e8512a1d7133c87554f3a9e628b414b8a28a9e70a8c1478a3aa9e3168c2d382fca9df16941f754ed94d2026c6164c39a9da27542908c38a9db149c28c89d6a6430e248c9528386de4a0a981c37d025200f40cc4e8da6424c0a691ce8d1a4607dc1068d049a473a3468581f31a4553ae1be919505fe0bf40df935aa9d3153c24654e786ce487aa72c09b1421538e557861115f5427e164909ea9bf16b43ff50eb859243aaa55c3870759035e6c480d701b633b2a4ecb9924b628ea9c2d3851be552161548295172d51fe96e83a30a1606c2a14c30105fe0dec0ec52f986f64be29f7c72d24394fae2d583e8a7970c9c1d553a781ae034c6584d8b9b16387c06a8d5ea6334c649d38d6501a233b29d3c0d501b232c29ccc053006a01da98ccd8f1a9a037c65c4d899b124c6470950a9813a026450d4e89806a1fd2733c2c72151395e72b8e891cce07c410493ea9d13395c10881fb27d5399e67c81fd1ca9395e72b8e6703da08149f54e679d1207bc6914e579cce395c0fc8cfaa55b405c9565321a642359406e8ceca64303840718cb0a607384c9818ce49d034c8473f8e810422340a990d3211a3607ec68a532183fa07e47524b2185522c82989c7910abd2c8614a829f16414b7e34e919386ce464a963c2a9052a2ada956cab705162a92949c3870e6f157c39b81a8a45f0a7c55251b9a47606a2436c8791fc621b282ac4a709422e9a80bc293053a2a8a7eac297054626627b2c017001604e27adc6a927dd3aee1c483871639397e1a887068e8f1d1c0da4e25a1aa46e481b84909c0f3e540c64da786e61cb440192910dee024ca554d87a3323d94958402380463aea6aec1c917c133360a981e50641325e81b91390331008e96f8022965b04840d04a9d8a9a4a4a3f1c54d033d031e1bc91c2803f007c06385928ebf01540b34747862e0d7234bc0a7023a06622dec6a5021a3332011c5bd0046397c70c46499aba369c6724647801a2cb22dec02328522a74173c39729090716006800b019106e601a807281ef1f8c34b8542818f16fc01080c6808f364415f4023a58e0afc54e83a129c61c14324864704ea1c1c29b853d008e36447f39429043e020419d802301ee09141ae82cf03721b942d385bc83730bc42d8922e81ef2a7496382bf07423f9c0238d9129c61c1413a833b0046192432387070a6e14f407b81b9059e3f52011c1c5004600640b3832483731d1c040942905ce179c2de40f7953a4b1c15f804706761d1c1d094e30e0a1924323827704ea1c1c29f85370a7a50a410f86e30372361c07b82cf20aa0d741268493092a111c98080d11ad503de37181b9057e087c144808101ee093412594af092a16bc35a40f786ba3d6c07b474780f64e6425e8c9719d916f62c983c711aa13a4a6f42e7837216f4956932081ef020437181b90b7a30cc173825f0c42164c35a801301ee50da173c69d05860c9c0408093015603dca1b82e70ee20eba173c72d0ebe5274a3f82e68b7b12f464b9312837312ec80b9312808f2a7496382bf0742098ca1494e30e0a09d413b86470c922a7438385370a7a498c7f380810df60c7419081c5059e06e4023457183da381a023c047048e15c49d385a70b26004c0ed45719b164f2c6734047a76e011a0dcc04f22421bb437490cb0b4613ac35a40479c4a380c6c58df30b7a011c0f781f10372339c710874708861e9470e84fb0ae1538e3678a9ca58f50a415892c6a9c3114c25e54dd9b2245aaa68c1c91a0151de15d90aea8db153c08e94d0a70f1ac48b6434d8062060a16ac34d05aa06526c6c37f1b192a7654e8c98a56b17f4a3b4ca386ee0e4c158946c953b02046018ebb25be2a72641d1a119152a7654e94dd29b60cec64184bb202e3b341948a6528a230a2641d4db19060ca46194c8388c6536c72f8c8307120d841d68a890ee21cb440194910dea516c34e92b51cd5320ea6d8c32953b5374a6d8e5f0102311c54e8c8307120d841d6832929221dc4651872d1006064494886f70dea516c08080930bfa1a7410983e707ca076c19d8e6aa58f536c72f92c69907311c54e8c8307120d849c354dd9d764b7ca6e527f8a9a0dfc053927ea9bf04d4a3f8dc0a9bb536c72f8c33151252ec4fe54dba95a3aeaa6cc1f11a794bee1c692faa8ff2a44a3f897c9523041454854218ab2414a75dcebb28420e9497154d7873251ba5c2c1c917094f2688991b9206e0fe489c82129d773aeca1f5333839237fa8ead1d5076d3aeea10808129b24ccc1608c47169a07243048ebaa6672dc404081c929ae024c7be9332845b0da411682e105a64f22a6ccb7129b207240408dff23724a8aa6cc081153a2e1404c81c929af35ac81b8dfea9ab07246f842e786c20b9aa69c4ff034d5346054819aa99f0d841b18b3ea5bf3c1c96f54cd829e061aa65c361075953261b386f6a98f11ac62854c58d6e1b92a60c6c72981530e34e86e4a9831b4490d534f8a7e4d3aa5fc49d01dd52f610c83690e9542be1bc90aea593187c9645447801a007409b540d8daa1ba2134c7390e761d2c3ab82c3281a09a2999c6291c96511c3039332a88f511c5c254bb86564c1c8aa54b9855e) (ReplayFast.packedGroup 6 0xf446934d3980f639bc76181ed24623a3a693c5e307a612fc2b8851b0daa31fa2dec6dd0dc2169c2f385e30b4a0f4c2de84bf18a201eca9c86a51a4e2fec3088dcb1681349e37084bf09aa552c03e45718dba1b842f385a70bc616842d283d30b7a12fc2b894db0a32343e36a8c628ae3314403d857119bb372ca9f4c5199be13546288cdd1cfa08147694cdd9a02349c0f68d0f063233740b9818b13d1314626a8413085a34e46808d2703da3e64687457198a21844a568b5c897f16f41e985a50b42178c2d385e70dc21b742b884be9a4312649fc8425298d337e77b8d32897f362c2778e7b0202337c9c6928d2a6a536c25f8bf114ea0db40c8872d0f6634842af4e6d98d21b346314d2189324fe468644bf99be54d4a6d818b0a160c647368ec11a02131c274854b097e343468481ed1a4139b621684211d7e08147364ec19d8234040f68d289d83396c69987af082634ea66fc6d51df2337c504851f1d813be64f48c630a423b06a9a94da9b17317c6c58cdf1409362e62f8d8b29b6147c36a8c9e9b17553c6c545718b7a0f4c2d285a10bc6169c2f386e10dba15c403d94db1b9654d46c5d53f1b1539ee2a0853b09d1362e5bd861118f115c61e985a10bc6169c2f386e10dba01eca9c8e7b0726473c2b88c0b1b160ac48a94d8b95262dec67e81c9013235c22b8c5e700f60e4c8e7855d07a616942d085e30b4e1b8436e84ef024a457c3fa807721220ddcaa680af097a34346fc85711b1539ee2f186e11cf6457a74fd3d51cf701f41bb82ba9b97553c03d45bda95a16f2692c55122e516f62de86dd0dc2169ca814d0d894e12846284b69aa763be22dec6dd0dc2179c2d385e30b4216941e991f516d216f4a6d8e7b1a1916f603e82bb072646cc2de954100f51d167b291d28b7b1d1409a8d25065a27a44bf8a0500d616f2692cec11b963eb46924b698b4a1b74a9a85a50dba178c2d085a70bce3a7ca6d953d097e2da473dc1c91cf52da65b48b5d094201ac69f4e9f8b4a1b7427785a10b4e179c3708e9ea3eb178c36e86e10bce169c2d085a507a62fc403591f509de54d4aa28e9f8066424474f554597e2305425384bd1a7d47d636e86e10bce169c2f185a10b4a0f4c5f88c0b23ea550429489caaa8354fc8b451f58bce178c1e98bf10a4a3052686cb5d0a4a2dea67ec0af24811d160c583190e8a33f469281ed1a191d163a2820503f239623a2ce6903de3a2a1e9c5a10b4e179c37083d32a8a351c03d86e100fa1b842d385a107a655146a387452a823a7a1e9c6e10bc61d1436e85950bce169c2d085a507a6553c8fa5551aa663a4c0f68ec8aa9f0ddc8934f799ef214baaa5c5a50b4e1b847388ec503da081474895411a6547d6304953f29b6552c25586d516b214645ab928d23ea28bc049837323fa064aaa5c60929b6118c28f85252a96553436a8b76aa9b13bc946812523ea02bc03b4fc98a9613a21e9c46300f63f241e9954b8c1201ac6998d011a52352caa3c02f09aa0b84aa643d380f618241e9899e9f9301ec30491531f92118c4f083d380ce0f4a7e4c2b100f63f242168ef79ce2081476247458b4a178c2d385e70b2a1b8436e8ef72a8d0f4e6998d011a52352c01784d507a60cb43a24fc99a663404694841303da34ec7e48d129def18243039169097e536c2558df91dbe3bdcaa5802f09aa55363a281e2aa9737e477b82e11d9955260199090aa8f1b842d385e70b42551c74f86e10b4e16842f395452462351a74fced11cf607b474f5547aa8a01ec6a355459cf6081476855438daa1ebaaa0c051217a16942d085e30b4e179c37086dd0f560ac4248953f097948c618c923121214c4600b9310aa7f151c8b582bb2a6a54e42b2839322be14fc8e78495015e1afc920818ca2a70ddc8a94cdf99be05e42168ec499bf34cc694841302e634ec2858cdeaa7b152c2748541097a4fe2a9dc4d51dc5540e1ba9503076d54e6a8191c8aa6b1514a9a55378a8e14542b0553589d214f42b255339ce6104c73855318a8a3ca2a97c343280554b6006800b00e2381a82cd27920b2069aa95d15520b249a2a94c2a52831549e1b383890abe1ec43d987bb1e2a200c3bc91a70dea0eac35b869d064e1baa8b6c2c7066645b2a92c39f0ab642840d881472671548e1b382a50c12462ca0c552187421c12a8fc5c5080954761b5819083570e3c0d5551b8ef20eba3bfc3370efd4ec619a93b0a75712849d551eb8a9a47aaa8cc37927a94dee08a937aa58b089c96255178a8a4a12933c38f24cd47b61b391ecaa2b146457c5513aa26307429389ceaa2714ac29289d49d0b0d9474255118daa14329fac3710de94f8e1b78192a1d7055c8354905a7ea3bfa480d0eb120a146448052e986ce4ba29c6c341271943ae28f852512993a169f181929a3f044c8754d079a0e3a140fa8d1e9a0f082c6834ce383e6338aa87c5af07e154367b68fe2aa170e1c934405b80b64062789d17125220d6c78953a7a7a228e26c7c7b30abd362602e840a815f005400580ae99731cac3968f190f6606a406d855e8c9344d440040dd8c924e9c65c80dd1a99038e01e83ec81af362406b8cb901c6363aa84c20903de3a52a83c3651fbd54162a0853b09d94c4e9898814a4cb49942af550386ae0d4417e5501803a003c05954ff87123f4a805d4232015400e1ba9002a9fb)) (q (ReplayFast.packedGroup 6 0x3f4a2ddc4ab017e1cda2cfc3871fbd16561b88609249915c61bb880e805f00bc2e185ea8a131dc4204c72d10060fee1dd909487ab0e5c38343d38aaa0e540d842e586f63cec32740f78a12455a03cc40f00561b742e185eb01ee004c005801100f2010401b82e52a8607a41e9929f0cea19bc11390fb0bf654147e642e5839603dc03c80370dc2010c17243d387a610842198eec87a7350420c8d3a85cb396c0fc93ae80f303dc00585c3081e0b947d380791dda109476c42e581ee00ac2e1840f0bd6072c33d82e5006a0f4caa1953303fe0f521e9c0f705ca103c01a800b03960f4c1fd953287ab3acc2098eaa87a7170c7d342e58b86103c07b800b07aa15c47d3859481ef00ac2e1840f0bd603dc17283d30cf61b740e584090dc215c42ca9543085a341c7554595885a3b622b8c02b0b8617ac33d81cb1a7634747cc8ce287a70f4c69984251a810f4e219842d1dbd0b96207802b0b861b740e580f708120b9421983d300560fbc1f6854b039615c423d850504163aca282c50522ad15c61058eb687a7170c0e590fd1dda3ecc0fc8e9685cb00ac1f783ed0a96170c0e58d3b1f66344c2b890fd248e0f4c17293ae8ae33ecc68981cb03e63472204c40f0bd6195c1ea83c707de0fb42688463083210846a58d41220248a487e866f196e351c68e8d49045e166c2f686130fa21fac0ff8d01037e51d40ec82d106f61a9c12e868925ed0f5620984211a6503de07b83d507e7104c719407987e6106403c43fb83da15c21eac5c3081e102471e40f7881e03dc1fd83d48a5b117424943d580560fb41f785c30bd6072c866909100f63a4c1ea911f03da14b21eac1cb0a96170c30f81ed03e614b4759947521fa0f521fdc0f7081e0fec0e5452d9b4639ca1fdd0cd21223a4c0f681f31ce60b9475940f781ee10648808e4481ef103c01583ed07de170c2f586e10dba10641fd9091219601ec3fa80191c8a436c913866f08f60a0407b812703b601f412d8b211c3103de2a5907b0a7a03dc87d835b06b20c6a1fdc04f21950f562498541230d0f4e01585c30926455c7d7845d0d8e16fa172c24721a9072e3708e2680f33b7c2098eec805700bc2d285a70bce1b840158cdf085a3052015c1cb00f216942d385e70b2a1b8436e82e50c120f4c7738e711b1607fc0f68eab1d2241843d587c3063236a46bd8ee51bda1b54022802b088606dc76c874109fa16ec3c283fa87a701e417286090c0e072c01786dd0daa104c2ca84431a72551c77942e5805e16942d08ee308263bc436a8442839714b40174083a76e37cc70181ef19cd00be03c86dd0dc2179c2d385e30b4216941e9802f1836160c2c086cf01060e6c5f481cb05560ca47538ed31da239ac3c086070c120b946308c5316be373473d854b092a13a401c823f04960afc29e80f926721d1a0e5c6dd0dc2179c2d385a10b4a0f4c03c802f18360e2435b8be906ce469c40b87792335020e36780790dba1b842f385a70b4216941e9802f18361adc04183d517e5020e2f386cf0dba1b842d385a10b4a0f4c03c8c1b06ce1adc1ea8905121a242c57a82ab06520e1c1d78ec51da63b44735876f0ee2181c0e582db1e32167c3a581a703521df4041814321450f5615583d6805f306c16885950d6e1e84017832f0d9e0b1c4f5937905fa0e244cf837d0dfe18244b98813100648f2017cec51da239ac3038609005e0f523d0c2ab271a1e825b4c3670eb1241636a86cf18c91e8636786b7058e4de41eb8b5f18c218245b443d787123c24a7c407987a6178c2d385e70dc21b7435b83d70602040403c890518420cbc4f491f10d9e29d43d08c68920b16944828e32982b1b547604905882610b436e86e10bce169c1eb83010daa0b1c17e8c510b4a169caa895491a7501e629686dd0dc216942f385e307a6308403c8c5f0f034e7c769452d8dc2179c2d28d2680f316941eb90e50dba1b842d3938d0bce178c762836700f214b46874079882610b47648d2900a601e2296c52d0d9e31a42918a0e8a5b13d435b8389234e0b1c40b937905fa1de462883a91d920a742098b5c87af1b742f185a507a60f5c5f1852d0f0213bc08086b7065e272c09086cf14ae30643d0c905234d1e0636e85a50a5a39ec2f185e707ae2fc437085a11d8a1094209842d1da23b347648cdd1a5242d45fd854b092914b62f183d71816178c2f383d717e21b5428d8c1087af1b7437085e70b4e178c2d085a507a63054610832907ae317c3528ed287af0ca47698e7b09a20ca46c58c671a4239ac0e583d70f021e8462386b71cda14b46bcd313234d311e2778101188e14844f4812114ea47f477f4c6786523b42623d53518cd305636e85e30b4a0f4c60a8d79188d362e76282e11ce1311e36a8c430a3e54d46234d798dc2179c2d283291a4f170c6938ec49a7316942d38e712a6610b42218d00982b178c1e98c15187a1b5428d8c42982b1b7437085e30b4a0f4c2f38c150b860ca4693c413085a34a42048ec8982b305461e83291d8933762388d291d9a3b2485a8d78982b1a94761851b06521b546214b85970a3052628c35106a6142c3d7831a8b7b151427445719d26104c74844bf8abe3f4493e43d38ae21b7437085e70b4e178c2d085a507a612fc628807b0b7a149466e94da8b7b12fc2b886dd0dc2179c2d385e30b4a0f4c62885bd1a72) (q (ReplayFast.packedGroup 6 0xe7493648af86ce463a451c36d1e964682446cf4d03212226163833105fd218e163833107220c6a42ac395237521262f48686879b33cc0f78e0a85f712ac2af40c785f623a406381db9b9624ea063c0c7079a0e5c8e78343076e0ddc2c0801305a2076c1858dff039221221e6cdcd018e0db41e6830b10c6157c3d9880323421bd442f869d1b1654bc42a92b110cd218e1e483c7093211342f484ab10cd211e1858868879b0f241e383cd23d6211c4ac851921d6258a423c0c70686160400982d11b9a076c2c883cd078e47ac35a952f06da211c43186a51112254c6f981c90e8e228c783891890c7031c1e683c723d60db437a880b0f22218c945887c9113160400982d103b60db40b48d2707920f1c17086a30d4a37d44a988810e8e3de40a78dce908f0e3c42388630f621ecc78c8f151006069c93e91a109fe2532423c38f0792211c78c8f15034e49f4426c13d0d6e144a423c801234224ba063cd2711fa3b2c063830b0b1e16041e583c7108e12646a5885b124653a2423ce450616031c6e584bb10b6432478388d90b2a2232063c30b05f6372c1e483c70bd2114c2268d7b00c6126447483432a5e213434e86ed27aa1adc2af87b10f663c5440186f5068a1bfc42380c6909b0de41ba884c908f0d0ca2588af1179031e42380c7111122be05f88ae917b212c06388bc915f0e2c8e6912290e30dd4432c33f23850bee17d83671b960f2c1e383cd129e23541858ec1109a47ac43187b310061bdc2fe886511b21d1c30488c9111a153c056849490cb253c69388c51b962354432836707920f1c2f4844d09320aa496a95270b3e22bc46e926b10e1253e432832912030aa41d7486585f6372c1e383cd0ee2200c6e9886511aa47ac8d0894e90cb374c3bb87910ee2200c76083cd272a1a7482188639202157a17dcec10616372c1e38ec510ca218c17d877110064e5434e8519255e217a480c90107920f1c24c8dd712bd3b161a083cd24e23b4c764869d002647c42c081d9023e363476c8ec50f753b661e3855f1a02128448c4ed385a23b2e6e58d7a9d934e544068ec58ef20bee1a082fb09af0aa4a7c42fb86ce0e9418582fb10d24d8415494ab108d0bee16385890b02006c009837d023e50cc17d90e11e7a3b0c26b88bc9d870e749d84ec1879243aa75fc4a10abd3a4e35b91a69d2345ac4744e8f85623dea456c9291fc622b2491cf070c4922a635a86ee913322644918611115122663038609113139f62a8850e9ce70e548874e7187263fe26f7c5891bdd39be1e38e6f0826107c7704e6f87920f1c76c842b1ddd0fce1f98e3c9cdb155472dc5490ac938ee1cf92029c6314dc0ce4e2f86ee4672701c421086e10b476b4def8b0217aa5e9c55717a537b61c883b506ea46844264dd78bd211326e9c30b10b5372e2b48dcb1b9b349c47e4dcb895e244c257858f0b0212d43118e4b0c0e250a185c30b1a4f0f2471e8d27081e006c009841700ee33ca6dacdb5061536fe1e483c71b7e38a420d8e2c9b7f10442138e369b6b0f241e38e33082238f2217c42f27993596a86921c91eb368c9e84781837606f43a545bb871616ea2dec2b321d9136e1ba878089af4b5447a446b85323eda185c4db127623f423585bd1a4e0c2c0c78013004202c426b89191b6a026c25a8d649b6b51444a94da9873e06c22dec4db0b7a24ea5e9c3c9079a48d226dc30b0abe36a45e98d27078e1ecc396880309b649e49489095247a0404049869d0bfa084c4974da99a4e36a43d9872d10064a44238923c9b530c2c2af4bd38616157c69383c70f66136c5e989189b47026c89f4d8b8a964df26b0c10124f111ae257846a861723f424c83c9078e11342f4830a9a8f0e241d5446d865e0eaa235c5471a8d0c2e24c846d08d6351c2a38d7b29220c2c4a7446b831e163c2c080130042188c058891308d635826bdc08111a935861e38d6108de38ba6b0c3c71ac111b624c83c70792113423685e91a960c2c4afcd7b0956257a6bdc5190956254a236c49907920f342368d7b1a8e14dc2868499078e0f2422684ab1b1535ee24c83c7079235ec2264d8b8bd21b344b3446d89320f1c1e4844d08da24bc1858d7b8bd2352e489849f12852f4e3968803259e49e2236c46d10f30dcc204446d90261ce423686b724fa21f42ac8163243111b624c83c9079a143428985370ab204f46a38837094221e2235c46d08d62f4a26dc72d100649e426d90948b7b0f1c1e685450b7a13ac6a4c69d02024dc22dec3c7079a16f26a3c3cb078e483424785fd1a73024c5e9cbd32479135e26a84d726e1349e1e38e3286170f2c1e383cd0a9613a49fc848f0d3a17f404993de83c7136c0f1430586160c12690c3792361344e1b88f3e9a1f0ac42b84d079a0e374c27f8e3a9a0f13f427d8dd69a0334046da84d51b7d340626c84d71c6133761018cdc99c715142b14cdf840607fc7104cdd996e081c7514cb79d9607fc75a4049882201249fe464d8bea19343114c678d621bba628c43d1009311e19a8fbc982b196c187490b809e438a482c5e925f91fc69f981368f87317431a8c5a8f6f170488b47ab8d8217b43db87f08f431f44345924a8f0b277c308899e827344142579108826704cc8e481388f030cfca254747893e181c926474186f20662344d301041207f46f7464f86ee0adc1dc45bf8c6a) (ReplayFast.packedGroup 6 0x4c90d48cf80263e5a45dc013205d22de00990048b27004c2c940278026009a36dc5570db522b619a8fba913b00dc1f54899a17a0c7a44ac80b0e3249e232fc80110163c543c887010cbe157a440ca7717e65244630487d992a2efc31a8c928f871f0c5d4486d870e0d940c9872d19724c3a434c32b1b99219e96a8f1b25f5216e15784ab1fbd214e02190d521da437a426c5c3108f00ac2f5416b9ba2339c0b58db2903b30e440e4843802616b47fe4827801e414240ecc3b188214744ec43c796fa149c4d6430b86520a741d740c7866643c2009c0c70025076e151941882770e6446e401383b60c2c69380130276214c40e886906ce0f1c2f488670956210a09dc8271d8204ea421c013107b0e241e4c2a91fbd0f1e1e483c7089a1264a934827904e1ac409d48278d3a004c693881d108e210c41393952642202c1578791107a157c24c8904908f004c1b39395101620343c887790026157c24c881d1a4e211c48789051a19211e1c483ab0656233a236c7bb0ef211b2334c3610cd120c678c8f151dfa21348d3466d85120a0a334c32b0755163e19a91348b03154c381413b925e149c418402586ca351a009c8e91b9624ec40e80130276372c686893a80270094009813b0b1e1604311866d1c95004e0098f07108d009601280131e0e19a4009914910b519a609d88ba804b009409d8942804b009445b813b1b9619a446a4025804a004a42dcdcb127612ac42383cb1269009615880248cdb259c30389288c570ab4a0a401b8722006a24dc3311f750f2e1c685be84530e54327413b802603261bb82b722c5009633680138026374a010c36f27b9006e19890f68027372c49d849b0932006c7c58012803708a41bc849b003619e48b1401b8a9e0f2c1e384950126031c24d8dcb127612642af88310f6a1c84905889c8027163c2c0862b0452372c49d80c90036031c24d84990cd2004c01080b3004a21b42af87b11e3222b41c784b70bd204ec4ac402586f200940098855026e1d02114c2290726216c063801b0a9e0de40128013033a46ec09b422990b6372c063801b0a9e0de42c78025002600841148831033a04dc960893b0a4e220242dcdcb0976126a00fc38f24d1006e00d80c7002601cc24d854d06f2372c1e483c7003e162425e84530dc64df21e6c3cd1bfd007e1bc854d0f06163c00d8021236208a400f8379072a5464809830706b916462f486ec8b13475403e401f8b12163c2c88581003e21f46ca4705872e1c1224dc85b0b1e16041e5849b078e27cc31294e890b7241447e8dcb1276006c00984a700ee0f241e3885a8c4f0de48d1449b9b9624ec313849b0c4e0f2400d8013078e226447c8eeb1dba01dc44a84171a7d23e62c785810c55225647c8895002600840598d7e9133242431386690bfa19f46c18898921317f433489090d06189c6f749098c4e16242c085eb002616040ec8df90036189c03b89469133225447c860b1211189e2c78581120a189c4898898928f0ad47e18d4103de3a5a489cdcb12be24ea21ac41b086a34aa45bc635116d21f64a7887c91c308040f582031a15213e72a8e5d03ea33e2334c1db0cd2213a448c3371ec5126e489849b11f919a6334895e90bf4bc4a85485b9dbe3bb420b8d40909f391471f8673109e3a4471f8499019218bca7f8946909f38fc3378e6f1c7e19bc24c80c90c5e006c009884f2456243a427cfd30abe0d143d887b31e2a200c37e86f510971adca61466d86ee458a334c85b1c7e0f2c1e3884b0cd2153c42794e9091e19b475b8ef5040609546fc484f909638fc42d84b11c7e16242c780c90caa348471f80c90c5e213c693890e909f3f4c1c48d2711c1212e18588911c7e0324423885b0c5e0f2c1e38fd30abe0d141c4838d0f66213c4258803056a1bdc2fe93f910be0ce46f648919c7e12c41858d2710a5105669984151a75216e1e583c70932216ca748dd290b7216c71f861f0bfa03244a388911026200c37b83711139224631791c510f9216e71f85fd0c3e36d442d866d215e390444886f69c8338fc6da885b0cda42bc06488011e2a251c3178701071223a2448c36706e222426a2c3872a51105620a8d449133226472048bb8616219a440c8bb1101254e1c283ac845f0dbc11781929177254c2dd88ba9d8b1c5c0d44e3f8b1e162471f864a9ce30ac473849f38b1e16041e389f30c4a1242760c54d26f90ece1bc83b29c7f372c40e893a9beb0e1c1b28f469baf0abc076481da68620726e6d50b1e36487a6dfc13f1bb1360e6df83c9078e38ac71a84151c7d20766e6881d018e0324012801b11d20e5c7f38167072e1b3c19c831f06a6360a6e6c0c91a1b12ac4a1481d903a34326c5c3650b3d207640e82af17a70d9c2cf481d818e2f4c40e4d838b1e16243678fc50672458c80083209af70e5c8e74d0d8192250a49ac30b109522162558d0c8847108c69640c9818e0322334c3cb078e19bc33494e881934d0c43e93430042006c0649093004a059c49a8d83017e46ac45b481d903a14844424935926a04fc41848c9874223226a5d3ef0f6533761d18fe6996f337465b49639f0245524afc4a1122525660d4894f817e22da4a6c39b029e43da491c6b1255d24660e4829d1cb92376160946e91b312ec72048d58976390a464c645050522261ba8888918b0e8c90148bd858e))))) (q (q (q (ReplayFast.packedGroup 6 0xfca3a4287843e0a1a7afc3571ebd38e627d8e388fef1ddc3c8876f1e2a0e247d98edc8a6314c43d187f697d712ac8ff49c393862fac4b9810d13c52fae082810914dd270e52789c3020e2faa85cc68b2171004600891fc92bf00444af4def802237ba703c0111c0d137e00884de802700440094dd38022374a494c01112513b8e0088ee29aff00446bf4d478022351a69fc0111a7d342e0088d0a99f3004467c4c3b802230ea61cc011187127ce00889f292cf00444b34869802221a24acc01112b1253e008894e928f00444a349438022250a497c011125d1b1600886c49227004448946178022185a484c01112112416008890491fb004447e48f9802223e2474c01111d1237600888dc91ab004446a48cf8022233a487c011121d164e0088592804f0044013522d8bfa4daa915c12719eb21542a0943683d749540fa82011b2d004600881ea83e707cc0ff8cf4a45313ec75950cd86c2418274ec1c927e116fe194928284c309840cc458b9c8e07c4705458383da3a722b1c55124e907061c685be837f151425a856280931284830401989561652008c58b037e37fc0e08e0b002200641e6858303e239147238677219a432c7258e3d009238ca913cf1926d9486e1bd8e66927f155480092f28b17162c49f5219813235aa908c60707123b722c5c58b004612ac2c18e44a41b1554939518d9e323c5441b918d24f903466ca80d11ad5482e86a803f09dd47f62a688cf1e5147d60e78d0c9c6338c40d851d7859a475a8f8c44b248145962d991648fd31f3c3f4443d806e014c21e8076a3ab1b24167831ea3a700aca2c44798c2211e2244c557098e122454e40798dd201e437751cb896615a28e1c4c72429468e1598f58a33b0dc415292eaa3370e24a4d449184b651342485195870e19a245dc149117532de65b8df8a31f47c48848d00a31719047e24fc78d3a20049ca495f9f8a0cec367863d0c8230ec374466186ce1ce478c88030ede1ec4a6483ad0cc2157a35fc3650ede1dc478c872d1dfa05bc0c84197832e1afa434c33512bd21562a58fc6891f153c247442f86c221a20f1c37510a900b601681e2884f109c217518380a20baa7cac33b1f29242e019890a82b715640ad4f4b87423d2a699c00f1a65126e1c8849a917b0cd445e493586b224d28a9c5a728e1453e30c92d2845b08c411642d586de0b5289fc37328f9251e864894692130e64484495f8732257a69fc37d1a7d445e1b8929ca21f156ca3f50fd86824e1a876c33b29151a6e167869aa1cb04846c650e3870e076a86fc76f0cd142ee1cb8fe6a16b132c27550a3843e4b22847d38d21aa248a7fed2e90ee13c761d0835c9a0b3ff490f41eb837e37fc0e08e0b03d63862427c84f03d608046824d8b86ca0e1c6c583ad01aa3c72846c0bf1b2941861c48fdea0bf0dac92d5051a66240fa81ec399064916fe25585be8e2f4db405f8716a05f0ceca354fd18d3a3f42809d1cb0ac140161c39522a003154c8f14ffd8ede3c6478a8ff49eeb1f5c31d43499e720d247ba4ff9a7fe0eaa7fac76d287647127e8c1012a613f1e25892e49f671c0432d855e9cff213c68a81ef1cfd3d061f684ea9c13202440687530ef24c541a583a89bf7151c7a046898d124c0470481ef1bf5162e2b485838b16160c0e081bf1bfe382c0f881eb03de391c70c90db19e50b8616f82e09f634afc41b4fad90061cb41b6946128b639aa7cbc3891e73468479c866885c30b849b84f9582ae41ba7bdc55729613de6257856881a303446794f6582e633427adc35106353d2e322870a9e8b171483f4f3f89562dca79dc4ab13fd3cae4ff849f13d93c2668787b29df312ac58441c38506070c4a140b1802a002c0584ef7a476069a77ac9231f624e32779c2c706660bfa778c387052e4d549b64eef873e407a776c38706ca204c40a88170e5a1cf43bc81930eda034c1d64eeb8942167a773c6111db9004e1cf80129dcb0a347fa4ee386f215248958ee3033924a60d993c71251056e267815b0a2134ce00e80171a653b8e1e98def251d3b7e04c940f23ed3b761b3918b07593b661b2809926524f8a421c21f04fa3d6442182569da70d040c34ecb8aa60f52446c365111a0092764c72d100651f2760c4ed245a13a274bc5550ef53a4615194f89cdf3c6477e4e5d8aae1c0a72ac3891c830d84a4740138aaa407c00981b09c7f1cb440192791e8a1bd2129c5492309090e121825306b9381e038806f004d37be0438039002537b60d98351033d374e2c28335058e161c2be89089b9b4354a6f84909b970a8c98391f68e4b1b3c81e471f80b2101a26fc5f50b96164a162cfef09be1ad2072c0e50e3e064a079c0f3058a1c940a24db58bd21b926c1c6cf1f8d1ee693c87b92521123e1ef80a9091d1f162a8908e85ef1f148a042518076094417b81dc8027004c7954d7f802654926a3c0132a5934fe00994fa9a67004ca754d2780264be2686c0132329342e0098e0699f3004c9ad4c3b80263d6a61cc013284d27ce009908c92cf004ca60495f802650b24acc01325ad253e009945e928f004c8a7494380264ce249dc013217524d6009933e925f004c92b492980264a02362c0130d89244e0099276921f004c8c146178026185a484c01325492416009929491fb004c94f48f98026417a474c013242123760098f9491ab) (ReplayFast.packedGroup 6 0x243443a892f120d1f9e1e283c309de1da47e34479877e249c43b90a1202200f4719412b825624cc290851908f21f9c96082c511c51f9e49987e70a3e21447cd928d076247bc1af80930e8e4c1c44788a7112612842f4952690a324cc28c892c8fcf148441744799266147c28c8521077e11e416288510fce20cc41283db1c6515de2588f4888f324cc2bb852108f2206c94682c510e515de1e283c3229615da428cf7d1ec223b409088228fcf028c054854f13e61f9c47f83e321360d0c0888e0703151f9e94683b10242237c1a893c1286d1f5608086a509b915de1c7885088f3220c28c887e87c723bc28c88ec858b0d9c1c4885b078a15cc2b6857707861da43b2876f0f62200440994f925aa3afc37b8701054618ec3ea830e825704ac1e283c3058a0ec4389835f0d3a464437a42c5825624b41f18151240648141a88383073e4cfc23c80590196021c0cf8539208a1adc37f881310060b1223cc3c50786144c35b914b0dfd0f8e292816907c6047c68f90c9237e024c3f3833d030e063409e81550062009c0508479071e4bda23cc3bf221e21ac25084788fcf3cdc29b85391a3e23343f38874919b1bec1e283c3071e1d9440987390dfe1adc288813d25d51f9e8df80932192047c98a83410142381c0c643e390322004162d1a1119904ae417852b0a4e24b409587e7236e239a095c12b071248248db8872825704ac99c887a82570f141e191e725764d6c04588c30cd2237a045c5592576131c2a6812b1e520674275819b0d5a0d441f182c50362022c474412b8ab2131c08c812b1bda484c474802707fe4a726f6c559098e15340d78ded210223a29adc86f0cd221ca9abc69d11114d563ed86c0a69737bc0d8478d893e1e3299fc151023e3b4a99cc55911354cc632086daa6030efc1e1930129914ca61a18590a60f0efc1e19306a62b0efc1e1886b260e21da23bc3bf0786223c23b88e2a61f04841d8946d261d4c4e19d931aa61f47bc1a980a326f627cc0138351011302240d65069873e250c0d648fb867604ea23bc61108ed23d6467906891370de41ca89288a63498c1e09057081a38f2287c93908e714c428784730a3623ea40cc3c507861da2287c50f125a45444a2450f8a1e20648db88588a6314c449948199032143c1a188f508e6226c1c783c507861d943b388131016524c37f489b878a0f0c43a80790d3a226a47ac5550ad2450494284990a8e23d448b48198a6211cc987881911fd4c3e8a0855510f614c41e283c30eca1ce41c7882f24d224ca287c50f11cd14c62a88e5b253e14c442c88f5877e0f0c47a45318aa214c42b245978b2e49e2960c917251a20aa887c877251620aa7e8d0a12236443a6d1c48923dd2446401872d24f23f4484a489b8ed25122430c55120a5217646e802707ce13aa298c5471221143e29891cb0a1d214697b884589fe49f2287c50f122119662a392848a63250428789110a8e11cc1df83c10ad2451471e8e33080a12042e585c50cb1143e239853104a6143a40cc8190a52148c4a548199066146c41a453191f64c4c42c450f8a1e1344239853110a2251442e93291032211242ec82f0fcf0d9c1e183c50ece202c37a83890eca1ce43bb85790ada49a433492c10fce1a9a428c50f262a3e6c1e283c30ece202c7f1889a903314c4287882f257621ec466832b261d14c62aa91410a1d004e1bf8f9d0142067405380128a1f14c442e88510a3614a42aa84731cda159429c9313103221849028151208a143c368830290a311cc736856910a212646d1485d8a6211cc47f93131cda2172298c945125a4c5499885490aba4514499851b0a3a14c2998c54908e621d428d914511054ca69898874a62b0f141e187690e5640fc42c5313893a368a987c3c50786479ca73478d877e0f0c3c6502386ca0cac8119154a3130abca4a478d86ce181c8c444738f1a15a4257849908e624446d18e6d10b14bd6396934aa4970b1c97a5189a3124ac23c6c78d10f534e61ed924b0d3a4c7c73d85fd1a723fa2983cfe30c224c06404878f08ed4bf634e86f725f317f498f52a58e5a4f42239c4730ad11e4e2a3920c88e712d425784990f1a0efc1e188e71222250443d86071dc611cc42c879301361cd49484da3877e0f0c6d1903e8f1b0efc1e283c30ad2126425784b525f225141c78911254a1da429a83670ede1e3439f83ad294a11d297cc569095e24442b484b509320efc1e189410c0e11cc3c9873527a2094c42c52f7878a0f0c29a873f034d4bae41b81a7070e23ca974c2af25cb181c76e4531870e0f141e187650a62204c39c94d3234d14c61e283c30eca14c496052d7852e5252969c4ff07ad4b3e48884a312814a961df83c507861da43c6847308ea181c04988f1225e4a92964c5471f3d4b062bc857310261b0493e52af88be2372952c3c5078614d439a891127a2216294fc4990ad14a762ac9172a52b0dd47ff5281978602fc58452778d3a4fd2939c9430369096610f8353059a09648d1803b004d49b675f92579f02417a92ac3c3078a1d928f5c37324993d261ed854b024247ac67a8f490996132446a80a31c0e177c22b524b8a964dc484a810110164ecc7a452478bd212c422b523b8aaa30e40d8523589024faa918d357032547f614b8fde9f670d8c8304bef81022fba3f1c027026204dc05087e2807f)) (q (ReplayFast.packedGroup 6 0xf0c1e28767101648f400083c507861d9c40591a90f1e1d0c39382c502760d0c00083c507861d9c40586c70e6a196c3cb952f00f20fec47f465b8bfa04ec2878001078a0f0c3b287b30abe12643b3880b0d8e1cd4409865b0e0247141a28193212a024c1dd8a470ca621fa3cbc00107860f143b3880b0d8e1cd44a883fb86e60fea3c7c2c502760d0c2878001078a0f0c3b287b30abe1b1c39a881308de064c1a2878da38e1bfa3a1c727058a04ec28783c507861d943d9855f122e149447b952f259d1c9e162813b0686143c00083c507861d943d9855f09321d9c40586c70e6a1c9c0c881930202024c84a86f727361a742fe95050e863efca6688768e8700041e183c50e4e0b1409d83430d8e1cd40c881010eca1ce47d8472786e6000209dc82f0a1e000429585270d8e1cd48aa8521058a1c9c1c787430f1a21fc09d88d102c61b5400d478d8002143c3638735068a064c049819102020b141e283c30eca1ecc2af84990ece202ca3287072736231a3a1c8ff1206470c43a47278a1e00041e283c30a561d943d9855f0ece202c40987010e4e1d0c3c789068e871c9c3a183c50786143c000876510261c0429386c70e6a45543d985210abe1d9c405878d0f1f196c91e478d92ba235c49089510f0f1ac4a154727878a0f0c000876510261bfc35b876710161c9a3a1c3c5078600043b288130dfe1adc3b3880b0e861c9e8d487268e87143c1e283c30eca1ecc94389408e4f143c000852b0d8e1cd48aa82c50dd21b9419f85e911850b1647382c50a1d17962f286868e0f1ac444446c7878a0f0c29a46bd9f1a103402c87fc8d371b9c2f1869b0b251a4e61d86e70bc651cc2c945978682248c9c686b10b661ba4a0186c51dea18f48a790d48af31b4436385928ae700041e283c30b2d15b61ca8337240e053c893807d03060d4c15a804d1132497a244c69d1de511e60a88f7a88ef0e1496b4475872a15649a58e72811351b4051800313e60222239c15300050fc62ac88e903690f867fe8668800311cc00089388783510c8d343bf8bd21bb44b38fe48003000442c413b8276149c1df413b906614844a5412baa52022e09d876e8007028c0548026800304ac000808b00060f04293852112ae42ec4a543c1908220cc85d83bf8a3220d2001c08b0af215cc1df8841104620cc28c88350d9a337440d8e510d7a1c9c00143bf8a4e14844ab88ed12961b341df926310fd0efe1e283c3070e1da497b876f036f05cca73408ba36e0efc1e283c3036e0f0442088230ab60e8c0458929106a0dfc28f881f104a0f8441d860923d90f0695d83bf0a5614841e0855b074624a41bf808b11de240c46988a506560f8c4ae83e1925e0f8471943e38c124672045c55b01161b342638fd10a190f06486808b12c106de95d83c5078606dc443884111e6236c1c3876921bd06de95d81b7078a0f0c1f1876924aa1dbc39c83c1104620d477e84ff0d9e39421f1c81b0a42220a1e0c52111de465446941b79ef604f4473887b070e4bda003c367070e157c1d680db03510006000812b000e4aec4964007800e118c1df83c10d3a0f8c4ab8e3320f206da1f1c3bf07863e6c94691ef01260f8c404878f08e90f8e9ca91ad111d0f060038463078a0f0c1e08f9b251a04848f784ef01260fe41f1878708ed0f8e98086111c9e222a1e0c463077e0f044ab88d11c6638f48848e4f023a43d46c140018256001c231852500020f8c1f8847911e6243446d952f06da1d1c4b243f189a212221f1c12b09a200041f183f108f223cc1a1924888f335ec47343f18d3a0efc1e283c3020213743b4879680031464292812b000e118c1df878d08f20004080811f07e2234c46188d70d9a17a471990790dc90fc61df83c50d4a46847fb84dc800304ac003878d06ce14940008819100106de2b685af036e0fc4349803d0332066c1a885370e0d15b61df8e32836f16bc1f893030d6900062688463000215cc2b683c11fc61bd48d0869d09b234046db91091b5e06dc3a187c70bb636ec21d8fcc88f30d9c268800708c611e437a91a10d3a236c244c11f0682463a23cc007077e0f1440388090f361e3c23c88ab06fe12248df81990faa236a244c3bf0786024c23ac4a108e911e6982800788f21224003892712ae3c1c86488ab0fce236a003c47909120f141e18007122e3c1c45087f91296147c47f919106ce0efca6486f51a2617f434e8951096217a4719867d0dca0f7431e86c48ff30d9c1e283c3118a21fc3b287690ee2200436694e70dea0c9ca31400788f2122428c8007123a3c1c86488a511a61f9e8d0880d028b1de4185400788f2122428c85790ae623143668e510d7a1fe48398169078a0f0c0018877219221bc8c891a08007001c0018387028a4bda244c3e30912155c1df83c5078642ec47688e30a9e432445f87690d9a1a943cb84dd0202397c0ce448987c6249c47989570a9e51b47be85252136028c48681111c0e0d0c8f4802687c70f8c6bd89610a32255a23ccf9b251a47bc23c88f311c6223c24488ef0a3e006446f857711e111e61d8835f02420f141e18479070e4bdc3b4813d0ede4f2c0c34479a3de024c1d883511f3611e490188871b464c5223cc1210fce0f141e18479095643042af447987620d448f78f9b08f251b405183db07ca214444189610ab627cc0d848518a3e) (q (ReplayFast.packedGroup 6 0x4aa45b7426784ce090a347c4991a71099e4fd82670d1e1f6c4128f071076214625584a118fd20ee41d8bd11956304c640829b06da21f48b3483b90762f3c5c88bb510870db43a3483b8796324a412c825093212ac25084a718222a6463f8c63292234e464f4825904a2a6c60989630abd20962af87b30e5a20941e58850904b30448aa8a988fb70324347c2670d1e0de464b8dff16de1efe0e48c008d1f099c64a87bf093212842538a8706e61f6c8fb9369263a026439587310d3a166c2fe86030a4e1d4c16d8bb5175a4c7c5e342db80023c54147838d04321d8c38086ff046606f4347863905b64b6a3dfc55f0f661cb454391f722aa2cf2133c39504ce12ac3df878319251efe13384ab1926099c25384a109320cfca8c87bf148a2cac5d69369103f17a434e86ee8f7f1efc64a838d0fb647dc9b4872b0d3a3c543c647db96ca2d642938d3916ed1efe53885e90a4e319c5474267867e546419f8375150e157c3d982c722e1039e077826701cd1e0e15b8f0e8487324412187830f7e2c1440f838706ce216c8d58c928f7f090c3c18263160a207c1c3836710b61f6c6558a0912b61efc5c08f3d104a3044419c2890a1d1f6e3ed89fa8f7f00041c382a31d223b748c9876f0b36180c78a91a7238a1a2c2dc87be8fb7090c3c18b05103e1f6c1598c95104b08ac1c3836710b6208c24c84a10a4e209405c80db01ae3fb4a7c876f1e323c548c18ff4904b0e1c3b6915b0e723c6439e88030ede20549ca94c90cd24714345859b0fd30c3c3f486a68fb732541c3836710b6098c5b782a31d223b748c9876f0c063c6478a8837234e47142dc863b0fb642e2411c2a917a5207e1218c3090374bf437a481980020dc41c7855f1fa61ec43d98f15100649f49fa86f70d1616e42cd86030f7d1e0e5828c3106ce3bc45df44bf973e16ec62143bb86ce3bc2189c86d1b16034c070929284d334e460f4243992209a41218313229220ec6494243877609a41de82431412282c255801924ce269a121c26907760ef439d837904860e3c64984ab0e6e12fc7e980b90d6e18bc0338cf32786013c028847e8e77452439d47578956499a39dcb6f0de3006454c91ff26d24c746b28499094e1a742fe8c7f0a4e318c98f8c9e877b0ad489b43bb877609a2189c3930c8a0ad4a90907500fa0d54189827e87770ef458b87f909560ddc1dd82b10abe288440787b2877b4524690884284d309a41de873b0eae0de43c18bcf095620d42af8f070f662ed440186070e8e1bc41b6869d172244ec19882c7266e399a3c1c5bb19251d5e4198757179e291425583730abe1ecc39688030322455484a810126ae2e423abc5bb26da2a6439c872d23ee45545c08c1106ee219239dcb170e7646dc510473b93260dcc255855f0f661cb4401819122aa4254080935715a50ef61de826b105e206478388230f623c6478a92fb106e49f45e78bb5027a1adc3a3801b06da2e421dec26b105e20941de8bcf148a12ac25f855f0d6e1ec43d98f190e5a20dc8aa813d10350ef69d08c9284d7207c58c426993f609a47178859160a2dbc5df837920ea0a249b680bf0716086439d87210eae09ac31783bd0a6e1e0c049941290b338bc5828b6f177e4db439c87f78e5a47dc5434269a36e44dc15b884304d225ec4dd8a0b134e4fa48fb4269a26e0adc421828904d22f4454d8b83017e019c9f6465b8662196a134c3910672457c3fb835306be0dd489a82690e56214652291551721210e4c98a21155e47fc9b4931d0a4e14ac24c869d0bfa538c586931f15e1210614a8e18907700645b7424387260de45058cab095600642af8b830f6a087c1588721055a019c07680ef0172024c7ec8f5904ae210c1678242906b16ec00c8b2a906726ec2dd8a08905f2f442dd8caa9057187c7f243bb85622c5c41187b3100620ac1b683bb15a520ae9588f0715f520964dd93a11411208e859855e903f2b040e08b169037006c5c848198ff2206400c8c9290332cac9d08b808ff32abc00c8b168fef0e3c59580bf00ce456c89186b7094e16445ac4269871e4bec05f821922b61adc13447d58036016c24d47c78d3a4e5201cc5492256067401c839b2476021c80f4797873e053c19d91d503ce0c7c3c7c61704b11d0ea3c86f88cc70e2414c8f0b2331197e792865f0cc51cfe14c83851fbd1c9e1b991eb20c21974a7f4699843e0e8432282b324b23dcc82686990ba2185c8d146c78d3a4be235ec0cd1b29196e1ba82c722e20b122b9c6b728f114c60ea9113241508be3958801045e48f2287c001071e0d841d6876f1e2a1c0437f85b923263b743fb86a10d4641f208cc119286d0fee3fb94f8878b352c94343c385620eee19f9002858b1ce4409927d106e1adc118c13d003504ee2e786bc800304ec4a2853110f600041e283c304620dcc29a87670e6a202c84a83bb125908c600083c507861d9c40582c5235208c21fcc13d1ef508c60008373046200041e183c50ece202c8bb42318002143c1e183c50a6a1cd40c9809309de541492a87b30abe12643b3880b1f7e48f4000850f07860f1429a87350326024c92a87b30abe11bc1fd88e30ae60e2c4598e8f11120fe444b82311bfd15ce00083c3078a14d439a819125ee04f40b7882b0686061a1fdc3c3078a143c92a87b30a6a1de439f8006858b04042b9413b8002) (ReplayFast.packedGroup 6 0x1542fc808d00ea1c2445988c785664c9a459c8a1055221ba450c389070e2c623d2c6c10f4a1e2a384d0010e1121be1b383ad0ee2200c64992b118d91c262a98c930e1231b22fcc07500aa02342fc801305520acc8008a87297621bc1c48f3d182521be1b39495075a2fdc53987708bf3023403a801300aa1c9415485f911ce0e243e7d49518d9004e2a480128d0f364470c45f994fa2a649088a9a80eb015404680750d0e2efc2fc8055052e0e9497345f980ea015404685f90d0f2efc3c987dd0d0d1ee63e787888bf301d402a808d177e17e43928687992a219c58245f9977e17e443e80cf052e0e9415f8e168bf33c1c54380b724c6491430c85f9074a4b543b8872d22fa024c79a886e80eb023402a80750d0d000600087b88e230004388400980020022386c0010e19001600080048f1300043c4457b800215ea415c00120b91e2e000878a8e1f0004387471580021c5203ac0750fdf31b49828b6e80eb01d4636903f0e5a1dc45df829729f21c9464a47bf844230e203ac7bf019a01d456088a71b2901d696a876f1e321c9458288a700e91efe63687bf052e4b543ba8721150e3e74818809311ae315a343c055074a023434382bd2972324a3edc387070a2b023dfca450e870dfc01c46878d0e1d0ca288c6c8e8731fc23b8bce8d0f1a1c3a18b17179e219c3928caa8e870d9c157872511561dc440192b1176a32044338afa8e130abc1b3860722ce3b7431783830e111a1e54385550a920dfc0cf9365074621f46498367055e459c636405580aa27ea1a7c09b0e2d01564638c3100aa0ef41a7464f8d0e17f44898742869f0234543834f0c9e0152332d2f50e71193e3c980c9160a229c39280750e721cb48aa91f724f649e459e8b7702021ac493a853d20f50f0e15b882a80ab02341a78a8700aa193c46883c28c9f236c327866504ce328c64a46658aa645041e1c7db19120f0ca488c008c9f2c5c9548aaf056201ec2b84055869e023402a8725019a033c2b3c87d11662c1203ac76d192901562a38555251e0f4c0f1872500aa45042b380cb019e21f409a84af001a36f403a89c300d233c21a7cc6d069e0234543864f09b64f44398875301922dbc3df829f046d193e63693d101361cac3988f190ea6193c3928b05019219942de8bd1114e1db2332cb2b25f62e0a327c555072a078c3279141016a04d43328d4e869f2a1c04688a111b6237c1a7872511cd0d3e000837319460e3c412872b0e6a1c6478a880d24fa471484a923d0b7217b42cd868b0d821fbc82e81bb037a0d3a450ca87011a238c45088e911b6237a474d2fb27421ce49528c7e91432a1c450808c91cf32aca288c809143236c46f87251142026c64048db8aaa236a471cbcf28a22ed246fcb1728a22bea46dc1e3228204d46e08665820a041c60443478d4a3fc21a2c60709460a6c7938665068e0d147964849896a21222dec28f0432445a0e1c39f0c3e0dec10f82b3253216f497f80ab0385235e03494be91a7151c257907691a312bc69c48cd9e024a42463d1b7186123169d08bbe918705c46ec48b39b26229e05f8bbe914332ac64084a319562f4414d87168de717a46da86f30cf9223e22685cf2111220e8858fd70fc9090e1be8038842f0f6c923408d992227ec04682170486220c44788a10932128425388a718da315c45f8b6f054649ac64a838926423b7434e85fd116522fe15990a2914f129c24c88a704560a8c5df8c57070a3b742fe85e905721a1a459c527263e3222455d2d529f22f42453c4a709422dbc6368c570c3e02b49a985271911229600084a1176a320448d838525aa4c8476e876f0b363c5438086ff0c7218dc60a868b1e1922861b393430552225e8308c94911f42cc441888f19260f8e19783e2911f220c046824319260abc1fd888f1929224e1958c12911f2dbc157888f06ce3c9c31780b6911f3c1c636488b855e0fea443c38517a1220e10b8c3090ff0acc10f837f073e4a6497f937f038724149b981c290f747e41be82c7066a465c0af8d3319f21e864a194448e770a8c7d9408d811a27ea378c7b30f765184a8d408d842e1cec0468a8718621f6c79e8c93055e52ec600408d842e090c39d86f1150e30c404687da8de31bc43d090b3150e2dbc2af87b30e5a455443bcf3d18011e863788a8710d61e845e88bcf10eb12ac39347a1852e4b543d0877719561e4417d4873819e21f4726486b988a2e7c0e08c428e7727ec10b82430e764d0c435408da1420e8c2ad92f3011a486c437cbbf18020e14720486b950e30c464a822b05521e86a5d837307124c8483094f90eb23b74a4a85270ede05dc2cd8f15270630543d091a68e771cec543926b16de30c47818bbe8e771cec5b78c31192a21661c48ed88e77298c54d8a3507120a8c9828fb323263b7453e8499094e1a7429385fd14e24c7c5474217842e32422b8c067055a3472133c7db150d085e4fd824304ce15c439d8379042e019c859885910d6157c1448f7d0f6a024c9f2486b8976019c6764859a15e090a2b8c267048621642b84865894231b242cc2b5215d20ee7be81cd201e028c61c9068904b47dc9e88b648ae3136c15a85710942129c5438c0118da315ca4885e9104a32222b8c4db056a157c3d9872d150e47fc8aa85711679209625883db0d0a190c844426784864d0c13347db9926)))) (q (q (ReplayFast.packedGroup 6 0x12cc52347ef91420eb43b788771e32325478a8b050c661db441b927d126202f407887cf8d161fda251c49d09462a1c24e87cf2396324a3e7cf07160a40145b744a38aaa0e7c0d981b1018627cca368a86893b0d9c24e91611142525476e9193075a320457d891b0b361dbc3b88eed1e321cb493e87010352069c94892790d1616e42f680bd0176025c417449d84c612743e784a3195a1fba3e7ce6d150d128e655895b18fe077c58b449d8cae4584450886e834b022403a887318621c5c0d284a30aaa49d444387ce834b21443ee87490fb6224c6368367013640fc46693b90e561cb424e80631e321dc45828c57074e06942f48327027a115ca0190790311224e3a48499119a026c6364851874624fc00690a101721f7405b9517206224bc2b483eb0bc612643398e0f119a385404d842b189d1c5e0448a871cda128e06687491b2908562518716811302241d282148f4704940c34089992230c41b387a304c601d4044885111423f7c42d8edd23260eb424c84a1094e17f43b78f1911262c6464088d90352432406a886d1535224e78a91a70e021a2c2dc87aa90a3022461887a310a2224c65688ab150e0d9c1d687710e5a3b649488d8b155d224e0448c3106ce42cc4494851811230c43d191ab10a23c1c452485186ce2144449c59f1609022661887a300ea239c449839f112e0222432d0690a7a04447b4408986ce464c1d687770f22157c4328089219232243528c0091b74d5431d48d98d3a319498f8c130d4a3282459c617209a468a452c8a511570e1c58248a5914a42cc5e948a5962e548c5574893950e224c44bc3891929224e1b39193075a1d64a4a869d0eee04043c8855f0a1231b42538c892556315a3d1cc91186201d443988df06ce1e8c9b088ab110e1dc445988031126225c60084a1094e46846368c570aee3222449c88723261a7445587770f221dbc78a83672192224c75f90610dfe129c35b83412636313a3d1c22b26c222ac3b8872d114a221c54388db207e1e8c46c48878712221a46dc8db150d229645587770f2208ac78388a50abd21ce61888df10e6239e9b080748d2f0dfc34b48df86ce1f6c1d6876f1e322c149b68bbe916722cc54347a386ce0eb43b8872d2522024c3ac81011dba17f48c9869d02d21e8c2a59505112e126424947a386ce0eb428487590ede3c5476e91930b36237c5e38ca11292302425387010d4214bc31c86370f4615ea46fc36720c2136465048db86ce1d6408091930d3a0dec77948d986ce229446c430f8f720c3a46cd061190102261d8812123de0d4c9bd80888f5340b43d448d780063df2468c3432a31099e2fc8c92842b01d410a8c3104ce231615a916a914f0ddc43ec3432895099e03a889123a2099a435c75b0af520be07887f78e2a15ea1dac09302021a74a5b426b8abe3dfc7f14215842a09ac1da8c308ef71cb478943b580ea0d0c3bd8bcd0fee2c541da8b7f0cca1a1c54b466586f2449a1dac3770c3e0adc78383b523b62a5c1ac8ca904ba199497d47f78102303c1b682292a322dfc54b821923ee026474e477b80ea1c243bd80c90fee2cac9b491ff0d3a129ca978bac8fef20bc25387f6905f0dcc417936d0e721cb440191f70dea2d6441ac69d2a5d20be5788aaf104b54bc3fcc69d26d11fde2af91ff0f62489c557477b819246dc5108a45146a4db41b887391e32200c3d886f50abe1a74253952f14e11c261ca834307734f541a991c084d730c4122807507721c24135838f0ef621f48598fd28ef72f349d08ca68de7513424a43b986860e5c6bd802307723e143794749914e2c12379c7f9106a2f3c5c08687a62e4db21dcc6871531091603a83431d3d08f611e824506b9085603a821518620d0c379874907721dec5e68c7d152e2dfc41293670b791dee25f8b05114e219438b88cd14890ee61bb82b70772476c1ab877b179a31f454b8b1519521f669f493d08ef71dec5da8a7d15f64db439c8ea722e251845fb477b9d7e1ec43d98f190e5a4f44522936d14411d261a1928d06f2473c8b58357056e513c64b8749179a31f46078b7f193a1a949fb47499c4e37fc3a484a116ca07245fb47499c8a19ec1038e468de70d0c1149519016a35ac25fc4bf013a026c51a44bf96ca026453e4215992601d410a8075097e1bcc38488c504d709ac58a4709995220bc58c46f39af6008c34388e30b76237a343ca450b76288225fc687097e18a42fc88d88d0f12ac9c545f98c0e18245b244bf80ea0d0ca444215988212fc435936115c501d603a89fa83bf0e1c97483671dba464c1d6860d0c021dbc78a91a7238a16e4345878880eb1f642fc807500aa0234343872516de0a8c45094190ede21dc3178f19192a1dd43a4877110063c541b38709192612cc58281a70eda49f409e80b90d6e11fc379807b03be1ebc62b8067065e350410a841b1a751c2615188a128321dc440188d68d0f02343ec85f900ea01543438b6f0e121dec3fb87708ef70a8c95347098aaa151c4a3877b1dde02e4061920d05461c243ba87210ee2200c468809311ea235c6088cab1f2e327a46bc60929912346075849920491a1e5b782a30d0d1f662fc87ef00a91e2631d87d90f1122ce76c8b6e912732049828b828e130ebca7c88928bf3015403a87090bf121de78a8c95238a2c12384cf07150e0aa4a5d88768bf3) (ReplayFast.packedGroup 6 0x43cc27444159c061052479c57d0d6917de2fb914e8af3131c61d857911e30f947e448ed916e1fea475c63518e1236e75f88eb13d91d863b08bdc86370b3418d488787120d9c1d5487782ae031a1e4c38718e6301c2508361079121468d080079002202c4068f190f221de400347a59d7e2bda2fcc36123f9052e0aa814a87ff12ac5fd42e9814217e206bc2e91e0e214406b8c3707fe4aec500838718e6301c2508fdd0cd10ffe174885101ae30dc1ff8f07140221dc3d88f1926da3cf45e243ff9e0e0e1c3d283fe90ef149c2af84a118f51e966478f39180d0ffe4fb89cd10ee281a06bc85105d23c1c1bf87a511b6153495d900f24fe06743f1838f0aba13d4433888711da20c41ff80d7096e221472248ed8ede1ec43348ebf17e9035e2ae805907fe014c25b80d7056641540db48eb9d7e149c63548e990061eae2dc8367272a532442d868b0f55236e17488510f4a236c78388e911d6219c2938f3d176506de0db855e91d73afc0dbc7b10f763c643bc81b71df923a627a888691b73c1c27a838f110e236c2508bf51e7231aa46dc867071e53fc2af87b10f661eec78a88030ef249f43348bff17ea4ba446d488791d227b23d2c85105d23c1c1bf87a50a9a4aec807927f033a1f8c4758887100e20dc09e876d01720e3c7e9855f0c5e1ec478a927d17361adc289805f08fd23ae9b688879e321ec475f8c248f4b21441748f07110e1ec478c936d11d6221c3d88f15238a49f42dc87b3100613d43d28bdc91d73cf45cd48df80a6527a3d2c36d23421bd437b8c2711d6166c35086010f49214646f88511e0e23b4477c4a118e523b61bf83b10abe1ecc4018c072342323a46fc2e911be3c1c1bf8851045623b41d8886702d213d44738bf5071e23bc06d91930a1e1a9448a48ef8eda456c39c873d100620549ca94c92342471434586a30bda305448a85b90f71239ea7f88e70abd23b60b484f511d3128475f94ff11cf4a4c471c7b10f6602f44018f1524fa3c6477e939529921a2c2cd800491bf0ba4428869706fe0ec478388df26da1db405c88e3043e1fdc36a833b199a21bc01348e397162e7443b8b9891bf1ce478c88030f623afc459cc2723422f6a455c4a113d90ba69048b0b1156222c45582e924122c2c783837f11be4aec4598af70712128475f87b30f76200c3bc866915ae2364a9394c905664ad246dc5b929924e54300869f11b5237e78388b311be149c57c48df9d7e236425094ff1d7e1eec3bc87b3100618bc1bf821f299253e42fe82891eb20e6482648d98f761de496394f891670e244c684a106ce0f22455d20915bd22961b3906091431eec3bc84d6912b087c1598256910f3afc613852713a1201e2508c248ec3468461742e985d23c1c42892090ec22ba45808ad906c22ba415792b90bae43b23b0d20910a21d841c4885b06c22b3a3b0c85106fe0ec4783888715910ba61bf83b110a24824817821f0d2e22545748b13163e2b641b391a10d4a0acc40387610daa0e6419d8ccd24660ba4924489590a23c1c44a8ac9159a0d9c1c484a1079122561bf83b11e0e221c1548894912f128457b404986ce0a5c024489587120db47ef932109421a9457c48938d4a464a443cae115ba21de8d08f7f1d7d1b66263854b230d1b5e159821f0aae0e843228f4b0dae1b6445948738c8a3f3a174c2c305d1052e0a5802685d30dfc080811105d2009c0e380a104ad21be0a58111030d21469e2885090db009c70391e890a3047c68f91bf0142009c0aa8ed2905f46644ff47f78142024429d8f0482b71a5c90281510a26056c82280590a72009c0438f048e371c6c9b64705802e002c09b46418d8a190438247f180661fc23f7ca0b0a4e328238bc9050d051be60f3903c8d33079423f40afa6a6215467a80af255d182e1b2923085b31d441b0838504320b64a5e45f9814e009a08cc4cb023108e604e860b0471128e19a90f081a70e3c65c929101c2034c7404089894601d48e680888acf0d9ca30921e89c7087c1d0869906b9128e04482a9186112769e884859f023afa191c39f043e0dfc34b826720d2250c4f993d30365099e0a381111c6109162a39184834b0dac0c941979b1621b2044c075034a091446281a5048a128c0448267093a151c1c9818f00ea15a41a1916b224a159425791c906a60d5429e853f097e444c191848519fa06340cb86ad0d5224242c290fb0bd609d472b43238d3a0dcc03a832309c613ac24a81010bfa225437c44e387ce139c3e943238b1a12541918811006e063225fc6e900f200bc377449d834a09141c9917b00e9099e0d282450946063c03a83431ec602d425f862904ce35a21a7c5fd268109160448245239609140d2808900ea0d3c2a3856922d6461424e434f81121964122c4a3031e022403a81a522d6091415b80b5097e458406687491a9909160d280890ad21264251824509c60d3c5e78b1711d232aa1a7c373069e159c9d088e28acf2b048cf8afa869f2f44640834f1631138e122807522d6063c1cb85531fb6477c8929141247e0ddc05a84bf0c52138c6a68d69017e17e45e744e395f62c345699143155d128e03a81a50e2e0e4c8e78a86893b138c0668566834b01d404481a50e4a30c424e8367094645844508edd23260eb42fe859b0ede1dc4396929124f221dc0498095012e17b43f78c9324ea)) (q (ReplayFast.packedGroup 6 0x2f3610f83048f1f07941ae82cf03ce1e3a5e3c5a128d1145629b8514977f403c1744bad806e00cc2754b8b971631ea5c8c15d23ad2e2e29389f696ff25fc2938a9296ef2c2c05f8bc487e3007400794b307e12dbe5b28510908f52b406946d18da2211a2c1d3850b0607ec9da45838b0639e25b2d0ff0a192d6681d8cc702ee339a59ec57d21612cae2c385ea962b087c9ec8077006a4eb257dd0f90a252b463568f40915326dc05f898e8fe71fcc45441f7996a07dc65949499a3234240fb8d3c8b5b3c1c12ec55d1291095e12e85ad04ad2b067f7945c953f07940b2906e9537009c17480908fef08843fb4a978a4e2612540c4ab09422ee253ecc2517ba417c52f49bb886e10ac6964965987625924b1ca6929da4a424a0c55d25dd034e4a080d28f1b07e4705440986e61022069c0d30f1a257606688a11b2923c62538c1a8813102440948d9895630d2450c95d15bd1e96226803708a90bfe16386d507320cd443b90f705fe493c7f547598a724ada359c2c7066a45c22fbc6af0bc61bba1e4c5cf0b8611520cbc6b311e1035e263850d00ba414a069c0d31e7a065c06986b112c625943c684c701ae17dca15907b02020f241b2831316164b1c1c4875887930f243d58a4087930f242af45f7832e034c358896312ca035c3c689bb0bee0c4c46c87a48bef1ac44b289bb114217da4b2c6cd0dca17a43354963832e15744a480d30d621574a158a732931254e2928aec832f065c4a0cf3d01a5065e3c6819706260d944a083fd157925060cb878d06260d942848b028fc312ac3f04197832e1ec478c80d301ae1e343d58a41143a3bf416386d507320cd454f47ab8f761de496a478d9262034a36bc4ab09422a021e0c4a114f1065e06982cb032e0dec06b83c10f1a157c25586d7151a2a2c50e88670bd2290494c87aa8daf2a2c50e86d7077629023c6c0d70bef3afc53c43c1832e034c06b8ebf14f2157c2558a8519ba2a3454581c30a4e29044bb829725aa0d04990876f0d3a3c541e0419781ae065a1e4c4a714d9034e3c685f70792034c06b8a5f110e49b4612478d81ae0f242fb8c2f2922297a2fbc3c917b90ff614b89528793034c06b83c9093212841fe85f706262b3c57b9491110e2c0a2fbca51143a29e41b08007103613368d08a8487fb128425584990f1a250425084ab09320ff42638cdd099a34e41c48e4113da52347499044899b12ac24c88ef0bee326a1fed49118d6323466e861f191e0e248cd8e55291a18bc4fc91a7229e054435b85131252411411d83fd099a12341ee859292830d9425084ab093230145fa85e919ba17dc6038bff07121424a7c828901c21f048be862f285d1e365288a8b14f2337454685f70f1a2a122fbc61f0ab2131c98f83db0a9617dc8fd8c3a8f1b1a94381c2a926410f2606980d70e061e341e483131b1e1cb481f8eff28ae2bdc08094391605221ea158d4928711eae159890526b10f2650e83611de2290410f8387000e2f4c8d093952526216c1448a850d3a02e4545942b119217a4a9383c88f1b1c0c3c684f5110e0e247e990cd0abe0a5c3d887b31e2a200c3d591a6910f470c66e9491191d1e3638180d301ae0d8466e8a8d0712549c42d85e915151c0e06b8a511b1e3f741898acf1006157c3d88f15272a1a7466e8c070712221c3c64197950a149453640d3a412035c0698703094e306c5768a6d0cd6065c62e470381a6157406b9209293219ac4b18e45096e152c33587030abe1ec43d987bb1e323c543bc894126da20c47cc8965171e159c520496585663fd24a0c55f0f66200c396913f1281258e61b84c70abe1ec43d9872d1006258c9448a5f0a6e44fa4b1c8030e5a285c24e913f0a962b724a0ca1510a30aa486647039616157c6038a47151919ae26385570d9a3dec72e8f430a19034e06b8a9b14fa035c90484f501a605a4335870312ca149461747038e060e242af87b30f761de4428852511ce0d9c56894a7143d1c0e54b88808cd7155c3668fe70e0639141a883590ce619ac33793db0dc9034e53e80d7241213d44a0951312c60d9c069888092bb02fc5cd4941826a155c3668f4b12ba1c0c6e086732a26270c70c852b0a4a25022bcd4210da215e254dc4a714da2fa4a488c54952f1494647476190061d8253ec55d293129ce25384ab18b5257609a8e4512ba3702538c4a10e35291e3d987bb0ef2159a4ddc9bb06262c0423b8ac69377292c1dd8a2690a30d9c069c38913762144a4885091596034c1d64851949e214450c49bb94de2bbc0cbc0d3032d259660e8a5b29222f62443c327110d12465898527132d02ae055849092c7129c292852b140e239c4c8496195de149c4c5495d894e270a4adc9950a4e2c42476c8ed014a009a4abc21f1e3925461bf802705d204740d0494b86fe06724a4c4bb122e39124a3c0bf1779035e84980d6928b0a5c15789bc92830a5c4dc493f855e0a5c5624939895612846154933a1d63e647ca4931866a492a496d463272918863108a9c925314e48774621a3021c4a0e8c1d126764d8a30cc6210c32164a476c8ed004d1bce8bc86f2924f0e24334492188be233a48ed475289a114a48dc2a9052a2e9248bc4ab094231c248ad3791a4d108e8f9842708463b52486c4a718b9179e2f085e70b25241e1cf9272920737ac0b88d2891ff12ac64d48f7a89a) (q (ReplayFast.packedGroup 6 0x92604e809b12d5090697687ab135508564f689ff0c0e452410a82411dc6094c4c293e1132d09068a486070482382c12486351c9619347264249a8a225b2120ce4b06ee3f6c1cb82e70bea0edc12482410c460c146ff85a10b1508563039149068a094c8978093042a392c3268e4d0c6a26da10ac9bf053608521a2c34528a24e844b64345a8a226044b68fdb017e18bc1a24e0ba8a22602471c8e313f9382607880009bdb0c9ca7348e38e4a238a506c38725d1238e6f68e09141a27744fb8a0f06ce4ac4406877908d626fc9748387132e004c4714e0993a638244ff4ded940227fc7048ded13a138264f6838925d1380e09e88609bdb51444b84deb9772344c59245cdaa022b940b342e58d9e4b7476185cd058e0e741724dd38e561cb439a8f150f6620348e294670abd0bb61768225004d36f61958361074d36ee7e28ec3269222f20dbc1b714bd36be3678fc5067244dc33886ec9b330b1c1ce86cf066a496418e428b8516501a12cc2b307360dfc10f82588f7f0dec1cd8335058e465c92782fd04464de417688fd0f7d0a9624f82a50b3d35ee112889a8f7f1efc8634d69865e24026a5c4990d0532e60e08c3484b309647e0861d0c2e24149d44c439f5604da12cc2b3043e0e6c1bf91a301421e3c1ae827d018a09625c5c0c1153f148404448e98e5a4a4246dc52119590eae2908c42863b1bb418f831d045f17749a341d38ede08bca0c40c181e627b4060828503a603cc65c88470182352c0ae8d6917160e2419783ab0eee1e4446d41d381e632e442380c11a9605746b486d504c613d4263921503a63944639832f07564e0c474877083a70e241c38b0082bb1b541cc837d066a167416382cb09462a7c361859302ba21a4a0481d3004e0bf411282ec9ad30d8c1b08b369a9703cc53c80f319721afc57b8d4b19ba31ca6a5c0f319720e2476c8dba997325040798c24928303cc6a58c71122e16546dd42a18542535239bc9a123fe25d213cccb904f2218a079d20901e50d7e1b3874681e70d7c079898e86bf0d7c250873712812e3615183631dd51cde0798d4b108e1cdc4ee88e3a60a26b239bc84709ea12841c7855f1fa61cdc4718b8c9a970ef40604a7d894209aa4b1c611156503ce079835f850a0302079c0f3122e2504079cebf01e60d7c42380c10f66200c6908fe30f66200c6bd84a1154a0aa445240f39d7e0d7c42380c10f661eec40187791a4203cc7f18b4691370e647ff435f908e02d46b48ebf0182211c1af87b10f761de43d9872d1136258c98293a691373c6478a838f24fa1adc44d8367243e0eb4193828929ad226e41b813d094629f21afc2b509b6226c1af45df8c86177a6a4c527185d1afe1b28d490d7e487c39581731cdd352677f83650d7e05dc90f489b8f664fbc44d435f8a560e4c85d833922c60d7c6db8353100244d453b489b8f621ecc39691551a922d0a399d21d013e503a16dc73323ed03066a58bb11a9627b46a580c11b32352c6dd8daf15ee211c060889b0a4e0dc453c91f726d24c7404c872b0e62166c301875305b536ee4238b609b6f1b546c84daf8346368e066908c86bf0ce48b186d50dd20d7c9964d99a17631ca6c8c3390b21352e25088471a963afc3d988031fc62c9a44dc379072a156444d4d699b1635aa6a5c0c11d7e211c6b483950ab2352c1bc889b91364fec323901103c606c480a81989a97352c05c874c9b170274a724d7b9fc62ad26b4c71b23ba2aaa6a5c7b50e421ecc3968a9b01d60a3c9e88a309a930e4419c916306a644d2699c9970a562bd2693ca011a0314ac62e4cfd931e33c62938b0298c73e64a7a496192c214ac4c74c09941e149c65245df8bbe1a1254dc09b013a28c245bc8b7153508e6153823886930cac1a441eb83d636625dfcc0918c52d3e14b8b4e85eb0dfc5df42ed85ea0bb2320c5850c8132e61c8929499670e6c91d4cad908e0222655c04d05d532a615890028b3b0e646e9402d8b3a00b2653c3731d9132861b18e08993f0d947fc4c9d870e3bda284c3730a110bde2a282f698270dbc76f468d870a0e241c38ac688db0e141c38ac481831a340608c4b0a5627b2060c68d018211b45d8896587762bda473c32b18260f82060c68d08da03045d88385052e4b5448b91930ede17a466e869d1e2a31cca6291a68d1b128406040d381a61b6a236c807018106de90e8b4681a74cc431e89648183034c27a909301821a3447381b708d9320630394c888db2b1c1c4836708da157a473c9bf11ce26123b5c2ab254d1a365cd80c18d1a0304640855e8d1b1c6c0698ade8183034c4e984f50182263a079c32f29cd03061c3855f0f623c640d387bb0ef21ecc401929301822f4c1b386f529ce09943b5868d05ae03ca640c7bb0ef23202644c3851911325609e88bc98db2eec9828b30971b2744135899c8f57184472540d398da034c66e87ab177626d41c4855f0f761de4334893117191eae63982931149034e63680d30f5609ac59347ab8f56157a644c28d1dcd1dee1bd877a99030a4c9534c7d870a0a34a0c4c6d984a09ac0698b4698cb0d8c7724b4f85360a3c5a74c63968e0a3c1538ba2989f18d461a4c41984a47745a34c13a45a4e0a608c2cb0d5e164a604c2af052e0a8c5974bd186da41023c7c21f0f1d1dee401877a859f0b3c2c94bcfa77a33ca3bdd1770ef5) (ReplayFast.packedGroup 6 0x2e2c6364c0d811a3034636c1e313a5303604681e31a92078c5dc852118612ee63c3852b1835043e147810e972b12c469c4b258a4214645034b238a42147c69c89ea93f7129c8ff411b903628f207ed09f023603f483d49bd991a548c5b6415982b2427a4d7ca870a322a12305c363051a501a237c3650c163b742378fde844308843fd494d818227ea498c5190a3e25e440d8972916312ac5e147e989562a2a3ebc36314611f460189020821f0864609408d811a043c3e882af0fae0fec9b08b948faf0abc4de47d18446195c1d28723977e4b9a0e8c389114a146425081d0821f043c0468b8f0e46088e1bd834107360b1c4a69379044623f2391c723165e4c145dc90c914923b641c4926f17ad1c8e9a1893101121c8c6368b312192292c98e851f0a3217f45d7922b17951c8e1b3834107120904151894d0d6e469c6bc88130932129c250851910062c8c592881b1651187612082a3164d09068c98edd29f2229434e859b0ede129c78a8701234e17b435b85b90d1618ec98d87d7116220aa087c241195a043c30e46818d9251ca30ec385052e18747f091931dba126425384a10d3a17f428c8bf117f64c7c605461d8d0224bc30e8297070a3f848c98499094e128434e851917d22fd498f8bfe8d030a5c11583851fc2464c76e8499094e128434e85fd0a3207446068bfd263e2fca2dec6b122d907461b383ad23263b742de876e821f0a5c04682410682060c1bd8cad04560e140b4868103a23f848c98edd021e126425386d70d3a17f428c8a75263e2a4a0e8c55b068224bc357941f03a116f678a85bc8307047c8df929b014e028429b89f3035e50740c14681852e0dec1a0822b070a05a496a8fe123263b743b784a10a323c542de810f135e2a0a087d2d50ee21cb41c2829706ce14648c98edd0b363f8425087770ede2da48b8917d0586025c04a87630436184c3e587d10eba1c8c3b384c5021d16f62cd83d70e021ae43f44241848230141d29041052e0e1404683fd0ede1d5434085bd0746156c05b8cdd21424d943178089017247bc28c9027167516f61d2904107fa1dbc78a8297070a3b742fe83a5180e1c04452862f0932129c2de8be88d030e9482083fd0ee21cb452891f7167116f62f482de848302341d282410b7a0af414b8e188b7b0d042fb892e848302341208367052e0e1434085bd267e0df404483b11fbe12843a8c51918f516f614b838506ce0ff43b8872d0ea216f451c949516d516f68fb85bd15051a0612090c90d0126be54a8fe1024e1ac495584a714ed1a065468f0316e90b9629b865284830d041b383fd0ede3c548d386b7129902360468657074a1a0412089bd135e0fec4df801905ca26624dec38509563f824a2c5271779048e19a81228f7f1ac4a12422f8a4e3232046c3670aba1a0411789cb137a24c44a292d5070a02347f0877109321284253880313ea27a428c881b140908be2ae9343045e26bc4df8931011a365c3d987bb10061de49ca94f90d3a1efc7ea4d979d7e157c28c89b50a3e12644dc89b3257634e44b6422f870a0a5c96a876f0ee23c5440189c71dba17f48c9869d26860e6c1b383a50aba0cd449887bf011a14647f08499094e12846cb8701234e18bc35b82df21ee08bc7dd4d97940e27ac40d89f682471b3c091430f8bda0c3a340c55d0a42482404642df85721a020eecdc705be0b8c73081dd1d7135ce1b4838b0459217e1c3885e998f244c373485d8a9621720fbc1f703ea083c6b94c65a0b615f47bb42d383fa365a124c149290d08d619d8188845b0864304823505a608b4124474f873244d211ac74f05ae505c11a49bb8ea64d1207fc35301fd238e47189bb040e07b474c49bb9cea07ec72c48e39d9e39a40f88e8a868b238c4dd834491c7109421884331a5d05c66d58171198d1f6669e841f1a691eae02083ec8e670724558470b80ba059a326cab103922b52311c45b0e2117d619d91c08b170d4c7ad4477859a04548bf4249852244620dec3630491048e1ce8fbb21ee4d2438541138226048c01341bb837606f43b1440586e60dc44b541cf839e009a124d1af2472319210ac215080a032420289fd042a0ef44f6864d016a09242c586230bea11dc4b689850c2215540f193df228226bc35289b88beb25ac4c1855503c6450409a85f488ef40c403d8cb10c2211dc03589728c4726dc31187d912d51936771858b1346263c32689b688ef0dbc10c84768c47188c9b6458b8b16094c500458b849225dc94887310ea626dc2de89a288ef0a3c399440593fa0854202847713a627b447187ab0b1538be1548ea68b170e242c58e2e9c630ca44b74e2f92ee0aa4a4a47ab91c6098c41687aa9c171514276447793da11dc4e9482186e638fa23bc9fd080a382c1c4882108ee261415494950e8625b223bce0b104211dc2c5c37f0b15208643388209c171c94500482190421eae15481de880b27f410a84050f5526c61aa8225261510164f689b113a50a6e14d84049363268c30888e307120a7476e48e3a00228023d5c9ed136e274c64489a28c9b4bec311d3930b79027e04f93f1243917d64cd9481134916861248d6a8b1700e44c7447788ee25da1a2cedb085a34f214dc71f0b963e641404241853625144d8421593fa238c10a8629048227d495189a08483238c10a862904810b9e4d68d651301)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ec43d98f19226a1cb40d381a9107e26040a1814100010a66a0282988e7f2c446898aac88df0e141468c7d25a64dda14cc23112620eec1188931070a1cfc14c80f300ae29244cb85191322147c4c585e92a4e126495d89691a722634149846e9493366414c493193a61cfe29080f2853303cc11880570a42274c524873f05320c4c4bf4299870a0a6428c836708d619845e992e50ee206a40d384990e5a200c3c08045126225d239fc969132a259c1b2846b0e7e1d1c3b8851f09322634401881b1315292695d8a458a3227e24b3c5191321259650295231349254e4ed801913391b6661e9199187d10265c58a05250e27ba096c965171635944d340f3811210240968057046229c442380f3093a1b62079c84708c61d0407946d9a3ba2842096c6d9025920be6e981908dfb20bc50046d980ae0cf66d18230825b102402b833d025919c62ee86710cee43ec2c9433d95ee291436c8847067a2c0c5558953217654bc2f484b10b221a7435b896727ea19f4400862f1e2a1bf45854a45a192211c59847e1948a2c2a096c4090462015c09687e08bef04043df412d867e0dd4423812d076e0d5c2fb93350d3a1ac45249369143904b60968cfc8fc342ec42387e116632cc45554b97963e289c9548ab48fc3211c096849112b61f845244b319df247fc50e47a984320a443d48d12948b18d45844409881202224b2cb8b13e11026204823100ae29144b28a71108e4ab47db87770f223afa522c847188125964b28c24881310240444a29866a522a204c409145212961dd8230881312941188a29148a2cc41a086d90db630bc656838b186e297c2048b469663274c5dc8d48948b04b48fc854f06fa30bc5228d1f0682047c0d085250146052c0c48e07183529160968c2f0a4e274a514c057160a015c1188a29195a1efc080812d15be29143b8872d1dfe287251ecaad0a4a2a9a514c05704622b7c51e8a289493260c2938aac8db70b2c36693310db618f460885930bc61b92522cc7d155528f68fc854f06fa2b7c42390171f6e1dbc78a8cfd1a3e0d0408f81a10146000c0a5818900a601bc28986b70d9a469c589852515e928a64238a1d1e062aaa504cb8b14111296252808893af4afc77e42698aba275c40e852b04d12516549852514e9129602b8231094a30d45848385052e4a040d48f190ede3eda252c23100ae12942dd8cad070a548c55547f9893e09aa30ec5570d9a1e1c26380d70a1a3ebc62344a5908e32e2120c4a515d908c65c78123928a015c091861d046245bc55e824104620dd43fc82c58d660b123fcccad06ea146411e85bd148509061188ac717ae08f451e42318462195c55e82410ff2423c5948bcb117220649b484a70d3a54bc5d547f9964e2af41208341178a0e3c204c4090dfe1adc3fc86e884831d045204231945208c4120818f165e28f62558a3d0abd090645891fe8463090459890c915020e3c2af92650f621adc78c8231106d28a6551801915891d061ba8341023e473c3a08357222918764388122848329245144123928a18745cd81230f8e0dec12082c721fa0c4c521424186f6047c779869d000e4e52091c12300ae25145cd868d158e0d9c1a0885b158a4b1c120412380ae251430e8abd1736048c2cb8bbd0f8f14646564123995a0e1c1b38519173e4984091461d928a423c4a280570f8e2f24522865717360e1c1a0861d178929165cd8387172e0e1c5988bbf057a0fec8c98a4509b2047c6e44bc980ae25143e38341156e2b1c3468ab71546548c56292ad04811f1e84787c6972f2ca4a918bc88f8f2af45cd83411c122e5c04485190a3e2eac00387c72805382655e8b9b070e0d9c5df83ad0ede3c6464acc951df92e7e42d8bc8972f0d04998925d0db618f4608423d823e0cf41ba8391058e189c11e90be949300645244045808a38240c84a4597460c4c5244945971e50144a24a3d8f661ec419f837507220b1c3599135149525164db80571716251455e8b970d7e1484522852b0a4e28f25cbcb8b0a4e14842958b96928b4aec4a24a3d947a1e1c5214b97973e2e5c3c38b9c9cbf236c3914b31966200645eb48999132218a046cca70f65015e04681e300ae2e3a046c057011a2e6a72ccb8b13950ffe5a08fe317f5060e25083fe80af015c38481828beb0d4c2fa4057a686015a0c1c183011a2f721e5ca2b0032295a02bc18300ae395c60383cb1809395e2558c04876730e49dd909884530e541d94057811a060c5ee8229011a060c5ee83390306395c72c8057240139762538be89cb3395c7e190bd0dd9395e72b90d100f617a42c14e57810644c49f34e4f9a1a50ca726c5191879392e25591eb0abe17f43d992f5268139163a389a0869f4a4491e8093069d38fe4d292a91409179625885e49b8f12942ca4183a686060a65ccc35182700645a34c0d8a3230ba0c1cc0d1b8e060a111c5191919060e0468183197230da0c1c08d186e303404681831c7e02241118b47043247fc1478c130a32147c40385fd185e48ac60d4e3f908e0e341a08c41168e1b649b48c2f0a4a1a742048c1b28861bfa0c1c1e30305371e1ca91c88307297c08f929b0a6e0df41a0818326ba0d5ca274dab93da3f8c4d147e18c121f826cbc78714d9250623a89409af3466454544758a9e426c23a819e99bb3c1ca3b4c6d911e1b92606c08d181a) (ReplayFast.packedGroup 6 0xa6411386bf0482365c044424194de090454742278a4e148403a82d10532089c16282c91b322c62164c6db0f0e34ca162cb1310e62c32113c0750a42149c29582d10532089c04487bf0f0e040450c832f1119089e4b08241161908462938211044e4aec617422784221484295802105a20a6411382c9058a46ac622888718450b2653186db14d1089e10885210a4e14ac0108075044e0b4414c82c50a961ac41cc82c7066a167489a872b0f6220042af849905da0f6c52d913f183d0b162ae881d2a2609062f4833501fa422a113cae115b61e1c571421180420b4426d8298804300845c58211044e27d44d58d650a3209044bf422780ea00841138b8b058a254c1c383672a463912113c0211716089c4fa89ab1e5609aa113c871044e4aec010807504220b14168829907260cfc59282c7226a1ec428c8408858b2e2c4c687f91305089e0108b8b044e27d44bf8d651355089e03a8021171621c411382c50bca127c4fb4227931a25a44ca83c51305008603a8021092e089c08b91f906fa0b4414c8399058e0cd4361889b044a009c0f2901b115a448447e802b27cd09a61b3885a84834aec502422780420b440ae8298804301d4168829905fe00841208995135625fc4ed838703a63c6477e813d044e22f45074227870e089c0e9424180420bfc12082690592148454c42c98d7e0eaa134c0750482008431f424180420bfc1688299048209a451b8a6706e21b54251813d065e3272134c6bf0a4e30f4358942b0a563082120c0751611008601082ff00ea263c4d1900513a5008617f8021048209a428a8a2d146a0e1c330950a84d31afc1348521169509a62ca84990a4209a2120c0750592008617f802104820f6428a8a2d14720e1c3308c948a2b344c40687791a8a297a1ecc6bf0a4e0f645a8861d16910f662938d1310161c6493c81010f7e30ba120c02105fe09041ec888b14590f661c7952314bd090616882990d7e0f6429381010f7e2d241cc82c7066a1924689422787320b1c2c7402180ea0904113861d143a2aac689880b16061c64010424180ea0bfc1208a1714220e24a91424180ea0bfc29385151016344c39f8aa50d6250ac12087268a2b01d438c92790bee33c217fc2ff13fe145454f463f8a422c5a28ac2ff10e214542938ca50d6250ac2958c688a2b01d417f85150cb614ac5bf878714e914562938b110d6250ac2958af2858b0dd400c82c512d50bfe17f84f18032268a17fc2ff153d0f661b9882e85ff0b2c168829907260dd4163859d05fe24ea164c2c90a422aba17fc6d5058e0cfc1ba86af29e23ef417f42c98b2a371c24c85270a422c345108d3915e1089e03a8b9684232e2c06089f114121fe44d341b99df6192a0afcffb0ebd05662a7862d1a7d03f62ce86af0d5621a406ec93511aa241487d407585a20a6479e833501fa2e2c06082c905a20a6426d926b0cae0374144807510f62e2c4e988ab1f66179206ec21101fa1ac406e94f725b2168206ec21101fa0b4414c86b1058e4aec0af80b50372037207ec21105920b4414c8159066a1ac41cf80fd058e16740af8227004e250c0d681b3044a0f64278851507ca319c33886c90dd113c633b8cc687b319ec339932b0dcd0bb62a58fc91cf60bb42464159866a0b24168829904221ac41cf859d02b2089c4a181b30a7a41a41cf8c39044a483c13e863f06321a6a113c54b07ce04bc11384f105db132446a42c996620f6416082d10532084419f86b106ea0b2417643d9866a084435882d105320e7c1ec82c702b2057c8348943004e089413e83190dd10f6635883d885db0dd41cf82c702be222417e924f05d9089e1f3812f2846084a108c21117160304113828905a20a64455878d0cae49ac26d82b30bca022443d8fb313a517965c585e5135904b65c580c1025a25ea2f2cb8b04d627da113c211171622ac19a878d1792089c1688299073e06e406285e527b1089e19a82110f1a2e2c11388ab17920b4414c8bb9018a030c1bd887f201622548fa939c97730b4414c85a106fa2ee409491968b432e2c2d04bc984220304168829909b60224935865717161a745cf8f3d10f52e7e2af87b310064fd243dc99d135a09e615481d0844f08445c588ab044e09e22f2cb9f0bc9089e10882d105321e341cf822710f6179413e82d105320e7c2ae84b70bd21b9c18c81ac8bcb0b4414c839f06b60d5410f82250bca4b840d6487b844e508c06e422785a20a641cf86af0d562414141822710d11e361088b8b0aba3cac97742799a823adc1058ecc84230cd4168829904f2070c5e4887b1c4e084403d941b0bd212c46e693248423389c679878d01121c5c2f482111c8d1e366798e27073e15640d982730f192f26168829910f609e4168829903860e7c7138e19041633cc03d941b0962177c6e691d50d56242c18047178a421c5a13cc2d105323cf443d8279066a389c1608bc91c3121ee163839f06fa21ec620c6c310d1304678382c0979308340ff820b1c8e37fc88f8cf297730df406180c519f2393a5cfc35b06aa493a13cc335058e0e7c1ba86c310d222249278feb04f206b20dcc07303724e8a38bc5190a3e278a2d0c8ab016a168439b45e5858e0df40af8b9e8bbf12c42ef88d50bca1c5a5cfccf928652cc65c58a499e56157c3d988031b5527be4fb8b23130124c628c89ee907f)) (q (ReplayFast.packedGroup 6 0x206a176d1ff14d205162af81450f7509768ff8a590e7629320f4c045168a49b4599412584ba0a3c98782ed0ca614fc29e8337240e053c147854b0aba04940c5811520420134a5792170c4a16140f442ed829e0a3c2ae833b024a045439141e9857607a43bf4115a0d204540c34125801a002c09283e71a8e342c25e80311eb90b9e09283e709dd0a3e9b0828e85872ca453e8bb2851f0b6c1a682c305da0b9c4688b6d185e2ef41478389232626f41eb869d0a3e1adc9898c54869b0b9c647430b894231aa176c26705850b9e28c82dba4120222133c653029e0cec16d8537023a0d340cd41b18676533207fd46d01fe051c3d089f281ff0e7c83481b10222099c29e80fe85b7194c0a78864858b0b9c51942c3a6c20bb4162830b080a015c1618c8f16da02645de838d04320a3c1a182d51c4d0b0e02b836b187e2e745a4838d043247dc16d872b05863c5437f814f07360cec899440586160bb41628c2f16da2fac4628c8c86170bb41628c8f10b22db2176ca85058b0b141769491061601149458bdc8617011428c8c0085db0b141769491008a0bfe42c8b3885db011417682ff0e5a1dc41858b7485ff011460342eda8ae47dc5a142c5858a297c945811e858b0b14176805706c20e94a7983ad0a321dbc5438a4114623e543aa874d043245d2176c3850712292a162ce3b023d071e0e4828a823f146404440759af22902022c465023e01141688001068201d4079805702464ab4162851f0a320bb417f938d25b2165c0e38093080a1ea457342ff95c22bbc1c2919300321a74a018b10858b0b4403a8057008a1194956811f00020d0407981230a32423c28f82c515c22c4c577838507ae464c2f4857285db0b4403a8057008a119408f80f30246000428c908f15c23c0c50f42c589ea14641628b130e7e0a443048635071a0dc432f411f808a0b44000807501e6015c84785191559011617682d10002011408f837d00ea048c000936d0e72200c24493f485db0bfc168807501e6011427a812325760eec17642ff80021d04022c2d100ea048c1c58001068203cc17f846f0a3e1464022908f14c229bc14695232326207c549446f8002477c17f82d100ea048c1c580f308ca147c28c804506e2297c146859f08de322476e919309322a5453b86c71505125e34e931e808b0b4403a80f30a32048c000816906e60114000908f185d011663e8f4d008911961ba912700010bfe03a8dbb05a201d400080f309ea0bfc28c908f08c90bfe16382d1000201d407984f506ea43f428c82ff0cb628ca232c2ed062628ca204c4ab1541101663e92390c1501161c381d31cde3c640d481bb00890f6648b92ab14e501d6000908f000201d408f837d058e0e646208ef2878b0d9c42d8b888757000c0d042ff96fa14645c142ed969214645a542c59622146458b4227a4fa20dc7fa86b718c5065e3b485ef0c261d743e5407580ea065c5188313044e0b14044851916d90b1685d8b46844f089c168800102d20dcc5b984ab0abe1ec43d98f190e5a200c93c909509b2227c5be8837008a1db2113c31309b62d1a0cbc227058a0bfc17682ff00020d040cb87e90b2a251217fc873135d0bb6044851905cf006454942c580ea089c16284db0593006454542c580020d0416480890a322a5453090e3058a1dba164c2c90001089e03a91ff0956089c26d82e72176088c04442e780ea089c26d91ff23ee1cac98e93690b36180c78a8f19094212ac47f893d191a49f43b691c50d3e134c2dc80bb059721ac3b44227a3ee1cd4406872b23fe0c4c11391ab11b1089e78a84a7062600041a088d92352089a162c2c70e9d089e61b927d0d6e4c6c60d407580ea2aac03a822709b60b1400c8a24858b089c26d807525522c22113c075044e287400082c50a320224164c6d510ed0b1657088591625089e1138001068201d416492a905890b2650f85190a4a02240cb8a18858b46ac584422780ea00041a08aad142228f4552851906e602240cb8ab50712142491783ac832f0b2c36681971f9d08464358764832f4dbc4ac412d9b1642a4554411390421eca07ec2c727ae35ec089407580020b1c0a7833327ae481c0618113030d00864c68c811329000600082d11e7a0a62000c02101fa0b4414c81970002478c29e92710b4100060cb80fd17164aec00082e713ed000601080fd032e4aec096851f00ea2e2c1088335058e0b4414c839909a20e3c89a883f0e5620042af84050dee1e142f48c470d6e413c93e915b028613e40a08813102a1d9c3c08465000225d2108c98d130635944b4419781fa2e2c522894c81fb0084168829909b6084403a855d01fa0e843228873265e478c92c853d0d96235496286c50bc6065c33e867f103a089c24c828917a503f6010821108c603f495d82c9058a282c4f7851f096227aa162c021042203f4358807505a20a6416482ff07560e6416383350b3a44d43d8855f09320bb41f282c50d9240221d5c9930a3e262a17fc6b109620f6c2ce82ec85930084168829901fa0b2c2638197058b241416383350b3a242446a893521f503f607e824100ea0844113802105a20a6426d855d103a022428c89a507320b1c19a94551d21090659287ee844f264428c899281fb00841688299066a03f4a06421185a20a64290821102ba0222108c2110a56149c290802105a2) (q (ReplayFast.packedGroup 6 0x545208fc11f16250f667f1861110023d3c78c832713ad0e06a918c7e828b0f6484981b107020514044848f0aee147c60d448f981a02221ecc145168e04940a281b1008a0e041ec84cd097a011409281b1028a0e041ec8adf0abe12642538c37071e306c5ee8c2f2342200478c8f1526da06a441b927d173602e409e86b7288a08ec247813a897b011409281b1028a0e041ec84cd097a0222266c57711e2157a25ec14518190f6632b84630f621ecc78c8f15100630dc56f936d0eda49f48e280bb0b720f143b083d924ee1c4a1eccf151e3220dc93e80890a061d921e2c5f30c761d6c3ef4381997205160d884cd028a0e041e28367097a0e1c0a2885b16e50e0625e8387099a0e040a280450f761de44af83d8897b05141dc449f9682222c5a14381899e06c4266814507020f162bb855f094e2d521c0c1b1028a133426784d9070e12f43b787711e323c544019395078a0e0434e849e897b0d9c25e44d986ce049455a83890abe216c2538ab30aee2a9a267c7b310061ec478a8f19099a05140d88125099e4e5434e871301120e045ba44cf8f761de455a922f29f113360928145099e2aac02284d9099a1ce226cc55f008a0d9c1c381a901b60eb4266877089a73cfc2af44cf828a01143d984cd90062ce48d08b6c897b0e1c2f843d996e62ce415794ca828b05141c383630362011487182a31de21dbc3b88f19100612f400c8bd323263b7424c84a70d3a17f4266812112be0f62266cefd027a153c26580890aae1b34288823b099e124c001937517d2468462a44cb8a322ef48d58c8c897b05141c382a3036205a402284bd0112464c34e87130996001615183871dba183c871876f23263c640d480bd1dfa3c548d387010d160012265cc8f0d4a301a25ec145070e438c3b78f191dfa1dc44018363054612f47f0849925a6132640d890c897b051487185190ede3c6477e82a325a6323a251c38717a6464c34e83d888db1a94990414588da06c409284a3028a129c581857715d905160228125028a2b3a251c2a3008a2b3c352919326420e1458591ab157911b609281b106c60a8c2518ef90aba229400c8fe10abe2c7c2368b110f660484401846f06761b3ca6486f5199a17f434e8003296d128e02281250fce2b3a24fc713011112361a8948289132afc8d0823088f31f8455e4477871e0e2c5d2446f829211da232cad715b2466411841b790261ce41c041b1836206dc0d8812508ca0c4c05a812d1ad51196022819714f22944518836105463baa0dbc8070abe1ecc39681b6836306c452f8479029906c62448313091211bc232812512be2aac5818f030a3206c455e448988de1194022819714a228c487187711006257c266446f808a11bc52f8bdd08f32d1c8ff849911e2524469c8c2e88df0494237847906262aaa23cc46f062611bc0928859161511be518804506c6065c1518ef1151a294442b850e88cb11942378a5f08cb1194189812515563be48ff446588ca065a237cb4717d630d2232ca310fd20a8c5e944058506079c49a41898676054c0c443e78d9e04ea1f2cacb0a3e2b4a1eac12515ed0ee60928aaa87473c6478a8381908a20da176c04516710a3e1948918850b20048d04249a1261f6a0d8c2851609065e0928a1c832304940228ace829b01145ee413b867633341cc8249004d04960c8828f027604949318343029904ee09d8191032e0a3c4af8916832f0644147895f027606c42ae84bb032d06c60c8828f036204846bf91ef007a0bb20d8c19124d604ec2ae84bb0362031414780c311ba06441c08d7f006e0bb617684ee870304ec0c880b728f602d474641b7836e30920d8d0a10321051e52791f7166904ee0c8813b051e01142ae855b07464f1c82b8147036213242a0834307020f54a6e91d311f24d94a57413b851e06442ad83a3077211e409d43b9a3de03fc9b24381925e1ab42f183e50c3616d489c84ee85db253c05b4233a6823e420a6d1d3125d04ee09d8191046601141c0905707460c5c9af413b832208cc09d855b23c60532170c54b09da13bc265825d87ce241a0a6c045070206441d1855b051e157482b854b029a051c18b81b10d860d742a0822511ba27cc1f384ef0dba50d4a57848d00625382119d263032106c62a5854308be21720cbc2bd177e3ada057c8d5015d038e090854d208613ac35680e283230a3c0c88121036106460cb8191046612845b04233832e02d490c8197078206420f4c4a1150506460cb8125008a08cc12e81e905da0dac2af87b30e5a0644080856c83d30974119819705c20114176836b107a07a2176c49d166d0b860228b6b1686495c2af425d8466049451c825d008a28ac4288a2c846747fc092825d032e29f4541873b14b9065e147823305c2065c24c84a71a722d520cbc2e1024a065c2af87b3068645ac15a8e2728c2015a0cbc2e10abe1ecc401872d0f6208cc147854b08c6049432b804517a24a4404a923d0dea20842cd84c1032d0b8651882338466049412ec395068645ac15a83b88467011412e82ed04660b8442c8499051e0d3669c88f085c3297c1478369094e12641c481db0ee2200c40d8a6c8467011412e82ed094e1264546828f046634e46114233a3ee1cc43a9809906d23b646e582a306960b8411942ed980e2f7442c8a5084bb011412e82ed23fe1cec52f43378962) (ReplayFast.packedGroup 6 0x2afa132c26517790f56044860b0a3216b431d85bf07aa0f8c556463b800a10bc1c389648c4b0e1442d460ba686182a30dc2911819182e148860b0c2a46ac61a460b8522195c305861d1e0e32e2305c2910c161534002812121ca0dfc93f81a101420f9c30d461d8432210c4e8461b90862b742dd8b988c170a4430588471826186c439895c8c370014617852713b5182e148860b01123c1c30a8c132356393230ac29112b9183e78380048c170a442fbc0c1091d17ce51d836b293917c615782a316f517be15782a313550e5e002898281830304423800485230e5c14845e5a2920012148c29121762a7a148d4ad0521177e2ae94b707a90a469a18005008a271c6d780050b7e177c2f28fc518ca0ce414845e5800a268a148c9ff0c120a446b98ed08bbf00144db45bf800a263a2dac8a90d7916a693580568b4313fc6698ddf03fa376a08cc5e90962085c1ed8119089a014c0018fe9124251922cfd037227206822cec61512264f3c34945978a9a2cb21cbc39706723f14367913722be09d47884167809e059a2cac4ab09422bfa1cec2b31ee50c761b0832905520e9a167cfc50c7a462c19d86cf073a46ac6c1831d0bc60b3a2c8d0372272066a2adc1050ab5163e0a591d9004d0a7614e85bf03920d2c04f45158a2a07244c145778a4225da2b9cb8b13a515b60a48f6881c7038c8f7455b821a27e22a0c3610cc514c600089c68a2b088402b89868a1308c4a488b9c89df1fcc59586b489b32b146408aba899f313c61b44cd959a4a1c56b44cb958a1d1c55d44a39836147c6184477a89a4b3223ac36b0f664b443dd43d9989e2e6a1dfc3610526469216bc3291e7a2962132c38706c24a4c2cf855f04ca1ecc3dd874b10061de49ca82d7243d0ee624c881a81fb0ccc07e409f86de027a0acd2bb02b10b661bc894085ab22ac10a42c9870e11da14cc37908e90a361188b9280f308ac03c426b82d20002110c2d1053103ce16880f2814b0294110412385a2048a10cc1691715065e1598796811b0a3416c4005811a1274002411f906a4252046c07916c20234002811f00f22d540c8c3db03221a3c2af41918a961ecc39688030321044e7258112811b047c002854b0a3e022404683be800b01e4002811f251a28c2057ca8314e2292a03cc079000a02bc41280af023e01e409291fe83230d3c4104125893234e448b40af800a0d0c08f8079024a4a340c8952f0b221a7435686a90d6e065c32080af07822e7a0cbca7d27ea200478c8f1526da49f45258a83056a177a0c8c005023e4a3416440798322049403c8005068635948fb9369263a1cac34e85fd1e323c549b681970dde1ba42f186b724fa31743628c4b258a2ea20cbcbeb18b506464fd807980f2001408f8045251a293c2989332824b06440e48125000a047c9468197043201142988a1d172a02d48548d70843309ac002916b008a047c2988005251a04940cb834307720a2415a807914322bd455c80990392457410c82d51cd501e6002834300f21a741ec880b27e90f663c883bf894e157a1dcca1513f62b2a0cbc12516124aa4002811f251a065a135c005024a01141a190bb04d64ccc1f242ed9c0e3cbc013411f85da047c5b642ed823e00148db82ed292228c21b8c0191815047e08f8005008a0dc41bc8c971bfe07245ff4371823e00141618a8523fe129c9b4869d2a5e3152161ca8517d6323208fc0050cca047c16180052a5e01141a185e90fe616a42bf857d0d3a164435b812506e21bd4400880b1e2a1c6428c808921760ee405a91f7077e49f454643bfa152360450d43b9a17617a425883bf0cfa0ad432a42c3800a0b0c08f8343003229f428c808910de31c41c0d46d1efa028c43642c38586524416442c3808a0f2c5f58c04823f0014332811e854b00645f8428580322bca08fc1250a4a14640028343008a0a9404490bb1102047c16182851e323c5441b936d24fa471409e86b70c5e144c7cc8f5517510b0e0228be8823f047c56542a58a4a316c5f58a6c84d744e4868818c828b0d0c0c5411f943252445774005823e00145a3411f800a051408f880704d508d600c871b1031047e002814518490016002814516c23afc1b3811f000a0bb43dd877904030ca490f41b18406080469e411f8772001611a8b8d0362047c00287130d3a04940a28af7070e128a002c145024a047c57b838709ea0d8c0b482a52a463bc40028c79058621cc63d42a5808a05a40a2811f024a2bdc1528125028a2bdc1c386a509450a961c384f506c6548c778800517f608c44398bfc823f047c11a838703620a9409083d8823f08d408f82a5028a0e04151895f06c60e1c1d6877110063bc46f54381846a0e1c0d8811f054a04841c091e30a7a410c34e84a38546464a1c0c2a3094508d69828234854b133408f838101120a9428c8c8917790a961b182a504c6132a1c0c4cd070e047c0a28045099e31d45fb83810d4a464c14691ab1769133e0a284bc899b049458281250a322c0a1eac519162108d60a283d4823f04940a28089099a438c3b783a3008a04940d88145023e1334871876f1e323bf409e836305463bac0908bfd067608d486881c9065239aa266c2a3099a0e240ed876f1e2a469c35b833b25be1ba2266d3051601047e04482a3024a0d8c0a2811f1dd612f628c8c6a823f022408f873b0942)))) (q (q (ReplayFast.packedGroup 6 0x48c1088a43062614240648005026a26e40828dc0842308c428c8cad000a149ca48896c81e708f40e7936d017e1ce40798211044204d44fc8dc11b2a05d45e7421194e21c6c253936d0e721cb41af873d102a0e2c380862f04221264002861f076a0adc341446b812a166c43543b5877602fc8ad86b726da1ce44018a61183a42542f4833b28f10d7e0108a9518f6318418991f7187e0f0c5be40f39006146429380f3195a001443c91a112dd08f60e7835f047a2ef429389b6847b183c11e435f839e0d7c11e860f04420ed4235808907761c6c2538c2f091336dc62a446b817e456c35b83bb0a4227546c88716876b183c9b687391006149c8d089c686bf08f4010860f191e00842938a00847b0864060808904220d7c32b800522de08c411e838f0a322ecc45c8b9d0942001ca6493951fa6499430686010d4216e43c44211818202249b682111e3200143b792d5019217da11ec021047a0cf628c8bca847b00845388750842308645388930839f073c11e8b0883270dcc1c6855f1fa649943d986390c6e1ae439688031042064c84a84c1012a1a8c108423d839e08f4656846b03820064551423d839e08f4290898e847b11ac19e823d0956073c2ae82910382157c1188a130f6647ac39688030bfa54740d283b5212911ae0e78464867b073c19e8cad000a11ac0e08a97157d11ae19e8cad000a073c010849088cb0084585433d839e0cf40e08519157d0cf60108519162508f619e80210432073c11e8b01158e265c94387bb0ef251442358a27251a2ba211ec1c1043208c44c28abb24da08f4509928d156d0cf601081cf05f61ec43d98f1510060cf409181c116150cf60108465067a4664244433d8042210c580423d80421a3412441cf839e0114000837b024603cc19e85bd00024db439e88150a321ce4022837b00420eec35986d9047a2a4a19ec1cf0b76048a0e7c1cf1786073c19e8cad00322c9a19ec4ab067a0fe62af83e787461ec21afc51913710cf60e7822f80422f120e7d36d067a1ce440181cf0e3612641178e5714e60db440d422fa6da1cf440a93a106be08bc01086fc86bf00141118cac867b16ec0108c9a866700845464291a1ca00120e7c0c1039e2a04044855f0f620e8c11880211776210c5eb424986c2216a0e7c0c1043200849b68a71017e1ce439e8803102a16ec044871b190e2fec4fa891f22b647141b680790d721aec31b86f50dee1a8c3dc8c148043073c01085a9049201141bd81cf09c6092400081cf004208c430a8385052e0a447f09193094e1a741a0940315d90a46010833c8493008412485a9039d09260e791ab00420922134c9170abd09969b980fc839f0994134804507424dcc00080fd86f60ccc6bd80fd058e42fc9eb81ce84d3008460280210522395c2af87bb0ef21dac01089c726c209a40108ace84d30a441c3826886170864185832306be2712185c35f15990a46010829117b909261248ace84cb008411883e7070a015c124893f1df23f82124c3e700421292069ca1714e22972010c30b04ca00844398a9e80434d0c1fc8265004214841248e408043099429385210616008404480d315090fe618591ab07cf0a449a1895c86174d0c1f3826506161afc29094bb195a132a185c26504320fe41f3816900420b4429080891f9e0c2c2a584c71ef6253c760430b8a4e0c2c50f43f984ca0a4472f43e7852209941eac521195a32e2132d34304c90b9e15486f0824b0494539426585ce09941ea91ab0b690f560028cad07aa14644af8b0287ab008400291ab019a36546568519062602fc4af8a4285cf09941738cad000a17bc1ea85be85cf099401082e71e7614442af87bb0ef20d841688a471c62487a173c36100420f9c2d68ef90abe1ecc39688030dea1bdc34e85fd05ce12741fc951d034a2bfc08080930bbd0b9e00285190042157450f8a2510860b9c50d45ad86c200842d643e786c2182c77c855f127e1bc41f3460b86c216b61c3831310b62a2a2abd491132114464b4899507f312ac15786f10abd0f9e512862514250996148826523562572132c29104ca32b4002895284cb0a4401082650c2a0db4148861b11b2157c92687b30bfa274c1b688030dea1a742ae800505cf0b9c1f380a5010e52d2132c55d127212ec132855f0c3a210c19d87b314ba518470f426594ce127461542018a32269400c8a04826f0ca41d74021a686008207ccf9b0009008601080f90c1608041328137023219ac04485210b7d04de0028219026d09961008005004203e43058265077646ac4db4201804203e430583611e0e46ac10c8201112e157c3dd877907fa257c4c2420181f23c1c10c80212356182c1dd895f136d008607c860b06c2008410083f90b7e0cac26583af0ee2200c37a852b0a421a74576942b0111132e15182af15650fe6002860b04ca17bc1eacf3b17a509961b0832b085e32741fc80888403001410c90290bde2f4c09bc397260a2632010c0f90c160d841bf8f0724fe086448b855f0f661eec4018779026e00841fe8597099602841f34137922e157c3dd877906c2080207cc2d104ca155c3668847018200142a78fe706a207340ce9015026e03e4288430b86c20e1c003885b23423232132c0890c1609940028519160610bc4fc42658c160f540448f0723560d8428c830b0abe1eec3bc826507fa) (ReplayFast.packedGroup 6 0x1dbc78a86ff0d6e035c7da919308be1a7400842d98232306a111c1d10096039c10c838d0092015c29085270a5632b46178c550bd20d8419584b127060f8431785fd05bd074602480570096039c29381d10a56008406782190a4202246568b4f057a32e475e8361124e1f0c3b89401285507466468541185d064e6188a5f110e306a087c527071a30bc7208a8481cf012c024805703a2039c0c9897724da27b4a4889f9021e268c1118cac821f043c8ff89fb26d217f424c849713c1088e0e089ff13da0f0c28f89e08327012c07381d10092015c0108005195a088c8b780cf05b2118c2a581c1151624f4092819285b3157448b84bb1c8618d4475926d1515088e0028cad01ce012c8b781c10445048e8b7800481cf0744025838d0092015c168812313a625dc14b80e724da3b64a838b6913da268c25381010ab6187c67a89e08247012c024805700f2001465682d906c2198c14b83bf0ee21ddc40187911d7e147c28c8123114a2a1453c83b914d90b660028cad14be23949368519184a30bc2a5819309320d3214ccc2724da29820e8d1b70096012402b81d10c1e274c1b08297077e1dc440191a113f21bd437b88a50d3a17f424c84a7263e27820e8c04900ae0a642b982d503a10a6606080890092015c07c82210f761de41df848e84433afc25e40dfa5160b62025c0210096086429380df0a4202240858333110e340206fc0490096086406f8299153d086e5ba80191935037e010804b0432037c10d81191a01037e025802101be32b461b8c9b07c62dd210dc04b03c3149c085c021191d040e01088fe81bf1484025c0d301be012402b822105a2001402581030a960ccc1a1916f024a157c3d9872d10063eb4410944d069d040e024804b072a037c9a7800506ee015c656851906da08841688021152a0d0c8b790c5194a12ac2af924d0f6617f47d68247289a0b9424a404b81be118c024805706da088401080af07fa07443b88499100613241c2829723261a8c350836d07fa1dc43968005195a3b743bc876f10b6074428c8079004225540258a9481bf012402b836d044200840608397011201e41dd823d070a0ff414b81d110b61dbc3b887791dba464c25081e90e5a1a84351892500972da4948810b02060b7404a80df01aa1d8c10d86130f961c34387875d03c20fdc29a84f900950eee024805705a2008406080890a320eec002836d068645bc1f3849d190e12ac2af87b30e5a200c7d6927908b311dc37a43e780422a0c4218aa08777008463d849d15290e5e010898124da27da11ec02114d253b461684850349088611080f901a508860248057004208843078a070a324684505880d05b21de44ee8c7d1e0e26b2110c04900ae008406080890a32281c63d84a103a2234461f41d1870a17e20e7c8871751047e2958a6c81e7008460340e793fe15044e340d380422802057c021186d01260578abd015e039c024822101e60e9450e80d3039e32b402a81d1110e047c1cb89fb131507466788557130d073e05780490442073c07380f3143a034c0e8823d279237fc2908514847b0adc42041d18a42259a079c049015e073c32b823d07760e340798cad03a103ce24e838d01e63b6409143bb844200844cb8ad915d21a34720423d81ce02bc50e41d195be3b6455540f38a422622069c219131a49b44c3404981ce02bc0e78079000a32b407980490192118c32b8a1d02462b7a024c005195a01e432b80c9009212740918adc8093286c02480d282470e3414b92d507ae07443b886b90d7613dc8cd87650c6e0842079c005195a039c05781cf0042289c24e8b0101e62c4c0918ae90786147c57a412380421274580868d052e464c7f08b690d3a129c08092ab15e903ce3e3800481cf02bc0e780e701e6048c11e898f076b046408f423d815e33f2118c51915c1048e10c898d23ba0e5a08fc52b15d903ce248898e81cf03cc05781cf023e0a440738297112e2292073c00506fe165c0498121251a0a441c68add09423afc7e987b50e42039c23780630479047e0028cad1e0e001428c8af91d7e1eec3bc92d501922b82079c465015f03cc1da80af1b46047c656808901822904593888713f62ea208fc521136d02be1da80f3039e001465680af0462047c1b681b707ce1cb44018ebf0a3e157c24c812310362ea2091c231147e0c4c06485f2823f00140108a4b024612745dd83c30a3e2eba057c005195a0ed407981cf07164db453880bf0e721cf440a851f015e456c38086bb0d7218dc1dd84f70eca1164108811f0c3e21540648a5a823f0e2c538936d0e72001465680bf22b61aec35c873d102a1c0431b84f70eca08441dd86b70a3e047a108c8030e5a0dcc9489095247a1e04235411f94d64ca452e40af8a3e008438d8499015e2a3469c8c5c815f4db439c880314e200840578211023e314a1dac0f3039e195c6d183b50996129404480c109c6046459388b51752129c40c44e39b4608ba252c4e3094a0464290851f1365138e0108521137d132e0798da3076a32b41178f07094b08644da83e71d7d12467838218876b15340028291024232b41bf81a101420ed41f3855f08de0ba40c48e0720a90ed6010928d052208c45d28bbb06da246c775435f804224342af423d83120ba2108ca7100420eec61641238042292c1898ba481e7073c11e80f30462)) (q (ReplayFast.packedGroup 6 0xabc7ee83ae81a702bc00080d30a4e037c42385f107f6323206fca9f0001034e057800101a6211c0b4802118120f8c1e340d3800205a40108240818f034c063801100020864057836106560e1c90f876f085e098c04480df037604644188f991066341206fc0010432031c05780d306560d8490f87770f2204641af40d3804202bc1c3800106560d8490f85270ee21e04647801104c60aa428740c7815e00041958361243e1dbc78a80df234e1adc9c1862f018e0e1c8dc80b9193a04f421783a5043200446568089288a068c34c80d30582123447a40df800202bc1958361243e1ddc3c881030abd031e05780010a4e10bc1d28cad0be24b8a057c0af06f2031c8d88010818f02bc000821902d2149c1b685210a56022465680df018e039c77c855f0f66200c37a869d28560a1455340e792b6006455640c7815e00042908cad043202241b6837900ae004406380d30f6220042af86f50dee035e24c86c714e5031e2938c8d0032031a069cf151e32153c3b68837238a49f405c813d0c5e1adca228699119e2e441d540c78a4e2db2057c0af0002004410c88bf1a9204641358b4704324f240b4807b183601a4a6840af87aa000202bc01100ae348405740578002008410c8f070435000600080d68097157c3d886570022098c1c781bb1032268a000c0010cae031c02580d310a2015c04486d501ce263c2ac816320a60aa423689f881cf129c25083610022098c00386f50dee468472886a30d4214bc3cf879d0f9a1fb4360856f0aea184c151850e80af012c063805701a6214425384a10002195c28c80e713f204644f040e787120044131882913420a8c0ed93211dba0f5c3b786a30d42180c35d8f1510563dd438040d38002004469080d280af00441cc8001018e012c10f88bf04b20acc16a855f0f623e9407380c913110006063804b000203e40c48389034a048c2f780570ee2200c0db88a526423b748d08499094e1a742fe8a05263e27a20dbc3fb018d0696000888b139506260258f3b0096031c091895301f200440c48839135608d44ca80df0306080404441898096048c278418386f220ea091cf0701f3031c02580012052157c3d987bb10061de40c180f90245060e0c1804b1491060e0259029018e0004008818313820ac419c92670452261a0c1c011043e012c06390290abe1ec41cc818305620ce47d28229132a210c4c641838c3a276a091c9cb1902271202bd41900ae0eb207cc3890639035e025853081a7012c4e940c781a6012e02580c70c1e03e406b80750022001410f837f00f2226c185827881f3035c00880050646039e1c48011043e0dfc1cc80f90566225c7e9862f073a039c82681e503ce003444a825721c103e62ca885081af001478380f9000a00441598323043e0dfc03a839901ae08c4024c1210b2e11bc02482e881f300440028323043e0dfc2f28ae715ba210c44d8ac8818f00840258011000a0c8c585404b8c1e001400880c7056603e403a838f043e0e647d287b100960882063c0f9000a004406381231e7a060a091c3f900e9031e07c80c700220e641c78075000a087c124804b0246128428c8c7882470044a7f9293219a18bc05c866c818f03e41c78011000a035c49c855f24ca1ec435b8f19106e04f40638bdd0022001407c838f01ae24e403a855f0f62499478c88370d6e04f406381b71006012c7268843116503e607c802111de208a08dc21f07323f0448280e6821f30649748bfc81f30014008802101ae30da073c2b307321e3c1ce40d78562189a02bc3611335012e002837f0b2e028493f812105221534008821f073211bc09d89510d6e062493293d900de0acc4424049a7b20622008c0110096086402485210112149c29581cf01f10126111804900ae043c025405780960864008804900ae039c06b81c106c2249c3b887770e5a200c3c891550a4e290c2af852b0932046a073c0e70096149c10c80110a5603e408c8ba881f300445de40e781ae039c6568bbf002222c40248057219a2e6a073c5210097004402589b700eb32b4002404b802207340258123136d012e00889b701f201240e683950022015c2ae804b01ce22c41a18075269e088c2af87b30e5a200c0d2809322ee52ba03ac0111162012402b855d097609a470f87b10f663c54a308074809700440248057004215745eb8a4b009612ac2af87b30e5a069482f809317764d3ca5785fd23d5073606b80e701f20124008805703820e240e6822308ea157c28f84991a722ea2111c011148107360248057002207349368bb0839b012402b83c110a107060088b9a81f3004407380f9136d039e00885191779035e008822e80970044010833c8023012402b82d100960e340738169043200441ca80d703821484293852b195a02241f884890a96131c0e688130dfe1adca108ec10d3a088c536936916a9088ea1b9453042d073610c872d10064554536836d066d0706024801101ce043e10c854f06f2067c0e680a307664d3206bc04b01ce012402b80d7021e149c2908cad03a207042af81251515074616184d2821f1ec43d98f150e5a45546bc40d78092039c0088cdd0431004602580e70432012402b81d10022043c295852103260d8449387710e5a200c8aa833714d900460e8804b01ce08641c6804900ae088c290852b0112156416c8927052e) (q (ReplayFast.packedGroup 6 0x86003804b01ce015c01080c71cb22d044fd81910549031e0108057093a039c0258007000212ac954855f23d6266c59b87b30bfa1cb440192792522425408080930d3a084c1ed852b028d00860108057093a039c02584d1000e32b446d80c71389015e0738057000e00040088a57079625bc255855f0f6a1c8406f402181ce001c000802114b230644e692a911b62d0a073c0570096001c0088005108e0ddc15880e7218a03cc4078ca307ca1ecc0c884cc81e7001c02b800506ee004415880e7218a000452b87571429039e02b8011000a0ac41bb80070002008452c8c19101e12ac6c7405780961344003810300ae042c07380f901e6031c65640578002040c010800714b230645f289cd2552127c10c80571959040e003807900ea040c089827917c5044e081810b093a01d40258007095621d42af8bdb0f661cb44019279212a040434e92ab0a3e2f62085c0070002295c4458a4c8207012c0038001002200842ae8a5918322f9424e84ab23d60c4c5fe855f0bfa2b643d9872d100611bc0a792792522425408080930d3a52bc109853f04b903e642c8beb17c503ce59988751681039e10c8e5910ea2702025c007002202bc07c80f31816039c1b884ab00962cea07cc0070002294c3e383ca81bf037c73880b90c5503ce00385270a3201d465689cb17d6266a073cbdf10ea302a06ec007138d035e0038bdc818300040038a50815f00840038c0680330db41c488e6800f00040088007015e030400c80d7195a022406e80e70a96221c65387b30abe129c5aa8859077a064a073d491002227e429591551caa1cd46a4880d056a48f42fe8fe518a9037600380c10032035c0448cad01ba152c65387b3024a157a06ed491000238fc8aa872d0f66074206bd4910a42147c4fc819113c1031e28f85210022031c0c889e910ea12ac02589ce818f148427a80110aba281443a84ab103a012e784855e80330304057800700020db40638cad0112006406b811f000225cc29284a712f2157c025854b098e1ecc4b488030ab21bd47da869d08ba3b042bc40d7802212c4079852701ae0f6ca1591fb0d5a1aa406e8c3a81af000454240198002035c29380e701f214ac517801914e903e6000942b0d3a1fa47c586f481cf000416240d7800225ac00c897e818f00042bb40c1815e001c00082190182022428f80c724da277c06b85e901ce0b5439b40e78432039c06489d081cf086416a952681af49b410c8001002240a44fa87370abe21d43d98d0f0c39031e10c800112ea25cc53e84a1108625ac4bf85e92a4e03244b840af800e008407c80af2922015c044810b110e349a02bc0210a42147c5928b2313d6152c24c84b107b6157c0898a0e800f0014003834301cd001e0038057018e0044002884702060acc30f80d70712466c23a862f1a96157a06bc0d70322128a081c0750a32040c1c4887508ea157c0928c8c82070dac03a851f0022035c2a58191184212ac2af87b10f660e8c401882115b61bd429e8e4b09c2053c34e82e081af303403a40c780ae001c0028011018e0ac41bb8ca3101e21f486287b30b2a157a063c00700ae0044002821f018e0acc08183890626466ca4684750dfe18bc2af86b7112e0e7c1ce828303ca035a081c0050022001c02b80c705660dac03a851900020a64403855f0f661cb44018da708b25472063c0c7071211d413440c78aba24e42af87b328c20cec9c7405780ae001c03a851f0042031c0c88c5c818f01d428c810a80af001c00280010022008424e8057047a0ac41bb880f10fa1ecc17d8c8680af008447782e70abd001e03a851f000a00440638007022a224400288470002004402b810314d9015e00080570fd2214208ac005108e00044d7400780ea147c28c8011000a211c000802114ee2a540818891000d040e1ed82b3042e17a4258806f0f82429c2264007804200045348aa1000e0abc2af87bb0ef204da063c0750a3e00140008011018e040c158837710fa431436b855f0f620e8c50d88431449040e03a851f018e0004081811514b653f44284115800217a41e0952714bd040e03a851f018e0db400086d70abe1ec43d98f1510061bd434e833b0dd21adc8d38a5e81a70cec06940c7800200140108a7703d20db41f3855f0f661eec40187790dea1a74a9780c714d103e60008219072d03ce000897681cf3d8c00840df86ee2f347b140d78186065a069c14f0f460452063c0010022008416b8900815f000419940578002297a003c02108110006057800104d6086400880d3117e035c00380c70a56046472e873b1669001e063800700020864008818300ad035e057800104d603ca02bc00104d602bc5ee4007800209ac0578acf018e0044000821901a622fc32b80af04d6098c02b80f3000e4e54290869d011250ac72e8b391196206202bc0c70022000410c80d3117e195c057826b04c6015c59c88cb1032046472e40c7800202bc13580c681a702bc000826b0a4232b460280191671031e2938bfe815f000406380af0a42470c04440c7815e034c0638001076a0862057c0110002034c32b80af06c20cac13181e10712249c9c1876f0ee23c5440191a70a4e16e47a793950bda166c350892b0f11034e06980af0002037c49387770f221dc4401832b071208647a7939501ae157a06fc021000202bc64d81030656) (ReplayFast.packedGroup 6 0x49f48e286bb0a061da404283c480b30164853403d802202240408001007a30ca025c011011248140259202807b004404480810022022484980110112482402a80110112042c0908713098e0ec48f78a9d01ba50dc1a9803d0146040c2c7814b00a603fc36f8512821700040858ab1163a2b5458782a308d903760008c3306ce1a7408780dd0de9043e0008ab1260a2bf2085c0dd0002320c6014103a8da06147b080a3029503fe2a68121098e47bc5d6862110de061c0aa800281f3000459f88a316f103ce0008d5d1699039e000864c81c70004a6740df800250f2048c00118b10156008808900aa1a5c1bf86d502ae04ec49480a1033d015600880890daa0152040c54922890156008808902b6033400880890d2e1fdc0a5892904760dfc0ce805526ea24ca02ac11d022222da024d2bd0b250046000801123c20202008c01123a2012404891cb00aa01240488f07002203fc1298bdd159e2ce46038e9111f61dba048c04904a601542a4809101be039c94290311cb614f40718883159e301c71983a30ede438c59b8b3b07a22cd2073c0550122037c024854904a6039c9428ace81cf0e1c08783a30ede2004a7c82af07fd037e00888c7009200440098055159e3e740508697121e094c1c3810f0732079409d8f170d6e0a241eb409197ba015600891d10092094c27a80552062396c2b4853d0966038c441809101be039c28d80f9080e201438f8ae501a1039e07986a501cd03e61f980f3989a4c145ab40e781ce0a8c9908c5c81cf1c0c5af40df809201548188e5b0a7a15a425980e3185e146c60d409180920154818801106fe243c15983990676054c58a818a80ab01242a4833b1cb615a429e8091024201547cd91ef09d6063457290d68123012472d853f0676152400880911e0e51b47bc82c101be1fd40c6818b1bde12fc408858d092902460248e5b0a7e15a419d801107324584129854922d203cc4d882c101ce1f94895811d02220d4c1768091017203e41948e2e81f330dc07c86b7063e04f408140f981f230da073c33b07322b94803904d04fa3dc47b787f30d6a47c437483190315037e19d825301be042c07383552255042e19d839901be09f41418f711ede444435a86eb0632061c0c5811d00ed03e656f927d01f2204a081cadf03561ce407cc803116646847f18b4881e7243c7ce86970142005c17640e7a8da000c03b81110319037e1cc81e520ca4f5a024c001180601248e880108093000419d801104ce00141b684f5004246ac75d8049117e037c58e922f0e660ca445183a9161e1dbc08c93c91e2a469c27d86b71cca333420340df800246ac06f90e30ede0e8c64c40df800222fc5b84049802200140108049000201e49828c6e8093000413391ab1d760acc06f821f06fe0e6402440df808a0c7206ec001101a1de48718b70808b00040228770818f0e2409540118022031c8f08b8f01af19940638549250a035c06391e1002203744338ace81bb47845ee40d7818e094c8f08011180d031e0008011287d03060008080811b0004601404b86a24c22008c0111cda00045e0804b052e0044046930f0002322c1c28892811b004404686530a6e481c1cd85f5261102be0008c8a811b194c29b920729660cec0a78f0505d201340c5407980022dc2025c0010022234461940459006320a008c045009601e48188e5b0ad214f425980e300222afc28d8ab880230044022807904a6012c8188e5b0a7a15a425980e311060a5c3468e33232613545814079808a01d60008b068097011400883a505a2012c09080750fca3e6c0499017057a01e45628aa30c120cec02a818d09b218a401881dd194101e609087e50126094c7cd92d51b621dbc3b88f15011a2acc8cc8ab480eb00041b6935115862c6c14b8f9b23de2ac40498609045a06f2025c045157a0044022804b04a60efc3b787711e2a200c8d08b1323322c42025c00126a22c3c56186a5052e0ca44574045809601e403a804480f3012c00883a506da01141298f9b177e0e1c1d6876f1e320e8c5bb81a880eb40c472d85690a7a12cc071405582421f9419d805480970db4008804500960e1c15483ad0ee2200c8d08bbc80970e1c1d280bf052e012c0498f9d270101160008bc100220db41948044809702fc14b929f1d8900463328075002240c472d85690a7a12cc071804b185e1a945cd8c2528222d1a025c4b300f215241bf819d0202012a03ccadb0a362b82025cb9b185e3094261804b271101d68db800480af000405f8bc080ab11bc239818680971a9432888030eca13742338346802319945cd8665009600841b68ae704a62ba40088d8715b9012e332802104a630d49d08c36808b0a5c1c292f126d9008e0008bc08043000401140119e0e2efc15e86fb019a033c1ec88a11b49001e0008c98800b30cc000c001008a3cf40084001800e00440108001056a03040258219000a47fc98e85fd1fca3972002c001074a001403a80550182012c293821900ae001c59d88870a562cd203ac5210097001406e4001800e02bc000805705fe012a02bc005195a148406e404b800e0532000c0af000a001c000896f149a08641c4804b14560a8c39d93211dba1264253869d0a4e17f4527931f14a5012e00380210cae08ac13c8cac800b00840088005114e008403a80790cae001c057827901ad))))) (q (q (q (ReplayFast.packedGroup 6 0x8546b4876f1e323c5403f8aeb2742075c0d3927d174e04f435b8861189a00b47cb8be680ff08741558389141a01fa10ec2ab0cae02441d282bd043a29b215ec115042a01ec0338ce5057e004c16042a38712548c5aa42279e0e0abc32b86fb074a0af4151421d844e08720b6c09107121514671853d1042204c39c8771238a49f40d394f929ce18bc35b8289064e1ba4341869d0b3a4dc40b68214852f1ba456086ec8493007c62b41c1827a1adc43080888117022c0e042278e5a1dc426b42218ee21cb4536821da07e312a0f3c101228e270a0ebc32f01120e3c9348f190ede539a0e7c5512025072e68884ff19a9057654d8a7b01322d8a0adc53f0ac90436197832d039d031e12481cb03b60434110406982b6488202bc5dd0da6190c0f385d4808b0aa402b91ab03460cac1b08263070e36f4811885f0ede02240dd8069000e02140ef8045023208a202bc0c1011a015c1c380c71b7a1dbc78c92ca818f0a5c011406981820234048806902d20304063807b19ca0acc1718ce103ae43542d381d50afa494c20a40c7851221cc1c386690ede3c6478a8227000d00b632b815d066a3cf4063802c8287030401e407fa5ca2baa014c2a900130e1c1b38f1f25ca0eb45b48edd23261dbc3b885ff1e3206ec39681a72522050c0a0807f0052002438a87111de2087422d874b0eca1a4416e871c805b1c940168b5e831f063c4e1927885f701cc03d805308990bde163839111310bb68b7802085cf515c7b68346818f0e9432b80c685cb0b840c48d4c85c702340d2c1c900f1067e0d281cf06ca067a0d2c36106d606920f0c1dd013e0782170c05700e906de05a81891abd037e15480de83132a6c0c481b6827f04fc0f042498492023214ecc390636009a135cce504d636c211ec0c120be073a11cc2b31f2506560ca8214846f3e847d341cda28204d20cac13516b1027e0ca822b007a08dc0e7819f243a4a0c14f83630e620d2c1c38389070a1d4c04f8213039a0a3411c926b047908de01e8005053a02120cac09d0456030401e81a306d20b8407980df034a0b8c0ca87310ea608da171c2e3137608da170c329034703040464189813a02640d1415b84562a6c04c8a6a821330140828108829b05340c4838d02b505361c4838502990b7e19481da85a70b4c6608da103de3672169c2d3197a07c465d42d384120b4a16dcdf92a12536468442d985b210cc21884191a6d0b663ec843708423ba2162c2c518e10936126835c85af14e487342c386a24b0a0bac2c30846109c21a4171870e2da20b7c17102ea05bc66842d58aa2143429c9144858b31cc31a8bb08587108c1618429082234da161cd2f083a3b5a158c3d9099e2e92085c6b105ed00961c48025193e1dc434e880302161bba084cc0502122a4a152d48d0dfe16e41b99321075a3b7435187710bda1c3c39688210f964a44260861308d21d92151c0cf0f86385a045c72513d500b60168a3101160df401c8020811700b4518836707120e945b9808b037a47844c1866315460abc97483d715521adc8fc8335073222b416090cf00ce0cbc68a408b96e60d9c331802d14620e940448011055653e43b78f19003e266419a808a805b2dcc1c482a3011246648d387010d721aec3188b27066a0d9c1c483a505820aaca7c91931dba1dbc3b8869d0bfa181c30281bb0e5a1c3c93c92910efa0404049802d0602214c70742a386ce0e2440b87791e8d022e04594f8827f28c408282a300f20a9455982b10a8a46145c4838f236a2e0409f9058856328c403c82a3054a2acc08282d102d204d45bd94570a3a14a43958b8116ba3c6439286d5171220dc09e906b02e224a42209046854b40c41528aa71462041416881690ad212cc05a812d1a9e04d429191b5155d0a9681882d102d20a942a29141236a15a429e84b3011204fc15888271d8240cc56842b1816a28c46aa852316a50a965b690310a522d52151c0790aaa450416d851d0a462dec8188b568533181c5b0429180460ad4010428587260dd41638c4105f90a0e333923c84f3020c7e1903884d74fcca2942699aa605dc6bb426784ce05e40bb8cc484cf335c0ba8dac83733e8c0dc42618c0e1824554425d92c62bfa12cc44b2485095e0bb823084a713f471b400180024d42124c001152108560008214848300045f7423d80022e1211ac0011d0508c60008532845f00044d4422d80022b0a114c00118dd088e0008c7684430004501421b8002324210cc0011445085e0008afc8427000456a4201800227620f4c001185107860008b3e83bb00045fc41db800227220e8c001181d073e0008be0839b000460b41cb800225f20e0c00113cd06f60008ab0836f00045b341ab80022d320d2c00114c9068e0008a7e833f000452a4197800212b20c9c001126d06460008bb6831300045d04183800227f20adc0011891054e0008c84829b00045ea414b80022e1a0a3c00116b504de1c7891110261ce493e81a70d6e380a095c12b026e07c46f484fd1d8d04ee005801704c23c1209bce8709fa3782095d0c31cc90496026930c8247030c6594121918633ca08fc3891d0904760589240822b152479b803c82271544964410f920a24d4141410b839624b2081c3a1223903fe1a890dc81bb014c20540a38a924a6a042c001151102061c481d31aca3c6478a88370eda) (ReplayFast.packedGroup 6 0x4a8217bc80505db0bb471b82611c590bb614782bd1c510b9e53c92e915150b7e2a885690aca1104799415b8a76056a129c2531ba90b7620785da832f103c0cb401b885a006a16cc5d900350af6215801a80d701ac00d42ab8952006a151c43300350a86291801a853b146c00d42978842006a147c41f00350a1620d801a84eb106400d4267882e006a130c413003509761fa801a849310dc00d42458862006a040d0050101051e7d0814684830e6c14e423d86620bda11dd03f047904ee1bf813a8247048c77740d784c6035a0efc86703bd08de2a487e500663cc2113c5a50f5508864139032843b109400d41db83b60a3c1174201a0a6131c5b241e7a9e24c8a0e3c529003504ce27e84fb1bcd03d66f284ff1d610346068890b01ea04cc2298091095e41e2099c40d06721bb207ac3390ddd034606886e10632242ca02803f0105034619c890b0bd21ba417c81e71ec60344947807d220e020a068cf7903ce0e4c8d98f63016a1ba448585e10bd203d40e38133038a03420e3c1e7072646cc0e38201026a1ba417c82848403412421f87c4838f209c0e341e78bc24d1c37482f903af242c0414133a2d60be41c98f63239e4494314813306aa450461d853f0bf609d404141c781ea46dc3ea81308383098412e405f8ba6017c2a88f8c831f17bc4ed417585520ab414a8ba282d7101c894818b262105960b5817304cd05861a28457003505660bb81791b82448467941479f1241fc13e4115873e3e8411b829b06060582087c105020e2cea085c85304b501b6036801a81e3043416f82008123115416c801a81174754087406980ba429a017c45102ea006a016c4150035009603182910716126414491228037009460d809100d2006c017802d14da078ca8b818e80d301a45f48159003600b48aa8a6c80d303c4034801b005a29b49488093067e022c08a927b27a247dc6268b5719522eac9d0810b18bd045619f802d14da006c9488093005e08548fb899f195226cc9d089e902171e0c15b861f01fd022e017808b01e202440168a6d003649ec3928c6081e300b4536801b1ac2042c048406980360244017802d14da262c8aa927924f62b2c080810b15dd006e0ac809100d21cac78c802f005a006c08a94050381006e03480f1028e071c1ba833f0daa0b1c376849b003653c42e381651f86136c2f541c7812201a4017802d03832b2ca8b81e7038d03c6034814706721b5437686e90b4603c489d849b0036171c9a382b50bd503c636a90bb012201a43958f1917e620dc09e886101e1051ea028bec80d31cac78c8091028e01a40ac8c57022b007c0e04069812200bc03482150cb2262a034c0690122545c08a41c7826a3702034c0690e6a20343958f15005a29b457981c718ba46647b38ab922922a9a0e3c091028e2bc428e915115dd07063928c5c828f024403482d106721b5437686e90b4646d42774069812201a48da814682db0ce436a8b6f0dd9051e0178089028e27820acc02f13c1051e03480910e563c64392951718ba007c576406981220b44397879b005e079c0348115005a29b410a89e313ca12cc35282e7098617f426e83cf2a6d0456048833905a200bc016813503ce0cb46d9406985a200bc01681350122079c06483390ac6085403480b51aa201ec0bc8cae81e3154419c86d5047624a414b4039a92e52a2017c0390ad245ac1a180f10dd21bbc33d802e81e300e40789169028e452408a85a301e217ac2e280390ad21edc36e8e511d96151c8a287c31c7202220a3c1150b4603c42f585c70dba45ac1a182bb0b120e4c7884115822a50141a18f6322264c94713411581e200e408a82450f864e4208ac0f122d200e2078d405007215a48b58343005a45bc259867b222601a405a8d591ace081c6af4039805a29b401c91f70e621d4c04c824106de45ac0e3829080730bb40a3402da36e306c012c0910e4a31740788025005a49f440b877921c62d52016c025005a0244576803916a903c60788aed074a02440ac8a6d022a1adc016838910ce05b49828e910ede1dc44f08ba91e323c54124876d106e1c042a880b9017604f431785b908fe0f147cc851709821d920b6c02516a9056601283891db22d52078c02516aa00b40488039a60a316c3c98c4a804b03c45368f07012203c4536837f06ce00940ac88c117ce0aa401c8acb1de2077a0acc0f114da015403d8215065e019c19a8d2881e303c41bd836707120e943598771075a3cf4a4240f197d2009607883a501220454536833b06520092078c36102b205b453681c106922bb41b0809101e231520e0c02d13d208544c588bf1de226ca0b6c159005a0e240488e55038227a410a898b096605b20acc0910aaa00b41c4874314da39040ac41c19c8252444f1415993d249d410a40f1871219a43b78f15065610bc93e81c1193901fe78d8836805b0d9c03f8091005a151c32b83a501e229b408a8f07044e3a5c0ac859105822d541508be881e30aac1c483ad0ede3c5403f8091054646645d491611e7a2784a5d8be880ff01fc53683a5012204540168f070cae0e94160807b0ae2278203fcaed05560e241b283ad0ee2200c396876f03763c5478c92cb034e49f48e280bd017618cc318929124f248f484a809701e218143e7402d85560e240168a6d06ca08841d6402d843a0e2404883a5022a)) (q (ReplayFast.packedGroup 6 0x32611a8cee815f1b54456408590c6142c24d4079866a1ac4a064001815e0004042800710b201e2057c001000e0214060808d0712064c1158365004207f4a488657075a52548c980af0ee208a435094610a960a949c1400180020b3c0104001800246ac01040019b7603c437d80eb268602146dd80050002067c84980c9204603a4149822c81d354ac10d40c9851a084c0e8829310bd022e7558eb304ce3472012c215030603a43ee818301d208542598793140246dc4bb80c9134608541b9898f071e009434391f7136e1cac39a8f19101a0ce432785dd0bc6022a074c18301d20f4c0828029134504168db8977255227fa074c183022a03a4a5689a281d346dc4bb89ff0c1248f48db8977013227fc40482a70e424a3c05c8215020a0aac0744115a36e25dc09e898f0052268c04c80eb236e25dc41b88e90e71041601085470aaa3e7a077c21f07323cf46214029842a151c8a28089295a085478389ff0456274c4c7802912ed03ae50087250305039e1a8906281c7008c25b409fa75608a2011c023013b009489b4075804a45aa011c0750046386204dc0e3013d008e01184b5018212c404d803d042a043403a8005056619e4071809d10e649ac8f180890a6e217c2c88217037a039c3088dfc813b12d406084b100ea026c00280230566038c33d803d042a043424c809d0eea027e1d38389000d027610a872100ce03bc049809d0451024e0a583d710964c82011c4b500460b8435e4023896a0304258809b007a08540868075000a1264114808d00460efc03387750ee61c84394929701da03bc03c80b901260dfc3a680890a3a02bc2a681a1020205ec27f813d0ffa0f5c003409b820a0cec25a84b1045212d404f809b0109027e08284b5018212c407581150356027c0f44115896a0304258810501d6078419481b681d712d403a84b10932045404280050182047c39080eb01720b840a681530ee21cb411d822882a70c74046414da142053208fc7310eea08ec0ee83bf0321045625a8075093204544668084822b0acc10f84b50962030405c88c9010a04540f481dd02a60ca408f4115896a01d4060819f24b61cb43b882b3043e02e4464800529f2001a082c4b5018201d42588215021a04140db8e0d056619e471181151abe394c058824704f1045610a806719ce111c70d84710451041625a84b100ea17a408a8163010a085403380c10346026c08281e904d639543398fc502a5058e10a8d6b1ca6048e0338ce5048e092c11f83050d11045625a84b1016a06246b540498c2e012203ac4b5024601d425a91490229048e14a8022822b0a7c03c4075896a07f2022c04500e9037e0c785ef054e2672055c5512a21004e154829f168e0aa40fe81d50026297c0ea8f3d0156045493d8735101a0aa406f81230bfa0d1c5ee412380ae045426881fd03aa004c09a80ab00ce0a24083884900f6333a055c1fd03aa015c148821509660a24154829f133a187c0e180ab024504561548005055230bc2aa8057022a085493a8290822b0754069821f0aaa0a240d2811504f6058c8b941a58aaa0aa40df81a483ab0aa40ea429185520ab44ed428b87921b8483f809084f70a840444241848a32d211ac2bd19d108be1478d3a84330cec01887d283fb0aa4002408b873206a40d380b9027a022a008c0110111075614a8b9a80af458402b414f855a0a5414f8b2e80af0a248b580570469051e27d8cea80af015c144916b01bf0aa40d24057a2c2015a069c2a903a9015e19d82891c760e7c8b580df043e051c060803d029e481c06980570316061c8ea80c5018600cc3a28617048217a413d867e83ab0a7c5a341a5855a30d209fc13f1f32398a0aad04905ae154424393ea827f3acc14b8d1c8223044468c82971d59044613a82a31a2d03962a88fb481af1ce478c877b0ede37b2063c2fb02c1009607291cb034a031c0d180e5056e0ad41178025027e0ad415b80e503460b44063822f01ae06941b6829103fa086405f80cd1b09035e71290d103aa12c4323806b05c2330a012c29101ae0224168854f2136044446b815506f2167c1a18075028a0e0405f93bf004a014c6fc82751b3508be15a8708834b0adc0d281a2827f0adc03c40c7a36e031c0d182d103920adc1178657027d031e0d182d101ca0adc0638e251bfd07f604c828b26ce47da063c1a305a2039415b84b100f601ac67093c92272031c66740e58616030432b82b5056e46dc05a80e505ca0c2c18981a3153607240fe4313827e1c2410a42e585ca0adc07291b7153602d418f8cb1056e0c4c172911f0ffe16c418d833b0ddd0c6e818807a86270c4c15b80e5236e2a6c05a8d7083fb3564896913121a2356c6b381fd19610b9615b91b7056a033405a82e486270c6c185c2b701ca46dc54d80b506260c2c10a4313856e02d4189431fa06201aa18dc2b70182039c8db8291017e039454d80b5056a421a074c06b01d1039618d8215063e0adc15a828904522d8403391b7016a29e41b7809901ca2bdc947879919610c6e1149161056a033457b82b7063e0c6c05a80bf14f22d8404c8d4c8637152406b831a863f0ad45d8431ba28a0222072c0bf01c90c2e818830a862740c41a185690cf61bb46b3828f0492358c89e8cb0861705a403d806d196109961cc826484730acc07f8238860340fc63842ff86f6) (q (ReplayFast.packedGroup 6 0x3cc1a185c70b8209640eb8f532a9e07f2102c11503f60d0c1028213897e082e408818c840b00dc19d87d3102212fa006c21f2202171c2e0923529de4414006800b05864cf20fec2bb0b120e4c7ab41fb8cf603ca0f2c0c301c50776061817282af18d4520407780ee048c027805303ba14e4071407780ee01c4499407782ae079403b41f98da207a457d41f3824614ec0654015801a005403b40f181e2502a0f6c365295507a62d1802b0dd1021e2d786ee8003021c000407980f2000202cc059000105560aa800083cb0b7c00041e19a4a00020eece7d0001076e852800081cb039400040ab815600020ebc659000100a6014800080bf017c00040d181a20002089c1130001075611b800083a3472c00041cf9f0600020e6ce0b0001056e0ad800083930b5400041c3839a00020dfc1cf000106f6a8b80008373454400041b785ae0002051c0a3000104de09b8000835b396c00041ab91a600020d2cce30001068e488800083434b24000419fa3ca00020cccdfb0001065e942800083271c9400041918f8a00020c4cf790001061e7778000830754c40004139827200020c0d28f000105e693a800082e745140004143a30a000209dd161000104ce3f28000825f15ac000412ba01a0002092d0310001048e2a880008237151400041198aa60002086c555000103e6259800081eb12bc00040f38ad20002071c5650001032e2b08000818b152400040c38a8e0002060c0c11c6a098471540c184ea087471440ad8676061a054d0490001029e00085470b8206e2050c0010a8a23da030c0010a920dfc0ce839906fe018410f8fab05d20302030c1e5007d01561eb89d28097374427e8e1c807f00041bf8549007e0672016c453005900fe000804b00aa0dfc07780011f3a000403080a7007e15248a085690a7a440427486dd03ae0c82030c001014e00fc10f839906fe3f0402a86ed0dde1b4c8e984e71276031c18b80c1014202b417a811b042a45a403088df011d018609280a900c100fe01f82f90ddd023e031808e81833e7400040a9a0de022402a837f2786014c06080a91bba377c0fd8dda818305cc09540a98256081c0f68de2814f000402a837f01de087c80e839906ba0c1c43080891f56029c3f195350dc643cc34480531a0d029e02a837f01de0004a268f07043e0e641bf8fc122920d7480e8307014e02a430b85ab210652841278f9c8153087c1bf901d289a41e412f80010dca44042b440a780022184044907906fe15f41f68db5167a4a8417a84011a0d012e0538f9c808b012c6f880451cfd012e427820b03e501160f682051a0500ee7008e0d03f23392010c6c9294500060258000800b09247574001800a030401d8001004201140c1409f9b7e0222047ccd102e6240a031c06302f2240a043c08f010e3e1a04dd3a52521026612482451a31024e68d82a31d69023689390910b15006e124801b1dc102161518275043a34aa03cc68106720e44a8b83750d620b1c3838079025e1f5437782fd0da62454874406795362d8404c8a78809b3f0c0059475066a0b1c33a85c701fe4d1c8ea891480030004025c09d004100060018001000900f61c48f0b234d00ee01e8000805f1ebc04240039cda03040014019826603d2001ce6d0006006401180208033012c03d800780d633ca001c093000e153c78385911cda012c001807b00d60b8c6704003800e39b402580030736006401d92510c5a00bc7b080a9187205ba017c0071cda012c001839b003200ec928802f035a4c640549014805f001c736804b00060e6c00c803b24a218b4904802f07be3ee461c82cd01220a2c8868324805f001c736804b000646dc1cd8019007648242a78f070b22008401782b904e61a2200cc00700323d84061804d09e5000e003854f1e0e16448db8e6d0026012c231808d0582195c049810d013617a408c903927e61fc47b0800300a6019a04dc07b00d6339a049ce6d031102367068df1021a076c07940679be6387c70e8e210b3216dc14282dd0f921e540cb404ba36e00f2003c00700ce01542a4804a80cf001c8db8142800f001c0608243000d00ee2f48020800f39b410a91b7021a001c01d939719564804175403b873646dc0098007042a006404d8067007602340538092811b40dc0798ce0807746dc009803b011a024e9048089073602841848123187206b47a28d06811b40dca8082b920d20c441e6403b80ce46dc00980a700760ae41608ce12356038c676809f011a17a40e480928137001c1cd8019236e004c7b58214803332ac01881810359001e7368021000e0dfc0cc8f050a9a511c09d93c301c6006498c82b30195001e8db821500320ae41cf80e30186001493591b70026043404d87711006001a061c1b3035a14dc0cd890b2631001e06180c511ea001c04683891f2e03e47f18222803346dc10a80132686038c709809f000e023400285e90031063e23d804109ca53ba0c4d1b70286060a0bdc297051e09846728e15213a383a0b1cd5702e635da02cc5c10bd64444015805882a73aac1308eb28207040c69682971da9040e00d82611a6901662c0810320cd00be3428059005d053642682008297017480c8b58810330d46498b731516020464d411f9bbe336c0f78de2822b33cc71982671c79043e3048298820b453463840f186ca1f5a074c10f1461) (ReplayFast.packedGroup 6 0x7fc0708d6e81ab03846ba40bf841a080c0708d6c8153026400580f5089a0f74049806f0f4a019c01081dd01120afc160826d04e209cc47680270ba2341c07d824d033102660058093023e0cec06c82ec8127024407a8126805f04244ff40278186164c30c852c8037030c22e8efb04aa073a005c1890015005e2c9914f03b1002e013801700164e6400d4027802e002c7cc81dd100a455c8948089017e041427f82bd049234c200bc1dd2a3d002e0548017021e002c01380c3092607cc84b402788c2425c09180c3036e150a005c47b00464214005909701ca0fbc8498f6e802f10f47cc801703ba455c8948089020a09240e581f10b4233fa00bc02708f6005c09c85b3008651340ec80e5005e44a438f8023087a3e6415f80b7073e04740908028804f005c01380930b66434c0cc4093887a3e6406180d50126026489440d5a2ae026609180ca81270b6c0df80da804f10f47cc91bd0916055438f80d4802f10f47cc8017090211f424585ab004e010c0ec91050c3203942e78093013244a404481b101b9009e7cc843d19ee0b6c07081f6802f10f47cc8017004e01ac4a480ff19ee238404c8cfa81ff3e6421e8d230086441417891650306455c89480db83620222013c027087a3e64691910301b604e402181d905e2459442980ff039a060c29e871f2252022465f81b50542061445440db804e440c23d8023087a3e64061825b01b60a6c14081231f6a150c1f785071b52071206dc14f19ed009e7cc843d0afa16cc2d7830303d6009c10986e4804f036c67b40179f3210f488d8cbf002e15fc2d98cf7004e036e06d82da804f425c2e580232126192a00bd0850016005c84b812307de009c7da410f8b56137a06ece9503ea252204cc093048a083c4a440938132024a00ac44f002902be988906c80ef0dd419f8391058e1b5451480af03ce489201bc13702a6047c01b81310676054c08f803702d2043a01bc037088e384a01bc03702a60774402812e806f0cec0a9811f00ee051475a814d051e00dc1f68ead0afa03720a9c02102a602240ee81371c26112c25c415382f60cec08f80d902f613d4221815282f7112c079415ba45239420a6cea91d6a3a8c12b8dc4823f05f4025410f9d423a941188dc2820b047c27f8d431d3607bc73b40ad80960cec0c5408d86ca07b4a058b1e8097023403b80f30882112c19d808904a6012c05686ef05f2081c6e7408d80ee022440280879c7a13f46ec406781e6056c087801106760084044808701ea1104225912706ee0dd4868810500ce02d43148d7d09fa238c27d8d5706323922043c14d011a056c087880505da053419d8086811b05340a280c3021e0cec0cb8f5301c650140bd853d0fe62eb4237808d009e05f442e81db0f4e1fea0bdc35906aa44920a6d16b021e0cec0ad844303d207f486d4145804212e2087c343028a043c0ad81de828b0d0c0a6410f828a00841a1916b03d206340c580d1001a17aa082c10f020905160a2843f01e505162e2815b1b1205120adc077068607740c5818d004203cc06884b882af055c545414d831a03440c541319b62385412b8e0e823b047408d834124c2248c3de8447019504be708828f1c29049e08181fa823b248c093834101b1042e01180f281f34fcc09840e9920603a407c84410096078404440f9826e387a074c16900f6240a064c62904d203a46a740758972008e01080f9042a008c03d806d19e501360ba810b01a501262d7812f21e646f48698493216d008609280f3038e03e4010909d044e0cec0c6402181e6071c102817b004203cc0e3866f0cea053400880f90192047402b80d31ea608e2010c0f3038e056c33d866f0cea082419d807502f62c845e3825b01fe17740268021009105ee0a680f3038e547c33d80f902f63aca064c14d0192071a104c14d01e6071ca8f801101f2047408a42058cf645aa0e3c14d038e0cec0efc6ed0dde455c105802c817f02fc124811e838f0cec07980f90dde071c01b9180838f053417b41b18546081412284ff19b5035616d80d505a5058600a8161031601743d640d9831a00dc3e940d581aa0364120414d824a24ca09bc49901e504ce0d88d1904123ad2059c94b016604ca074c1090c1203a2089cccb051e332205fccd9057a336a013c45d08be164c2018026813b048c0a6401f842e046c04e88a102e602fc45a81b916ee007c94081d117620aa40ef401f8e9202fc0dc8b77071e0abc00f88a900220cec5208df506ca1dbc01e8f19231a1adc0d38f89027a341a00fc01f085e3c645c7876f257607b4520409d842e06e404e81370226009209bd16b2a9e0aea089cb77013a4a0410d8635236e2904a2882c5043a022409b8113038d08760c482a0843702749c8413796ee4a0431a8b7708f2251c09b8a40842f251c58140b785820a1c15f4047816e19cc023418f831e089a054c5a52a3e3ebc00583ef01ca11ec0544213818611ec2824205848a0a8c6a14005840a0a5c00242059a2e0a3c68d40c9aa3e045200dc01b019107ee67782971c6d055e0ab8a8c82ff209c7f94103849208ba042cfcd07d222741f5857d24a6024200ac085020500360fd80f30972030c0fe85c70b82170c2c2857d0b0e0afc16081c901c6065c044853d1a0e005408a800d042605fc37181cc802b005419d8f231ebe24220fec20503f6)))) (q (q (ReplayFast.packedGroup 6 0x96002801b024604340a5808e8047000c002801b024614dc29e85c520e2547c21d8f8d09d20174371808e8007001400d8123021a000c85588270066009a001c00300460094002801b024600b45ac816b26223e347c785e10dd500b619a8002804b001402f801b024604340518129022e1c2c855808f000e0bbc079843f0d11008e001800500be006c091810d0046028c08b82f30e16023c402907118a2110444783208047000c002801b024604340118827066a3fac0078b588047008c0b782f3011d008e09180228007001400d8123000604d4012810d005a001402f8123104e01748948f8d0bc203cc22090f30d11000e00d85370062252c0cd800316b205bc017800680070014029800300e500c6016800502461c147c6858711e500b60028123006200d43828f8d1f1e00b42034035800a006c09185371296066c01a816f100a41c4628844118d900d60028123225200be0c4802e8063001400d8123026a009c02e840d22523e34016c5e10dc9009e091802582de008e00a8804800b0014091808701110016091810d0a7a209c0028027066a0c54188800f0142008a00ec123021a14f40ed8b59088e05fa00ccdb902ee387a002c005024604344138feb005a006c00c8b59066a0c5418880248033048c086800e800b048c086800f003a00b4091810d104e001407980f50032543c37283150ddd001600e802d024a043409188270a6e113c07a902b005e252c002805b202a05d415f8335007500be091810d0b9900b6091810d104e05fc08a94ef024d007600e8007004f00a400d401d821a048c29e8027224250dc00e40278a7a006c29b802709da14dc0ce819b16b2094418a83110045009e29e927102460434413805b004e24740414029824604340ac8e26804f14f49388315004b2474011c123011239440a384fb1bee07bc702401d8246043429b88272242059c00e80b2803703cc0868023023200a406f801b0d6e009a00dc21501e6048c08680f50046006c01480df01120b040ad401b800e048c07b951f0dd900662228fcc801f4fcc0b34007801e001a00bc10b1869005622080f2801f0cec03d400b80ce0092002c0c506fe03bc4a54003801e00c40ea40018312002c0e88017000a118c00080350006175c035801513fe03ac15681dd05560224675825d13a625dc41683650506026c30285ff007a502c04a86b90a020b2c3b7401583ba09ea002c0170016040c035800b0002005c01a81d10006024401684810906001400a847b1a6e039404482a109f627fc4e982ad07ae03aa002c02d0582001200ac02d012204e4950837b026a01ac089802f05b233ba001c1d1006a005c0058015000600b42408483003204e400d82bf05820bfc030401b802a005c0058003005a120c24081d1006a001200cc015002e002c001802d090612040e880350082001602680048007005400181d1006a005c000800b0186213402c801b013a0224020803f0b8e02640ba80190116209c241847b25761bcc09f4041857e0b0495980608037074401a8c1103a2005c00a8003006a002c00d803f8bd6169408a401b822a15f402c813929de071409f801b02e9005600181d1006a005c0058015012200fca7780411b1a0b04021403f802e002c04881d1002a16942f585c7000600d402182bf05824acc01f4043802e002c04881d1002a16942f585c700b2213401a8111013205d201ac189018605cc000827b004900ae0998df8804f015450040178002005c079401b85020e64202401781ea01ea000c00b000200ac07a8017089a006c2f34017805603d4000800b0b66010ca2690d5006a029400b8027009e024419d811f00de381c6869429008a01446cf85c90502012429f81a080a34354a2681dd00a20222022c06700420afc022405180ce00841328149057e05d400c404f800216cc86a802b002e03d42f08026802f00ac0d5804f005603d400580010b66434c033802102ea00dc0488043019e005a027c00121aa0994a2640178bc2005a01ac0c3005603d409580cd00024354a268ffb01f900ae000800b00563a2401a8114808b05d401b402b800200ac01ad44d023a4412015c0010042002c0158045006a00b42d38fcb0bd600341404045801600040108059005a00d601a833b023e1f4a015c06700420afc0ba803701150006010800b009e01140ee833b023e022405380510b8e432c00090910bd648dc0189441005608cc033829d1ca213ec5ff8c2f06523872000c045009e029c09d80512196171c08f8067004203d4038800101260b0430c88ed0eb215b2049c045009e029c09d80512196000403880f50b8e047c01b80930c32029447687591175029e022804f00ce008406180a9006e05d4049821f017e03d4224812b00020a04073827d014e0d5c4ab400180023c8a05fc02100b20a0413f839f1ea502a6022804f001603cc07a80a9001a488a054c0f5018602a40cb8f528153008407a805900ce0b0408f80b704320b0a022c04501e50266140839904fe0d6c1128f510df1024e03380d2808b013c00580f5022a0cec07a80210b4a17ac2e3800d0089013e0058093009e0244241802c809f024c0338021018600c419d811f0096013c10c80f5025650c46ff8cdf006e0afc160824b11da03ec7d4858281270cec2c18099001603d4049833b015200dc65b80bf01aa) (ReplayFast.packedGroup 5 0x6001806700021b5437686e903d2002410a81a102f201dc0b682010d2a1ad2004c0010daa1bb40f486e90216002403b85eb0b8a0644277400980021b54376800901a2002c0db80ab20e22d62005c0010daa1bb421f81c88013042c28981bf087e07e2000c391001e00248ea80010016042c008400b8006003c004800b035a019c05a80b11ec608f4175803902c90046a568003001e002400581ad011218a400881631b7e0702008c09f0259003e001800b072206b4033818103ae06f40f183b7021602240ca81c306ee1f44064851d02b90026005800916b2019c00740098006019c41381ad044201e47f5400382460224001800b054203cc001800b00ce14dc29e8009236e004400d903500c603a47b28447175a42b407c401b8006002c03380d1003900460018009001600a400180f300fa46dc14484990016019c086903500c604d41ba91bb0a3a0e0c1c98b03003e448a004c339000500160858c9a8007001409180030022043450e8005021a2b7c004812301120abc1b2801b0712502c01e91890ede1dc43bb86bb0d723c543808631000a048c044810d0a6e14f410888210ece130c581401b823204340028b0a80130434001802116120016002811900120b24091800300220084086801b250206a478c876f15164564158808d0512008c5df401b800a002409180030022022408693a1173629040128365003e3c82002c119021a00245bb81230006004401080cf019a00140ab8d92800b0024002810d000604641648b7703523c643b7802106ca3bc46fa8bd6800b04640868b770006008406780cd000900260018119003600840048c9a80473c643b787390ace035c60240098232006c61b80230246046400d80891bea0abc3b8872d001247dc5ba400984560022011c1230006004408c8a8d00370e3c001801b0046009c0168df4804f006c01182af071e000c013802d8ede3c640d3802b827a02b2013c123002252ac078836104ca2942012c4c3071e37d48c483650ede1dc479087811dda3c643b4872d017a02ec8e281a722fa18c40a080970c45008e00d81230006004452f8023185e4aa4a488b4704ca2f72011c1230006004400d8a5f28a2309434080008037000c0108c350246000c0088021021a046429b853d00362a2c64688210ee20aa4046401b84c6048c00180110042046454580812922099460240158096062a002c2b11b25000e091810d0a6e001402f8003004600940038125002a006c0af805d0e1601a419a9019061a42d405b944d087204dc015401b800a009400a81210035005600a8006804b008c0018005024614dc29e8025100a31442208bad018d)) (q (ReplayFast.packedGroup 4 0x6ca006c00114bd0016000800d14be00140068a1d0022003c05682af06ce04f403f940a801b000c00280110002003400e8adf06e6514495482af15ee2aaca05932103421dbc3b8869d000e3c543969279020206341eb91990d6e2af4375826522a63eb4567400d8056000c000883720961ce478c873d0e5a200c3b7881524fa1adc2dc802708c6030c0d080cb000e006c3188df511ca4a4493c9095247a0254080869d0b361a2c32e818d0dd61e2c43581dd100a00dc00690d90fd61d940448fad09861a9a00dc10b1e321dbc1c78373002e502c0e982890046006a013c10b1e321dbc39c872d004e37d418040278002005ca288c24800b00440568193004e04f40028b0b000230dc1c393771be9009e0c98a8c8023009c008800583260012008c10b004e2a2c00e8001002e042c1b98ef113fe0e3c72a8ed9180a004479e801a804f000c0f2810b004e000410a8029143a297c1c782e6805300049549451184a2d8457b88671caa2ec479e8bf4804f009c0c98c7328a22a32013c00301d6000406181a102862c2c5468c3704f60abc6fa81710ee2041c0d18c8e803f000c00f40258a3a0222010c00301c5007e38f9129035d00560a88014803b042c584401b82162dca008c10b1785003e0858a8a8017042c15f400186720002004c00303c9) (q (ReplayFast.packedGroup 3 0xdec44d4009800a003409d80ea800f001c00480eb002a007c00780210186046c03a889d0181003e0018015003e00440c68127022a030c0c780ca801304dc0b4800f001201d2006c0050002004c006400f800601b400381a5003202bc676400d800600340028001001e005ca2881e518490046001821500ea00540d2808502c1003e09b800306ca502c3b88803247a42542cd872d2522025404b91f70eea1c841c4876f03763c54a4a9209073602240d983d70d7202e438085b9061e03b431882110af601943b284c50e290036001810b000a04dc0068389001e0b9c15794f903421dd4390813b12ee01b46eb80b90736) (ReplayFast.packedGroup 2 0x606b40008005001a001c9a18c36800f0034002800700122a3400080f3008e3862004c10b00ae0abc0758aa10372424c0128a92800f003400280010012004c0018007034204dc0008e190016042c0c380b904de09dc828819f18e24aa4a5d8b6b17fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33532 : (runProg 6 (evenMask 217) (s33532,get4 s33532 0) p33532).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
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
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h39 h46 h47 h62 h64 h72 h80 h84 h91 h103 h108 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u13 := (R (R (R (R Z6345 u16 16) u64 64) u80 80) u128 128)
  have u77 := (R (R (R (R Z6346 u16 16) u64 64) u80 80) u128 128)
  have u125 := (R (R (R (R Z6348 u16 16) u64 64) u80 80) u128 128)
  have u44 := (R (R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108) u128 128)
  have good : Claims4 f s33532 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3873,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z1001 20),(R (R Z5035 u39 39) u103 103),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1801,(R (R Z5626 u39 39) u103 103),Z1801,Z1801⟩,⟨(R u62 Z2742 62),(R (R Z7411 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u1 Z200 1),Z4228,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1197,Z5161,Z1197,Z1197⟩,⟨Z1962,Z5806,Z1962,Z1962⟩,⟨Z2889,Z7572,Z2889,Z2889⟩⟩,⟨⟨Z459,Z4564,Z459,Z459⟩,⟨Z1357,Z5284,Z1357,Z1357⟩,⟨Z2203,(R (R Z6805 u64 64) u128 128),Z2203,Z2203⟩,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨Z599,Z4920,Z599,Z599⟩,⟨(R Z1552 u126 126),Z5495,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2509 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4065,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1076 93),Z5067,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1827 44),Z5713,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2779,(R (R Z7438 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z281,Z4343,Z281,Z281⟩,⟨(R u20 Z1214 20),Z5189,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u8 Z2045 8),Z5842,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u62 Z2953 62),Z7633,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z498,Z4607,Z498,Z498⟩,⟨(R u91 Z1410 91),Z5420,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u44 Z2249 44),Z6831,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3395⟩,⟨⟨(R Z722 u77 77),Z4957,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1594 93),Z5537,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2549 113),Z7101,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4119,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1125,(R (R Z5107 u39 39) u103 103),Z1125,Z1125⟩,⟨Z1851,Z5738,Z1851,Z1851⟩,⟨Z2818,(R (R Z7463 u16 16) u80 80),Z2818,Z2818⟩⟩,⟨⟨Z317,Z4429,Z317,Z317⟩,⟨(R (R Z1253 u72 72) u84 84),Z5229,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2083,Z6742,Z2083,Z2083⟩,⟨(R (R Z3023 u27 27) u60 60),Z7692,(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨Z525,(R (R Z4635 u39 39) u103 103),Z525,Z525⟩,⟨(R u124 Z1455 124),Z5439,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2322 109),(R (R Z6862 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3488⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4980,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5561 u39 39) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2602 113),(R (R (R (R Z7201 u16 16) u64 64) u80 80) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3769⟩⟩,⟨⟨⟨Z139,Z4167,Z139,Z139⟩,⟨Z1147,Z5141,Z1147,Z1147⟩,⟨(R Z1920 u103 103),Z5773,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2856,Z7507,Z2856,Z2856⟩⟩,⟨⟨(R u8 Z369 8),Z4516,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1322,Z5261,Z1322,Z1322⟩,⟨Z2171,(R (R Z6779 u16 16) u80 80),Z2171,Z2171⟩,⟨(R u124 Z3087 124),(R (R Z7758 u64 64) u128 128),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z556,Z4691,Z556,Z556⟩,⟨(R u29 Z1501 29),(R (R Z5473 u39 39) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z6936 u16 16) u80 80),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3566⟩,⟨⟨Z955,(R (R Z5013 u39 39) u103 103),Z955,Z955⟩,⟨Z1752,Z5603,Z1752,Z1752⟩,⟨(R u124 Z2662 124),Z7321,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3877,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z1005 20),Z5043,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1814 u103 103),Z5632,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u62 Z2749 62),(R (R Z7417 u16 16) u80 80),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u65 Z226 65),Z4252,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1201,(R (R Z5167 u39 39) u103 103),Z1201,Z1201⟩,⟨Z1968,(R (R Z5817 u39 39) u103 103),Z1968,Z1968⟩,⟨Z2893,Z7582,Z2893,Z2893⟩⟩,⟨⟨Z475,Z4576,Z475,Z475⟩,⟨(R u91 Z1390 91),(R (R Z5288 u39 39) u103 103),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2232,Z6810,Z2232,Z2232⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R Z615 u108 108),Z4926,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1557 29),Z5505,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2513 113),(R (R Z7070 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4085,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1091,Z5088,Z1091,Z1091⟩,⟨Z1831,Z5720,Z1831,Z1831⟩,⟨(R Z2784 u126 126),(R (R Z7444 u16 16) u80 80),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z291,Z4356,Z291,Z291⟩,⟨(R u20 (R u8 Z1218 8) 20),Z5213,(R u20 (R u8 Z1218 8) 20),(R u20 (R u8 Z1218 8) 20)⟩,⟨(R u8 Z2049 8),Z5856,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u124 Z2975 124),Z7644,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z502,Z4620,Z502,Z502⟩,⟨(R u20 Z1424 20),Z5424,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u44 Z2257 44),(R (R Z6838 u64 64) u128 128),(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3434⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z4961,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R Z1628 u64 64),(R (R Z5543 u39 39) u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2553 113),(R (R Z7136 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4132,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1134,Z5111,Z1134,Z1134⟩,⟨Z1860,Z5746,Z1860,Z1860⟩,⟨Z2831,(R (R Z7481 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4436,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1286 93),Z5236,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2115 109),Z6755,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 (R u91 Z3029 91) 124),(R (R Z7704 u64 64) u128 128),(R u124 (R u91 Z3029 91) 124),(R u124 (R u91 Z3029 91) 124)⟩⟩,⟨⟨(R u91 Z541 91),Z4649,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u29 Z1473 29),Z5457,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2359 109),(R (R Z6880 u64 64) u128 128),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3512⟩,⟨⟨(R u20 Z894 20),Z4986,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5568,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2612 113),(R (R Z7237 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3795⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4188,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1169,Z5147,Z1169,Z1169⟩,⟨Z1934,Z5785,Z1934,Z1934⟩,⟨Z2867,Z7517,Z2867,Z2867⟩⟩,⟨⟨(R u8 Z376 8),(R (R Z4524 u39 39) u103 103),(R u8 Z376 8),(R u8 Z376 8)⟩,⟨Z1332,Z5267,Z1332,Z1332⟩,⟨(R Z2183 u108 108),(R (R Z6783 u16 16) u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),Z7770,(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩,⟨⟨Z565,Z4904,Z565,Z565⟩,⟨(R u29 Z1505 29),Z5477,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R Z6941 u16 16) u80 80),(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,Z3595⟩,⟨⟨(R Z985 u84 84),Z5017,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1759,(R (R Z5609 u39 39) u103 103),Z1759,Z1759⟩,⟨(R u124 Z2671 124),Z7347,(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z1009 20),Z5058,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1819,Z5639,Z1819,Z1819⟩,⟨(R u62 Z2754 62),(R (R Z7425 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z244 u77 77),Z4328,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1205,Z5173,Z1205,Z1205⟩,⟨Z1973,(R (R Z5823 u39 39) u103 103),Z1973,Z1973⟩,⟨(R u49 Z2913 49),(R (R Z7596 u64 64) u128 128),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨Z486,(R (R Z4591 u39 39) u103 103),Z486,Z486⟩,⟨(R u91 Z1394 91),Z5294,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R Z2238 u108 108),Z6816,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3321⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u46 46),Z4930,(R (R (R Z694 u13 13) u16 16) u46 46),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5515,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u113 Z2518 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4092 u39 39) u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1114,(R (R Z5094 u39 39) u103 103),Z1114,Z1114⟩,⟨(R u44 Z1835 44),(R (R Z5726 u39 39) u103 103),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2789,(R (R Z7450 u16 16) u80 80),Z2789,Z2789⟩⟩,⟨⟨(R Z295 u72 72),Z4381,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1229,Z5217,Z1229,Z1229⟩,⟨Z2068,(R (R Z6716 u16 16) u80 80),Z2068,Z2068⟩,⟨(R u124 Z2988 124),Z7658,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z506,(R (R Z4625 u39 39) u103 103),Z506,Z506⟩,⟨(R u91 Z1440 91),Z5430,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R (R u44 Z2267 44) u60 60),Z6846,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,Z3455⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4968,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z5551 u39 39) u103 103),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2557 113),(R (R Z7190 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4151,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1138,(R (R Z5119 u39 39) u103 103),Z1138,Z1138⟩,⟨Z1867,Z5757,Z1867,Z1867⟩,⟨(R Z2837 u103 103),(R (R (R (R Z7488 u16 16) u64 64) u80 80) u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u8 Z354 8),Z4443,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1307,Z5240,Z1307,Z1307⟩,⟨Z2136,(R (R Z6764 u16 16) u80 80),Z2136,Z2136⟩,⟨(R u124 Z3033 124),(R (R Z7726 u64 64) u128 128),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z545,Z4659,Z545,Z545⟩,⟨(R u93 Z1484 93),Z5463,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2409 109),Z6906,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3528⟩,⟨⟨Z927,Z5003,Z927,Z927⟩,⟨Z1723,Z5576,Z1723,Z1723⟩,⟨(R u113 Z2616 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3814⟩⟩,⟨⟨⟨Z182,Z4204,Z182,Z182⟩,⟨Z1179,Z5151,Z1179,Z1179⟩,⟨Z1943,(R (R Z5792 u39 39) u103 103),Z1943,Z1943⟩,⟨Z2873,(R (R Z7530 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R u1 Z408 1),Z4539,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1348,Z5271,Z1348,Z1348⟩,⟨Z2187,(R (R Z6789 u16 16) u80 80),Z2187,Z2187⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R Z7790 u64 64) u128 128),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u44 Z574 44),Z4910,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5483 u39 39) u103 103),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2496 49),(R (R Z6958 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3615⟩,⟨⟨(R u20 Z993 20),Z5023,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1763,Z5613,Z1763,Z1763⟩,⟨(R u49 Z2688 49),(R (R Z7399 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4051,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1044 29),Z5063,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1823 44),Z5649,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2770,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u128 128),Z2770,Z2770⟩⟩,⟨⟨(R u8 Z261 8),Z4336,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1210,Z5179,Z1210,Z1210⟩,⟨Z2030,(R (R Z5831 u39 39) u103 103),Z2030,Z2030⟩,⟨(R u113 Z2934 113),Z7618,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z492,Z4596,Z492,Z492⟩,⟨(R u91 Z1406 91),Z5302,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R u44 Z2243 44),Z6821,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3337⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4952,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5533,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u49 Z2526 49),Z7083,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4105,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1119,Z5101,Z1119,Z1119⟩,⟨Z1845,Z5732,Z1845,Z1845⟩,⟨Z2805,(R (R Z7457 u16 16) u80 80),Z2805,Z2805⟩⟩,⟨⟨Z300,Z4393,Z300,Z300⟩,⟨(R (R Z1248 u72 72) u84 84),Z5225,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z6733 u16 16) u80 80),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z3011,Z7679,Z3011,Z3011⟩⟩,⟨⟨Z510,(R (R Z4631 u39 39) u103 103),Z510,Z510⟩,⟨(R u124 (R u91 Z1446 91) 124),(R (R Z5435 u39 39) u103 103),(R u124 (R u91 Z1446 91) 124),(R u124 (R u91 Z1446 91) 124)⟩,⟨(R u109 Z2314 109),Z6853,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3462⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4972,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5555,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u49 Z2586 49),(R (R Z7194 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4159 u39 39) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1143,Z5126,Z1143,Z1143⟩,⟨Z1871,(R (R Z5763 u39 39) u103 103),Z1871,Z1871⟩,⟨Z2841,Z7496,Z2841,Z2841⟩⟩,⟨⟨(R u8 Z360 8),Z4456,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1315,Z5246,Z1315,Z1315⟩,⟨(R u44 Z2152 44),Z6769,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3042,(R (R Z7740 u64 64) u128 128),Z3042,Z3042⟩⟩,⟨⟨(R u91 Z550 91),Z4672,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u93 Z1490 93),Z5467,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2421 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3542⟩,⟨⟨(R Z932 u84 84),Z5007,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1737,Z5598,Z1737,Z1737⟩,⟨(R u20 Z2647 20),(R (R (R (R Z7306 u16 16) u64 64) u80 80) u128 128),(R u20 Z2647 20),(R u20 Z2647 20)⟩,Z3821⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4220,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1186,(R (R Z5157 u39 39) u103 103),Z1186,Z1186⟩,⟨(R Z1950 u46 46),Z5798,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2882,(R (R Z7556 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u65 Z441 65),Z4556,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1353,Z5278,Z1353,Z1353⟩,⟨(R u44 Z2193 44),Z6795,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R (R Z7847 u64 64) u128 128),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨(R u44 Z585 44),Z4914,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1529 93),Z5489,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2502 49),(R (R Z6991 u64 64) u128 128),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3619⟩,⟨⟨(R u20 Z997 20),(R (R Z5029 u39 39) u103 103),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1788 u39 39),Z5620,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2720 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3874,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u20 Z1002 20),Z5037,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1811,(R (R Z5627 u39 39) u103 103),Z1811,Z1811⟩,⟨(R u62 Z2743 62),(R (R Z7412 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u1 Z206 1),Z4231,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1198,Z5164,Z1198,Z1198⟩,⟨Z1963,Z5807,Z1963,Z1963⟩,⟨(R Z2890 u128 128),(R (R Z7577 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z465,Z4567,Z465,Z465⟩,⟨Z1359,(R (R Z5285 u39 39) u103 103),Z1359,Z1359⟩,⟨Z2205,Z6806,Z2205,Z2205⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R Z612 u80 80),Z4922,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1553,Z5498,Z1553,Z1553⟩,⟨(R u113 Z2510 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4079,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1077 93),Z5068,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1828,Z5716,Z1828,Z1828⟩,⟨(R Z2781 u126 126),(R (R Z7439 u16 16) u80 80),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z282,Z4344,Z282,Z282⟩,⟨(R u8 Z1215 8),Z5208,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u8 Z2046 8),Z5843,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u62 Z2964 62),Z7635,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z499,Z4608,Z499,Z499⟩,⟨(R u91 Z1411 91),Z5421,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u44 Z2251 44),Z6833,(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3417⟩,⟨⟨Z724,(R (R Z4958 u39 39) u103 103),Z724,Z724⟩,⟨(R u93 Z1595 93),Z5538,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2550 113),Z7112,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4120,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1128,Z5108,Z1128,Z1128⟩,⟨Z1854,Z5739,Z1854,Z1854⟩,⟨Z2820,(R (R Z7464 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z340,Z4431,Z340,Z340⟩,⟨Z1254,Z5230,Z1254,Z1254⟩,⟨(R u45 Z2084 45),(R (R Z6747 u64 64) u128 128),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z3024 u27 27) u60 60),Z7694,(R (R Z3024 u27 27) u60 60),(R (R Z3024 u27 27) u60 60)⟩⟩,⟨⟨Z530,(R (R Z4636 u39 39) u103 103),Z530,Z530⟩,⟨(R u124 Z1458 124),Z5442,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z6872,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3489⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4981,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5562 u39 39) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2603 113),Z7227,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3771⟩⟩,⟨⟨⟨Z141,Z4168,Z141,Z141⟩,⟨Z1148,Z5142,Z1148,Z1148⟩,⟨Z1924,Z5775,Z1924,Z1924⟩,⟨(R Z2862 u64 64),(R (R Z7511 u64 64) u128 128),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u8 Z372 8),Z4519,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1323,Z5262,Z1323,Z1323⟩,⟨Z2179,(R (R Z6780 u16 16) u80 80),Z2179,Z2179⟩,⟨(R u124 Z3093 124),(R (R Z7762 u64 64) u128 128),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u91 Z557 91),Z4692,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u29 Z1502 29),Z5474,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6937 u16 16) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3589⟩,⟨⟨(R Z962 u27 27),Z5014,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1753,Z5604,Z1753,Z1753⟩,⟨(R u124 Z2665 124),Z7326,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z1006 20),Z5046,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1815,Z5634,Z1815,Z1815⟩,⟨Z2750,(R (R (R (R Z7422 u16 16) u64 64) u80 80) u128 128),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z227 65),Z4319,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u20 Z1202 20),(R (R Z5168 u39 39) u103 103),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1969,(R (R Z5818 u39 39) u103 103),Z1969,Z1969⟩,⟨(R u49 Z2895 49),Z7583,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z476,Z4585,Z476,Z476⟩,⟨(R u91 Z1391 91),(R (R Z5291 u39 39) u103 103),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2235,Z6812,Z2235,Z2235⟩,(R Z3263 u125 125)⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4927,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1567 29),Z5510,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2514 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4087,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1095,Z5089,Z1095,Z1095⟩,⟨(R u44 Z1832 44),Z5721,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2785 u126 126),(R (R Z7445 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z292,Z4367,Z292,Z292⟩,⟨(R u20 Z1219 20),(R (R Z5214 u39 39) u103 103),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u8 Z2050 8),Z5859,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u124 Z2976 124),(R (R Z7651 u64 64) u128 128),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z503,(R (R Z4621 u39 39) u103 103),Z503,Z503⟩,⟨Z1425,Z5425,Z1425,Z1425⟩,⟨(R u44 Z2260 44),Z6839,(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3451⟩,⟨⟨(R (R Z750 u13 13) u47 47),Z4962,(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5544,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2554 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3739⟩⟩,⟨⟨⟨Z113,Z4136,Z113,Z113⟩,⟨Z1135,Z5114,Z1135,Z1135⟩,⟨Z1863,(R (R Z5753 u39 39) u103 103),Z1863,Z1863⟩,⟨(R Z2834 u103 103),(R (R (R (R Z7482 u16 16) u64 64) u80 80) u128 128),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4437 u39 39) u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1287 93),Z5237,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2116 109),Z6758,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3030 124),Z7706,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z542,Z4651,Z542,Z542⟩,⟨(R u29 Z1474 29),Z5458,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2360 109),(R (R Z6882 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3524⟩,⟨⟨(R u20 Z897 20),Z4987,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5571,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2613 113),Z7243,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3810⟩⟩,⟨⟨⟨(R u20 (R u8 Z160 8) 20),Z4195,(R u20 (R u8 Z160 8) 20),(R u20 (R u8 Z160 8) 20)⟩,⟨Z1172,Z5148,Z1172,Z1172⟩,⟨Z1936,(R (R Z5789 u39 39) u103 103),Z1936,Z1936⟩,⟨Z2869,(R (R Z7521 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4525,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1336,Z5268,Z1336,Z1336⟩,⟨(R Z2184 u108 108),(R (R Z6784 u16 16) u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7771,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z567,Z4906,Z567,Z567⟩,⟨(R u29 Z1506 29),Z5480,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R (R Z6945 u16 16) u64 64) u80 80) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,Z3596⟩,⟨⟨(R u20 Z990 20),Z5020,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1760,Z5610,Z1760,Z1760⟩,⟨(R Z2677 u84 84),(R (R Z7352 u64 64) u128 128),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z1010 20),Z5059,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R u44 Z1820 44),Z5642,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2757,(R (R Z7426 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨Z247,Z4331,Z247,Z247⟩,⟨(R u20 Z1206 20),Z5174,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1974,(R (R Z5824 u39 39) u103 103),Z1974,Z1974⟩,⟨(R u113 Z2921 113),(R (R Z7604 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z488,(R (R Z4592 u39 39) u103 103),Z488,Z488⟩,⟨(R u91 Z1395 91),Z5297,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R Z2239 u108 108),(R (R Z6817 u64 64) u128 128),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3323⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u46 46),Z4931,(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,⟨(R u93 Z1581 93),Z5516,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2521 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4095,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1116,Z5095,Z1116,Z1116⟩,⟨(R u44 Z1836 44),(R (R Z5727 u39 39) u103 103),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2792,(R (R (R (R Z7452 u16 16) u64 64) u80 80) u128 128),Z2792,Z2792⟩⟩,⟨⟨(R Z296 u72 72),Z4387,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1231,Z5218,Z1231,Z1231⟩,⟨Z2070,Z6718,Z2070,Z2070⟩,⟨Z2992,(R (R Z7659 u64 64) u128 128),Z2992,Z2992⟩⟩,⟨⟨Z507,(R (R Z4627 u39 39) u103 103),Z507,Z507⟩,⟨(R u91 Z1442 91),Z5432,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R (R u44 Z2268 44) u60 60),(R (R Z6847 u64 64) u128 128),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,Z3456⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4969,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R Z1653 u80 80),Z5552,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2558 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4152,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1139,Z5120,Z1139,Z1139⟩,⟨(R Z1868 u108 108),Z5760,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2838 u103 103),Z7489,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u8 Z356 8),Z4447,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1309,Z5241,Z1309,Z1309⟩,⟨(R u44 Z2139 44),Z6765,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u124 (R u91 Z3034 91) 124),(R (R Z7731 u64 64) u128 128),(R u124 (R u91 Z3034 91) 124),(R u124 (R u91 Z3034 91) 124)⟩⟩,⟨⟨(R u91 Z546 91),Z4660,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u93 Z1485 93),Z5464,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2411 109),Z6912,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3531⟩,⟨⟨Z929,(R (R Z5004 u39 39) u103 103),Z929,Z929⟩,⟨Z1733,Z5577,Z1733,Z1733⟩,⟨(R u113 Z2617 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3817⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z4211,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1180,Z5152,Z1180,Z1180⟩,⟨(R Z1945 u46 46),(R (R Z5795 u39 39) u103 103),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2876,(R (R Z7538 u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨(R u1 Z420 1),Z4551,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1349,Z5273,Z1349,Z1349⟩,⟨(R Z2188 u108 108),(R (R (R (R Z6792 u16 16) u64 64) u80 80) u128 128),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7795 u64 64) u128 128),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u44 Z575 44),Z4911,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5484 u39 39) u103 103),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2497 49),Z6965,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3616⟩,⟨⟨(R u20 Z994 20),Z5024,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1765,Z5616,Z1765,Z1765⟩,⟨(R u49 Z2693 49),(R (R Z7400 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4055,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1057 29),Z5064,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1824,(R (R Z5709 u39 39) u103 103),Z1824,Z1824⟩,⟨Z2772,(R (R Z7434 u16 16) u80 80),Z2772,Z2772⟩⟩,⟨⟨(R u8 Z262 8),(R (R Z4339 u39 39) u103 103),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u8 Z1211 8),Z5182,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2041,(R (R Z5834 u39 39) u103 103),Z2041,Z2041⟩,⟨(R Z2942 u125 125),Z7621,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z495,Z4597,Z495,Z495⟩,⟨(R u91 Z1407 91),Z5303,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u44 Z2244 44),Z6823,(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3339⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4953,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R (R Z5534 u39 39) u103 103),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u49 Z2527 49),Z7086,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4107,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1121,Z5104,Z1121,Z1121⟩,⟨Z1847,Z5733,Z1847,Z1847⟩,⟨(R Z2810 u39 39),(R (R Z7459 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u8 Z302 8),Z4396,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R (R Z1250 u72 72) u84 84),Z5226,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6734,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z3016,(R (R Z7681 u64 64) u128 128),Z3016,Z3016⟩⟩,⟨⟨Z511,(R (R Z4632 u39 39) u103 103),Z511,Z511⟩,⟨(R u124 (R u91 Z1449 91) 124),Z5436,(R u124 (R u91 Z1449 91) 124),(R u124 (R u91 Z1449 91) 124)⟩,⟨(R u109 Z2315 109),(R (R Z6855 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3464⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4973,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5558,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u49 Z2587 49),(R (R Z7196 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4160 u39 39) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1144,Z5138,Z1144,Z1144⟩,⟨(R Z1894 u39 39),(R (R Z5764 u39 39) u103 103),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2843,(R (R Z7500 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R u8 Z363 8),Z4467,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1316,Z5258,Z1316,Z1316⟩,⟨Z2156,Z6773,Z2156,Z2156⟩,⟨(R u91 Z3044 91),Z7742,(R u91 Z3044 91),(R u91 Z3044 91)⟩⟩,⟨⟨Z551,Z4677,Z551,Z551⟩,⟨(R u93 Z1493 93),Z5468,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2424 109),(R (R Z6933 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3555⟩,⟨⟨(R Z933 u84 84),Z5008,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1749,Z5599,Z1749,Z1749⟩,⟨(R Z2649 u60 60),Z7307,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3822⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),(R (R Z4223 u39 39) u103 103),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1193,Z5158,Z1193,Z1193⟩,⟨Z1951,Z5801,Z1951,Z1951⟩,⟨Z2885,(R (R Z7560 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4559 u39 39) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1354,Z5279,Z1354,Z1354⟩,⟨(R u44 Z2197 44),Z6800,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3211⟩,⟨⟨(R Z586 u16 16),Z4915,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1531 93),Z5490,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2505 49),(R (R Z7000 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3620⟩,⟨⟨(R u20 Z998 20),(R (R Z5030 u39 39) u103 103),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1791 u39 39),Z5621,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2731 u125 125),(R (R Z7405 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3875,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z1003 20),Z5038,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1812 u103 103),(R (R Z5628 u39 39) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u62 Z2745 62),(R (R Z7414 u16 16) u80 80),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R u1 Z207 1),Z4232,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1199,(R (R Z5165 u39 39) u103 103),Z1199,Z1199⟩,⟨Z1966,Z5810,Z1966,Z1966⟩,⟨(R Z2891 u128 128),Z7578,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z471,Z4568,Z471,Z471⟩,⟨(R u91 Z1388 91),(R (R Z5286 u39 39) u103 103),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2229,Z6807,Z2229,Z2229⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4923,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1555 29),Z5499,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2511 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4083,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1082 93),Z5069,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1829 44),(R (R Z5717 u39 39) u103 103),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2782 u126 126),(R (R Z7442 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z283,Z4347,Z283,Z283⟩,⟨Z1216,Z5211,Z1216,Z1216⟩,⟨Z2047,Z5849,Z2047,Z2047⟩,⟨(R u62 Z2965 62),Z7637,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z500,Z4617,Z500,Z500⟩,⟨(R u91 Z1412 91),Z5422,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u44 Z2253 44),Z6834,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3424⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4959,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1606,Z5541,Z1606,Z1606⟩,⟨(R u113 Z2551 113),Z7114,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4123,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1132,Z5109,Z1132,Z1132⟩,⟨Z1856,Z5742,Z1856,Z1856⟩,⟨Z2822,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u128 128),Z2822,Z2822⟩⟩,⟨⟨Z343,Z4432,Z343,Z343⟩,⟨(R Z1278 u27 27),Z5231,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u45 Z2096 45),Z6748,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u124 Z3026 124),(R (R Z7696 u64 64) u128 128),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z536 u27 27),(R (R Z4647 u39 39) u103 103),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u29 Z1468 29),Z5455,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2356 109),(R (R Z6873 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3495⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4982,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5565 u39 39) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2604 113),Z7230,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u20 (R u8 Z147 8) 20),Z4172,(R u20 (R u8 Z147 8) 20),(R u20 (R u8 Z147 8) 20)⟩,⟨Z1151,Z5143,Z1151,Z1151⟩,⟨Z1927,Z5778,Z1927,Z1927⟩,⟨(R Z2864 u64 64),Z7513,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R (R Z4521 u39 39) u103 103),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1327,Z5263,Z1327,Z1327⟩,⟨Z2180,(R (R Z6781 u16 16) u80 80),Z2180,Z2180⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R Z7765 u64 64) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u91 Z558 91),Z4719,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u29 Z1503 29),Z5475,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R Z6938 u16 16) u80 80),(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,Z3591⟩,⟨⟨(R u91 Z979 91),Z5015,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1755,Z5607,Z1755,Z1755⟩,⟨Z2666,Z7334,Z2666,Z2666⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z1007 20),Z5050,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1817 u103 103),Z5637,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u62 Z2751 62),(R (R Z7423 u16 16) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u65 Z232 65),Z4320,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1203,(R (R Z5171 u39 39) u103 103),Z1203,Z1203⟩,⟨Z1971,(R (R Z5819 u39 39) u103 103),Z1971,Z1971⟩,⟨(R u49 Z2902 49),(R (R Z7587 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z478,Z4587,Z478,Z478⟩,⟨(R u91 Z1392 91),Z5292,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2236 u108 108),Z6813,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3317⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4928,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1568 29),Z5512,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2515 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4089 u39 39) u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1101,Z5091,Z1101,Z1101⟩,⟨(R u44 Z1833 44),Z5724,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2786 u126 126),(R (R Z7447 u16 16) u80 80),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z293,Z4368,Z293,Z293⟩,⟨(R u20 (R u8 Z1220 8) 20),Z5215,(R u20 (R u8 Z1220 8) 20),(R u20 (R u8 Z1220 8) 20)⟩,⟨(R Z2051 u39 39),Z5865,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u124 Z2986 124),Z7652,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z504,(R (R Z4623 u39 39) u103 103),Z504,Z504⟩,⟨(R u20 Z1427 20),Z5426,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R (R u44 Z2263 44) u60 60),Z6840,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,Z3452⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4965,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5545,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2555 113),Z7177,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4140,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1136,Z5116,Z1136,Z1136⟩,⟨(R Z1865 u108 108),Z5754,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2835,(R (R (R (R Z7485 u16 16) u64 64) u80 80) u128 128),Z2835,Z2835⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4439 u39 39) u103 103),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5238,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R u109 Z2121 109),Z6761,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3031 124),(R (R Z7711 u64 64) u128 128),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z543,Z4652,Z543,Z543⟩,⟨(R u29 Z1477 29),Z5459,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2362 109),(R (R Z6886 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3525⟩,⟨⟨Z908,Z4990,Z908,Z908⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5572,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2614 113),(R (R Z7247 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3811⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4196,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1175,(R (R Z5149 u39 39) u103 103),Z1175,Z1175⟩,⟨Z1937,(R (R Z5790 u39 39) u103 103),Z1937,Z1937⟩,⟨Z2870,Z7522,Z2870,Z2870⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4527,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1341,(R (R Z5269 u39 39) u103 103),Z1341,Z1341⟩,⟨(R Z2185 u108 108),(R (R Z6785 u16 16) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R Z7775 u64 64) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩,⟨⟨Z568,Z4907,Z568,Z568⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5481 u39 39) u103 103),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2493 49),Z6948,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3613⟩,⟨⟨(R u20 Z991 20),(R (R Z5021 u39 39) u103 103),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1761,Z5611,Z1761,Z1761⟩,⟨(R u49 Z2682 49),(R (R Z7361 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z1014 20),Z5060,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1821,Z5643,Z1821,Z1821⟩,⟨Z2763,(R (R Z7428 u16 16) u80 80),Z2763,Z2763⟩⟩,⟨⟨(R u8 Z249 8),Z4332,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u20 (R u8 Z1207 8) 20),Z5177,(R u20 (R u8 Z1207 8) 20),(R u20 (R u8 Z1207 8) 20)⟩,⟨Z1975,(R (R Z5827 u39 39) u103 103),Z1975,Z1975⟩,⟨(R u113 Z2927 113),Z7606,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z489,Z4593,Z489,Z489⟩,⟨(R u91 Z1396 91),Z5298,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R Z2240 u108 108),Z6818,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3325⟩,⟨⟨(R (R Z696 u13 13) u46 46),Z4933,(R (R Z696 u13 13) u46 46),(R (R Z696 u13 13) u46 46)⟩,⟨(R u93 Z1582 93),Z5520,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2522,(R (R (R (R Z7081 u16 16) u64 64) u80 80) u128 128),Z2522,Z2522⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4099,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1117,Z5096,Z1117,Z1117⟩,⟨Z1837,(R (R Z5728 u39 39) u103 103),Z1837,Z1837⟩,⟨Z2796,(R (R Z7453 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4389 u39 39) u103 103),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1236,Z5221,Z1236,Z1236⟩,⟨Z2073,Z6725,Z2073,Z2073⟩,⟨(R Z2997 u126 126),Z7661,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z508,(R (R Z4628 u39 39) u103 103),Z508,Z508⟩,⟨(R u124 (R u91 Z1443 91) 124),Z5433,(R u124 (R u91 Z1443 91) 124),(R u124 (R u91 Z1443 91) 124)⟩,⟨(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61),Z6848,(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61),(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61)⟩,Z3458⟩,⟨⟨(R Z776 u77 77),Z4970,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R Z1654 u128 128),Z5553,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2574,(R (R Z7192 u16 16) u80 80),Z2574,Z2574⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4156,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1140,Z5122,Z1140,Z1140⟩,⟨(R Z1869 u108 108),(R (R Z5761 u39 39) u103 103),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2839 u103 103),Z7490,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u8 Z357 8),Z4452,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1310,Z5242,Z1310,Z1310⟩,⟨(R u44 Z2150 44),Z6766,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 (R u91 Z3035 91) 124),Z7733,(R u124 (R u91 Z3035 91) 124),(R u124 (R u91 Z3035 91) 124)⟩⟩,⟨⟨Z547,Z4669,Z547,Z547⟩,⟨(R u93 Z1486 93),(R (R Z5465 u39 39) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2412 109),(R (R Z6917 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3536⟩,⟨⟨(R Z930 u84 84),Z5005,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1735,Z5580,Z1735,Z1735⟩,⟨Z2626,(R (R Z7301 u16 16) u80 80),Z2626,Z2626⟩,Z3818⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4215,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1181,Z5153,Z1181,Z1181⟩,⟨(R Z1946 u46 46),Z5796,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2878,Z7552,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z434 65),Z4552,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1350,Z5276,Z1350,Z1350⟩,⟨Z2189,Z6793,Z2189,Z2189⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R Z7807 u64 64) u128 128),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u44 Z580 44),Z4912,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1527 93),(R (R Z5487 u39 39) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2498 49),Z6986,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3617⟩,⟨⟨(R u20 Z995 20),Z5025,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1773,(R (R Z5617 u39 39) u103 103),Z1773,Z1773⟩,⟨(R u113 Z2708 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4056,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1065,(R (R Z5065 u39 39) u103 103),Z1065,Z1065⟩,⟨Z1825,Z5710,Z1825,Z1825⟩,⟨Z2773,(R (R Z7435 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨(R u8 Z263 8),(R (R Z4340 u39 39) u103 103),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u20 Z1212 20),Z5183,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u8 Z2043 8),Z5838,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2946,(R (R Z7622 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z496,Z4599,Z496,Z496⟩,⟨(R u91 Z1408 91),Z5306,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u44 Z2246 44),(R (R Z6828 u64 64) u128 128),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3340⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4955,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 (R u91 Z1592 91) 93),Z5535,(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨(R u49 Z2530 49),Z7089,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4108,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1122,Z5105,Z1122,Z1122⟩,⟨Z1848,Z5734,Z1848,Z1848⟩,⟨Z2815,(R (R (R (R Z7460 u16 16) u64 64) u80 80) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u8 Z305 8),Z4420,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R Z1251 u72 72),(R (R Z5227 u39 39) u103 103),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R Z2081 u72 72) u103 103),Z6735,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R Z3020 u60 60),(R (R Z7684 u64 64) u128 128),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z512,(R (R Z4633 u39 39) u103 103),Z512,Z512⟩,⟨Z1451,Z5437,Z1451,Z1451⟩,⟨(R u109 Z2318 109),Z6857,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3465⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4975,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z5559 u39 39) u103 103),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u49 Z2590 49),(R (R Z7198 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4163,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1145,Z5139,Z1145,Z1145⟩,⟨(R u109 Z1905 109),(R (R Z5767 u39 39) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2844,Z7501,Z2844,Z2844⟩⟩,⟨⟨(R u8 Z365 8),Z4468,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1317,Z5259,Z1317,Z1317⟩,⟨(R Z2161 u46 46),Z6776,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 Z3080 124),Z7743,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u91 Z554 91),Z4679,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5469,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨Z2435,(R (R Z6934 u16 16) u80 80),Z2435,Z2435⟩,Z3559⟩,⟨⟨Z934,Z5011,Z934,Z934⟩,⟨Z1750,(R (R Z5600 u39 39) u103 103),Z1750,Z1750⟩,⟨(R u124 Z2659 124),Z7309,(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),(R (R Z4224 u39 39) u103 103),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1195,Z5159,Z1195,Z1195⟩,⟨Z1956,Z5802,Z1956,Z1956⟩,⟨(R Z2887 u128 128),(R (R Z7565 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4560 u39 39) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1355,Z5280,Z1355,Z1355⟩,⟨(R u44 Z2198 44),Z6801,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨Z593,Z4916,Z593,Z593⟩,⟨(R u93 Z1532 93),Z5493,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2506 113),Z7004,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3632⟩,⟨⟨(R u20 Z999 20),(R (R Z5031 u39 39) u103 103),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1799,Z5624,Z1799,Z1799⟩,⟨Z2734,(R (R Z7406 u16 16) u80 80),Z2734,Z2734⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3876,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z1004 20),Z5041,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1813 u103 103),(R (R Z5631 u39 39) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u62 Z2748 62),(R (R Z7415 u16 16) u80 80),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u65 Z221 65),Z4251,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1200,(R (R Z5166 u39 39) u103 103),Z1200,Z1200⟩,⟨Z1967,Z5813,Z1967,Z1967⟩,⟨(R Z2892 u128 128),Z7579,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z472,Z4575,Z472,Z472⟩,⟨(R u91 Z1389 91),(R (R Z5287 u39 39) u103 103),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2230,Z6808,Z2230,Z2230⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4924,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1556 29),Z5502,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2512 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4084,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1083 93),Z5072,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1830,Z5718,Z1830,Z1830⟩,⟨Z2783,(R (R (R (R Z7443 u16 16) u64 64) u80 80) u128 128),Z2783,Z2783⟩⟩,⟨⟨Z290,Z4355,Z290,Z290⟩,⟨(R u8 Z1217 8),Z5212,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u8 Z2048 8),Z5853,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R Z2970 u60 60),(R (R Z7642 u64 64) u128 128),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z501,Z4619,Z501,Z501⟩,⟨Z1413,(R (R Z5423 u39 39) u103 103),Z1413,Z1413⟩,⟨(R u44 Z2255 44),Z6836,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3430⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z4960,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R Z1627 u16 16),Z5542,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2552 113),(R (R Z7117 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4124,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1133,Z5110,Z1133,Z1133⟩,⟨Z1857,Z5743,Z1857,Z1857⟩,⟨Z2828,(R (R (R (R Z7478 u16 16) u64 64) u80 80) u128 128),Z2828,Z2828⟩⟩,⟨⟨(R Z347 u72 72),Z4435,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 (R u91 Z1281 91) 93),Z5234,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨(R u109 Z2110 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3028 124),Z7699,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z539,(R (R Z4648 u39 39) u103 103),Z539,Z539⟩,⟨(R u29 Z1470 29),(R (R Z5456 u39 39) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2357 109),(R (R Z6877 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3503⟩,⟨⟨Z883,(R (R Z4983 u39 39) u103 103),Z883,Z883⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5566,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2605 113),Z7233,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u20 (R u8 Z158 8) 20),Z4176,(R u20 (R u8 Z158 8) 20),(R u20 (R u8 Z158 8) 20)⟩,⟨Z1158,Z5144,Z1158,Z1158⟩,⟨Z1930,Z5779,Z1930,Z1930⟩,⟨(R Z2866 u64 64),Z7516,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z4523 u39 39) u103 103),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1330,Z5264,Z1330,Z1330⟩,⟨Z2182,(R (R Z6782 u16 16) u80 80),Z2182,Z2182⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R Z7767 u64 64) u128 128),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z560,Z4720,Z560,Z560⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5476,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z6940 u16 16) u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3594⟩,⟨⟨(R u91 Z980 91),Z5016,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1756,Z5608,Z1756,Z1756⟩,⟨(R u124 Z2668 124),Z7341,(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z1008 20),Z5053,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1818,Z5638,Z1818,Z1818⟩,⟨(R u62 Z2752 62),(R (R Z7424 u16 16) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u65 Z233 65),Z4327,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u8 Z1204 8),Z5172,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1972,(R (R Z5822 u39 39) u103 103),Z1972,Z1972⟩,⟨(R u49 Z2908 49),Z7594,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z483,Z4588,Z483,Z483⟩,⟨(R u91 Z1393 91),Z5293,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2237 u108 108),Z6815,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3318⟩,⟨⟨Z671,(R (R Z4929 u39 39) u103 103),Z671,Z671⟩,⟨(R u29 Z1569 29),(R (R Z5513 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2516 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4091 u39 39) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1111,Z5092,Z1111,Z1111⟩,⟨Z1834,(R (R Z5725 u39 39) u103 103),Z1834,Z1834⟩,⟨Z2787,(R (R Z7448 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z294 u72 72),Z4372,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u8 Z1221 8),Z5216,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2067,Z6714,Z2067,Z2067⟩,⟨(R u124 Z2987 124),Z7654,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z505,(R (R Z4624 u39 39) u103 103),Z505,Z505⟩,⟨(R u20 Z1430 20),Z5427,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R (R u44 Z2266 44) u60 60),Z6842,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,Z3454⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4966,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5550,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2556 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4148,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1137,Z5117,Z1137,Z1137⟩,⟨(R Z1866 u108 108),Z5755,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2836 u103 103),(R (R (R (R Z7487 u16 16) u64 64) u80 80) u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4440 u39 39) u103 103),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 (R u91 Z1293 91) 93),(R (R Z5239 u39 39) u103 103),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R u109 Z2122 109),(R (R Z6763 u64 64) u128 128),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 (R u91 Z3032 91) 124),Z7718,(R u124 (R u91 Z3032 91) 124),(R u124 (R u91 Z3032 91) 124)⟩⟩,⟨⟨(R u91 Z544 91),Z4656,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5460,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2364 109),(R (R Z6902 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3527⟩,⟨⟨Z926,Z5002,Z926,Z926⟩,⟨Z1712,Z5573,Z1712,Z1712⟩,⟨(R u113 Z2615 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3813⟩⟩,⟨⟨⟨Z176,Z4203,Z176,Z176⟩,⟨Z1177,Z5150,Z1177,Z1177⟩,⟨Z1940,(R (R Z5791 u39 39) u103 103),Z1940,Z1940⟩,⟨Z2872,Z7528,Z2872,Z2872⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4531,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1347,Z5270,Z1347,Z1347⟩,⟨(R Z2186 u108 108),(R (R Z6787 u16 16) u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R Z7786 u64 64) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u44 Z569 44),Z4908,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1508 29),(R (R Z5482 u39 39) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2495 49),Z6953,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3614⟩,⟨⟨(R u20 Z992 20),Z5022,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1762,Z5612,Z1762,Z1762⟩,⟨(R u49 Z2687 49),(R (R Z7398 u16 16) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1042,Z5062,Z1042,Z1042⟩,⟨Z1822,Z5646,Z1822,Z1822⟩,⟨Z2764,(R (R Z7430 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u8 Z258 8),Z4335,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R u8 Z1209 8),Z5178,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1976,(R (R Z5828 u39 39) u103 103),Z1976,Z1976⟩,⟨(R u113 Z2933 113),(R (R Z7611 u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z491,Z4595,Z491,Z491⟩,⟨(R u91 Z1402 91),Z5299,(R u91 Z1402 91),(R u91 Z1402 91)⟩,⟨Z2241,Z6820,Z2241,Z2241⟩,Z3335⟩,⟨⟨Z714,Z4936,Z714,Z714⟩,⟨(R u93 Z1583 93),Z5532,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2525 49),Z7082,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4104,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1118,Z5098,Z1118,Z1118⟩,⟨(R u44 Z1838 44),(R (R Z5731 u39 39) u103 103),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2802,(R (R Z7455 u16 16) u80 80),Z2802,Z2802⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4392 u39 39) u103 103),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1242,Z5224,Z1242,Z1242⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z6730 u64 64) u128 128),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2999,(R (R Z7666 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z509,(R (R Z4629 u39 39) u103 103),Z509,Z509⟩,⟨(R u91 Z1445 91),Z5434,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u109 Z2313 109),Z6850,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3460⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4971 u39 39) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5554,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2578 49),(R (R Z7193 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4157 u39 39) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1142,Z5123,Z1142,Z1142⟩,⟨(R Z1870 u108 108),(R (R Z5762 u39 39) u103 103),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2840,Z7495,Z2840,Z2840⟩⟩,⟨⟨(R u8 Z359 8),Z4455,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1311,Z5243,Z1311,Z1311⟩,⟨(R u44 Z2151 44),Z6768,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3037,Z7735,Z3037,Z3037⟩⟩,⟨⟨(R u91 Z548 91),Z4671,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u93 Z1489 93),Z5466,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2420 109),Z6927,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3540⟩,⟨⟨(R Z931 u84 84),Z5006,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1736,Z5583,Z1736,Z1736⟩,⟨Z2628,(R (R Z7305 u16 16) u80 80),Z2628,Z2628⟩,Z3820⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z4219,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1184,Z5156,Z1184,Z1184⟩,⟨(R Z1949 u46 46),Z5797,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2879,Z7555,Z2879,Z2879⟩⟩,⟨⟨(R u65 Z440 65),Z4555,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1351,(R (R Z5277 u39 39) u103 103),Z1351,Z1351⟩,⟨(R u44 Z2192 44),Z6794,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z7816 u64 64) u128 128),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4913 u39 39) u103 103),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1528 93),Z5488,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2500 49),Z6987,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3618⟩,⟨⟨(R u20 Z996 20),Z5028,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1785,Z5619,Z1785,Z1785⟩,⟨(R u113 Z2719 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4063,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1070 93),Z5066,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1826 44),Z5711,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2776,(R (R Z7436 u16 16) u80 80),Z2776,Z2776⟩⟩,⟨⟨Z267,Z4341,Z267,Z267⟩,⟨(R u20 (R u8 Z1213 8) 20),Z5186,(R u20 (R u8 Z1213 8) 20),(R u20 (R u8 Z1213 8) 20)⟩,⟨Z2044,Z5839,Z2044,Z2044⟩,⟨(R u62 Z2952 62),(R (R Z7626 u64 64) u128 128),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z497,Z4605,Z497,Z497⟩,⟨(R u91 Z1409 91),Z5309,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u44 Z2247 44),Z6829,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3393⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4956,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1593 93),Z5536,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2532 49),Z7095,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4117,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1124,Z5106,Z1124,Z1124⟩,⟨Z1850,Z5737,Z1850,Z1850⟩,⟨Z2817,(R (R Z7462 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨(R u8 Z308 8),Z4427,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R (R Z1252 u72 72) u84 84),Z5228,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R Z2082 u72 72),Z6736,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R (R Z3022 u27 27) u60 60),Z7688,(R (R Z3022 u27 27) u60 60),(R (R Z3022 u27 27) u60 60)⟩⟩,⟨⟨Z519,(R (R Z4634 u39 39) u103 103),Z519,Z519⟩,⟨(R u124 Z1452 124),Z5438,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2319 109),Z6858,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3467⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4978,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5560 u39 39) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2591 49),(R (R Z7199 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4164,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1146,(R (R Z5140 u39 39) u103 103),Z1146,Z1146⟩,⟨(R u109 Z1906 109),Z5770,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2846,Z7506,Z2846,Z2846⟩⟩,⟨⟨(R u8 Z366 8),Z4515,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1321,(R (R Z5260 u39 39) u103 103),Z1321,Z1321⟩,⟨Z2170,(R (R Z6778 u64 64) u128 128),Z2170,Z2170⟩,⟨(R u124 Z3082 124),(R (R Z7747 u64 64) u128 128),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u91 Z555 91),Z4680,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1500,Z5472,Z1500,Z1500⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R Z6935 u16 16) u80 80),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,Z3564⟩,⟨⟨Z936,Z5012,Z936,Z936⟩,⟨Z1751,Z5601,Z1751,Z1751⟩,⟨Z2660,Z7314,Z2660,Z2660⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4227,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1196,Z5160,Z1196,Z1196⟩,⟨Z1957,Z5803,Z1957,Z1957⟩,⟨(R Z2888 u128 128),Z7567,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z455 u77 77),Z4563,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1356,Z5281,Z1356,Z1356⟩,⟨(R u44 Z2199 44),Z6804,(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨Z594,Z4917,Z594,Z594⟩,⟨(R u93 Z1534 93),Z5494,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2507 113),Z7011,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3633⟩,⟨⟨(R u20 Z1000 20),(R (R Z5032 u39 39) u103 103),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1800,(R (R Z5625 u39 39) u103 103),Z1800,Z1800⟩,⟨(R u62 Z2736 62),(R (R (R (R Z7410 u16 16) u64 64) u80 80) u128 128),(R u62 Z2736 62),(R u62 Z2736 62)⟩,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33532 ok33532)
