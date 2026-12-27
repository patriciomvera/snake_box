import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s20132 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963886879429279828) (lf 57349) (lf 57349)) (node (lf 8781442908838841073806) (lf 9150449850652492824628) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5839167571) (lf 5534662808028219293704) (lf 5839167571) (lf 5839167571)) (lf 136905641205941)) (node (node (lf 79791760605864921497911300) (lf 1144019866924613648) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1515577) (lf 747682759421771784) (lf 1515577) (lf 1515577)) (node (lf 6510321749) (lf 6051207674188580175886) (lf 6510321749) (lf 6510321749)) (lf 3187075)) (node (node (lf 14429708439) (lf 123157382692916) (lf 14429708439) (lf 14429708439)) (node (lf 4228309023) (lf 96767426330644) (lf 4228309023) (lf 4228309023)) (node (lf 15906676933) (lf 7305658340891777351716) (lf 15906676933) (lf 15906676933)) (lf 3293509)) (node (node (lf 127005338427527) (lf 9371765731446508404766) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729259987013) (lf 138004682637422) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104127590605) (lf 127556637229126) (lf 139104127590605) (lf 139104127590605)) (lf 12080930868))) (node (node (node (lf 1335443) (lf 16912449552) (lf 1335443) (lf 1335443)) (node (lf 12282405043) (lf 7896107283534492270646) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269653364884) (lf 90169080578056) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 69826975260727)) (node (node (lf 94567463469188) (lf 1117024657037197328) (lf 94567463469188) (lf 94567463469188)) (node (lf 136902151184567) (lf 137997837058056) (lf 136902151184567) (lf 136902151184567)) (node (lf 8523604055) (lf 6789149494732342476814) (lf 8523604055) (lf 8523604055)) (lf 3457297)) (node (node (lf 1515669) (lf 136352327729216) (lf 1515669) (lf 1515669)) (node (lf 1581121) (lf 738675561106538518) (lf 1581121) (lf 1581121)) (node (lf 15638257863) (lf 107763145932836) (lf 15638257863) (lf 15638257863)) (lf 3228009)) (node (node (lf 10920724715757726105608) (lf 864791188308672552) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 128106595147973) (lf 12349300792) (lf 128106595147973) (lf 128106595147973)) (lf 132507192090799) (lf 15033983072))) (node (node (node (lf 13221568645) (lf 131948911853584) (lf 13221568645) (lf 13221568645)) (node (lf 134702322573477) (lf 9298276011418640646208) (lf 134702322573477) (lf 134702322573477)) (node (lf 999917328870719638) (lf 891787500929466376) (lf 999917328870719638) (lf 999917328870719638)) (lf 16712106168)) (node (node (lf 95668115988614) (lf 11677319208) (lf 95668115988614) (lf 95668115988614)) (node (lf 1548443) (lf 1130533258238197772) (lf 1548443) (lf 1548443)) (node (lf 827459) (lf 134149948997646) (lf 827459) (lf 827459)) (lf 3211559)) (node (node (lf 1843359) (lf 136353669906516) (lf 1843359) (lf 1843359)) (node (lf 1663171) (lf 882795697320525860) (lf 1663171) (lf 1663171)) (node (lf 136904835899593) (lf 8560118003799113007142) (lf 136904835899593) (lf 136904835899593)) (lf 3219847)) (node (node (lf 11068532865973856059404) (lf 954875276826345512) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 5167947789) (lf 1071965573368102982) (lf 5167947789) (lf 5167947789)) (lf 7584194665) (lf 1080953531370700830))) (node (node (node (lf 4764917767) (lf 819754091852234768) (lf 4764917767) (lf 4764917767)) (node (lf 1499191) (lf 9372062994310682837068) (lf 1499191) (lf 1499191)) (node (lf 1827037) (lf 792724803277864972) (lf 1827037) (lf 1827037)) (lf 1139548161054703836)) (node (node (lf 14295408787) (lf 116559775957036) (lf 14295408787) (lf 14295408787)) (node (lf 8389140541) (lf 828740405016592398) (lf 8389140541) (lf 8389140541)) (node (lf 8929278100447367282850) (lf 792724803948953622) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178809)) (node (node (lf 125906229502117) (lf 139654620758136) (lf 125906229502117) (lf 125906229502117)) (node (lf 7822338331541218279556) (lf 1130531060959739942) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 68727060930605) (lf 1099005864239333480) (lf 68727060930605) (lf 68727060930605)) (lf 1597456)) (node (node (lf 1433647) (lf 8264952087519248678956) (lf 1433647) (lf 1433647)) (node (lf 7449665551) (lf 16846258284) (lf 7449665551) (lf 7449665551)) (lf 68727597867123) (lf 1116991674574110772)))) (node (node (node (node (lf 1106053) (lf 11543085072) (lf 1106053) (lf 1106053)) (node (lf 106114751783085) (lf 8265060178308352278580) (lf 106114751783085) (lf 106114751783085)) (node (lf 16309215443) (lf 6789041405042750504968) (lf 16309215443) (lf 16309215443)) (lf 139104664330421)) (node (node (lf 109960357789828) (lf 1117002666804314128) (lf 109960357789828) (lf 109960357789828)) (node (lf 35737953558569) (lf 1130504670667014152) (lf 35737953558569) (lf 35737953558569)) (node (lf 8389369941) (lf 675618017350172686) (lf 8389369941) (lf 8389369941)) (lf 3285391)) (node (node (lf 100615985488019) (lf 139650057355316) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523341855) (lf 882790749048438804) (lf 8523341855) (lf 8523341855)) (node (lf 15369543845) (lf 91270471270436) (lf 15369543845) (lf 15369543845)) (lf 3260743)) (node (node (lf 1035927981061849222) (lf 7896161313535881281566) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4899528713) (lf 2056368) (lf 4899528713) (lf 4899528713)) (lf 9298240007368016167116) (lf 13087801408))) (node (node (node (lf 1409359877) (lf 819741997224149008) (lf 1409359877) (lf 1409359877)) (node (lf 16308953267) (lf 8855446061760190873654) (lf 16308953267) (lf 16308953267)) (node (lf 1761367) (lf 9002758780282980319240) (lf 1761367) (lf 1761367)) (lf 66528440393833)) (node (node (lf 112161729912964) (lf 94568603549726) (lf 112161729912964) (lf 112161729912964)) (node (lf 16711622837) (lf 698139315498287116) (lf 16711622837) (lf 16711622837)) (node (lf 8523603999) (lf 828759097989333006) (lf 8523603999) (lf 8523603999)) (lf 3162391)) (node (node (lf 253979) (lf 117661166649416) (lf 253979) (lf 253979)) (node (lf 175926223028284) (lf 882790749182656534) (lf 175926223028284) (lf 175926223028284)) (node (lf 15503777959) (lf 9002902910864219226148) (lf 15503777959) (lf 15503777959)) (lf 3244397)) (node (node (lf 11745468587) (lf 1008906378532012072) (lf 11745468587) (lf 11745468587)) (node (lf 127556839325892) (lf 1044942876092203076) (lf 127556839325892) (lf 127556839325892)) (lf 140203773485231) (lf 16644595832))) (node (node (node (lf 11074183301) (lf 954857684640038928) (lf 11074183301) (lf 11074183301)) (node (lf 101716973625493) (lf 7896161336625625464904) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120967255) (lf 127552476479496) (lf 8120967255) (lf 8120967255)) (lf 1024123)) (node (node (lf 1140973577) (lf 13690830888) (lf 1140973577) (lf 1140973577)) (node (lf 1564827) (lf 85221547360268) (lf 1564827) (lf 1564827)) (node (lf 1925349) (lf 6789140490831622602772) (lf 1925349) (lf 1925349)) (lf 3457321)) (node (node (lf 303139) (lf 131955757547606) (lf 303139) (lf 303139)) (node (lf 97926681115943860034904130) (lf 1071946881670430756) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1117020816129425608) (lf 127554489745446) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3441021)) (node (node (lf 103915728511141) (lf 1117004865827602472) (lf 103915728511141) (lf 103915728511141)) (node (lf 130305886871693) (lf 16845946950) (lf 130305886871693) (lf 130305886871693)) (lf 132507057856689) (lf 112163272884264))) (node (node (node (lf 11208302727) (lf 1135006070465789968) (lf 11208302727) (lf 11208302727)) (node (lf 65424767508503) (lf 9372062998708729348180) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810587) (lf 882802293383659532) (lf 1810587) (lf 1810587)) (lf 9335178535360133824700)) (node (node (lf 14295670933) (lf 136350985551916) (lf 14295670933) (lf 14295670933)) (node (lf 12953559221) (lf 891797947900542990) (lf 12953559221) (lf 12953559221)) (node (lf 7047258181) (lf 828759098526203926) (lf 7047258181) (lf 7047258181)) (lf 3522875)) (node (node (lf 1026915284114751620) (lf 864777994169024542) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630279) (lf 1098969578946330662) (lf 1630279) (lf 1630279)) (node (lf 110016382146554406048989228) (lf 9003056044246666379320) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 105564055535632)) (node (node (lf 11142328850567594852366) (lf 8264952088618760306734) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 630801) (lf 16846274670) (lf 630801) (lf 630801)) (lf 68727329169461) (lf 963877534855512118)))) (node (node (node (node (lf 1597573) (lf 12885426192) (lf 1597573) (lf 1597573)) (node (lf 105564995961004) (lf 9298113875234985246772) (lf 105564995961004) (lf 105564995961004)) (node (lf 5704933397) (lf 78074452492296) (lf 5704933397) (lf 5704933397)) (lf 9298276040563618382004)) (node (node (lf 11476770955) (lf 1117004865827602448) (lf 11476770955) (lf 11476770955)) (node (lf 66524816023605) (lf 1044920334828765192) (lf 66524816023605) (lf 66524816023605)) (node (lf 16980386013) (lf 7231862345302922264590) (lf 16980386013) (lf 16980386013)) (lf 3350935)) (node (node (lf 7896026205551422750854) (lf 136351656640566) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 17114341567) (lf 1130531059751780372) (lf 17114341567) (lf 17114341567)) (node (lf 7047274567) (lf 11812503588) (lf 7047274567) (lf 7047274567)) (lf 3277145)) (node (node (lf 57727112241189) (lf 9372062969021915398174) (lf 57727112241189) (lf 57727112241189)) (node (lf 4899512329) (lf 1044936279022436408) (lf 4899512329) (lf 4899512329)) (lf 9298226494919463764140) (lf 14228414548))) (node (node (node (lf 2483134469) (lf 1116979577059786768) (lf 2483134469) (lf 2483134469)) (node (lf 64325255864341) (lf 9150503900445091135552) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426780905495) (lf 891809492369981448) (lf 65426780905495) (lf 65426780905495)) (lf 8121147449)) (node (node (lf 3154255887) (lf 116558836432926) (lf 3154255887) (lf 3154255887)) (node (lf 499755) (lf 138000521592844) (lf 499755) (lf 499755)) (node (lf 17114587351) (lf 7231952417295469838350) (lf 17114587351) (lf 17114587351)) (lf 3440927)) (node (node (lf 1302559) (lf 139651399532616) (lf 1302559) (lf 1302559)) (node (lf 12953575601) (lf 1130531059885998102) (lf 12953575601) (lf 12953575601)) (node (lf 108807751456828358694338600) (lf 1044925281423130660) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3195253)) (node (node (lf 15772016811) (lf 1144019866924613672) (lf 15772016811) (lf 15772016811)) (node (lf 127556839325832) (lf 1130534361507938372) (lf 127556839325832) (lf 127556839325832)) (lf 1080995317913796782) (lf 17046986878))) (node (node (node (lf 1006706695) (lf 810743593928343568) (lf 1006706695) (lf 1006706695)) (node (lf 134702859460757) (lf 8855392030659290234956) (lf 134702859460757) (lf 134702859460757)) (node (lf 8120967241) (lf 6124958620587021942796) (lf 8120967241) (lf 8120967241)) (lf 2056435)) (node (node (lf 14161207443) (lf 16643981352) (lf 14161207443) (lf 14161207443)) (node (lf 2056371) (lf 738668406630473742) (lf 2056371) (lf 2056371)) (node (lf 1925351) (lf 134150351650836) (lf 1925351) (lf 1925351)) (lf 3457325)) (node (node (lf 1400995) (lf 131956428636256) (lf 1400995) (lf 1400995)) (node (lf 117111747322053) (lf 16845668388) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040960235) (lf 1044936280431722552) (lf 16040960235) (lf 16040960235)) (lf 3383707)) (node (node (lf 130304007577741) (lf 1135023662652096552) (lf 130304007577741) (lf 130304007577741)) (node (lf 990904631520952460) (lf 1099005862830047336) (lf 990904631520952460) (lf 990904631520952460)) (lf 132507124990128) (lf 136350381572136))) (node (node (node (lf 13355835527) (lf 918834384642424848) (lf 13355835527) (lf 13355835527)) (node (lf 93696104730989123407855638) (lf 9298276029010826690656) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1826971) (lf 8707691942095406694412) (lf 1826971) (lf 1826971)) (lf 14093884496544365527102)) (node (node (lf 30238650327059) (lf 116559910174766) (lf 30238650327059) (lf 30238650327059)) (node (lf 16980091061) (lf 1071941932995690510) (lf 16980091061) (lf 16980091061)) (node (lf 7852564549) (lf 7305739397988488773654) (lf 7852564549) (lf 7852564549)) (lf 3440961)) (node (node (lf 30239724216359) (lf 8855220868584682405918) (lf 30239724216359) (lf 30239724216359)) (node (lf 127007083520135) (lf 138001058758712) (lf 127007083520135) (lf 127007083520135)) (node (lf 139104127639757) (lf 130854232637496) (lf 139104127639757) (lf 139104127639757)) (lf 10940039198)) (node (node (lf 97318524477583) (lf 8265006131814288850990) (lf 97318524477583) (lf 97318524477583)) (node (lf 925793) (lf 2056310) (lf 925793) (lf 925793)) (lf 136905641320629) (lf 918844280247222307)))) (node (node (node (node (lf 1597575) (lf 14362001424) (lf 1597575) (lf 1597575)) (node (lf 1466419) (lf 9298276004821570879540) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 792723703497785352) (lf 64327135043605) (lf 64327135043605)) (lf 69827109511283)) (node (node (lf 24740152582149) (lf 1117009263874179088) (lf 24740152582149) (lf 24740152582149)) (node (lf 106115288719541) (lf 1130534357481406472) (lf 106115288719541) (lf 106115288719541)) (node (lf 1135030266232471756) (lf 9002749776382260445198) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3260681)) (node (node (lf 1237129) (lf 116561118134336) (lf 1237129) (lf 1237129)) (node (lf 12819226783) (lf 1130537656821645332) (lf 12819226783) (lf 12819226783)) (node (lf 7986798663) (lf 828752499308953636) (lf 7986798663) (lf 7986798663)) (lf 3162467)) (node (node (lf 31338833158153) (lf 954862082686615592) (lf 31338833158153) (lf 31338833158153)) (node (lf 860233) (lf 1130534360702631992) (lf 860233) (lf 860233)) (lf 69826572574767) (lf 14362894422))) (node (node (node (lf 4630814725) (lf 105557411561488) (lf 4630814725) (lf 4630814725)) (node (lf 93091568025198314593337364) (lf 8265105220901695832128) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 999917328870719638) (lf 8560117987306438590472) (lf 999917328870719638) (lf 999917328870719638)) (lf 8121032761)) (node (node (lf 783713206178758790) (lf 136350046027806) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 94905178124558540946620442) (lf 1130511268005314572) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 794719) (lf 891790799464349710) (lf 794719) (lf 794719)) (lf 3195173)) (node (node (lf 14966579351) (lf 136353133035596) (lf 14966579351) (lf 14966579351)) (node (lf 565315) (lf 137998776582166) (lf 565315) (lf 565315)) (node (lf 132506789404873) (lf 828759099599945766) (lf 132506789404873) (lf 132506789404873)) (lf 3252619)) (node (node (lf 59926403915789) (lf 1080973869248479272) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980235) (lf 138001863589956) (lf 13758980235) (lf 13758980235)) (lf 1974385) (lf 783715955963707422))) (node (node (node (lf 1543626759) (lf 1008901980485435408) (lf 1543626759) (lf 1543626759)) (node (lf 9002857885867424759956) (lf 9150548943038434689100) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1549304248956256328) (lf 8559964867118130970636) (lf 1549304248956256328) (lf 1549304248956256328)) (lf 14020088513050675216444)) (node (node (lf 1243039680132456466) (lf 98967589650476) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 9224227824150015983770) (lf 1130494775464869902) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990891) (lf 7305649325995941199894) (lf 1990891) (lf 1990891)) (lf 3391797)) (node (node (lf 55528357437477) (lf 136355548954736) (lf 55528357437477) (lf 55528357437477)) (node (lf 117111478853765) (lf 882796796832153638) (lf 117111478853765) (lf 117111478853765)) (node (lf 9224444023324234301610) (lf 12349472824) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3506559)) (node (node (lf 8707655931444491223180) (lf 1117015860944044072) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062970472097415308) (lf 16846225512) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 16443662547) (lf 819754099167117364))) (node (node (node (lf 7305658333200028598407) (lf 1144014369366392848) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 855785096552530070) (lf 1130481580922486792) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 2056395) (lf 127552744914956) (lf 2056395) (lf 2056395)) (lf 140204511576254)) (node (node (lf 10671546515) (lf 136351119769646) (lf 10671546515) (lf 10671546515)) (node (lf 4362592303) (lf 16845488142) (lf 4362592303) (lf 4362592303)) (node (lf 16443580645) (lf 134150485868566) (lf 16443580645) (lf 16443580645)) (lf 3178821)) (node (node (lf 88859811084653856798556166) (lf 7084369466302363254814) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 138001998282822) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507057823917) (lf 891820486278299716) (lf 132507057823917) (lf 132507057823917)) (lf 11544059948)) (node (node (lf 96218744414351) (lf 9150593962542034059310) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510190609) (lf 6124949611188743929864) (lf 6510190609) (lf 6510190609)) (lf 139104933028069) (lf 1117002669690388552))))) (node (node (node (node (node (lf 155653) (lf 963886881576763476) (lf 155653) (lf 155653)) (node (lf 8781505959783715651726) (lf 9298023803242437673012) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430150867) (lf 6051171642093026263048) (lf 14430150867) (lf 14430150867)) (lf 136905641074869)) (node (node (lf 9740205152082650513412) (lf 918844280247222288) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 35737953558581) (lf 1130494775062216712) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321741) (lf 6124994650483552600078) (lf 6510321741) (lf 6510321741)) (lf 3195139)) (node (node (lf 12282159239) (lf 131953475846196) (lf 12282159239) (lf 12282159239)) (node (lf 8523341879) (lf 138000521658388) (lf 8523341879) (lf 8523341879)) (node (lf 15906676901) (lf 8560036937906308562980) (lf 15906676901) (lf 15906676901)) (lf 3342661)) (node (node (lf 819750800901554310) (lf 8265006123018195828766) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 40136939708425) (lf 138005085290612) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127590573) (lf 1071984262582747240) (lf 139104127590573) (lf 139104127590573)) (lf 12215148598))) (node (node (node (lf 7158066364012550996100) (lf 17046683664) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148170899) (lf 8265060179407863906358) (lf 12148170899) (lf 12148170899)) (node (lf 1098995421161226388) (lf 792724803009429512) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 69826975031351)) (node (node (lf 112159649513604) (lf 1144050653250650128) (lf 112159649513604) (lf 112159649513604)) (node (lf 16711622839) (lf 10402988040) (lf 16711622839) (lf 16711622839)) (node (lf 6376054815) (lf 8560036925811680657422) (lf 6376054815) (lf 6376054815)) (lf 3178773)) (node (node (lf 12416360585) (lf 138551351017536) (lf 12416360585) (lf 12416360585)) (node (lf 1441187619047702584) (lf 747682760361295894) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638257831) (lf 8560181053094384680996) (lf 15638257831) (lf 15638257831)) (lf 3309929)) (node (node (lf 10920940896786378440712) (lf 900819985864507432) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 110514274869385) (lf 16845832248) (lf 110514274869385) (lf 110514274869385)) (lf 140203907735783) (lf 16107462768))) (node (node (node (lf 10000375941) (lf 136347495235600) (lf 10000375941) (lf 10000375941)) (node (lf 134702322573461) (lf 7896125307828606435400) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510272597) (lf 108860778528776) (lf 6510272597) (lf 6510272597)) (lf 136905574121656)) (node (node (lf 783713206178758790) (lf 12080021544) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 2056381) (lf 1071941932861472780) (lf 2056381) (lf 2056381)) (node (lf 843811) (lf 6051207677487115059220) (lf 843811) (lf 843811)) (lf 3260711)) (node (node (lf 15101075615) (lf 138552693194836) (lf 15101075615) (lf 15101075615)) (node (lf 1728707) (lf 891802896575283236) (lf 1728707) (lf 1728707)) (node (lf 136905372803273) (lf 101166210285606) (lf 136905372803273) (lf 136905372803273)) (lf 3375485)) (node (node (lf 11068532865973856010252) (lf 963882476215304232) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 7315496973) (lf 1130534361642156102) (lf 7315496973) (lf 7315496973)) (lf 132507192107241) (lf 98966985670696))) (node (node (node (lf 4765048839) (lf 900818886352863248) (lf 4765048839) (lf 4765048839)) (node (lf 34638441930775) (lf 9371909876321398472788) (lf 34638441930775) (lf 34638441930775)) (node (lf 1810643) (lf 747674511876603916) (lf 1810643) (lf 1810643)) (lf 1139548161054703804)) (node (node (lf 117110136283283) (lf 117659287601196) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094074925) (lf 1130504671069667342) (lf 4094074925) (lf 4094074925)) (node (lf 1876069) (lf 8560036930209727168534) (lf 1876069) (lf 1876069)) (lf 3359035)) (node (node (lf 125906229436549) (lf 139654889193596) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412634141899923931268) (lf 1130533259983028262) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 68726792429613) (lf 1441910) (lf 68726792429613) (lf 68726792429613)) (lf 89620801110032)) (node (node (lf 61026049810471) (lf 8265006130714777223212) (lf 61026049810471) (lf 61026049810471)) (node (lf 630857) (lf 1099009161364930670) (lf 630857) (lf 630857)) (lf 68727597867093) (lf 1135006073083625524)))) (node (node (node (node (lf 1138821) (lf 11677319184) (lf 1138821) (lf 1138821)) (node (lf 132503030849709) (lf 8265096207105371308084) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134419) (lf 7231763262812585050120) (lf 14430134419) (lf 14430134419)) (lf 134705544077493)) (node (node (lf 1006739467) (lf 1144024264971190288) (lf 1006739467) (lf 1006739467)) (node (lf 66524816023607) (lf 882790748243132424) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389369933) (lf 6125057700878335901710) (lf 8389369933) (lf 8389369933)) (lf 3293443)) (node (node (lf 118208171532435) (lf 116560447045686) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953575607) (lf 1130511268542185492) (lf 12953575607) (lf 12953575607)) (node (lf 1892455) (lf 828759099465728036) (lf 1892455) (lf 1892455)) (lf 3293511)) (node (node (lf 8486322024707295297670) (lf 9150539910550412492830) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259986953) (lf 882806692436803640) (lf 57729259986953) (lf 57729259986953)) (lf 9298240007368016167084) (lf 13423370312))) (node (node (node (lf 2483101701) (lf 900806791724777488) (lf 2483101701) (lf 2483101701)) (node (lf 1482805) (lf 9150593966940080570422) (lf 1482805) (lf 1482805)) (node (lf 7986667591) (lf 91268592222216) (lf 7986667591) (lf 7986667591)) (lf 8121147509)) (node (node (lf 1171471) (lf 95668115193886) (lf 1171471) (lf 1171471)) (node (lf 16711688377) (lf 1130484879725854732) (lf 16711688377) (lf 16711688377)) (node (lf 15101321431) (lf 1044931880103510030) (lf 15101321431) (lf 15101321431)) (lf 3277079)) (node (node (lf 1302683) (lf 123158724870216) (lf 1302683) (lf 1302683)) (node (lf 175926223028280) (lf 1130511268676403222) (lf 175926223028280) (lf 175926223028280)) (node (lf 1908841) (lf 891802894092255268) (lf 1908841) (lf 1908841)) (lf 3309933)) (node (node (lf 11611234443) (lf 1080963973643681832) (lf 11611234443) (lf 11611234443)) (node (lf 110514207752328) (lf 1130531062973005892) (lf 110514207752328) (lf 110514207752328)) (lf 140203773452463) (lf 16912769148))) (node (node (node (lf 13221666949) (lf 1116987273641295888) (lf 13221666949) (lf 13221666949)) (node (lf 134702591025317) (lf 8265105225299742343240) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120885321) (lf 1071931486024613896) (lf 8120885321) (lf 8120885321)) (lf 1040507)) (node (node (lf 1140957193) (lf 14362001448) (lf 1140957193) (lf 1140957193)) (node (lf 2056383) (lf 137998105493516) (lf 2056383) (lf 2056383)) (node (lf 1990885) (lf 7305649324896429572116) (lf 1990885) (lf 1990885)) (lf 3375405)) (node (node (lf 319523) (lf 136353804124246) (lf 319523) (lf 319523)) (node (lf 97926090784102505085681668) (lf 1098968479434702884) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1117024664621465800) (lf 129753513033766) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3473789)) (node (node (lf 97318390243469) (lf 1135019264605519912) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306960629957) (lf 1130533264412213352) (lf 130306960629957) (lf 130306960629957)) (lf 132507124990184) (lf 116561319460904))) (node (node (node (lf 13355786375) (lf 1144013269854748688) (lf 13355786375) (lf 13355786375)) (node (lf 65424633159703) (lf 8855446079352376918102) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827027) (lf 1062946278478807052) (lf 1827027) (lf 1827027)) (lf 2089087)) (node (node (lf 117110136283269) (lf 138550008840236) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953559213) (lf 1044920335231418382) (lf 12953559213) (lf 12953559213)) (node (lf 7047258149) (lf 882802294054748182) (lf 7047258149) (lf 7047258149)) (lf 3350935)) (node (node (lf 1026919682161262724) (lf 1008893184392364062) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98531217821732469624815622) (lf 11141341222) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104396091627) (lf 1044936276539408440) (lf 139104396091627) (lf 139104396091627)) (lf 117660831105040)) (node (node (lf 11142328850567594819598) (lf 7896026214343152943150) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 794697) (lf 138005084815476) (lf 794697) (lf 794697)) (lf 112434528969722038816768052) (lf 1116992774085738550)))) (node (node (node (node (lf 1138823) (lf 13422362640) (lf 1138823) (lf 1138823)) (node (lf 131953275027628) (lf 9150593965840568942644) (lf 131953275027628) (lf 131953275027628)) (node (lf 7852433477) (lf 8559964864919107715080) (lf 7852433477) (lf 7852433477)) (lf 9150688575524852891828)) (node (node (lf 7453250302387237781643) (lf 1135019264605519888) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 66524279119913) (lf 1130531058946473992) (lf 66524279119913) (lf 66524279119913)) (node (lf 14832804045) (lf 7305649321597894688782) (lf 14832804045) (lf 14832804045)) (lf 3547567)) (node (node (lf 1237141) (lf 139650191573046) (lf 1237141) (lf 1237141)) (node (lf 12819292335) (lf 1130533258775068692) (lf 12819292335) (lf 12819292335)) (node (lf 7047274535) (lf 7231952429390097743908) (lf 7047274535) (lf 7047274535)) (lf 3539291)) (node (node (lf 31338833174537) (lf 1008901980485435432) (lf 31338833174537) (lf 31338833174537)) (node (lf 7047028805) (lf 1130531062167699512) (lf 7047028805) (lf 7047028805)) (lf 9298240007367613317292) (lf 14228676692))) (node (node (node (lf 4630618117) (lf 1144001175226662928) (lf 4630618117) (lf 4630618117)) (node (lf 64324987297813) (lf 8855392024062220468288) (lf 64324987297813) (lf 64324987297813)) (node (lf 118211661586583) (lf 1044931879700856840) (lf 118211661586583) (lf 118211661586583)) (lf 8121131113)) (node (node (lf 3154370575) (lf 117658348077086) (lf 3154370575) (lf 3154370575)) (node (lf 516147) (lf 828747552983023628) (lf 516147) (lf 516147)) (node (lf 14967038111) (lf 8560117990604973473806) (lf 14967038111) (lf 14967038111)) (lf 3473695)) (node (node (lf 10551960982613777399830) (lf 117661435084876) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559217) (lf 1130534358420930582) (lf 12953559217) (lf 12953559217)) (node (lf 108807751488355205487591464) (lf 127554355527716) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3277173)) (node (node (lf 8633859947400709554314) (lf 918844280247222312) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 127556839309448) (lf 1098986071620747332) (lf 127556839309448) (lf 127556839309448)) (lf 1144046262788374702) (lf 17046683715))) (node (node (node (lf 1543577607) (lf 819750793317302288) (lf 1543577607) (lf 1543577607)) (node (lf 134702322458773) (lf 9150539935839179931724) (lf 134702322458773) (lf 134702322458773)) (node (lf 1549291054145634376) (lf 6789041407241773760524) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 2056427)) (node (node (lf 7748434236364146507923) (lf 16912449576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1400987) (lf 738675560569667598) (lf 1400987) (lf 1400987)) (node (lf 1990887) (lf 6125057705276382412822) (lf 1990887) (lf 1990887)) (lf 3359023)) (node (node (lf 1466531) (lf 136354475212896) (lf 1466531) (lf 1466531)) (node (lf 125907840344261) (lf 96768164585510) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906726091) (lf 1071957878195994680) (lf 15906726091) (lf 15906726091)) (lf 3408255)) (node (node (lf 130303739076749) (lf 1008923970718318632) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062962225558880396) (lf 1130537662458789992) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 132507124957360) (lf 139648916504616))) (node (node (node (lf 11208417415) (lf 954863182198259728) (lf 11208417415) (lf 11208417415)) (node (lf 101717107859607) (lf 698134917183275016) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728715) (lf 828739305169420300) (lf 1728715) (lf 1728715)) (lf 115457101795695841518534718)) (node (node (lf 47832447049751) (lf 117659421818926) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091053) (lf 1130534357884059662) (lf 16980091053) (lf 16980091053)) (node (lf 7852564517) (lf 828744802727559190) (lf 7852564517) (lf 7852564517)) (lf 3473729)) (node (node (lf 25841275035655) (lf 9150368773764572102686) (lf 25841275035655) (lf 25841275035655)) (node (lf 1035945575462789314) (lf 107763951951940) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 130307900154029) (lf 1098979472067952696) (lf 130307900154029) (lf 130307900154029)) (lf 10603749406)) (node (node (lf 131403519221927) (lf 9371810776238875213870) (lf 131403519221927) (lf 131403519221927)) (node (lf 794641) (lf 5239505895649074839560) (lf 794641) (lf 794641)) (lf 139104664576213) (lf 954873077803057187)))) (node (node (node (node (lf 1204363) (lf 15033171984) (lf 1204363) (lf 1204363)) (node (lf 3691421747) (lf 7527136373262611120182) (lf 3691421747) (lf 3691421747)) (node (lf 134704470204565) (lf 6789140484234552836104) (lf 134704470204565) (lf 134704470204565)) (lf 69827109511255)) (node (node (lf 42334217707533) (lf 1135023662652096528) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416639157) (lf 1098963530357309448) (lf 12416639157) (lf 12416639157)) (node (lf 1826911) (lf 738668412133474318) (lf 1826911) (lf 1826911)) (lf 3293449)) (node (node (lf 1515671) (lf 117660629778496) (lf 1515671) (lf 1515671)) (node (lf 17114325167) (lf 85222084231188) (lf 17114325167) (lf 17114325167)) (node (lf 7986798631) (lf 101166076067876) (lf 7986798631) (lf 7986798631)) (lf 3309923)) (node (node (lf 57728185999397) (lf 1008905279020367912) (lf 57728185999397) (lf 57728185999397)) (node (lf 598025) (lf 1130537659237564472) (lf 598025) (lf 598025)) (lf 7584210991) (lf 15033172003))) (node (node (node (lf 9463472261) (lf 109955994943504) (lf 9463472261) (lf 9463472261)) (node (lf 101716973740197) (lf 8855401031261475225664) (lf 101716973740197) (lf 101716973740197)) (node (lf 122060220809366) (lf 101164197019656) (lf 122060220809366) (lf 122060220809366)) (lf 136905641238713)) (node (node (lf 86871016292486) (lf 138549069316126) (lf 86871016292486) (lf 86871016292486)) (node (lf 1564861) (lf 1130512367516958732) (lf 1564861) (lf 1564861)) (node (lf 794717) (lf 1044913186795225102) (lf 794717) (lf 794717)) (lf 3260709)) (node (node (lf 14966579343) (lf 138552156323916) (lf 14966579343) (lf 14966579343)) (node (lf 581699) (lf 16845553686) (lf 581699) (lf 581699)) (node (lf 136904835915977) (lf 1044931881714122790) (lf 136904835915977) (lf 136904835915977)) (lf 3277175)) (node (node (lf 11068316684945203691532) (lf 1117002666804314152) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1053954476615417994) (lf 16845930564) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 62129856946281) (lf 810737553727979550))) (node (node (node (lf 2617368583) (lf 1080959575597105168) (lf 2617368583) (lf 2617368583)) (node (lf 9002839869819446395028) (lf 9150593979034708475980) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778333) (lf 792723703766220812) (lf 778333) (lf 778333)) (lf 14020088513050138345532)) (node (node (lf 10182981059645083369476) (lf 100067101294636) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548349) (lf 96767426281486) (lf 1548349) (lf 1548349)) (node (lf 1925283) (lf 8560027923010472411158) (lf 1925283) (lf 1925283)) (lf 3424565)) (node (node (lf 88255274414891845003001860) (lf 138554572243056) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125908377247941) (lf 1130511269750145062) (lf 125908377247941) (lf 125908377247941)) (node (lf 1941613) (lf 891820490170613828) (lf 1941613) (lf 1941613)) (lf 3539327)) (node (node (lf 8707709976289488486540) (lf 1144037459110920232) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 909383) (lf 1130534364192292972) (lf 909383) (lf 909383)) (lf 16443662515) (lf 864790095440904244))) (node (node (node (lf 1122313) (lf 918839882200645648) (lf 1122313) (lf 1122313)) (node (lf 828762948696850582) (lf 698139315229851656) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1663131) (lf 134149814779916) (lf 1663131) (lf 1663131)) (lf 1148555359906676926)) (node (node (lf 14429642899) (lf 105565196386356) (lf 14429642899) (lf 14429642899)) (node (lf 4362592287) (lf 698140415546802196) (lf 4362592287) (lf 4362592287)) (node (lf 15638241477) (lf 792724804888477732) (lf 15638241477) (lf 15638241477)) (lf 3195205)) (node (node (lf 88859811120682653817520134) (lf 7896026205547059920926) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035945575395639430) (lf 127555161251944) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104396091597) (lf 108864805060676) (lf 139104396091597) (lf 139104396091597)) (lf 11543273516)) (node (node (lf 131403384938639) (lf 8264961099116549947444) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583932433) (lf 6789032397843495747592) (lf 7583932433) (lf 7583932433)) (lf 139104933028053) (lf 1144024267454660680))))) (node (node (node (node (node (lf 155655) (lf 10603446288) (lf 155655) (lf 155655)) (node (lf 8781505959783715618958) (lf 7822320306140008218676) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16309199059) (lf 6124958618387998687240) (lf 16309199059) (lf 16309199059)) (lf 139104664461525)) (node (node (lf 13490004103) (lf 954873077803057168) (lf 13490004103) (lf 13490004103)) (node (lf 31339772813353) (lf 138000521560072) (lf 31339772813353) (lf 31339772813353)) (node (lf 8389402717) (lf 7305586271203111387150) (lf 8389402717) (lf 8389402717)) (lf 3219847)) (node (node (lf 14429642887) (lf 136351522422836) (lf 14429642887) (lf 14429642887)) (node (lf 4228243487) (lf 828747553519894548) (lf 4228243487) (lf 4228243487)) (node (lf 16443547845) (lf 9002758795676143108132) (lf 16443547845) (lf 16443547845)) (lf 3162439)) (node (node (lf 1035927981531652258) (lf 9150449838557864919070) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 598087) (lf 16845766774) (lf 598087) (lf 598087)) (node (lf 130307497500845) (lf 1099005860347019368) (lf 130307497500845) (lf 130307497500845)) (lf 12886237248))) (node (node (node (lf 1089541) (lf 86864103194640) (lf 1089541) (lf 1089541)) (node (lf 16308936883) (lf 9150539923744552026166) (lf 16308936883) (lf 16308936883)) (node (lf 9003002017000365523092) (lf 6789149491433807593480) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 113038991888536552793096246)) (node (node (lf 918828891447050372) (lf 1144052852273938448) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12953526453) (lf 16845438984) (lf 12953526453) (lf 12953526453)) (node (lf 1040479) (lf 747675611388231694) (lf 1040479) (lf 1040479)) (lf 3195157)) (node (node (lf 1515657) (lf 139650862661696) (lf 1515657) (lf 1515657)) (node (lf 1441187619047702584) (lf 96767426347030) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16040911047) (lf 8707755005684329529380) (lf 16040911047) (lf 16040911047)) (lf 3342697)) (node (node (lf 1400875) (lf 918834384642424872) (lf 1400875) (lf 1400875)) (node (lf 128106595147913) (lf 891820488761327684) (lf 128106595147913) (lf 128106595147913)) (lf 132507192058031) (lf 16107724912))) (node (node (node (lf 11074117765) (lf 138546786926608) (lf 11074117765) (lf 11074117765)) (node (lf 103916265447589) (lf 8855355999663247949896) (lf 103916265447589) (lf 103916265447589)) (node (lf 8120885333) (lf 9003056017858387312648) (lf 8120885333) (lf 8120885333)) (lf 16712007864)) (node (node (lf 9346855575561) (lf 12885426216) (lf 9346855575561) (lf 9346855575561)) (node (lf 1564851) (lf 1098963530625744908) (lf 1564851) (lf 1564851)) (node (lf 106994141370981130044981282) (lf 792716007721582612) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309863)) (node (node (lf 1843393) (lf 139652204838996) (lf 1843393) (lf 1843393)) (node (lf 55531042086981) (lf 1130512369127571492) (lf 55531042086981) (lf 55531042086981)) (node (lf 1117024664621465828) (lf 9003056034351061729318) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3391869)) (node (node (lf 97318390292645) (lf 1008918473160097832) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928551661581) (lf 138001997807686) (lf 59928551661581) (lf 59928551661581)) (lf 132507192107185) (lf 109962102112296))) (node (node (node (lf 9597689991) (lf 1080962874132037648) (lf 9597689991) (lf 9597689991)) (node (lf 31339772698647) (lf 9150593983432754987092) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810635) (lf 91268860657676) (lf 1810635) (lf 1810635)) (lf 1139548161054572732)) (node (node (lf 12147925125) (lf 123156845821996) (lf 12147925125) (lf 12147925125)) (node (lf 8389107765) (lf 882790748645785614) (lf 8389107765) (lf 8389107765)) (node (lf 7315726437) (lf 8781397859094644441110) (lf 7315726437) (lf 7315726437)) (lf 3391803)) (node (node (lf 810742502000967812) (lf 783713199668396062) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412670170696942895236) (lf 1071947981182058534) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 68726792233005) (lf 8707746009480191049784) (lf 68726792233005) (lf 68726792233005)) (lf 94568939094032)) (node (node (lf 61026049777679) (lf 7527172396562072010796) (lf 61026049777679) (lf 61026049777679)) (node (lf 794701) (lf 130852286546030) (lf 794701) (lf 794701)) (lf 68727597867061) (lf 900819991971561526)))) (node (node (node (node (lf 1204357) (lf 12080021520) (lf 1204357) (lf 1204357)) (node (lf 132504104607919) (lf 8855392017465150701620) (lf 132504104607919) (lf 132504104607919)) (node (lf 8929188018558074372242) (lf 8559928836122088685576) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 9298276040563618513108)) (node (node (lf 5033271307) (lf 954875276826345488) (lf 5033271307) (lf 5033271307)) (node (lf 66524279136297) (lf 1130511267736879112) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101305045) (lf 792723703900438542) (lf 15101305045) (lf 15101305045)) (lf 3318163)) (node (node (lf 100615985488007) (lf 117659958689846) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953575599) (lf 891797948303196180) (lf 12953575599) (lf 12953575599)) (node (lf 7449944167) (lf 891809494249029668) (lf 7449944167) (lf 7449944167)) (lf 3342663)) (node (node (lf 31338833174565) (lf 9150548917749667250206) (lf 31338833174565) (lf 31338833174565)) (node (lf 598085) (lf 1130511270958104632) (lf 598085) (lf 598085)) (lf 8855504637150434525356) (lf 13691543628))) (node (node (node (lf 4630585349) (lf 918821190502694928) (lf 4630585349) (lf 4630585349)) (node (lf 31339638464533) (lf 9371954895824997842998) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839052823) (lf 828759097586679816) (lf 5839052823) (lf 5839052823)) (lf 8121147497)) (node (node (lf 25840603766799) (lf 105563719991326) (lf 25840603766799) (lf 25840603766799)) (node (lf 1116998273120780468) (lf 738675560435449868) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 17114603743) (lf 1098975075632054286) (lf 17114603743) (lf 17114603743)) (lf 3359007)) (node (node (lf 1269907) (lf 131954818023496) (lf 1269907) (lf 1269907)) (node (lf 175926223011896) (lf 1130512368188047382) (lf 175926223011896) (lf 175926223011896)) (node (lf 108807751488355205487820872) (lf 108862657576996) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3285391)) (node (node (lf 15772000427) (lf 1116992771199516712) (lf 15772000427) (lf 15772000427)) (node (lf 1044945627757707400) (lf 1130533261996294212) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1144046262788374758) (lf 16912449603))) (node (node (node (lf 13221798021) (lf 1135001672419213328) (lf 13221798021) (lf 13221798021)) (node (lf 103915996881045) (lf 9150548940839411433544) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510256201) (lf 134149546344456) (lf 6510256201) (lf 6510256201)) (lf 2072827)) (node (node (lf 1224988445433233416) (lf 15033172008) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1466539) (lf 16845471756) (lf 1466539) (lf 1466539)) (node (lf 1876163) (lf 891809493175287828) (lf 1876163) (lf 1876163)) (lf 3391789)) (node (node (lf 1351843) (lf 138552827412566) (lf 1351843) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 90170356318244) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1117024664621449416) (lf 1071947978699030566) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3539325)) (node (node (lf 130304007577765) (lf 1144026463994478632) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886822541) (lf 1071984265065775208) (lf 130305886822541) (lf 130305886822541)) (lf 1085498367919587504) (lf 117658683621416))) (node (node (node (lf 10134610055) (lf 864791188308672528) (lf 10134610055) (lf 10134610055)) (node (lf 93694038668630720082395158) (lf 9372062999808240975958) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827019) (lf 11812306956) (lf 1827019) (lf 1827019)) (lf 14093884496544902529086)) (node (node (lf 954862087049461892) (lf 139649520484396) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16980123837) (lf 1130531059349127182) (lf 16980123837) (lf 16980123837)) (node (lf 7852630117) (lf 96767090540566) (lf 7852630117) (lf 7852630117)) (lf 3375425)) (node (node (lf 8412526040113556504708) (lf 1116979577059868702) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023060679) (lf 16845684774) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507057873101) (lf 127555697705016) (lf 132507057873101) (lf 132507057873101)) (lf 123156241842192)) (node (node (lf 97318524510375) (lf 8264961095818015064110) (lf 97318524510375) (lf 97318524510375)) (node (lf 925769) (lf 16846323828) (lf 925769) (lf 925769)) (lf 139104933028083) (lf 1080969474624847936)))) (node (node (node (node (lf 1204359) (lf 13690830864) (lf 1204359) (lf 1204359)) (node (lf 131954281685166) (lf 9298167918430513791028) (lf 131954281685166) (lf 131954281685166)) (node (lf 5704818709) (lf 8781325793804024987656) (lf 5704818709) (lf 5704818709)) (lf 9298262528114529304756)) (node (node (lf 1155085) (lf 1144026463994478608) (lf 1155085) (lf 1155085)) (node (lf 66524816023593) (lf 1130533257969762312) (lf 66524816023593) (lf 66524816023593)) (node (lf 16980353237) (lf 8560027918612425900046) (lf 16980353237) (lf 16980353237)) (lf 3178761)) (node (node (lf 10134659209) (lf 109964048269376) (lf 10134659209) (lf 10134659209)) (node (lf 12819292319) (lf 1071941933398343700) (lf 12819292319) (lf 12819292319)) (node (lf 7449927751) (lf 7305739405685070168100) (lf 7449927751) (lf 7449927751)) (lf 3318163)) (node (node (lf 57728185999399) (lf 864790088797028392) (lf 57728185999399) (lf 57728185999399)) (node (lf 4899512329) (lf 1130533261190987832) (lf 4899512329) (lf 4899512329)) (lf 1957999) (lf 14362001443))) (node (node (node (lf 2483200005) (lf 95660598951952) (lf 2483200005) (lf 2483200005)) (node (lf 93089501971846011145191444) (lf 9150539929242110165056) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 122609976533143) (lf 1098975075229401096) (lf 122609976533143) (lf 122609976533143)) (lf 66528306077753)) (node (node (lf 96217938911371) (lf 123155906297886) (lf 96217938911371) (lf 96217938911371)) (node (lf 516139) (lf 1130504670935449612) (lf 516139) (lf 516139)) (node (lf 17114587295) (lf 101164599672846) (lf 17114587295) (lf 17114587295)) (lf 3490079)) (node (node (lf 10551960982613777399822) (lf 123158993305676) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953526449) (lf 1098963531296833558) (lf 12953526449) (lf 12953526449)) (node (lf 108807751488355205353373736) (lf 129753378816036) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3309941)) (node (node (lf 1417261) (lf 954873077803057192) (lf 1417261) (lf 1417261)) (node (lf 630859) (lf 1130537660042870852) (lf 630859) (lf 630859)) (lf 1144046262788341934) (lf 17047249022))) (node (node (node (lf 2617319431) (lf 900815587817930768) (lf 2617319431) (lf 2617319431)) (node (lf 6936804533563976614036) (lf 8265105227498765598796) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1549304248285167688) (lf 6051198665889813790732) (lf 1549304248285167688) (lf 1549304248285167688)) (lf 2072701)) (node (node (lf 1220629) (lf 17046683688) (lf 1220629) (lf 1220629)) (node (lf 2056363) (lf 738668412469018638) (lf 2056363) (lf 2056363)) (node (lf 1892547) (lf 6789140491931134230550) (lf 1892547) (lf 1892547)) (lf 3457327)) (node (node (lf 1351717) (lf 138553498501216) (lf 1351717) (lf 1351717)) (node (lf 112713432342661) (lf 138000521805862) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040943819) (lf 1098979475960266808) (lf 16040943819) (lf 16040943819)) (lf 3441023)) (node (node (lf 6936768500368374268044) (lf 1117010363385823272) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062970472097464460) (lf 127553751662696) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 132506990739632) (lf 1080958479508570156))) (node (node (node (lf 13355901063) (lf 963870381587218448) (lf 13355901063) (lf 13355901063)) (node (lf 7010591510958326464662) (lf 1130480481410842632) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056403) (lf 101164465455116) (lf 2056403) (lf 2056403)) (lf 140204511707358)) (node (node (lf 10256777031044682629126) (lf 123156980039726) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564735) (lf 1098963530759962638) (lf 1564735) (lf 1564735)) (node (lf 6778560549) (lf 101165136543766) (lf 6778560549) (lf 6778560549)) (lf 3522881)) (node (node (lf 56628003282983) (lf 9371729702649489375262) (lf 56628003282983) (lf 56628003282983)) (node (lf 963880284776317062) (lf 138001864065092) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 139104396091621) (lf 12348997688) (lf 139104396091621) (lf 139104396091621)) (lf 1335336)) (node (node (lf 131404458762415) (lf 8855355985369596788782) (lf 131404458762415) (lf 131404458762415)) (node (lf 925713) (lf 5534653800828964536328) (lf 925713) (lf 925713)) (lf 139104664576181) (lf 963880277192015907)))) (node (node (node (node (lf 1335435) (lf 16107044880) (lf 1335435) (lf 1335435)) (node (lf 3557187603) (lf 8265006136212335362102) (lf 3557187603) (lf 3557187603)) (node (lf 1098999269653364932) (lf 8560027915313891016712) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 69827109511223)) (node (node (lf 112711552835723) (lf 1144030862041055248) (lf 112711552835723) (lf 112711552835723)) (node (lf 136901614297269) (lf 1130537656016338952) (lf 136901614297269) (lf 136901614297269)) (node (lf 8523620447) (lf 90169483231246) (lf 8523620447) (lf 8523620447)) (lf 3326217)) (node (node (lf 12416376969) (lf 123158187999296) (lf 12416376969) (lf 12416376969)) (node (lf 17114325151) (lf 137998642364436) (lf 17114325151) (lf 17114325151)) (node (lf 6912794663) (lf 7305793448880598712356) (lf 6912794663) (lf 6912794663)) (lf 3178857)) (node (node (lf 57727112224777) (lf 1116991671687872552) (lf 57727112224777) (lf 57727112224777)) (node (lf 7047028745) (lf 101165472596024) (lf 7047028745) (lf 7047028745)) (lf 8523735087) (lf 15033720928))) (node (node (node (lf 10000343173) (lf 112155286634512) (lf 10000343173) (lf 10000343173)) (node (lf 134702591025331) (lf 9150593972437638709312) (lf 134702591025331) (lf 134702591025331)) (node (lf 118211594469526) (lf 107761266884616) (lf 118211594469526) (lf 118211594469526)) (lf 16712106216)) (node (node (lf 95667109314694) (lf 139648580960286) (lf 95667109314694) (lf 95667109314694)) (node (lf 1548467) (lf 1044920335097200652) (lf 1548467) (lf 1548467)) (node (lf 15101313244) (lf 127552879132686) (lf 15101313244) (lf 15101313244)) (lf 3326245)) (node (node (lf 8191210140077751713934) (lf 123159530176596) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1614019) (lf 747687708499165220) (lf 1614019) (lf 1614019)) (node (lf 136905372803301) (lf 96768164282406) (lf 136905372803301) (lf 136905372803301)) (lf 3449251)) (node (node (lf 11068532865973856059428) (lf 1135017065582231592) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1679437) (lf 1044943975603830854) (lf 1679437) (lf 1679437)) (lf 7584211053) (lf 864780749256523806))) (node (node (node (lf 4764852231) (lf 1116988373152940048) (lf 4764852231) (lf 4764852231)) (node (lf 9002857884217955877012) (lf 9150666036628746534988) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 761883) (lf 7305649320498383061004) (lf 761883) (lf 761883)) (lf 114852565098911132447113276)) (node (node (lf 1243039680132456452) (lf 105564659515436) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 4362575925) (lf 138000521609230) (lf 4362575925) (lf 4362575925)) (node (lf 1990851) (lf 738672810179985430) (lf 1990851) (lf 1990851)) (lf 3359031)) (node (node (lf 88255274414894044026257412) (lf 139654083887216) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 117111747289221) (lf 891803996086911014) (lf 117111747289221) (lf 117111747289221)) (node (lf 68727060930667) (lf 107763951648836) (lf 68727060930667) (lf 68727060930667)) (lf 1335312)) (node (node (lf 8707709974640019669132) (lf 1135043453861691432) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 581647) (lf 1130537662727225452) (lf 581647) (lf 581647)) (lf 1126034063570387122) (lf 954862087988478004))) (node (node (node (lf 40134926016521) (lf 954868679756480528) (lf 40134926016521) (lf 40134926016521)) (node (lf 855785096552431766) (lf 698140414741495816) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 9224371956932425629850) (lf 6051198666989325418510) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1148555359906676926)) (node (node (lf 10671546503) (lf 116560312827956) (lf 10671546503) (lf 10671546503)) (node (lf 8523358271) (lf 738675560972320788) (lf 8523358271) (lf 8523358271)) (node (lf 15638241445) (lf 6789149506826970382372) (lf 15638241445) (lf 15638241445)) (lf 3227973)) (node (node (lf 100617059360903) (lf 8264961087021922041886) (lf 100617059360903) (lf 100617059360903)) (node (lf 1646665) (lf 138004279984232) (lf 1646665) (lf 1646665)) (node (lf 139104396091565) (lf 127556503011396) (lf 139104396091565) (lf 139104396091565)) (lf 13087637548)) (node (node (lf 7010555477762724118670) (lf 7822284277342989189172) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6510157841) (lf 8559919828922833928200) (lf 6510157841) (lf 6510157841)) (lf 139104933028021) (lf 1080976073842098252))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 327696) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8781505959233624260750) (lf 9150485879449511854132) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295916691) (lf 792711608869699592) (lf 14295916691) (lf 14295916691)) (lf 139104664461493)) (node (node (lf 13490004101) (lf 1080973869248479248) (lf 13490004101) (lf 13490004101)) (node (lf 66524279136309) (lf 828747552714588168) (lf 66524279136309) (lf 66524279136309)) (node (lf 6241820749) (lf 8559964868217642598414) (lf 6241820749) (lf 6241820749)) (lf 3260675)) (node (node (lf 14429905047) (lf 138550545711156) (lf 14429905047) (lf 14429905047)) (node (lf 8523341871) (lf 1130504671472320532) (lf 8523341871) (lf 8523341871)) (node (lf 16443547813) (lf 747687706016137252) (lf 16443547813) (lf 16443547813)) (lf 3211591)) (node (node (lf 1035923583015338118) (lf 9150503881753393463326) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047028807) (lf 1441947) (lf 7047028807) (lf 7047028807)) (node (lf 139104127393965) (lf 15838658668) (lf 139104127393965) (lf 139104127393965)) (lf 12885450816))) (node (node (node (lf 872488965) (lf 783713199668314128) (lf 872488965) (lf 872488965)) (node (lf 12282388627) (lf 9150548930943806783542) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653250196) (lf 8560036922513145774088) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 2039929)) (node (node (lf 112161729912970) (lf 10603528222) (lf 112161729912970) (lf 112161729912970)) (node (lf 136902151184565) (lf 1130481581190922252) (lf 136902151184565) (lf 136902151184565)) (node (lf 778271) (lf 91268994875406) (lf 778271) (lf 778271)) (lf 3277077)) (node (node (lf 101165137297544) (lf 112163608428616) (lf 101165137297544) (lf 101165137297544)) (node (lf 1441187619047702584) (lf 828747553654112278) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16040911015) (lf 8781541981979301953572) (lf 16040911015) (lf 16040911015)) (lf 3195245)) (node (node (lf 3154485291) (lf 963870381587218472) (lf 3154485291) (lf 3154485291)) (node (lf 128106595131529) (lf 1130512371275055172) (lf 128106595131529) (lf 128106595131529)) (lf 140203907735727) (lf 16644333688))) (node (node (node (lf 13221601413) (lf 139646432772112) (lf 13221601413) (lf 13221601413)) (node (lf 134702859493557) (lf 9298077857433082495048) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510272585) (lf 1044909888260341768) (lf 6510272585) (lf 6510272585)) (lf 136905574121656)) (node (node (lf 1140973581) (lf 13422362664) (lf 1140973581) (lf 1140973581)) (node (lf 1564843) (lf 1130537656284774412) (lf 1564843) (lf 1564843)) (node (lf 1892581) (lf 6125057704176870785044) (lf 1892581) (lf 1892581)) (lf 3326247)) (node (node (lf 15033958558) (lf 123159664394326) (lf 15033958558) (lf 15033958558)) (node (lf 46734412128261) (lf 1044925283906158628) (lf 46734412128261) (lf 46734412128261)) (node (lf 1080992019110461640) (lf 1044926380934758438) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3416479)) (node (node (lf 97318390292621) (lf 1080976068271767592) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886871749) (lf 13288824902) (lf 130305886871749) (lf 130305886871749)) (lf 132507192074417) (lf 112155286634531))) (node (node (node (lf 10134560903) (lf 1116991671687872528) (lf 10134560903) (lf 10134560903)) (node (lf 65424767508519) (lf 9298167936022699835476) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056413) (lf 828759097855115276) (lf 2056413) (lf 2056413)) (lf 1139548160517701820)) (node (node (lf 14295408773) (lf 131952938975276) (lf 14295408773) (lf 14295408773)) (node (lf 8389107757) (lf 1130511268139532302) (lf 8389107757) (lf 8389107757)) (node (lf 7852597349) (lf 91269531746326) (lf 7852597349) (lf 7852597349)) (lf 3506491)) (node (node (lf 1026919682631049378) (lf 819741997224230942) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8412670172895966150788) (lf 1130534359494672422) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 110016824881924623630630988) (lf 891813889208533048) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 98966985670672)) (node (node (lf 11142112669538808283150) (lf 8265060173910305767468) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 925773) (lf 138004682162286) (lf 925773) (lf 925773)) (lf 66528305913909) (lf 963870386754863158)))) (node (node (node (node (lf 1335429) (lf 12214255632) (lf 1335429) (lf 1335429)) (node (lf 132504104607917) (lf 9150539922645040398388) (lf 132504104607917) (lf 132504104607917)) (node (lf 1744981) (lf 639585921796259848) (lf 1744981) (lf 1744981)) (lf 9298276040563618513076)) (node (node (lf 9597722763) (lf 1080976068271767568) (lf 9597722763) (lf 9597722763)) (node (lf 35737953542185) (lf 1130512367248523272) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101305037) (lf 6789140487533087719438) (lf 15101305037) (lf 15101305037)) (lf 3326211)) (node (node (lf 118209782210711) (lf 123157516910646) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953575583) (lf 1044920335634071572) (lf 12953575583) (lf 12953575583)) (node (lf 7986815079) (lf 1044931881579905060) (lf 7986815079) (lf 7986815079)) (lf 3211609)) (node (node (lf 22542605918217) (lf 9298275992726942973982) (lf 22542605918217) (lf 22542605918217)) (node (lf 7047028805) (lf 891813891691561016) (lf 7047028805) (lf 7047028805)) (lf 9298240007368015970476) (lf 13690830915))) (node (node (node (lf 1409392645) (lf 954849988058529808) (lf 1409392645) (lf 1409392645)) (node (lf 64325255864357) (lf 8855337980866691924032) (lf 64325255864357) (lf 64325255864357)) (node (lf 7986667543) (lf 882802293115224072) (lf 7986667543) (lf 7986667543)) (lf 66528440295481)) (node (node (lf 2080514063) (lf 109961766567966) (lf 2080514063) (lf 2080514063)) (node (lf 516157) (lf 1130494775330652172) (lf 516157) (lf 516157)) (node (lf 15101321375) (lf 11812323342) (lf 15101321375) (lf 15101321375)) (lf 3408159)) (node (node (lf 1269899) (lf 138551887888456) (lf 1269899) (lf 1269899)) (node (lf 12953575609) (lf 1044920335768289302) (lf 12953575609) (lf 12953575609)) (node (lf 108807456308923179341512744) (lf 9003056033251550101540) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3482023)) (node (node (lf 11745452171) (lf 1008911876090232872) (lf 11745452171) (lf 11745452171)) (node (lf 1044945627757707400) (lf 1071964473856475204) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 9372026984762366017710) (lf 16913031292))) (node (node (node (lf 7231862348606289805445) (lf 1144008871808172048) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 134702859460773) (lf 9371954905720602493000) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120967253) (lf 6051171644292049518604) (lf 8120967253) (lf 8120967253)) (lf 2089211)) (node (node (lf 1543675923) (lf 16107044904) (lf 1543675923) (lf 1543675923)) (node (lf 1466523) (lf 698139315632504846) (lf 1466523) (lf 1466523)) (node (lf 1876131) (lf 828743703215931412) (lf 1876131) (lf 1876131)) (lf 3440941)) (node (node (lf 1368227) (lf 139652339056726) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 11007123492) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449976939) (lf 11141038118) (lf 7449976939) (lf 7449976939)) (lf 3359103)) (node (node (lf 103915728511117) (lf 1117009263874179112) (lf 103915728511117) (lf 103915728511117)) (node (lf 1062970472097464516) (lf 1130534363923857512) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1085498367919587504) (lf 117660831105064))) (node (node (node (lf 11208351879) (lf 900819985864507408) (lf 11208351879) (lf 11208351879)) (node (lf 93696104730989123407855654) (lf 9150666047623862812768) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056415) (lf 7231952416195958210572) (lf 2056415) (lf 2056415)) (lf 14093884496544902398014)) (node (node (lf 1237015) (lf 105564793733166) (lf 1237015) (lf 1237015)) (node (lf 12685058221) (lf 1130533258372415502) (lf 12685058221) (lf 12685058221)) (node (lf 7315693637) (lf 11812388886) (lf 7315693637) (lf 7315693637)) (lf 3408193)) (node (node (lf 1368103) (lf 8264925058224903012382) (lf 1368103) (lf 1368103)) (node (lf 118210990497927) (lf 101166882185272) (lf 118210990497927) (lf 118210990497927)) (node (lf 132507057873069) (lf 129754720993336) (lf 132507057873069) (lf 132507057873069)) (lf 139648916504592)) (node (node (lf 105015240155303) (lf 9371765740242601426990) (lf 105015240155303) (lf 105015240155303)) (node (lf 598033) (lf 1269878) (lf 598033) (lf 598033)) (lf 136905641320661) (lf 1144019869408149568)))) (node (node (node (node (lf 1335431) (lf 14227767312) (lf 1335431) (lf 1335431)) (node (lf 131954281685164) (lf 9371954894725486215220) (lf 131954281685164) (lf 131954281685164)) (node (lf 7852433429) (lf 6125057697579801018376) (lf 7852433429) (lf 7852433429)) (lf 9298276040562678857908)) (node (node (lf 24740152582155) (lf 1080980466318344208) (lf 24740152582155) (lf 24740152582155)) (node (lf 11511308765289750364200) (lf 1071941932593037320) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 16980353229) (lf 8781388847497343172622) (lf 16980353229) (lf 16980353229)) (lf 3211529)) (node (node (lf 12416376981) (lf 112163071557696) (lf 12416376981) (lf 12416376981)) (node (lf 17114325175) (lf 1098963531162615828) (lf 17114325175) (lf 17114325175)) (node (lf 7449927719) (lf 8560118002699601379364) (lf 7449927719) (lf 7449927719)) (lf 3514795)) (node (node (lf 57727112241161) (lf 900818886352863272) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259970569) (lf 1071957876786708536) (lf 57729259970569) (lf 57729259970569)) (lf 8523751535) (lf 14362632278))) (node (node (node (lf 4630683653) (lf 100059182333968) (lf 4630683653) (lf 4630683653)) (node (lf 93091568025198314593337380) (lf 9298113881832055013440) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122060220809414) (lf 11812274184) (lf 122060220809414) (lf 122060220809414)) (lf 8121131065)) (node (node (lf 96217938911367) (lf 131951999451166) (lf 96217938911367) (lf 96217938911367)) (node (lf 417835) (lf 882790748511567884) (lf 417835) (lf 417835)) (node (lf 1843297) (lf 8560181040999756775438) (lf 1843297) (lf 1843297)) (lf 3522847)) (node (node (lf 10671546511) (lf 131955086458956) (lf 10671546511) (lf 10671546511)) (node (lf 869299194305118384) (lf 85222218448918) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 136905372803303) (lf 134151425392676) (lf 136905372803303) (lf 136905372803303)) (lf 3342709)) (node (node (lf 59926403964965) (lf 963880277192015912) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772262603) (lf 107762542362692) (lf 15772262603) (lf 15772262603)) (lf 1144045712696983726) (lf 774708756708950046))) (node (node (node (lf 4764803079) (lf 954858784151683088) (lf 4764803079) (lf 4764803079)) (node (lf 9002857885867424759972) (lf 8855401037858544992332) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1549304248956272712) (lf 6124994649384040972300) (lf 1549304248956272712) (lf 1549304248956272712)) (lf 14020088513050675347516)) (node (node (lf 1243039678052057092) (lf 95669054717996) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 2056347) (lf 747682759824424974) (lf 2056347) (lf 2056347)) (node (lf 1892515) (lf 7231862349700968775702) (lf 1892515) (lf 1892515)) (lf 3506479)) (node (node (lf 29140078370853) (lf 139653010145376) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377215173) (lf 828753601303609382) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040943787) (lf 101166881882168) (lf 16040943787) (lf 16040943787)) (lf 3473791)) (node (node (lf 8707709976289488486564) (lf 1080987063388209192) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854107422429315212) (lf 138004279509096) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7986913395) (lf 1144008874291871788))) (node (node (node (lf 13356032135) (lf 1116992771199516688) (lf 13356032135) (lf 13356032135)) (node (lf 855785096552530086) (lf 698136016694919176) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1728667) (lf 1044912087283597324) (lf 1728667) (lf 1728667)) (lf 140204511707326)) (node (node (lf 10256777044238822162438) (lf 131953073193006) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362592311) (lf 10403037198) (lf 4362592311) (lf 4362592311)) (node (lf 15906709733) (lf 8781695096670051434518) (lf 15906709733) (lf 15906709733)) (lf 3547567)) (node (node (lf 56628540203047) (lf 9150395795362336374814) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035937878814244998) (lf 108863463579718) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132507057823949) (lf 8560181070686570725444) (lf 132507057823949) (lf 132507057823949)) (lf 1597480)) (node (node (lf 131403519221903) (lf 8855446057362144362542) (lf 131403519221903) (lf 131403519221903)) (node (lf 6510190665) (lf 6051162634893771505672) (lf 6510190665) (lf 6510190665)) (lf 134706483601589) (lf 963880282359513160)))) (node (node (node (node (lf 1597579) (lf 16643981328) (lf 1597579) (lf 1597579)) (node (lf 7717953587) (lf 7822320307239519846454) (lf 7717953587) (lf 7717953587)) (node (lf 990909030104334484) (lf 9002749773083725561864) (lf 990909030104334484) (lf 990909030104334484)) (lf 66528440148023)) (node (node (lf 112711552835717) (lf 1117010363385823248) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953526455) (lf 85221278924808) (lf 12953526455) (lf 12953526455)) (node (lf 6510338079) (lf 792724803412082702) (lf 6510338079) (lf 6510338079)) (lf 3375377)) (node (node (lf 1220745) (lf 131954281152576) (lf 1220745) (lf 1220745)) (node (lf 9371810785588483047582) (lf 16845537300) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16040927463) (lf 8560172045895129923620) (lf 16040927463) (lf 16040927463)) (lf 3211625)) (node (node (lf 57728185999369) (lf 1135006070465789992) (lf 57728185999369) (lf 57728185999369)) (node (lf 7047028745) (lf 138001058283576) (lf 7047028745) (lf 7047028745)) (lf 140203907735787) (lf 15033172035))) (node (node (node (lf 11074084997) (lf 116553870016528) (lf 11074084997) (lf 11074084997)) (node (lf 99517816152213) (lf 9371954901322555981888) (lf 99517816152213) (lf 99517816152213)) (node (lf 122060220711062) (lf 8560181037701221892104) (lf 122060220711062) (lf 122060220711062)) (lf 136905574121656)) (node (node (lf 95668115988618) (lf 11543085096) (lf 95668115988618) (lf 95668115988618)) (node (lf 1548459) (lf 1130531059214909452) (lf 1548459) (lf 1548459)) (node (lf 843877) (lf 130851414065166) (lf 843877) (lf 843877)) (lf 3162407)) (node (node (lf 1581215) (lf 131955623329876) (lf 1581215) (lf 1581215)) (node (lf 1630403) (lf 828752501791981604) (lf 1630403) (lf 1630403)) (node (lf 132506789388489) (lf 11812519974) (lf 132506789388489) (lf 132506789388489)) (lf 3187075)) (node (node (lf 11068532857727317475340) (lf 1144024264971190312) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7315497029) (lf 1130533262130511942) (lf 7315497029) (lf 7315497029)) (lf 7584211049) (lf 963877533244899358))) (node (node (node (lf 2617434119) (lf 1144009971319816208) (lf 2617434119) (lf 2617434119)) (node (lf 9002857885867424645268) (lf 9372026965513663807564) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 104576584825608356753915930) (lf 90169349013516) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 139104664527037)) (node (node (lf 12147925139) (lf 112161729380396) (lf 12147925139) (lf 12147925139)) (node (lf 4362575917) (lf 828747553117241358) (lf 4362575917) (lf 4362575917)) (node (lf 1990819) (lf 90170020102166) (lf 1990819) (lf 1990819)) (lf 3424567)) (node (node (lf 99517413499013) (lf 138555109113976) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172896167502018) (lf 1044926383417786406) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 68726792478765) (lf 13288996934) (lf 68726792478765) (lf 68726792478765)) (lf 548880)) (node (node (lf 8707709976289488437388) (lf 8264925065921484406828) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 909327) (lf 15838961772) (lf 909327) (lf 909327)) (lf 2007157) (lf 954870335466537012))) (node (node (node (lf 9740205138888510980100) (lf 1116998268757737488) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 855784546461073558) (lf 738675560167014408) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1810525) (lf 6789068429939049660430) (lf 1810525) (lf 1810525)) (lf 3162371)) (node (node (lf 12282224791) (lf 117659824472116) (lf 12282224791) (lf 12282224791)) (node (lf 4228309039) (lf 747682760227078164) (lf 4228309039) (lf 4228309039)) (node (lf 16443613413) (lf 7231871364596804927524) (lf 16443613413) (lf 16443613413)) (lf 3260741)) (node (node (lf 127005875364007) (lf 9150404802561591132190) (lf 127005875364007) (lf 127005875364007)) (node (lf 4899528773) (lf 138004548419692) (lf 4899528773) (lf 4899528773)) (node (lf 132507057627309) (lf 134153572876356) (lf 132507057627309) (lf 132507057627309)) (lf 11678277678)) (node (node (lf 8781505959783715651750) (lf 8265006135112823734324) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7584096273) (lf 630578722541502472) (lf 7584096273) (lf 7584096273)) (lf 136905641205973) (lf 963886874261880867))))))
set_option maxRecDepth 524288 in
private def p20132 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10da748c0f900453a2e2dc85ac9d130e4c745417b8a26052c744817a83bf090c16c41d983b20afc0ef4e3f8b7614b2361c05f029639ac3618e3e9c9f0e4c7274e8f806e393a00dc01b014139962808e649b430c4c6d046c78dd61b1a737c1951cdd386e70d852e9d1b12c46ff4e8b806e1afc6df8e4e8a370654317851b1d13386c2984e878d061c1a727c33909d2393a740c33b1d0103462ec847d01a21032742c1d1042d0d3e19c834e9cdf052c2898e6e9b97053c6e54e838052020a740c42d06d5372e1398dca9cff01c41bd4e7d80ee3752392c69d0e4a14ba1bbc33f06ed39ee249842086ef0df41bb47418a3e171c2a347278e821c9a73cc041011139de27884190bd50a5e0c98267052e146a371c7510dc60ae206dc0cf082a00dc06d4e75882e11526f1c14f1b95109e0a78de28847108c23184268d8b018c3624365867a0d92739c3a7038d03de01b8415019e0d3c07b86f90d531cfc3544e71808603b2737c26502f5399619e80471cc91b1672c86c50a37052c28d4e6d8a9e15a2735c0cf01ed39a60f88df28e17135426b80228d8b1b143854e6780aa020a732c3cd06c5398e02180a29cc3015c72c47018b921512346c68d0e01152629083a1038f13ec2a44091808602440e380a09c57052c02a851b8a3638aa2d8c5510b6138760d882d88df7387437d4e5f805a385a72ec14b0a3a05ea72dc5230311396619d851908560daa72bc1f31be5394e02581269c87144c13286391c86386c72941cf839e071c16c46c58e2a1b1272ac46d079d394e27285309c2f0ce42788413069d10fe19f83a31c2d10f621e846b087d377e03b8dde9ca3100c21d4e4f882a0d3a6ccc33d1b3139361358e429c971aac3844e499c76015c34dc723010609f638a869a84f709ec162827c9c8f13e431d8548806b052401a4e458c1a08942654e43829638fa720c14b04ce06540bd8e1b0a6538fe289805f02f50dce19f83728d871b0c355c72d0d55097e038837684b7097c15e825a9b9701dc6e54965820212cc21d461788ce118418b86788c23053402281648b2702bc05889648997185c26586108b1f164c264858e9c7b1924245809b1c0a15940e0874b8e961b4639786d0946f17942f38a369c771444298416d8a1205b271cc31304e936560f4864b1b291c963758724814b023c0524e03861a380a71bc0bd0356023c0ee4e35867a123424783668dd31d6c15c86f70dd138ce13887550dbf1cf436f4e31880a1772398c7070e821cc2717c08f017538b60a881ab004538ae133817a9c53005c2704e278c6618e46b94e258676018c1b546bb8d761cce39687329c47088416c4e21829e149c2704e1f8b6a1a5270ec7410d2d386e2da871c8e0b1c1439f86949c3306a40fe4e1780820d9270ac51f0a89195e1708656869b0ce41a64e138e7e1c12708c2671345195e32486568bb319442ec46e1867213a41c7834c8bb3176423e4035845a13ac01a815a8d7f13a41c98530852f0a5c35f873f0dc1383e30486648cf70404259813c815312d418e867a814f029c00580a89c1b124c1a883d09c17193c25886789c1304a418280b30269381e2a185d48e230be438846058c0a17cc2704e0585ce159432d4e03835208241014e018c9e0c4433d4667892e199a342c14d007e141c125816a8d07001c34286829bff0c6c33e4dfd89f60d7a34ccde70d3106260a78273031137ee15186449bf30c5c33b4df78a52061e0a781869beb12dc0a34df3829e148c0c34df18c06190a6f7c22104ed1c4617083288d131a2438884549bdb24e404d88e89b830b7c6c5467d8c9e19f2579c33d029a013401140058a020f2c1b34001800a00046e046a58e821a9239ac2e9028d1a36346873495e32bcc578847c9bd7142402683629bd31c543804183829e060a6e0c0db1b82115235cc7410d711af62908de48d231a4435e4093825e024a0f7c1ef03da0b626f3c72d0e210dd619f83749bcb0cfc1bb4ddf867e377a6f1c523031137860a781889bbf14a41bb4ddd828222b26edc0e101ce008a6ecc1a90405375e249841e86f70cfc1bd4dd5867e14a41bd418b829e14a40c547398dfe1a9e39686a68e531ce43944dd3891e0f426e0cdc10d49374624882f11b9f19343334dcd8e821bea6e5c5290311372639487390df91b363a386cc9b8f1bfc34486a701ad37161758dac9b87115437d8dc18e821c3a33bc64f0ced36fe37d87410e3d36f6095812f017536ee2f282e50cb11d2636d873d0e9115360d481fe8a97152c263854c9b73134c26c85ac9b6f131c26485ac9b6b03ac1ae84269b671d3c3a14db1859a081a6d7c15102a60b626d6c1a903b5362e32585971b1536ae1dc847c9b53193417985870cd1369e6cd83248db31d1c36c4da586820d0c23e4da3813e057c0ee4da1844236726cfc0af094e36426cec1a905de0b626cdc7450ddd366628283648b6b1cfc35f45b38b6613442da40c1815e363205fc0bf002603026cbc6ed06491c663ad86f5864a1a4e34986f48d031a0438c84c49b2b19c43abc7570dab1cbc36a46d38ea21b4a6c9c40308411d163a387449b1b192c6c64d9182520bec19481351b1f1bb4356c7510d59363625381290b2e0c2433881350e2f1d6435ac7170d691d3e3a8874e9b170bf42528671065b0ca4195c74f0ea21bb2157c32d055e0caa6c4c3b7079d) (ReplayFast.packedGroup 6 0x36dc70a40d78a3e13dc2e1854480b7327402d83dd01ae023202dc05b024a377202ec3bf0dc1016e046837d00b60e941d380f51916324c648805d0a3a0464640842d06d61c246f3811f08aa105463e40f587ba023402d80d7874a34b202dc05b011a0df406b8c8b192a324c07a805d02323204216836b0e1a1b1c73787f489771244330434b89ca170429640d78976016e02d8d03011a0e8c67f80d7023e331a06bc0370dce105437f86a70232334c06780d680b702341d1805b192a32441a587f5824a323a35fc52506f50d2e28981950d7e3a2438e8c7d0b6a0454640805f1cdd016e0928d33011a016c1d1834b0232065408f8cd51992033c01b86e7082a371a1a5cd1f032a344a02dc125011a0e8c1be811900b634cc28987f50e3a16d408f8513069639bc66b8e89198514ce2da85328feb14c42748d208697345c289834a81c7038c06947f389ce18d429847f18066383a39fc4f1069d1cf615d827e8e77010422bc4fb06c503d6289851d1a45023674d80f5011a00ec08c84571902324c2168061023e049463e84c1191e322c132851d1cd6392c1b5445781ea3a6c22b811f024a0f74686873b0e82349a39dcd15199613ec27c8d1d0846096c5028d2888af115c034808d0d0700ec04445558856337222bc1251d3603d40468119023e115c6408c7d191e32546458ea51925115e22b83dd1a29115e22b83dd1a46332c68081950c721cb46928e948697344c6648d171bba3a2207ac0f506963a84035873b1c790d2e74d834a898711ac25e44bb87ba34b21a5c73d09f6349c3a08e9e82f73694685408d811a046407a817b189e324464083c10696324c2168a43023e31f420a84bb14910d2e035873b1d4e32520bdc08d01ea04640bd8e73023e337c02c83dd1a3a317466583390066022c1e080cf082a0d2c37c867f0fe21fcc25dc493083e116623983d082f7023407a811902f6115c02c8125023e0f7468e8d2318ba332c68a83390066383c27484150c72022c06786f90dfe373433f8de70e3e130c22c83f10a5912e6034875088af0f7466c4263885a10bc695417b811a03d408c806b06f2047c092827b02f601641318d311a0609ac73c426384c6344c6648d1919fa0ce4274826b08ad098e1318cff198e341c19c84e904d2115e21780f684c709940ca89a282f7336c66a8cd719ba334c274805b0a3503d639f806b0e763922046c11902f6313c2aa808d192a13ec7398c931b761d04646408d99022b4456a80411d4e324c19d8061085a14443fa836b0e0e1c243558de708ae12e425d811f024a31f464780cf005e39ac31c80f50d06098c22a808d026a104620886b708bd115e22b84530c66103c64c4ea7990201ac1bc8c9b191609ac217862d1442293429ac2a304f505ee1ee817b1ce604942aa811919b2345429a8d0104ca09ec6958e79885e288229ac0691cf105ee092811f1d361554020811907ba33646918c5d1a2a332c02c808b0c72033c017817b09823402299c71d0a6a12fc2994ea5832a099421686c2898301a4044417b82960994737819502f61b0426086829d47106c6cc4e9b80d60dd26eecddd1a3218b468b472f8c5e1cba2aace9b0aaa39cc750c385192539ce035873a8aab39e4035801700823a6c27d836506c6124c19e8d270a3e39cc2a385c307aa11cc2aa84e10bde047c2104e9f870a3432693c3dd07be349a74dce9b00d61cf274ec3b901252d165a18b4508f93a6e1ba873c9d330f041a64e8f9b7e3902724c399071a347a721ce4109d200dc38f8dcd069d34967328d249c8313a42974e3d87323252707c3c10dc1281620a82311409381628083629bbb18c431c8d3099330d942828c989b770f741ed8c969b6b11ac2104da59a1e065467d475183e61d1e29381868e7f0e341c28d1c800f1a9c003473d87320e1469143798a520de239dc52106f103466d280d08e5f144c720438b8716392228dc5130a350a5e02a82968e5b0654721471b85ce38f2380c4f70e011c563248e048e27193470746f7828a377232ec4931b6904d6094813482bb192432e4149829205720adc14902b50d2619c834886970ce41a54133825204ca1b5c33b06d505e60a581788cdb192c33646738c9619ca337c64b0cdd1bae3248dba8cb3192432c465b8c92196a338c64b0ce11b9e1c98e8e8d6f1bdc35b468f8dd61a3a34ec6eb0d391a2e38a868a8d931cbc36446a18e5e1a8236dc73d0db51a1e3a386868dbb1d4436e46e58e5a1cea33fc73f0cfd131638d84c488bf1c4c22f42b98dce0ae2343c6e50571001e34380068cff19fc003468b8d16001a347c68f000d398629283729cbb018c72e4e318712398212fc33f04bd05b60a6816c9c131944718467b825619ea333c64d0ccd37f62538e08806b066c01a4005867a001233cc33d1bf90626039818881a704b406945dd8ca217720d9c151036519d632786748777193c33c4185829e06121a0c341077505ae0a6816a82cf05340b34169829a05a21b0c33d06c10d9e19e83668ab3194c2ac46658c9a1992331c64d0cc51986326866086f30cfc1bc440d868610320b2c14d02c904f6095813c8cd319343344363867a0d8a1afc33d06bd396e0398e5a9cd301bc7344e97862e382a054c64f0151062e03b818a9bd70cf46f54da9892e36a274acd011a3a144c744405d80ba018c6454e938806)) (q (ReplayFast.packedGroup 6 0x2e445a3818d16bd370e6e1819b032a2cf26e1cb3f03222d5a354c03f00823bec6e18b27160a00245c384b9172e14340208b8b004a393c1c986f91c261aa43728b8f1bee378c6ea81f104c210a456f80591cd5370e004803f00f6066c5908afd151613a431c83931b8610a42168dd516853bee16082cf04aa2c3c5c88b47045a2ea4587846908ee107c47ec41511f92dee092812d058211a41678477025e3bec5878b9116f63ccc12a8b47031a08b45af814f00d23c540118ba9083e10543ef4efb9df62e1a78bc3a901113bee092812d025e3ccc77d819b03222d5c0a780691e2a3c640114efb88f604b4238846908ee04bc5908afd167e065459e814f00d23c54011841f16820cfc77d84151e2e2d12799c03f1dbd33662e484f719b13b7e0e68ede9e6318c43444f2f85a60b0409780a3014e01140eb4f2d80860282795c20704253ca6096812f029e01dc01140c383e2030a78fce5b0a4611c423b80771e3d347668e816b04921082793c4a902693c9627281970a5d030e097812b00de030a791c0771bed1c961ce84eb033a1c92790c47108ee01dc2948dcb1e3f10ec1bd4f1d969206745e64ae988f611c4234847715e20f6c5744d978256051a5b7c6ad1b2d035e29382c9059e035c13c49eb89ee151a4bdcb53164a0b24167812b16de09d4132897b015a27aa78dc4cf00453c6619f847108d211dc08f8119024a107c5828439164e2e2c5c784151e2f10b44014f15825a04bc19e804100453c4e5d78d0d172e1cfc77e8be29a1b2d245cb8d0d16293c462f685dc81af053c27b82cf08ee154406b84e10c761772780c2c1059e148c2a28e171e0237842fe8049053a0962787c02b004e2ab2786c51f0b593c2e1dd85ac9e1315447104f07867a0cfc1d7427384e604446e584369e0b143c31685308e1704b4097870a99ab33547184f0389a21642041c42b01052a2e545804d008229fa545ca8b007e2d02780c12d025e05a40a684cd00453bfe17d83268e27125417887128d1310ac3448e589dfb092c0b34889889a113c44445778ada15dc2704efb86860cfc21c46f185ee09b419386df0de13be61aa83b29de715ec24b840306a23bcc20e8d890c093bde2ba856b09c1181e2fa860709c136560d380b11b29184e26984c70c253bd61d983ab0a420dea6cac3070b3a3652739c3031ce53bce29c836d0751070e239846d087506fe0e182b1037d3bc61c8838f18913bbe61e839d1af9154e2a983409d8b1d3c76242059c8a0952100c205058e08026ffc5a71bfd3bb62ce81e89aab0cac3374d0b9aaa39bc6854eeb8922373a774c2ed1b9d3b9e231843a9dcb01bc0c14ee3820e09e2770c309095219c276fc50302d11ba6325861d04361ba433746d78dae07a276ec50302cd1b5e35a86d69db705c40f347498e9208da76cc2b7046d39ce24e8e729daf1594245815c8e2b122c38a4ed58bfa1992769c55b0cd13b460be8e388adf15e42b784e09d9f0bf4753c4a11d4d3b3617e866e9d5712947554ecb85ca17a432c4ec9895a3b1e18b83ba9d670bcc7594ec5894e0c247554ec3851e0c92760c22104b13afe23683d49d7b14041b24ebb9b4e196275ccd9b0cb53ade23983d49d6b05bc13746b18dbe1ac2759c4911d3d3ac629381849d5f101c0694ead831e34ea755c5970ce13aa63a286589d4f186c3374ea583aa140c0b54ea3880610e2750c17104dd3a7e2be8dce9d330c24337871702693a562ce86709d1f1d4c3a286ea9d0f0b1c0eb4e838912178c32c4e81894a39d26d9cdb30cb139e6311866e9ceb0c0c739c61d0cdd39be28381669c97012c7024e498092059271ec0ef04f1385e27e81669c1f059c0b284c70012061a6eec07506e91c1635086b2810701541c4851d01061c141b54dc3882a00dc6e1834e9b8f13f46ddc03f02d136961d28e729a5b12b41dd4d2b8c6639d239fc4190e7d07ee03781fa9a5300a41ca8c929a4f1bb41944d198a123462692c27d010134360248d0c9a47011c1b04d218a1201341b34d1f8092094c6694d1d849605aa68cc04d06c91c96013850d019616fc39280809a2b002c1a041e583ca268a689c04b1d45343627e8d01849205aa67fc0750d79337e27a8e9899bb03a412c43b7876e156266cc5210a8d335e11082788a2f145c02a80c903ca020470f817899ab1c1403f4cd38a0e05aa665c221062609e2664c4610875331e2638de499870bbc6d64c9b81d2364a64cc0fb01a5325e27e8168992710541a74c919bc2061c0b58da102d1323e284816a991b14240b44c81839605a2344c6890e1100be067808b005e0cec74386e498fb00fc0b24007806e0ce4067800701b5317603586bc95ab01ac1d2808895a301041d380889347144c0cb817887b301540cb8e8287a70f4c23283d88e8f15fc2e741fb83f61d1a2aac42d0aa912fe74787f081ef0c5413c408d8e3e37341f486e080b7016c03489a3011a3754649408d9346016c046837d01ee325c28a81191902018421686e50e121aac08f812518fa323c7358269193503de19d806906fa149c6f08261023e046463e8c8100c210b473586ab0e121b9425f851101ee32541d38c908dcb018474046258bae385c31286e50dfd2816110825493470f7450289a31a19290e0d884e0940b016c03487511baa349a4d1c05b00d23752131c26319b11fd66df852c81eb) (ReplayFast.packedGroup 6 0x5b21ddc31107751a2676c81ba8cff0c243374625894239e22d8c48f0979163e16f83228b0f12a4356874f026609a433745478b4e02a223dc289055d117e1da848708bd115607f831504e910e62fe866288370b8474143e18b0e199a1e5c31b0b4e19da164c31d096a0eea160c3c7079611f2139c02b09d60e2a0e8c055134503c62748e5f0c661fd206bc4e51c7d033e5ef8b87039a140c16082cf011609640b340c39c3605e2036c5fb0cc9017e036811080b700647144007800e2e1a028c36f087100be022805a800f2f7c003841b005e1efc0288595005e073476f80090b920b4c1648dbd1e5501462e48471059201442a8851f1e150146017841b09ee2d943f48be5031e064c76f81cd00fe2e5c686802502ce2ebc77e822b072a2f8c78985d70c561a32017c41b08f611a40e980cf01ae00bc19f807707423ca478f8b9703322d2402283d10b1d00be06780d7178200bc0e9805f08f6030c234847108ee2bc41be841b01e23c3c02840d78a461d440f9801900e6035c0c2405180a22b0c5f280c519a903c627b85c90a4615140e9837d018611ec238846908ee3b7c0e6804900fe00240b38e571bc20a745788bc117ca2c545d78b9700a2105479840cf88e2148c23b80cf00ee378c1bd81070875033e5e380c3019d017e02f80470755033e1f08af68117012476f407f809a3b7a003cbdf005e151c0e881550a063b7c0e680491dfa009402681670456001c03f8a8b152229ec54d84e90726324c31986ff0e6639dc2eb8a9e80ff01fc045811b165d022e0cb811b164501fe03f8b0f17a22ea427880f080ff065c1cf8aff16d2022c5ac400797be074428181cd02ce08ac2a38efd1dbe01340248423004a01140aa802f08e211dc13980c30876033c03f800715d62b3c57a8ae5073e022e0458e5e80ff2cbc5948afb166e01fc59a4007800e10bc5ea8bb7163613a4078cd2901171ce406d40078f2a022c58d80071591022e0288423025611545878b1716122aa41cf850f0c5a397c20986250672022c381898901e21a3a22ac007157a2b1455b807f873e18b472f85d70d19001e02880c50116001c5d48bb3073e34ac34c807e819f11c423b843b004a2a2c53d8a7314fa29dc54f833901b61054067808b00b210bc35187ff0cfd07460e8841b805e2a8a0e8c547005e1d04139876b0836074403b8bbd00de1f9c1f08f1d0b8a16c20e8c547005e1d04139876b08362d1c015805308e211dc5ea843b03a2115434a807f06fa0e241bc8bbc88ab384c7188dd517790746017874103a203243f34273825a11c423b812b00e609ca20dc19d005e1d042a3841b00121d4478e84551e422d0a22ac3e103a22b4a20dc053033a00bc3a085470d12106c57e8029067a0e7c0a7847b025a11c42348477025e3ca40118b4500de14443f386e50e1a1a7403f80c500be2ab220dc33d073e053c23d812d08e211a423b812f00963ca40118b4500e61444590842d0dca1c246f3841b07623af220dc40f083611543198b4a8d1306743a08b410d12048457e4689833a1b9c20a86f90dfe384c6f38b4d073e38c43168b4308aa372c2178b208a8f00bc35486890a8e1f7a344ca870d122a42354c02f1dbe1aa4004875101862002354c6a915222a040ca8a86900320044018b97033e2f32401c3df15d6067c56f480194ee0f7c54b458f839a140c2e48f010b1d017e097805e8fd32d940c78b488f7f2d3c0c78b6a8e831efc3a08a908d1b1a3473b47e795d6067456945b18a4e07cc2d8476b965e067459046a98d521daa3efcb91033a2cfa2a3c19f0a8d1efe3df8b5f031e2d1a3dfc197033a2cf23b5cb91032e2d5a3a0ca81032229fa354c19f03262d7a344c19b033e29fa2a3ca9103322d1a0e9c5c90a4627aa0e8c12f025607c405c405f83a2028202dc50303a605a2017c119023e1aa42a38125025a11c423b812f005e1d041d383a50872017c0a7806900461dac344847708d2107c0928afb1652105459282c1059e016a3b5c47708d2107c09282c1059e2c345d2841516ee016e799805b04aa08b43ef468988ee11a420f812f025a01a40a78023025610b4401876b0f7e1a2425c8e69015e2ba2344cb01082a2dca02dcf331cd2016a02fc47108ee10e409282c9059e09d4344805f04ca06343f4842d010a1f9a3f4c47b08e211a423b8b771e662d123f3c12d025e1f9c3f4802280bf11dc234841f025a04bc57f8b5d00be2d623a0c1250a8e00bc27b84c101120194035880115ae2d745a9874107c22d92400c68908e211dc21c8125059e0b2413a82d304ca063440081fd16ee2b6c216897b10e9200627b8f330e822d0c56983e116911a26591818d164a3ccc590402f8d1213040178b568d132c14593812d08e211a423b812f074e0e9420f8b8b08722e3c02fc415085a200c4008085004500be593805f02962c142388477011201940358adf08722e3c216851d0d1239945598385005d1a26582846908ee107c5c5841506fe29222a3c12500822e1c2e4854711fa2c9c5828b8b16ae017c20a808719b2152c5c7862706fe1a245ce4547970e172427b8523010e151a47ec47708d2010420f8b8705820b3c092803f04aa01ec23d8471059209d447e8b2115fa2cf4545841504ca021c66c8a1f06fe2d1247ec47708d2107c0c68aff16b208b447e46a9824a2dec01f86a91b86))) (q (q (ReplayFast.packedGroup 6 0x23d25a9cc2b0ce6072c63280c5149d2d265a48b4b169b339c6a182691a9d017e0e581c518ca0b64062822300be329a5a5c17116912af625183090c4a03cc55e4b49945225f45168b47860a16625a2c99313ae26a44b589db05fe16625a1c13f162908fe11f82d88eaf046413c46739a8630ac0cc8d08842b167425282150eae19ca59fc2150eae2a7a33ec5950cf92c56037891c83ab00ec0ea4afb88e20b62515c1a903fa1534055859514563c9a545ceb10ced293e05f8ca680d301a46f0406f864201ba2ccc59913a628ae38b8ee08e770c646ce45798af21cea10ac59d04291bd608782788317062c0c1807308791b4661081911891085605881ea83430b8432c40cf8da21aca037c06f1546033c140829b05520bf459f8b14819f2a8c03780cf042a293a067c0cf15160684037847b126a239404d80a718ea2bec2fe843918da1724323447b85e22c22067c06f019e2a8a10ac2df11c9033e37a88f480df08540d0806f168217f415482f10c9a2a8c23d82211b42095c2348ed3019d11ee17e890f119a254423d86ed0e9e3aaa10ac1a100de2d041548aa3042a2d0c1108a2a9687243c46688f5051205c44a88d390b323ac46a94b418afa10e2037c06f15460a6c5a0406f80de2c161fa89508cdb31b40628cae80df06840378aa316822c1417e82af0dda1ab43364b4195f60bf41578b3f8dda1d3c4a9890f0c3a19be252866e80df365c0d482f10c9a15f4105873b03ae330c0a6815f028e0c646ce8225048236a403780a3003e168259ec603166f03a412d474185de1d0412a4b3584f203fc0a34b2f8a860ec252ac3fb14a92ca62518d90961b2c344c94b278b0219a2592ceb1015106860d0895496471bb435689ea962b163c4724b098af6199a54fc4a51d2906860d08aa305520a0417082fd064e1bb43a7829b12a63a044874a4b85f627aa3b5c2e11b3d06860d082e1149e2a8a06ecde308790366082836f0879000e06e800301b106860d082e1153e0bf452582210ed60ca255ec71702651dae18986ed0d5a1dac45a84a91c7a04ca554c46308e60f5a525ca9f05fa0b8419486ed0dde1d3c3a28a4b05fa0b8419486ed0e9e243c2528e7512a61b741f7892a81f303a411180f8953f2a7c0d04a2b9456051a2c3c2fd0b0d2a2e11081470ed70c4c3b54a8188c23afa53ec2c504a9068655181a105c2293e6c589509497177c55e865912a6116c73a890e834323d40d089a305f20b8419486ed0d5a255c336ca4b14fe19b2525c22114570c543b541a1834223d24e9c4a9150106860d089a312ae1bd639988e48b0f1d0c3a685870de91b762a18642834306840a3466d9e4e22d20d0c1a111e9078e07e8e90834302c447a82e10e221bbc3a281a101d22aa455e864083431c4437986c90dde1d14376874f05de268c170866d03c62af458a825904b60b140aa86dd1456243c31289d302e20682515c67b0202049c03280888343292c4e9828903411b765168a4f13b60a240b881a180fa06820f1c9a303c6255a336c7110dde1d141708aa303c6150c55e864283c71c4437686dd0da62a2c1708afb196a356409b8ee519ea350c33681e314fa243c30e8b088cdb1bbc3a286ed0e9e19c46b8866d08b6171c13586591ada18a451540f981f23aba590c3231b1e04ca586c96b161a274a58dc30502692c5e09682231b392b3e05b8ace962b057c072825a961f32a47728d38961b02b418288fc95f72c3457d89d8961b0a541448a2a9613243c46681711d420adc0f34b05919a0a544a94b0182e2233257fc5df0cb12bf66e4856880df082c39d806e95f70a2c4d44a9f953e255a57ac6ad1a4d2bc61a883d295d7096c574c69508452b966c7813495bf1adc56dc40108bd2b5e077812695a701cc0c342d3859a0afc1698a42959f02d40114ac981be008a562c2250bb92b0e12b8259009205a2559c2f7065115062a08ab2957b177c3018659091224f2400c65b09ab20043a6406f83520bbc2a682031986075c0a7808f00de3cbc0af8c911b3a135455bc22300452ace300863e8f7f124c1a887bf08392ab60b88c9e8daf37f418286d694ef29dc004804106f60ec2554caa912a5290e6d78a4305b12aa620d893c95170be45454aa39346255a54fc547028d068e0b781a2953705c414d8a1c952f150c2e94a8b85ee27b2543c22505b12a06056813494ff02c4057896e94fb27e44ec8a2b05f23b6a53dc04706cd29de1d983a900d60dea539c0690305287e1a883ce93d702bc253813493470b240a3423b84760b622d5c5ab09c11016202841c838315940e041ad835a0eda4bdc2f71b4d23f6251813490eb0bec09a4803815e364238dc2e10e2a1c6c3a682b510031a4c19447ff862a0b623fac1ad0ab11fa60228c808fcf03cc3efc4a302651efe23983ce8f2b0d4407484228ed703fc13c4741859a07720e0c09b03811cfe0f486d30dd903de11080f68e770bbc10581610b4b06a40eb45a18b42169427040f1873e03c225fc5131e490e3e1c784be81af143406b4739862e3b8a399c4a51b291c0e2548e9887b30e7c1ec41e580aa0792018c03119bd1c0601b8c928cff12a433f46258606189221cc2f108711b962448eca8d5300dc39f46a385ce3b5a0b5c4fd02d51a7629187008d3318b47134695809a3232347c2ed1dd51a361d3873a86f301dc1bc416d809a) (ReplayFast.packedGroup 6 0x302617e8c0785220c9a5f1c57b0cc1069630e81a4979b0bdc17e8a2c86071ab43a7835d1dc202ac18146e98d5a2f32254c49717c50c0e2ca8206834b0c0c143821b025212a433f87030dd21d5405581a50dbe3ad40fe4be58ab63ba25f1c58117bf17e43304bd58a4213825e8c5fb0cc1006e021801b1ce12f36376858e978312cc0878e50977b0c0c3118e330c492ede0eb804502d52ece1148baf8bde38225d4c30913d52e96083827b1e4610f25cecb4708e638325cbc5df0c812e4601f8126971f12cc0808e508fcf0c043f34a1d833a35b2358c04d191d09c607984a304e21ac4099410d841a04324fdcb8f13f60a3c50e4b8f850a0a244ff4b8b8bfe13825bdc2851a852dde0ed81d716e701146694b69803a003c0514b65808a010c12a467d8cfa1bb22d5c2fd1d5516a62d485aa96bf0bdc30e84a51aaa0aba5aec2590092095a5acc2f10c1212543344b15823e2c525abc03b09810d761848f2681d70d740758dd687af124c1eb847308492c565a1803f04a9017e02f8b1492fb0654615405f80be25f41068b0496a70db41d84b4d85ee0c8a514ca2909fa13e412d4b4b85fa1294193832b1ce925f658a82a512f92d262018b4786a2375a5a2c0af0e0519c638c867083ff05440a781fe84db1ac41364b4384aa1c140b44b3f80ca38ba587cdb702d125f64be8b149587194c70e4a878806124c1a8841c94ff0c34174833692fb0ba402f810d861a0cda084c10d0212008a3ffc30113d51d2e3288a8680bf2c54152805e8e170b7c19445d98bb2183237ac3150de91c1612a850704b11b5e11087fe85730ae44e946cb834e1b4a15cc6b505710fee12b85031585070604d8565037d0316056870281171c14066405f962a022c06282f10cca125c49a805f07f6254202fc0c501160bc433284610cc6070404580c505e2198c2ba805f11ca199424b89350136029c4ab86cb0b9223345618221121e18fc4a9861d051a31ca365c08b018a0bc4332849700be239419b82c50e9625f233ec74f0cfd070618785c51c01022e0458b14812305bc13b408b85d22554324805f11ca0b9c47a81a7018a1c2c4ab864f06220c3c09f88b514fe37f436b8129060a19f435785950d0e1b2c700821903821184236847104ae096416c89350d2a022c04883d68e1723d4183805f11ca069c09f88b513a61acc36a870a953f0bf41944a4f860e2a7a511c1a703751d2e12b825901ca325c32340c5818a2c52385c30701623bb2351c2e70d461d2c0e040c5827e0314174870b11ea288c45a81a7015a2544369c59b0dad19f618286ad0da604d40f4849b0cf9288e58483e9126925f6053830b12a6243c49a809b12fa0a34466497d8662319a385c05f11c90c3e18883368367066c69d40c5827e06cc18580c505d20c3a0d9c0bf036511de6128c170336309a0d9c0c514fe23d448788cd036606142918a73149d06ce0b881b31942301408c8c8304d23292187c22104aa044c13c41b382e232840cc8c8a818b04fc062417788c2107a062c0c50a0e017c0b4800b0012094c01f8045061e090434a82e902ee09dc0c384d309a218340d9818305b211dc234841e830711d4233841e82ef09dc6f98644818b017c2838169007e0114005800901721a540c180c5042616e44be85c911ea29fc487870b144605dc0b88cb318a60e3c658497d91ea29fc4be8b0198a6032c6044a23919a05c4651819f180925f60c183d314fe1c2c466819302e22fcc60583c114451c2e62880cb18090c3e185830f030602e419880c591ea031458089a912fa02b43854a2b9456343c7568c32945728ac0cb819d19f51c8639487208207040c7684b0d9d0e0cda54dcc371a7e063c6884a2b983206446114275861a09d20eac2ef02be07522d7c5270b5d01be291854480bf017c037830d0632051a197c61b0e0501be037832f1239260e29b8644865f017c197805f06162a6c0b78a2b030a3b94539852306160c3c53f898311992a6e02f830b1536243a57dc4090be22b1254dca2b119a34fc0b888f494570cc402fcb15054a0bbc02f827584120cda10ac309145507ae110827480bf01bc10a805f054a07aa02fc06f15f627c410a805f161a2a6c69f4b0d80de26bc57dc2a5042919b63368c36842b085458a4aa3950a2dc40cf8b7c9473183412b4983980e2c3c0cf8caa818b308c64f80c518c11c2e64f8c07032632a210ac05f05de0cda0f5c29b13e2060c7728a1d00e60aa451e818b1472187c0f58983015a03cc64441eb93e2287417f816f164a085451f405f80be0a6c0f546d18da230aa0f5c05f00de07ac19a89f1143a0bfc0b88b3f154507ae02f806f066a26ba02fcb43044209e458a805f168607ac11080731be6061c08c870a93b72e8c5ec819b16a11c2e177811304aa057c0e2870b05b225ae5d18bd9033e2a920f5c22102de083c177899313ae2d142c9896b060a2d1c4ed864f1d2e2c3435986d503d6079c2ca81a515f638025a2c16f168a0b244ed4b45860e2cfa5a1c05f162a083c0c28eb114e63b942918b43168a29fc5274b458cee2d12527cc11197a067c65a405f9bde017a514ce150ced27de206847c80bf2d0c58a820f119a2d2402f83f513ed017e705864f1452017c5a6897d015a293a02fcb6b05de0464615805f0ce528a60b883f514512d265a58b4911e92d2e08c8b531696)) (q (ReplayFast.packedGroup 6 0x26cc1b486530ca211bc23a814d075213f4270853b139210dc22289c28f9f36841b486291bae26cc0c187cf13820eac20986851631375e1df83c115572c4c0178aaa8f9f2c1c1b4862905861934168814d03061f3c28384fd0e0a2c6458ec3a91bad1f3e1b486530ca211bc23a8437163a10ac31887cf136e275466cccd909c137de0918b189be7189c319862d17d636ee2838dba9bcf141c68f824b03061852000c42b00023cc225cc4b916e937266e4852e9baf26f44da85e9132d26ae5b082cb05a22e4c13b819304ce26aa2d7c6530c9e07cc2d74dd5823a2a926e4caa5032e2db2680c0491a01370e0c98e2a9b7719443268d1f030618326d0c47908ce0f4401783ce8c5318a41be8dbb1b4236f63178dea9b770e143148b789b430e341c28ba68c530df43148ae51b41282e6ca8b7c8c5f11e4233807f1a1a0f52314c39f1b2a2f622ddc6270c5e18a45c68a0b176915a62a785bb0ad126b613389ac9b4336541cc8a929b3b2a5403f8a849b2b053427e8bd49b2700b402e4c2d8ca6194419f8c2c9ae318e45cd4d4f8b7e2e02505c6510c9a282a1cecd41073a139c5c1439d873a353c2974a0b8496282a5eac6530ca20cfc5ea40a5808a072c0524d6f804e00a45554d5596c6361c02a839f0e5d146e6a085250a362f9c2dd8d868a37350429285bf17b62d9c2728055073e146a6a9c027019602021e2c3c506990e0e5dd838315492e7e3168639173d353e2df8b791a9714945c04d418ca619440a6833d0a121382276c4ed08260efc1a442a7854e043269dc4e9070238ea278c41309e217aa061c513018507a617c8329056207a2365c0b30d95349e17884911da92d361458b4c96e7092c5b94d179a2e349c6214d3587360e1462146738ce6064c0c68c209a570e141c68d7a9a53105c4cc4d27872a35ea68bc37f071230f2687c18d1a7d34360e586948a3b147471246bb8d76056a0a4c0390291340e17e84a11aaa2a7a617cc2f06fe30c267ec48d09861072260cc390d0500f601e84c099f735bc69a818d1a952c361758b0c99eb123c72a84bc99cf12346c94cdf85c2158475c870a99bb15ec5e84cd58892206233bc2ed1611120e18d8676890314841b944078902205c3ae8761080e120c23f8cd507e20fac40e88130af60d4465483d31b1211cc1dc8605084a36a47964cd98a760ea266accd50902205c24183f107d6207440983510a720ea266ac481102e1d743b08407090611fc1f883eb103a204c2bd8ef306a20f4c6c48cd50a4a18141bd8da9187133562bd83d316120bcc61c837b0a42172a65ec2dd05221c6265ac571076d301e16e8c0684e70674139458385e6160a344c2e30d1127be17e82f905ee27ba2ecc4990bb132ce173865895d303a43018ae9167929ee7838a7b07652cf61548b3c97cb037c5f24cb18f261ebc2f187a8995714141b34b1b815a2c6a61cc01300120282616c52909c125e61e68978893b12747664a2b80aa1cba11dca2b04762df4542819716a9101e242882087fb0fe41fe892681c7101c07144838906205236bc12b0dad2a7e1708a9e97cb102c61c483b985a2f9441d4a6d89f213f412b4a6989f60d924c6c2fd09a9243630e890c93132634224844f131126364c584431319298e5348449089e298a534ca6d088629a2334c2f10c0e19a2654c497079d0896111822493ef15d42bd8366844b0b4411289f6871718d41c540e38446038a64cc5031b7530e61118c98983b131c781493b890a120c49d42538d2a107c129841c95931214240894294370a3450d4a7b9e360d9a021c043159125fe280835e92f3140453d496792f225fc4b6828b12cd306e072804e95cb01ac01f8088848b0bec572423b848a08ea23bcc1d1872306c0c8819d08ed30e660e819f032a11da60dcc1b032e33f260ecc1d187206340cc8476987335040c78c38983b345c6818193183930ce09b8126985b0ff41fb883c984730b469c8d3b033e308a616cca9186606546164ca9832e064c6a84ab7824a096a44cc85d08a22152444cdaf156e0b62442c889113211444424ca789a6131c3064a39829a054c51c44d585c213540d04a3989be133c51c498588360b846d3497f852a0a244bf497992d22614146897897cb0fe44d9484d85be0b844264b8b8bde2e2a38cc2fd0e323a9a5e8c49517a1184634a8edd0c220f4a003c46917ca001a630c1571a21299e24a86050cc928561708d9087b3074470f83d89417141c30749fb93f6299c50a49fb8bca282a4d7ccb50c6e330200fcc61003e13824d4c9fb1352266c14189ae994b04945154a3d8016002405d40b9851e0a4c51e401f80b6007c05c4ca18a0a18522c1c5830bf2198a64fce6f1dba1982180c29f066d09c618082709927055c4d74c91825222d2647c60319b92ef60798bbc93a704943224307860e274a1ebce6f1dba18440b68e4907ad282e2f18a0a991b0bb4608c30b1821320616e82df13c131ce16e8328945b0c041848a2c8d0f069c171868682bb0b940ae40918d5e1acc34386d5043202440f343e185e60f82636c2f305b13196281858898c3007400b80b894cf179c5334c2b85560cda613c57d16ee198a33ec61d0cf9309610d82368ce30bf433846f184361bc260ccc37019631b2378c2830de1305e26b84db0b59302616e8c0898230a8419b406d892a01b2605c03b0145) (q (ReplayFast.packedGroup 6 0x15e01b8da1005e07341a38da1022900de019807b0a7636541d9853b1b2a00cc6d08629136600dc0e68bcb032e377c5b140378a763654019814d16fa2dfc0cb8503185a2d52019c057006e36545bc803700ae36545478dc7036a2e9c27e8da10c52194c327814d039a1fa45df8abb09de0efc01986fd0e5201742dc85bd03ed017632986511cda2f0c28f85c70ffa138201bc53b1b4200dc02e808d152a0734542408d811a060c5bf808d0306036c5608da10715036e046814b030605343288653067e2f6c29284e10a0e2f742098df301b613a46d0864f07821fc46e6871f1d1605343288653067e1494270850717ba01ac314852d0a260cec5b14183867e36843298651029a140c0e68d4b09c1052e19f86530ca205345d68bb10a061494270408d9b4202345d68115839a2dd2046c50d0b7e18a42748df30a5a1c7c6e687f10dce04540468d1f15550456314850d0b7e13a46f9852d0e3e373435484130692047c6eb40db88ce11d40c18d1f0839017601b8da1179607345be4037867e18a43298651029a01740a5803717562f3c29284e10a0e2f4c27686ff0d4e046408f812516622c445c9823101b500de01b8bb1029a1944329833f0a4a13842838bb50c52119c23a841d09722d6c0928b8d032a1cb45958115171a0b0c1688b0b0e0a08c4694403780d60b2c16880370a52378c1bd83391dc50cee0a68c2d0a0e14a41bd83390c66190c529433988de11d46e5843a806f18a401b8b6702320494599872d173100de1df85c109ca2db40a686510ca60cfc29284e10a0e3684237846708ea144c01b8281032a107425e86471382271422789c8806f05343288653067e149427085070c5200dc3708dcd0e3e0d1429640378c5200dc19c8dcd0e3e14b43198df70a210ce6314834908262c6409183c48297017419f86290ca619440a68a9315322a3429284e10a0e2a74319814b06961c7c6e684ec82972a4c2878aa081af0ecc4d9405d8c52153c2de805d15262a34272850d077e2a1406b8a75071e1fc437c86fd1b9a1ca438f856706960f7c53c814b150607c4791414b951a0ce40a581950d022a242f083ad1539035e54686290fd2141c19d8a9c80bb2eec31480d70a0e0174286855d0e3e0d2c09285108abb18a419d83bf09ca16f46d087271b9a39b43f881b5014e2b1a19dc33b09d9035e02e803f0b7a16542ad8da10596193c0a68c2d02d2035c0e58b750b9e15341df8a5f0b3a27d206bc03f02d206d427286290aba2ee455c85bb0786035c39085688abb00fc0b481b50a1a139431483bf0ad21cac3938de90e3e1fc41a5862d1595017601f85bd0a9e18a45d584ef077e2df42ae81690fd206d402e8abe8abb141c5e98bab077e16f42ca855b1b42119c23a841d0826172c528453b80ae2f22061c19700aa030a288c6331ae10f165c68b9b0dce347c58343ad8ca219346f3434d897e2d521a2c62d0c662faa19dcdcd0c661c7c06b41f79e1a2f0a02ecafd0065015e329864f0a76015c28f85ad0b8e2e2202bcbbb00ae0f041a2805d1776015c1df8b7e80bb2eec02b83bf078236840e68ac1014a0eb202bc53b0a22015c5be864f00ba07dc2d9405d87ba2bb202bc5111b420da431483c50a76144402e85af1b420d3402b83690b822d8c0cb8a9506760eb61ee8aee80bb3684288834d0a760da431482d50586193c2ae805d012a076c1d6803f161d0eb65bf83ad0b8229122aec65305aa0b2c32785ad0b66149c0fe45118a763684288855d005e073455f83dd154e01760fd8ab116aa011402b8369032e0174542455d8a2214ec02b8da106d2194c32785d50b122f641ee855d014a2abc0cb833b14e9157656c8197032a29e40928ae28a2316e42ae85d517b2193c329853b0b122eec1ee87f11b9a1c7c288458983e6149c2db4511977613a428883690c522be419d8dc88abb36840e68b888a770f6c5f443c5875229121c5c1cb014d0d36329864d18c90d1e1e08ab0868b00bc56641cd8ca6193428181cd0b210cee01f805d80ca3c5a02bcbbb1b420cec31486530ca21934327814d00ae00dc1a284ef00ba13f41df89b313961f243e389cd069a138437c850b0a76147c29c89c9138e16f42ae8be70c321a0202ec34500ae00dc06a8da10c52119c23a838b0a0e10941e2805d1b7e0d1a1e2cbd3077e10644e0438b868a13bc02b80371b420cec31486530ca21934327814d07160f141df89cb0f921f1c4e6834d138e157427086f90b7a142c2da8bcf0d0238845b08bd70c4239721e2c38b068a36841df85c1138d0e2e02b86290b722f6428884151c850d1602b80d506d218a43298651029a060c1a285071b7610544da87cb19b10d1602b80d503060da431483450a560ea420a89b4868b015c06a81831b420da4314838b011a10644da87cb07520d1432986510c9a05340178503157e138429c858887170f04464405788ce11d43e78d1f083a015a1a3c5110b823902046cbdd005e2b1a019c0330789015e3e789c3077e0f040468056868b13f41a28ac0811b012427e808d005e0d163f48b7e811b2b0476f8ab080af0f041df8d1f0c522c7470089b5068a0d1c08f838b156a2b1c55f8a750c6a015c69d8723011a34921c5cd1f005e2e545e58bdd07162a52700c36907512c7668f83690c52193468082490a062c745ee49c39b4227046d087c90c52) (ReplayFast.packedGroup 6 0x150c32240a5851e0aba008c7a1002205143c4401180220cfc19e80cb075603c425684bd091a047c06d80a50a860452078c0f10f69045626e84cd0c1a0cf465887931afe105466840f185fa032c00880a50a861ea43bb829501e21d6c349832705c20b7c3d78eb30ef903c605280cb0022150c3d482fd067e0d0c753807f0f31036e24880d7895a12f2065c76107ea1e92061c2091b89029619e833f07520046008878a80ff12ac21b4019861a3862008c07f06fa00640088088811f1244046c4ab097902061c4839f072a35da03fc33d067e345a02ec20b1985010e17482a6806f131c268858c806713cc01c86bb09e100be275852e805b100c0bb8ea280530b9c2b084850cb5009e01c834e8003020401480010a5600b46a086b10c5211bc23a8df1006e009c5cf89d513760db421b4027806e00a401686b1000214ac0408df1004e00cc6a08629005e01746de807f0746010c5df405d88de11d45cf805d0a5210dc526835114b20fa444f405d96aa06545b8402f81020004019802d1a8218a4292852700ba01fc017405d96c606545ca40378852017401b4081814a00a202ec027005a015e1d18e9a806f009c01b842d0856046459c4037978a10bc08c8b2c805300b428480291a4218bc329833d0ca238845c0802d0a12009c21f8d210c5e036a014c02d0a12009c21f8d210c5e0004314802900ae2c0c680802e805300b42848027087e348431780010d6208ac31480370051015e0168509004e10fc690862f000218a420b8b83006f1a14017cb7916e22d5408a8b8480532e0c273863316f22d545c280630bae396439885ea8003009c019802d00020e9c5e5807f16f90006013808d006600b435886950c5237ac68c8dbd00522de4074840f04560b0c16882590c062df42a5857f1b0e2e545898631000100a60168d191bd6009c28484750d0a030a013c033005a00dc01380291b2a282c03f8bca805300a40164027805a00dc019802700532efc03f8b78804f0174016802f029a00b42848c2d16aa00b46a085251a9e1ac4047814d0a1230b429580570052017412580370066142c3148055004e020413e87230739023e01680331b39017602e8a8500ba00dc0168d41011e14a45bc408f80ba00dc0478a0b16f1023e02e803716f200b46a086290a4a353c5b88b5500aa1cbc5c2405d806e00cc0168509029a01fc5df8a95172a36546168bcb0a36355201bc033005a35041b48b891b7a01fc01b804387b62f6a01bc51f076100be31780a51a4100a601980cb16fe00bc55840278a5600b428486290052009c0178d8716261cbc6808b94804f00b42848629004e35bc680805c806700dc0198a85006e02345bc802d0d2a156c16a82c3006e076c02183dd15b9010e01686b1009a0cf41688475029a010a046c02d07462b92021c065011e38bc57981e30086034a01bc033005a35046de8037074e365428f8a8f07b62a6201bc46f08ce12f401686b10c5e34840528df1005a18bc6908037014a02340788a6f11420fe452e4037805a1a5410580370c5e34846de82cb05a202941d880d70eae29ca06bc02d0c5e348405280371a1a1ac4314846f08ce37c425e80f101ae0f0c55d8abf155e2b2c55a8115832a1b12078cb9f17b1035e52d83f3112100de016862f1a4234346de80330d6214240a68c2d07462a0c0528a7515262a246f883c3173e06544e440338ab600b46a086b10a121a5431482cb0c9e0b440a6807b006616e401b8dbd1a1a18bc10785391a420ec40528c2d04ee37c402e83c3019622444388895107a21ec1468b5e80bb2afc5578acb14562ad201bc02d1a8200dc6ca85250b9d00de0168d4101e200b403d8d410d6218a41d885cf0a4e015c463403380f6156c0168d4100ba00cc505803701e20ec406b40f18a3e2e0406dc3db16f100de2de8b7d0a3e2e02019c07b005a1ac41158d411b7a18bc69080a5006616f406d83b10a4a00da06dc51f0a462f9c5cc8b670c620a5a019c02d0c5e34840528dbd00ba3504284814d01b6365428f803281b701ec1d88c2d13562f5a02ec07b0ab611bc233852b0b82035c25e805c81af00b4284862908f2119c23a8deb1a3236f44dc83d515462dcc061cd011cf501762e0852b00f600b43588509029a0ec4616805d1a1a015c4eb83f310810176016846708f201ec29585c10ab60f5469080a512d60172052c02d0a12013423384751a3902362e08bd880bb271c1e18acc80af01ec16a82d7059608ec55140378b8216f45e7403397d20f6c5e4402d8a7600b46ca803300f60ecc6ef402d806e2dd40168629006614ec6ca803716fa17046c98dcd0e3e0d3201bc53b1b2a2f6401680331b4218a4329864f0b82139401b8b5b032e12fc061871d03c216d402b83c315721fa405284c715ce07942db8bb080af14ec6ca803300f6368431480d6806f18a4019802d0b82364c6e6871f097e2db2016c53b1b2a0cfc0198da10c52194c328814d006e015c5d68bcb005a0f04560804500ba2f6c29284e10a0e2f740468b630a26065c02a8b7f014a072c57781650192020434b827d1b9a1c8c35487f3162609245ca408d80ae14ec02e8bdb00ee1d445bf405d80ae2eb429d8d95179600cc0a685bf0a1a01745b18c2d0a0e03c45ee405d80ae00dc5d683c1158214ec6ca8bcb006600b46d08629032e145c57780a516fd))))) (q (q (q (ReplayFast.packedGroup 6 0x54c13b42f5828a0aec3c082f516121d741f4878c85eb0bd41ee8ec906261e8c3d8875d0b321dfa1eec78505061e0a1edc10704f50f165d18dae832b082c0ca43ad829e09ea1cfc0af0ee1091612282ae873b182464d43398a4239fa101c3eb07e2221a0e9c20303a607f20ffc3e51059020604083388147080c0ff82308027004c00480a2872f03a4673439184420a6c12c438f85f62bd458d438b998a10b46664383836232d21c0c56506d5042e205810b08750dae170880084d30bc43324031872200c2132c26904ca34f2133cced04ce338219fcb050ed90ba62a8852500c10b4e2a1863c85a30b4432682c30002095430a42cb89563a4a008c0110cd10a5e008888884fb0044533427380222e2a084c0110211078e00881e2846700442d4423180222b3a117c011148508b600882d283a7004478441b9802215ba0bcc0110b41056e0088dda8293004477b4123802215da08ec0110c0d020e0088e2c80c70044302406180221382011c0110045016e1748230807b17247424039896219d201ac04106c100ce2918068806300c437d8d52805f1a6c017402780022d4401a8bc9004e00f458f8061177613d41bf87010df2384c0198b6d00c639645f84033806600d45e4805b17b2009c01e8b1f00c22eec1bf841508ea119c20f8e5b00722cec19f8a4880c3004401a8bc900b62f64013803309f62fc428c803d163e00045a886530ca211bc23a84370856020c03087f70e121384355852316da063c0318aa5023a2cec1358e6a810700d41c28bc8804f00d45e4803308de11d40138083086e048c1c48dd482472cec5f882cb05a20e045b6827f04d6269a013c0351792009c041c42b17e1009e02d8bd9006a2f2401989b7004e2fa428a80610e1a1b1c01c8b6d00c605e4327859d137d00e623784750071018628e836b16da018472d8b3a804f00444db805b17b200d45e4803300022d44329865108de193423a851f0f8a26f472384e117da138c27d8bbb004e1c1c28e8b6d0073396c22040278072373435c80270bd2056a02dc03517922fc4215838708ea11bc21b8928806b00045a8805b01062f640c880348107016c01e8b1f17e200cc0008b510586119c32682d108ea14847238bed04ba08cc0418bbb084a106450887dd17aa13dc5f085d709e618ac2788a0f0e6e14f43488a0d0ac20522041c011163e00045a88bed04660b44161825d0ca61944233847509f6138421084170fb9016e5f8846f05960b4423a805b1776020c59d843b085e0de45b6827f04d628841c9839517b23694552408380b62fc40418cff17b1020e5dd80330a1e18b47448117163d016e02d85290a422f640418123073e0464552412380b614a4290808316da06e40918aa481072fc45ec862d16da11bc16582d108ea2cec21d827f085e09ac51386c3045a18f202dcbf100022d44237847500b62f6427580831e0a1c742da81d3167610ec726837916d9074e02d80830066048c55281b903122db20dcc00116a22fc45ec84eb1e0a00ac391827d1ccd048e08e80328107048c02dc6530ca213ec02d8de4806b377c5b6403380022d440198bd9071606e455280351bbe09cc5e4403580662fc4041863f17b22e8c0008b5103722a940cc8b6d1b86074c36083970d722eec01a822d9a262c7a041c03317b20e0c1c581b9154a00045a882731792378c1c58ba300022d445528199135a2db2019c38b174600045a881b9154a066416182d117e2020c5f682570c8208bc2eb8a070fc20a5c019838916da2eec5e484fb1859020e0088bf103722a945d1800116a2066401586530ca213e411684e117aa148c5e4808316d908b65f881b9154a2e8c1c1838b00022d440a78b6d04ce0a5c3f2822d072a2c7c6898bba87172e8c3188bf087070e2c1c18bc906f20b2c1688ee2870700441c5814f0ca619441c78bd90a460e0c270438f80022d440dc8aa5173e09ca1c5c2cb05a209da1c1cba300022d440dc8aa503320b0c16884f909f629b45f68383045e265a0dcc1b917110e06008814f0ca619441c3837f17b22eec29184fb09c106e65d18001070206e44ed8bd917e2143c0008b5109d618e4298871f0d7200d408f8b1e83730e045d1800116a206e45b6818d17e2074e16582d104ee38420dccb5703a606e21c0c381071a2eea1c0c12300820e1456a8bc882470e645ec403d80022d440918ba303320634552803d16d9048e008800116a2194c328846f08ce11d40918aa5033a063c5ec8b6d029e396c2918b3b09c2391c27d8bed17761074209839517e210ec2178a4883732f840008b5105aa11e4161846707aa2b340ee83c3037227921b4c7111b1e0c1a1a7c2cd057e09520dfc157037d0d3652787171bf90d2e14d8cca86930a54157434785ba3b0a1a2c2fd0e150d0e18a80ff0536335a19fc43117e10cf6256867484770a646f741b38da2063c0ce8d488337067c0cd8c2082f705ec11d818d03650ae6094864b06120ae216bc2d505ad08ee69c81911aa1004611d8010867330f419c8c4286770bec38543398702312216bc00103ad0a9e7788eee8033082400c4271896e268a124c31d1c1508ee1f98760846329f419b41f785e615f433141e585e63a7a0e6c495039715f477441958afa16920c1cd9b1dfd05de2f181148297086c143861f04e104561708eba81e30b946d386e48197) (ReplayFast.packedGroup 6 0x7c26d84cf029e053419a82090b161dd467d8561087d054e1e9815304ce0ccc3c24153804212dc0a3814f029a0ccc0a983c5169e06345b54245815e129c122402180420cfa1e2c33517420f12010c00f00060f7200fc75d0286137c26784db09ae007c1ed83310666008457b8af91b5d0f6e00780030f09050e1e983db0f0a050c3ce440f801e1eaa1edc3d307e604fc3b443d3801e000a1e2c33106660f12007c00f0eb90ed634a804908450eb66f1843680cb0194568439f845209e218bc4bd024236d217ac4950bf62f442ba856b0cca18f415e85371c12018216dc20b1b5907660ec86b107a50b5e2498a1e85a3194416842d582561cea167c00113b50236246808c821712cc085427585d609d211dc30b047507ae16381ea85870b0c16b41ad8ae606b2112c2cf044909fe16e86f084ab0a2c5af422d8552323a0f5c2d5045906561888e0a82a705440a9864f06220b6205dc64d18d9028610d8bbc81030bcc0ca4021816202bc3dc401d829e053454d81250971003e00783f30f39005e090841e801f0f7400b80a10176003c1da8c74801f02ec17a8eb3002e0074190821101aa0abc376814f02a2050400782ad0f620c4c1818770803b053c0a6801d03d61dd200bc281002e007625c8774802f02ec17a8017001e007200bc2810176053c0a98017057609da00bc00f05ea12443268dcf0b920b6c0468daf075a0c5c08c8016801f0bc4007401d84fe1fac14187e0802f053c0a6847708221f443e98cbd0f99003e2488dcf0b922c2417a84d7001e005c010801d0e2627dc12a82810536049406d8a7b1bca02043fc87fb16be1f9212ac4d7029e003c00b802102a6053400e8255023e29ec23b8de501021f1216dc47109790ac6652817a8177050405d82fb07ea1f0205dc39f002e007405d864d02a2054c3b880af13d62bdc35686ed06520ac416d82d90f460c6c369877e85eb349c17a439f8ee21e8c3d8839f1b190e06056824486ef0a8c5d2431d85120c9a165cee7097909fe148828b0fb1097617d8cde847312b42d840d5895a37fa001c00301aa053459e82f50f3a0fcc3ae41eb824a2a6a0c1c28302ef0b844bd865881ab1eac3c8800301aa177c2f4878102630aa432040d58f561e4424481eb0f061eac17086590e9a1a4c559400383d61e0c17b87a70516000c30e87b1063a05dc3d587a703d61e0c170814d01aa04c42128b4d0f3a1bbc242874503421bac2ef8b370f0103561ed81eb0f061e9c14587ab05c2133c26f877104ba183c3c084790436060c3ce8ce701aa08e436c86ef169909763b883db02ee1e9c0f587830f560534074825b0bbe09fc3ce840309620a2c3d582f705c2135c00b825d08b6122c590878d01de1072001c3db02ee07ac3c187a705161eac17b814d070208ac22a840f01d2096c66785df00061a9438782cb090a0452165c40f0852135c00b879d08a60ddc16544558f4e1eac26784df0f22183426843db83d61e0c3d3828b02ee1e5c30f8d748703133c26f860f0f0211e46b941778f561e9c0f5878305c205dc3cb8b4d0dda1ab43a787e70c4a1dc416487b082ef046c0bb425d85161eac17b82e1169a0c743778ce70e8a2bfa0bbc7ab03d605dc3ce848507b612143d3878302a6053413f85df0bc61e44074825d05de1de4201878305ee39ec1c0878c84ff0b8413f81a082ef1eac26b84cf002e137c25581770912122c26687910f1a183c0748403083b1074751417783d61e0c3d3828b0f560bdc1ed81770bbe04520bbc39702ee1e421edc1eb0f061e9c3d582e10f021bac13fc74d0d262d320f5c7ab099e137c1ed87a704fe1e5c08384550ee20bec0f5860f0f020a4423c81830f3a121c08a84cd89121e440908ce6890f1eac22a877104fe1e5c083814f02a61ce471c87b10efe0da43ae41eb829e054c0a6829b03d60aec2434183890a0b8414881830dd5115613f84cd0f2d09fe1ed87a704fe1dc40a084490f3909fe3d583db0f4e115414d87810502128c17d82e1029e054c5908cbd01de1ec418b827e88ab128c27087aa87b71eac0a782a307b61e5c0a984550ee2128c270c2e1075a03bc17d8af5026513763a68693153d13462f18d72834312140d042678256099a266c315029e054c087827e897f125c5f1431d8f2226143d5426b890a1352133c64f063a36ba132c4bf04ca099c674426584d6099469c44bf9aae099467644b9829e05346888d0f1ab1121e12a80e9147111e63d585e50f4d119e1428d1a831b06343ba4411829e0534208443f802e007405d8c170fae1edc3ea8597015e32fa17ac75d028a0bd43c2843f0849110614182ae887f0bec5918c7288331ef420c87ee884b05043b842f585ea1d9c3f1814502821f6c3b587ba883b2d1c6f2441981821fb2209c48d0979104623b87c2876b3acc205877901361e3217ac1410ee20bd43ae40a1801e007405083e116d10bd63c0814105ea104c0078017003a02ec1da8eb30142102c3c6839f0ef2026c62943b582820bd41ee82fb076a0f843bc86e913d50ed600b801d028202ec3c082f508260f740078021083203b43c682fb02521e44243839f094e27ac1da8ae1082231fa20cc4db099e01b45e882f30b19104e3ae82a307ba0bec16e878316de1ffa205c4910b6215ec75f43dd828a1e12131c55504c50bd63b882f50f0205141ee8281029e)) (q (ReplayFast.packedGroup 6 0x306a06cc8a308a2222a05ec3f702e220ea04fc5150a5a14aa04ec4b7028e027418c818303520bbc0808be5096604f40af81d5013e365c3a581dd09ee16441f9818302022f94259813d0012259421e847506da1af416a88850c7a08f4322409d83aa02f425b81830b22051c1f98161110a040428e81c30afe03641ea809d17ca0bbc33d8083058e368a0b0c9650812040421e851d0afe0aa432086450c02150c29b86bd00c200241b28d88817b0fcc0ea8271096e16440a3810103062f941778965087a102405e85b3035a22141b680d909ee01840b083531c6e159c55440bd92ca1024080843d0552190432286010a4201842d981ac813b027405e41d5896e051c08084b31ca20754297c3f30af10fde43783f710e1107e1f2889484930f9429741d5896e051c080818317ca12cc1548551049206a41058319027a19ec07281d5186509260c184b7028e107c12489ef0aa22d0415483f30ae61b742ef826b07a515461f985508b33166c42f42498492051a2c8cb8f028d163617e82f71301162e1a488d28023125c00845898bc613522c2c32b0e21060e1f98811096e051c5c783f3030615e640f844f102d060e25b81470ae615dc1f983f1103a150c0c183e10abb0f9440a4183880e205c1f8881d104217a40c183e5101e040440a82a3038615fc2ae457787e620322b9c3f30ad515be1f5882a8ad70fac409456987d6218a2b3c09f0105158665780c9186d157608089650a3a190c2048ca1079d076604f81d88aab398c093408381060274011455187e20f94447454f85f6301a1ddc3bb131514ee29d8a01148217a451a453b946e280c2f189fc8a5b14c4227852c8a630d3442b452f9122113c446452d869a217220fc29d083d14ae451844f113914762318cc88a37220445288a30836227228cc55900c11456417844f106113de2c2857300c1020e041802289eb13d41e2423f800208fa09ec3190279020e0418e9c89df10242ee434b820e0d2a07dc10501f50ffe2f4898c85b715f416d40bb844e02ea1ddc5e90bc625da17ac5a71d1903ee07d802283ef217417a8852818b0a4c28982ed07fe15f40fb833f018a0b6c0868b7301010cfe107830186160c02062c3ff067e0eec27780c510310eee14985130397072c23083ba818b253c45988f309ee0312277c29307fe07dc289820f0afa0bb45a08c2b058e2dda1ffc819096e0a4c1f083ff09de29aa289c33f12362064289829307c2238c28388b28a2720641f489328a2305fc117406d85e601b219fc14109f10b5e179857d067e07da067c0cf060d053e57882d7028630e40a7450f82a20e0c03085370b9501766d4808105e615ec16d804500ba334a286c3f91265141e16f8d9e8527253427c81450525081628282048a07004c717429389f220640a0891b05c2367c459401d852600721dcc2ab021906ae0d583b889f3251c1f9881889ef252c486894e89eb067c4be44ed9266026c47143ff87fe2952262c2fb05c20ca427686ec834714ac0d140d381a6008a1dcc3b9098906ae1dc868a821306ac08444e385d6138a279c4890bd20572161c20f061d017618c812b0afe0bbc0d4820b0af201743a582c3013e054458b80a289e30be40d3873f0b1d13be1ff83f914ad103e207865889db1ab45d444eb98fa30da0ebc31901fe0a8c1cf817f04f2054c0eb44e9841e30aa206c00d08190c9e17e82df065a293a0d0c6ed0e860c9c31b81a082cb059473783b489cf0b8473a832b1699139610482a514fd138e1078c1089c30d6477a44df8c8219142e885ed09b714dc0a441b3836618fc29e8bb300c1135e763846b09a2185c6fc85a30b3e05245ef806089a308a478844cf8bfa04c2258c62b0cb10ee61dc84b10f3d133625086708973180c3ca433386a20cca258c3f30ebd124e15580ca890f0a8c36e44799dc20f7c1ae447398720dd222ac5ed02a1114e0238d9886e70dcc1ba84c700120d8a21fc48d097a11ac2fd8bd119fa392c210436186c20d7c0048cc6884b0c6c696441f84421bd21dcc14107711076110829b0e710ee61dc877288330a2c4c2440f8bbe196c2ad87be87730ee406d87b308321e3c1dc875f07c20c244f586ad0dda103c385877a88330fa43af441185c23bfa1dcc7ad081e0b8425388030ebd053e1dc814e881f05143c343dd89663a8a1edc0b1015e25c209ec15b02790f4e1f28892878b35b462481931a91075e0d482bd044e075c16d804500450cfe0d4820b16ed0cce2a183b2860727ec5098a650bd229c217ac4851d1e39ca174c2fd05c2121419386310c6e36cc24e427d986e064c69f4273885e10ac6784093835e024a133c2c51b6108ce08d843c846333c42158cf28007000c17a41e380060ba2008c003002106e6001827c8367000c1394109800604220c6c00303c505e6001823282b7000c1184153800606e20a8c00302f1053e001815a8293000c0a441238006048a08ec0030239018e001806280c3000c03040238006008a0a6c2bd0cbe17720a1c2d708e62d1a00ec1570d11000e3ba8003003900a6255837a803f19cc6a18d1b031e30ea007c1b30da234240cb8d328007003c001801e804312ac2d8401f803e008410687848043103c010801f029e05441e9815302861e8c0a687690ede1d8c198820906061d943a18028829b050c0a983d30832054c3d18143001e) (q (ReplayFast.packedGroup 6 0x8f4123851d087a10ec0e1825f08ea10241aa822f09fe0f3a075c0f901d609c20c6c16104be10f20b0c087024d004632682f10022088407f829b02061b5c71c81af02fe037c12c4011802204fc2fe816107e62ba42898443102d058615484b302022f9409e80e51722096a008c13f0022144c09dc449023b0fcc40f411785d2144a008c1dd00220fcc12440b787ca0ff440a401188f6045c008811b027e144c10b8cef085e358a008c551027e085c08b871305e2193418c812b092e004433386650bea03641e9811d016a02dc09d80df044a0f241e3818d05b20a5c1208160831b0b340fc8b150411047609f82170a260c640fe81d3035e047407e818d076e0752112c2f10c9a089423e840d1685047610b8320822f12cc5f28101027a154417884970022199c3328571023a036408b836d03a90fe62a18df08023131c264801083e707cc241415b861226c2071c0e302b50fde2318eb684030f1464b801e83fb39f40fe820084b30c640958ac3023a09621e9c3f1119d0ede07a8427040107f60fe8db91b6e14940f540eb880603aa135c3d3076e09ac14986770a1a20621e9c09f01ee05d41db88b312921b2c47143b7876e09ac0ca83f307a50f761f9830e87a7020c41143b781ee0e2a1cec3b700c10e2e1f98804824714dc091437791c6337c4a64329927e113449641e98d661ab436a86ed03d109ae07b8df483ef2d040fb40f784d603dc09f88ee84d709ac07b813f11f50c866778d5f0862358a18ec01f1c2e0f12135c2c904d50c3e1f8881c85f3187c43c426b81ee04fc13542e9888611244a0426b84d60ba400c89210892246a174c925026e2042135c925102204dc00c891b04d60fe448b426b88860fbc48c84b9122904de39988dc81c704dc07141a18c36188c43b41838e8a103a07bc3f3101615dc1f9818301ee0684164826b06421124227851303ba2124193889c84d7212c19388a28343006419082e90a25060e07b83f303060ba404f418390420b84203832105f20ca413586ef0bbe1d1440f81a10b1211242898183083a2c9440b80e90202100c1ee8e7b0846152434a83e504220ac441e42e98892207a0c1c51b030603a42018e7b112903de1f980f7099e203207bc3f101ed0b6e1f9882081ef03dc0bac3f3101503de0ba80f707e621a443282db059221aa16dc09f05f2121426a8d030bbe111c3118863090e218207bc3f3103a0fcc0ba82c91042208c20382f90552027c26a8d03088e177c31180f70dba21ba0bac3f305920be4426832902ea208a136c197191503ce10d81710fce03cc1364227844e307c69781971a090a6615e873c801b00340048110844f089c0c8819d1851089e6a2818f1889038611380e11d5d08ee14c822114da01bc11d40b9864202e416d8a128357128c4a340118b0200420bac6ed0e9e293a0b9c17302ea06aa05cc0b90522276206fc0df01ca008a16dc29513350b5e0af802285870a5438c41db8a6e054c0ed429d891a108213bc2f90639095e0ab8c5e849b17d40a4423f92fe19e42ea42338cfa3022116c38b082a33ac2178d5c817706a418980ba84070ecc29083aa83ff0bac16141f785e217f421c829d04420fea07bc2ef02560c5414e82211d822d7412b80f7018907360d781cc82130b3415f825881ef042407b41d98c8a09e413b853715a5068617082fd05d20684377874f0e8a12c424e41cd8626388a0c5c2fd1321062617088ba8307229438a884e805b0fcc016417b8a2a05ea06cc3f304050316126823e81870bec2c640bd85e60b6a051cb4105ad027e00c80c4813b0bec59040718632028a02dc3f3083d0146108866c805b0f9443d4019813a00b409f84e500e20062016c3f3013a0bac061820f013e04fc02882a501d20c3c180805b104608cc0c58209023200b40c1808303fd00b6107839d15ca37ac0164083869a202a028c09d05d6030c1078301027e02fc05e83f3013e073406c8083104606242bf8a8706a20764295805119a62c3206cc0bd07e6027409f819501b106260ff83d303120d340fb4189869a214206cc0d911320d342b740bd813a027c09f80c308060fcc0ca818905d6083c61582c5045a0b1c27182ab04660824065811f017a15fc5bb8e7a817b02f41f58854817b15a41fb883b017a2dea0bdc85f016620ca04fc09d07e6020c09f809f018602740bd82a501960274061820f02f60a940c483f3027e020c1198209023e016c08c8ae5087905ee1f98083013a04fc04f8083013a030c10783f3104604fc40282eb0602062c15582330a621134409854302f509f6059885c84eb003c4034233906a211c1a6882481870fcc04e813f0106030a104c27d1ab106261bb818a8187030c411834d1009030e1f8885a80e306240388a3d1c5e030a0c4c23304e9006613a820905d6380c00c852703120c0406e439d8afe04641ce85d4830b061475885230b9914b605880af12e5045e296854481cf066c6244083832a0272028c4031692039c070811700a2020a296c36d087914ae2308e548a2b02bc058897483b72edc0ed417b8c8e308c0bd808719a513de1d483b109eb010465543c5878a13d461d81971a85030e10481a905d63a94061439d98ba10f20aec74902b9027604e82d587e62042138c4b3020204f20eec495073907561d48041076106b61f28882830703a45a44161810e) (ReplayFast.packedGroup 6 0x2ee09680ba81bb05d44f440d18416075a062c2f3184d00de2448588801b003401b806f87e6157201bc0df0caa03840688037032a04ec149403781ba15cc06f82e7090a103c3a18037018a01ba06fc0e305b6034406e80a701c20004073819502ca037c66a80eb089213b412b88ca81d7112447f40df81be2412073c3dd01a2038401b8001023a0fcc1768823101a020c171830d041a0694180880e81c70f74068867705b503861f980d1055615cc065830e81bf029c468806904ad00de01b838a81bb008c1f9857901ba0f7424980d081bb11341f9881281b30c2418289f281a300dc6fa40c58d5a1d3c23c40a592063aac48440699bda207a01bc2c9027e00dc0348b8f0a2501a61f9855d07e602940628823027e10a401b8001102202dc02d880f01fe0384034856b0666047c0ea40c58002203205bc823101a204465e881e814b04fc1f98823103a20246e0881080e716742cb885a806f0b240118073006e029409f8925026e23ba052c13f102101ce01b83f300d3208c4048327101500de09f82d5000204fc22185130aee01a41f983190cf6040403986ef0e8a1b9422783e51042207c40a851d006d01ce052880680d3000409f857705aa0004006810100d21bbc3a286e505b601bc0e1810b04e20fcc6e083e5103a15ac40a857b06aa32a2037c3f3104501a62bb8441068a244a02dc62506561102021c2830522244201bc2a3073e09ec13c81fb02fe0af41c180610bf22c9a008c1eb0ab100061158011000209ac2218ae900470fcc40b40118456000409d826a800300445748000802f0d2445f401180220f7400082a905e217f433284630cc618fc56284da802300341f98011100a0fcc41083f3102e0f74297801707e62b24221844d00460b9c15488231032204c1a5880f0b0e32cc019c5df0db9008e0218810802f0fcc29783cb05522b2401980370046248c4a182fb088611341bb8017125d008e1548037159209740114037865224fc00b84431291008e15480230886113401b801707e228ea01bc3f1145d00ce0ca881908860fc444b402387e228ca00bcafb1d1a15040bc40018002005c29780e916b2182464c8ab6802f14bc1f9813b0526207c22880e910262d242ae400d87e62022000c001054a016a003cde31bc2148c1d84001802212dc39a80010c9a038c00680e5028e0c3419b8007040207b4062801701a21a74331400d824e01a40718001096e004439a8147061a008c19b8007001a04140198201003e0f140b186950a96080c2a240338c9a378429181ef01a209043328663092e00da011c30d0c9a08841c8823b0e0a17d4011800703b9008e6118b870a21000600880330002038c01180e901ca044c10080dd0526298c4c4844308922af4512402381c612dc034800100221cd4093800d0046100c575860b00de007c1e282530a8a11842908e9280df100c1d6806f08c2094c068400d801a2d0c100822300e60442011c4b700221cd406f812701c6016c186803300d20cdc00080b701ce041406c801f078a13f407a85450046081a06ccde31bc2148c1d780d881cf0ba414940e380d20f4a06fc695040a096a068c0d101ce30ea068c0d1143a346a068c199033634ca05bc1f1147a0802000c4b700221cd402d80690476000403c82cf07a5000618983370476088450281270002041c14983d3078a07bc73e8bef08562f1a03cc221020600b406f40338066039403483d300f207cc100403380d20f4c03c831b006501e602d84b700221cd418d833680d312dc0088735021a016e25b8011028d00ce0f98a29078900b609781cc8047329c084401185920d0c008401784a2077a008c0110262005a008c0eb002e008c57482a9002213d40198e9b1a5600b2019c6450a861542008c01101d6005c57480230c0217c425b849905520c640958551006609441218ac3007f260c03040338c0217c40a88ae905520c640958c33024e0b4407e813901a200cc1a7820713063782019c3190256093c120816915863452011c2a90202074c0728161016d005e09f80eb0066046c0928121002e008c08b80f9084600fc09e846b08c2108201fc00906b20dd469a802d87fa06b2011cb8f0a5d005e0198121024a046c14080eb027e0c64095823d0496091c561802d03a6045c07c860b0bee038c09e806108d61184237801705b20d8c0d7802303020dc403c402d8bbe04fc00880a7096e24ec0058009009e0d04282803f022e0d641ba8d3500b600b41f28a4705fa045201fc12b096639442ec4033827e00cc01f81d3022e03a4575403f81ca096c01f83b5024e040408b4033827e06340e9803301d2045a019c0eb031a074c008813f0aa20c6408b860b0bee038c0b48151069e081c0fc8069006630742e541f99bc6049c2b983b101fa14e46f0418d802204fc18c80e5031a045c0fc80870ae507e600484e10ae507760f783c4831b040433d89650806329c0c640eb81d604c400880eb0c062b242ef813f03ba144c22183f3113622744c6887c83bb0aa408081d301ca0584093896509820104231845883a72f9413840eb83a604fc07581dd022d03ae075852e83bb03e4074865d1cf6108c2358695027a046c59b41d383a603e407480eb0ae607561a88b47173a11ac61c8ef50232021c09e41d3802204fc6538117063204ac25981010cf62f9413880e5031a)))) (q (q (ReplayFast.packedGroup 6 0x45c0a28141122a22bc0aa814d1259055608b8141115e051448a881302aa24bc7598507002d05560aa8915028a045a0aac1551262059c08b415582aa05c4457415582aa2a7a0b8c141022d05a62c28a4e82cf204c11c83e9124d053640984a7015e2854497814d0d6a1d642d580db1261055637686ad029b292c409414b8bf212ea07ec2ed060103e6095811503a6052c0c040f582fa027c175820f060204fc0be80f9033204ac18883cb017e2a2c0ba80f5023903e633585b905d6083c180805d027e017c07c81d30256060415583b901fa05d416282c7060e1abc36c874502aa05340c14155822a0b9410785e909e6156c5868155184a0a1408e414d8c8a2ebc0ed413b8256189c0be805f0276000404f80790b7201740a685e503662d2c0e1414d8c4e04ec0be809f0b72017400081990336139c22d8176827704fc07cc62702fa017c0e9812b033204540d681f10466086c143867f0e06066c3aa80ad0dbe05d406e826f061a06940b782e3042a005a05ac0b5128217a44af40b5816a05140fd40b583f603e40a080b481f3286429d82e11b3e219a07bc1070452394409d4079822a0b740cd405d80ba06341f4817c80df072c03781cc80bb05740be81d700f215ec33b805f00ba0f8425484bf02ce17b428781f9023a05d4108812b02e20614158863b1a71017624b805d0a8e07940a6405d80be19dc0b481f901f2017407b40f983de07e407c83230dda1d3c09581990cde18740c041ad8256060430e819882d319dc0cd40f981f2066a0a6c677059200040a680f783320abc376874f01ed00be05780b103b900ae015802e82cb085c11181ae82b30b9c0ac85630379058e1058dd8829b06b40b48733029903de52781d504aa058a04dc0f713ba195407b89cf0bd22672037c11500de04740ab809b038206ec0eb409b844a066c08e815705c61b3c366809b0db61bbc0c1841702ca08d2037c225033604740ab82e300de075c0dd86cf0d9a1b6c377823702cb0acc2c7409b877a06d4053809b023a055c0da816518bd06ee112819b023a055c171809b037e06ec2ad82b5056e0d1c37786d9046a1a2420b8183092a177c330422583360894147811c844b017c08a422382fa026c0c642218a86149427b82d282bf2d940af8740842f026c00b420798161552102c0411ca506760ce8c0d1946063c64a419d833a30140c88c02833b067413641ff87360e641c28c3e83db09cc6b341a19aca0f0463840758a9201d477a409d85c2104404e81ff0ddd042e248826881ab011c22b4037985e0e541c48d5a802f005c45481410341005e0d081ed11ba005c47484a7101202bc50a8d9111d60b741024017806e23b400b821711cd00de40484a7034200dc21288d6806f07b446e82070341005e00b88d903da23742a7810b1011005e0f688dd05f6068400b84ab0b62237c01b8713072e23ac2ef848b09a900de0d084ab03da237417d88e1097a124401b88ea802f238c40484a303da237417d80d511da3a9c3ad8693002d03560f688dd0342035446b820787020a2c103421781822022103cec911b5081669388d883db05140d041df841a027a06ec0dd041a06ae04f817c81bb07b40d5820500be0cd406e8e0f18fa0c7206ec20503be07b40d5813f03ba02bc02f80dd02ae02fc64e4205841e027c0f641ff88b63aa2000c19b000207f602f817c81730e9c02083648003000405c41fb80020c0a0fcc001135107ce0008c9083e3000451641ef80022f320f6c00110b1077e00089de83bb00044b741d7800225520eac00113d9074e00088b4839b00044f041cb800228220e1c00113fd06ce0008a16835f00044f341ad8002278a0d5c0011325068600088e48337000448e41998002255a0cac0010f35063600089348307000449e41818002254a0bec001103505e600089c482eb000447a4169800227c20b1c00113f105760008950829b000451f413d81d21824210413b899613ba09cc491097904de328865300c104c645f809b119104b66778d5f085a144a095c001121d047600088cc822f0004495411580022402088c57b097e14ac2298a80821b0494323410b8dda1ab45254105820a1a646b486311b0904162ef862b0d3218dc6b541038002278c64989fe81f3000464040f781ee27442f2899881ef178c2f3899e81cf1bb41a340d18fea018205ac3bb131d027e0008b0480df0b9424585650d460adc0ae405f8002017a011c1a102090066251838e801b05f404f400181ce111c05a806f00460fcc00680190002204c068830e8047039c221802281a30d4410583330a8602143a386bf075102d609d80e6813f02d4068400182ea040c1f9881101f203dc16e8001001a027c2ae810b0886205c2038a4f07d61d4c0c188128217157400683e11041042607f853480030fcc0004103827e03e61f9880507e6202c1a6800080f319dc0a340018002208a016c2ef053600b403c8221140a040c16b4001859200046fa40e7813e0032000c3f3061e000400682ab03fd000600080e703960032000c001054a07fa073c13f079615dc006801901f20a4c22480e711f1041617c88a2820315b44c181b281fb0bac27440f985d60cfa07ac0b1155903ce105854c81d711ac0a640e791a222e44888285060a03ca03cc29b00f1038e66e843e81c3123418b40d985f6036206fc49f0355) (ReplayFast.packedGroup 6 0x1bb42ca859d0d5a05d40d981a9017602f41058081008a01c202dc0a900b604ac25a8ec680b70b24029819b02fa017c08a84410dda1ab40d9401d8382014c0cd817d003a141c0e9401d8592014c0a3801d0332016c09582a3172e016c09580ff062a014c0cd817d00fa057400181d7015a13e4151827904322a7c37787450dca060c084871b031a1bb417e864b04560b7c0da898d0cae11742ad86e3029e06dc1bc83d704c502b6029819b1782060c0b383fe803b014c0cd817d03320bf403e815d00b604ac16f8181000232f419284f90dde1b3436c80a9021e12cc1f4818d023a39440c189850bce075c00e857b012a0fdc21d40a980a6051a02dc26100b601f402e405b82fa014c0cd805f022a110437686ad0366017c08a805303360a0c17b80f1030601f40ae805b0a8e02a4058817480b7045402d8b8f09f1016e029819b00b6066203ec5b90355014e0be80f5027e03f4029807d015a027a03ec09f002e03f40f080dd00be0454249811d02ae01f42758d1081fb03f409f81d281fb014c095817505fe017c08a821b025203f402e864901ea005c34386af0ffd03f62dc809e80a7014c07e81aa80a7075c0a980f502fa014c07a8017023a0a7c0fe811502ae318409d816d1c9239bc2f484230305054e07a802f02a606040fe81150bca005c0fe8115023a055c14f813a81fb00bc07e415382fa124c0d840b18b2a02c209dcd111c2e31f47378d0b186a067c6b040b1816213c2019c033131903460a980d08217042c217842b1909042e65c842d191103e661e81791885037e0bb817f196d02b60fe80f9030213e417a813a813309340854097822a016c095409182fe06946184037846210b40f6402f805e05140be402f828a037401781a7038500be0c981c1023a00bc09f80dd039607cc14f830b05ca19240e1819503a60c14056803703323a5c06f8091163500de056830505ca00dc15c835d0132025c10f821d0d5e1acc36686d502b206f40f3855f02e500be08e81cb038208ac017820f0c220cd4233812a839704740e081570387083c00b41c183fa04520c9c02f0cee075a017c13f028a083c0e081c3023a085c053820d017e00bc627802f017e029c0fe8e0f18fa0cd46288bf30326314a0e1c1c3028a04720e1c145041e017c00b8157022907060a2818c805b0c4c01641bf85ce005a06bce3501ad06ee2ef8ce70135039e0e981b305f61ab407341b39496074a08bc395022d01f603e811683630fbc08b41af87da045a0d6c3e3022d06961cd8116832f112c08b418f8712045a0c2c387022d05fe1c2811682f30dfc08b41778732045a0afc2ef02bd04f624a813c8223125408840b989f602e2085c10b03f904c6098880682e30e3408b41678912060a0b2c5131dd20a4a039c073103905362a9847c80ef10cc21a82c0805314a403b802881d703ac580407380e616620a5c52d04fa20c2088c5f30809040e15383b3022d008e011881881d703240638bfa819f0ec40aa40a3833619c40cc406f822a066c0cc8cbd030101560d083bf18dd014e0ef8212807f15fc67a4037819e288a016cb17005900ae23184c2804b12ac16540038b72195401f805d0922009401580030a6e391c25d8665029203ac25e4003804a045c32a85b9007e0174015806f024a009400182a706be25fc0a5402b8caa16e401f805d0c8a14dc29e8491006e12f4236802b0b92137a015c4910976373c2f682bf0a31009632a85b9007e017475980370a862a5c03785cb0aea19140538145011e144c0a08d270c4e0494090811b07663b7410881e1004a0d9c2fd80e0804b0ec473e837d004a29dc51e850b0056014c02a842f18960f7c6074055982a0f7c600405380aa028c0818053085e35343928d068207320c1ef8ce48147351c2178ce280ab0154081842f1b0634c40518cba820733dc66d8c870147063c28b4055832e14cc0e8402b8146031402a8103032e0f640158c54820731642178c76818b2ffc2178bf48147318c2178c5680df00dc2bd80a30b9500fe6fd806f092200fc29b814909861342037c06f054200fc64685c90c8901be0a3803f0afa15ec151831501fe04241cf814902fe0844037403f854600dc06285830206079423287f5007d03160628dfa81c70e4c08b40c58206031401b853d0a6e0184088821101c607ac248855908da12f2088c53d0a6e040c03080c5006e3ba41068331054211940ec82cd0ab1040e2f684d108c61982071c211062606c42ac84650cc2373c31d82bd1669031601b85d0814714dc29e8037097e2c242f682bf073901be053817d02ca0a8c1128c66806f19542dc803700ba135c0fb80e30a8614dc2e185c717a23234081806f014603142ab85b68207038c32a85b9006e017425f8b090c76053415e82bb03b101be0be8e170cf2029c0b2806f18d231ac62d82a3077e040c633828f02f1038e32a85b9006e37ec02e403782ce17142bd8575011e05c40718e6106be00dc08889d282e3059c2bd817102ee17ec2f68221029105de09286dc82e3059c2ba8111011e0ec41d986bf03c600242f6864501c227da0b3c4bb029a1a3c08885d51d6608420aac1ff022d044624884bd011e150c2e185c701c6398425d868f1b9e044431d814d057a0aec33c81d91d62144c01b811f0232055201bc037022d0556132822d121505362fc8454822f)) (q (ReplayFast.packedGroup 6 0x2c0448c39003e052c10585d4803f004c003800501c60504732819702c9004e006803b000e007c534803d001a00ec009401f801a00ec00f80138026022200fc01f000e0f3401e401f801a0464003800b003e001407a832102c9007e01181c7022d0036003815c8017001c006800b09820572006c0130d06017406a80ce8017001c01f80a302b9001e0028473000a001c0098374800f15fc0028e610902172a002c0f9022a02340028007006a19e40aa800500420d84003c005004a0032002c07d01f204540378027011a0094073808f015200140038807118a229c46a84c511a5001e2a1808f079602fc00588d10ac220fc41b883901022112002c027004a011c1d5836f0152001c00282090017171c01c4005804a011c1d5836f0152001c002800b0412082c100400b804e009402383ab06de02a4003800501ce01bc18f85390a7e055c104846508d2171c10880d1003e05ac0e281c90e950016012804707560dbc03780270a86023429c853f01ce023c00280f9001628f402281610092081c07284cb008603dc0ab84650022061c00f809b198234dc67c8c7b189a35fc02c80308087150c003801f0086013a022c0e7004a011c51e83ab06de01bc0138543011a14fc00281070226001c0268053008a007a029c055102a014c02d8295051221da02dc87f051a21b202ac0eb00aa0fa450d8a30809b023c0268045009e0fa40a6404f902a210c41b88390516014a026ca3d011e013c053804d099639140af404d811e096c0a38807009a082c2c989af11a101360588c34808f009c1d0809c804f0094047800501f2033c08180b9024e041c21980fb016a009c1ac804d075a11dc322804700b6132c722815f0262054c46840b5819e10cc081808f01f2141428483570dba041412d80b5075a089c468402781f2009a07dc025019e10cc5a9810301f23be41a980fb026e04ba05cc02b0171043623b88d08173044c07c843a813302640a740a380de010409280a30172366432340a3824a047c086812d01460084289811508da00ac08c835b028a17bc32285370246059c190410d808200d422b83630bfe04320b3c5c700220344108416382ee0694623415d834a05fc621414181ea02ec691412d804a3a6a07fc1b1035a205201ec05d0232045c037803d0176037407c812c80ff02ec1e8846d01b9019608a803f08da130407f402f80de144a011c023005e00ac03f85130a6e17240cb817102fe06946bc8c410d1a019408c81151502042c07384c10416052a011c02f005601fc289851f028214dc2918023085606946214023824a046413d81b10045056652788f680c30f6c40e401180c20544008406b808201ac1d1808882af03e406e40e382ae05e40718d8082af35ec0c28d7c82a731d431c8c78829b23144e589c9134a02044e0409d81f20272021c0eb1186010c462412f817604bc6d5400581f20454002809f813e20541fa8936813f0fa41f3881c80ef0fd445b4005804a001202dc10511a1009608c8024804f042406e400580fa03e40ab8005029a033c04f807701ea100c01382c100b6381203bc97f1d7a08140138076829b03e42e4808d022a08fa002c15701f200141d0809d805610da02dc0f900160814219814c800b05640ab8501011e01f4073806f01f2023406e802b022a00144bc8d2106ce049c51e80ef020e016c23b815301d6209441f8845108620e42f1809c82a700ac02d847701f2037423f8115011e156c4b38153118a0bec1b583e91395054e02d847702a505660ab807d01f2045404680cb12fd055e07c8103022a172407381571832140c2b041578206172403e800d075602a46f18209100d054e41b8843051620e203ec11b0049012e0ce80c701922ff45fb819117f100160258004800301f4000414f9ba2000202dc05b000100fe01f800081af035c000414783760002014c029000100860108000828b0a74000402b80560002047c08f000104e609c800082830cf4000413f88260002070c0e1000104ee11c800082573b24000411d8816000206dc0db0001045e67a8000822b16c4000410f9d660002084ce35000103fe6e9800081fb1bdc00040f98956000207ac48d000103ce256800081e312bc00040e78282000206ec4bd000102f624880008177123c000405f8c36017a046c08d000101fe03f8000816701ac35f40b1819232b2056c5ef03c5022e045835c809301240b040a9820e00960128000814706bc0d8881c813f06940bb8a90812f210c30d884681030bdc20c407d9d66000c03440798166214a038c003103d01be0a2800080bf128417e832d1d99017607c818f022e35ea02dc4ab0759015614482951221014e0d083c300a9007616f8016801b05c40d28c3c8003014c02d805d02fa027c0eb819900be01e408a801d002e066c0b484a502ea000409580970506110427c80a30dda1bbc2ca86ad0e8a06cc37283190966060c079816f1ca203bc13f400180a6066c0be805f022a0004073811c8003000402d819900ba075c029819b02fa05a40ba8313003a005c04f84a500be01e408a811d051e028c2ca80f3001a058a000c05b0332014c02e81d703360bf40be805f022a0604000806f1812261427c86ed03061ab45e081b280bb016c0cc805302fa017c03c8115003a005c0cd86551b1612940ae805d000606040008c090146) (q (ReplayFast.packedGroup 6 0x3cc002800705f62492003c0f901e60014000851308d6208c49280af13d61dac59486b512c60b743ac80a5027a133c4a2844512c1001607c851308de0c240028811157a001c3768345002e203c016880d068e201a003c00500023b1440e40058182000448f8005061227ac35686ed153e00044ad4005800a03e428984010612192c0948001093627ac28380170d6e0f8422f8936800b03e40008513127e02bc283832f002e01b44ac4003813e000600380010a86000c4e983b28007001c00080030a0a0b4a001c00100260aa43588007024a2cbc1518de300de0034005811b050200242a180e7000a005406b8109001e0ccc00184d309b239fc1bd801105a6176c00d857f079a00640df801d114e007c17d815a803f27ac35686ed0646231200ec19d085e03240638bf48037000400380dd08e211bc236854307aa172c61c81cf03ea16da00cc6b1000e00045978de30012150c073806f001a002c1e6804b003225a44d889a10142265200ccd0311a90046000800d0016001c70383cd0cd9000e00082a9000e000c008400f802a001c0008013024a2cbc1b3800f01c2381c0568a96802b000400982a9000e150c001800514ee0d6426980118c2a0b4a007c00100260aa43588007024a2cbc1518de3023600242a1800301ce01bc006800b000a035c1b380e10bde003c1058151002a172a007c00f002100566f181bf014e307473f80150192031c0624015833a231459488a68027001c06580008023229c46088d506d22312004c009000e00042a1800300de248c17d88d300261ab437683470022241a009c00d001601bc00080031246292c004401185521912004c0010006039c45d40018012000406d895f001a002400080f3027e036c2228942801300040048013001a128c094864901e604fc1e5813b00de002c48b88ef00222462009c00d00120004079813f0796002c1708013003211144784013801a002425181290c920004079813f079604ec005893911f22504008cadf1635002600080f3027e0f2c07388b101fa22e420d874d0d261c44455400180120004073806f115a01bc492800d0016186c5a24009800201bc490400181ce001c037800d0016001400f810f003a0084013800100120a04092812102360c8c37986c90022029c61c8e2f0af612fc584847b0286184c156837b02160a6446880cf0192068a008c00d0016007c087801d01ce0084013800100120a0419186ed0d5a047452580128003025408e80008013007c00881190012039c010800d0016043c00d8b3f014e11ec01b810b015e005200dc01f002201ec006800b0042039c08e8013015e0fa40458a6080270fa44c340118012001c037800d0016007c087813908da039c06783ab0a7e14e40088351014e008c00980bf00a1004600f80070012033c29c809901ce0084013810f0272126c008811d00362b5c012402785f6062a012c025026622e2012c01d0d5a1bb419188d1051e2412008c01f000e002406783ab0a72026429f8021021e039c006800b014e0d9c51e820501d603bc00a82fb002100564b6828f12ed0046006801f021e1f7c35686ed0676005a004c01f004a008409c8005005200242a4805702190026003801f027211b4087806f001a002c00280270206080c77a853f067201d404c8015001230e433681270b92084407681110021009e003801f027200a4037800d0016043c010846d003a00ac073800500f60214043811f02320e9405985cb0ba609ec2bd82110186029c03480270156024c13380d2804f033434f86a10d5a1bcc47e89670645009608780bd000e327c34a814f0132326410140218042007a011c4d900c6382415e81b880430034005810f01ce007400b805f0a0e22f200fc00d0042007c767861b0eb6340c349858a803f007c170895e803f007c006800b015e2ca2010c961003e003400588d5052a091200fc00d01ce062445e805f11710036002802e80170034410801f004219ac0058023012e340a011c01f05c20084012800b803e008400588150916001c26e854305c2196432d85df0ab61b742e582810b2a1332010c021003e008c41184a310ea1f9c1e5812b00f1008e07388048043039c00f82e10d5a1bb40108833104a0f2c4138277025620a2010c4a302521ab437686b7003e0b84324800b102a208c56d80f3079604fc095883f10ae09dc439400b80de204409d88230042002c0038807004e0aa41fc88170912008a013c2e1004b0b0c40f4023800e0aa40194021801a2082005c13b1046039c402801f000e002c1a8880d100e008414780a10666203c08b81250201008609d806f016d007e03788108017001c002800b0a86032c0928b2f076639f435882748017002c40f400d80de000c06d800d0e2602da009c14900210036038800b888a205a003c0070016028c03280fe80170014005848102b9002e002806f0a26033c6ee81a502c605dc2178c12800f0014003812500160de424081031cc20dcc2e5857f0d2a06c413a400b800e04940ae400780de001c005807f01fd002e005800d02ee05fc6c0400d801a010404480670016001428981c700460c82006c00b019e071c0118090801700141bc854900d6003423b8d190d6203a4005400d80d6152400681b1108500360828d130017377409340078026001c00680e301ce2cfc06f803b1cca) (ReplayFast.packedGroup 2 0x10176000a000c0dd00de0004078800500ee2012002c00701e6001406c80f90002144c078800900c223f435a875902b1002600480c1000d002600380050105001e07880f3000a036424d817b026a0004003881100e607a442f400781e600041fa895c800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20132 : (runProg 6 (evenMask 217) (s20132,get4 s20132 0) p20132).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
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
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h40 h44 h64 h72 h76 h78 h80 h84 h103 h108 h123 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s20132 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4650,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1197,Z5605,Z1197,Z1197⟩,⟨(R u45 Z2084 45),Z6732,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2987⟩,⟨⟨Z164,(R Z4858 u72 72),Z164,Z164⟩,⟨Z1413,Z5978,Z1413,Z1413⟩,⟨(R u45 Z2330 45),Z7054,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3318⟩,⟨⟨(R u76 Z545 76),(R (R Z5122 u14 14) u78 78),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1565 29),(R Z6186 u24 24),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2554 113),Z7492,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3639⟩,⟨⟨Z981,Z5257,Z981,Z981⟩,⟨Z1821,(R Z6480 u24 24),Z1821,Z1821⟩,⟨Z2777,(R (R Z7786 u64 64) u128 128),Z2777,Z2777⟩,(R (R Z4138 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4766 u14 14) u72 72) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1281 93),Z5666,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2185 u108 108),(R (R Z6805 u64 64) u128 128),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3012⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4898 u72 72),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1446,(R Z6024 u123 123),Z1446,Z1446⟩,⟨(R u45 Z2394 45),Z7096,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3395⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z5145 u14 14) u78 78),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1606,Z6238,Z1606,Z1606⟩,⟨(R u113 Z2604 113),(R (R Z7530 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3795⟩,⟨⟨(R Z1010 u24 24),(R Z5352 u84 84),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1847,(R (R Z6530 u64 64) u128 128),Z1847,Z1847⟩,Z2817,(R (R Z4172 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4795 u72 72) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1342,Z5750,Z1342,Z1342⟩,⟨(R Z2241 u123 123),(R Z6854 u123 123),(R Z2241 u123 123),(R Z2241 u123 123)⟩,(R (R (R Z3101 u108 108) u123 123) u128 128)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R (R Z5074 u14 14) u78 78) u84 84),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1487 93),Z6084,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2493 49),(R (R Z7171 u64 64) u128 128),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3500⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z5175 u14 14) u78 78),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6362,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2668,Z7582,Z2668,Z2668⟩,Z3868⟩,⟨⟨(R Z1119 u24 24),(R Z5383 u84 84),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u40 Z1937 40),Z6586,(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R u40 Z2852 40),Z4238⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4826 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1360,Z5815,Z1360,Z1360⟩,⟨(R u109 Z2313 109),(R Z6959 u24 24),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u76 Z489 76),(R (R Z5095 u14 14) u78 78),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1504 29),Z6127,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2521 113),(R Z7320 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3581⟩,⟨⟨Z927,(R (R Z5191 u14 14) u78 78),Z927,Z927⟩,⟨Z1760,Z6428,Z1760,Z1760⟩,⟨Z2749,(R Z7675 u24 24),Z2749,Z2749⟩,(R (R (R Z3980 u14 14) u72 72) u78 78)⟩,⟨⟨Z1148,Z5438,Z1148,Z1148⟩,⟨(R u39 Z1996 39),(R (R Z6688 u64 64) u128 128),(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z2947,Z4458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4753 u14 14) u72 72) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1229,Z5620,Z1229,Z1229⟩,⟨(R u109 Z2121 109),Z6737,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2991⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z4865 u72 72),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1418,Z5988,Z1418,Z1418⟩,⟨(R u45 Z2335 45),(R Z7066 u123 123),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3324⟩,⟨⟨Z550,(R (R Z5126 u14 14) u78 78),Z550,Z550⟩,⟨(R u29 Z1569 29),Z6194,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2558 113),(R (R Z7500 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3647⟩,⟨⟨(R Z986 u84 84),Z5292,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u44 Z1827 44),(R (R (R Z6492 u24 24) u64 64) u128 128),(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z2781,(R (R Z4148 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4772 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1293 93),Z5698,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2189,Z6815,Z2189,Z2189⟩,Z3054⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R (R Z5058 u14 14) u78 78),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u76 Z1455 76),Z6034,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u45 Z2398 45),(R Z7107 u24 24),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3422⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5151 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6254,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2617 113),Z7536,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3813⟩,⟨⟨(R u93 Z1070 93),(R Z5358 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1865 u104 104) u108 108),Z6546,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,Z2828,(R (R Z4180 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4806 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1347,Z5768,Z1347,Z1347⟩,⟨(R u44 Z2248 44),(R (R Z6873 u64 64) u128 128),(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u40 Z360 40),(R (R (R Z5079 u14 14) u78 78) u84 84),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u93 Z1491 93),(R Z6094 u123 123),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2507 113),Z7204,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3512⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5179 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1733,Z6386,Z1733,Z1733⟩,⟨(R Z2678 u84 84),(R (R Z7622 u64 64) u128 128),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3876⟩,⟨⟨Z1132,(R Z5387 u84 84),Z1132,Z1132⟩,⟨Z1960,(R (R Z6600 u64 64) u128 128),Z1960,Z1960⟩,Z2879,(R Z4280 u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4836 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1370,Z5851,Z1370,Z1370⟩,⟨(R u109 Z2317 109),(R Z6972 u24 24),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3209⟩,⟨⟨(R u76 Z501 76),(R (R Z5099 u14 14) u78 78),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1527 93),Z6134,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2525 49),(R Z7332 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3596⟩,⟨⟨(R Z932 u84 84),(R Z5197 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1765,Z6438,Z1765,Z1765⟩,⟨Z2757,Z7720,Z2757,Z2757⟩,(R Z4006 u72 72)⟩,⟨⟨(R Z1172 u24 24),Z5516,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u40 (R u39 Z2034 39) 40),(R (R Z6700 u64 64) u128 128),(R u40 (R u39 Z2034 39) 40),(R u40 (R u39 Z2034 39) 40)⟩,Z2965,Z4492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4757 u14 14) u72 72) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5636,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u44 Z2140 44),(R (R Z6747 u64 64) u128 128),(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z2995⟩,⟨⟨(R u65 Z226 65),(R Z4873 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1426,Z6006,Z1426,Z1426⟩,⟨(R u109 Z2358 109),Z7085,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3328⟩,⟨⟨Z564,(R (R Z5135 u14 14) u78 78),Z564,Z564⟩,⟨(R u93 Z1583 93),Z6212,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2578 49),(R (R (R Z7511 u24 24) u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3729⟩,⟨⟨Z993,Z5311,Z993,Z993⟩,⟨(R u40 Z1831 40),Z6510,(R u40 Z1831 40),(R u40 Z1831 40)⟩,Z2785,(R (R Z4162 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4781 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1323,Z5722,Z1323,Z1323⟩,⟨Z2209,(R Z6820 u24 24),Z2209,Z2209⟩,(R u44 Z3062 44)⟩,⟨⟨(R u39 Z310 39),(R (R Z5066 u14 14) u78 78),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u29 Z1470 29),(R Z6056 u24 24),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2420 109),Z7118,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3463⟩,⟨⟨Z724,(R (R Z5156 u14 14) u78 78),Z724,Z724⟩,⟨(R u80 Z1640 80),Z6272,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2652,(R Z7555 u123 123),Z2652,Z2652⟩,Z3843⟩,⟨⟨(R u93 Z1083 93),(R Z5372 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1869 u104 104) u108 108),Z6556,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R Z2836 u103 103),(R (R Z4186 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4813 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1352,Z5798,Z1352,Z1352⟩,⟨(R u44 Z2259 44),Z6888,(R u44 Z2259 44),(R u44 Z2259 44)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5085 u14 14) u78 78) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1495 93),Z6113,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2511 113),(R (R Z7291 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3531⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5183 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1749,(R (R Z6400 u64 64) u128 128),Z1749,Z1749⟩,⟨(R u113 Z2708 113),(R Z7637 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3881⟩,⟨⟨Z1137,(R Z5401 u84 84),Z1137,Z1137⟩,⟨(R Z1972 u104 104),Z6662,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R (R Z2890 u104 104) u128 128),(R Z4302 u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4840 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1383,Z5866,Z1383,Z1383⟩,⟨(R u109 Z2321 109),Z6987,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3235 u64 64)⟩,⟨⟨Z524,(R (R Z5108 u14 14) u78 78),Z524,Z524⟩,⟨(R u93 Z1533 93),Z6154,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2530 49),Z7344,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3616⟩,⟨⟨Z941,Z5231,Z941,Z941⟩,⟨Z1801,(R Z6452 u24 24),Z1801,Z1801⟩,⟨Z2768,(R (R Z7729 u64 64) u128 128),Z2768,Z2768⟩,(R (R Z4122 u14 14) u78 78)⟩,⟨⟨Z1180,Z5537,Z1180,Z1180⟩,⟨(R u40 (R u39 Z2038 39) 40),(R (R (R Z6712 u64 64) u123 123) u128 128),(R u40 (R u39 Z2038 39) 40),(R u40 (R u39 Z2038 39) 40)⟩,Z2976,Z4553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4762 u14 14) u72 72) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1254,Z5650,Z1254,Z1254⟩,⟨Z2156,(R Z6794 u24 24),Z2156,Z2156⟩,Z3000⟩,⟨⟨Z259,(R Z4886 u72 72),Z259,Z259⟩,⟨Z1440,Z6016,Z1440,Z1440⟩,⟨(R Z2381 u78 78),Z7092,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3355⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z5141 u14 14) u78 78),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1593 93),Z6224,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2589 49),(R Z7520 u123 123),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3765⟩,⟨⟨Z1003,(R Z5345 u84 84),Z1003,Z1003⟩,⟨(R u44 (R u40 Z1835 40) 44),Z6520,(R u44 (R u40 Z1835 40) 44),(R u44 (R u40 Z1835 40) 44)⟩,Z2796,(R (R Z4168 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4788 u72 72) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1330,Z5738,Z1330,Z1330⟩,⟨(R Z2237 u108 108),Z6833,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u44 Z3072 44)⟩,⟨⟨(R Z347 u72 72),(R (R Z5070 u14 14) u78 78),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u29 Z1483 29),Z6064,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u44 (R u40 Z2440 40) 44),(R Z7143 u123 123),(R u44 (R u40 Z2440 40) 44),(R u44 (R u40 Z2440 40) 44)⟩,Z3489⟩,⟨⟨(R u80 Z757 80),(R (R Z5162 u14 14) u78 78),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6288 u123 123),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2660,(R Z7567 u24 24),Z2660,Z2660⟩,Z3854⟩,⟨⟨Z1114,(R Z5378 u84 84),Z1114,Z1114⟩,⟨(R u109 Z1906 109),(R Z6564 u123 123),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2840,Z4198⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4821 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1356,Z5804,Z1356,Z1356⟩,⟨(R u44 (R Z2268 u12 12) 44),Z6926,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,(R Z3181 u64 64)⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R (R Z5089 u14 14) u78 78),(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨(R u93 Z1499 93),Z6120,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2515 113),Z7311,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3564⟩,⟨⟨Z896,(R (R Z5187 u14 14) u78 78),Z896,Z896⟩,⟨Z1753,Z6410,Z1753,Z1753⟩,⟨Z2731,(R (R (R Z7642 u24 24) u64 64) u128 128),Z2731,Z2731⟩,Z3885⟩,⟨⟨Z1144,(R Z5409 u84 84),Z1144,Z1144⟩,⟨(R Z1976 u104 104),(R (R Z6672 u64 64) u128 128),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u113 Z2927 113),Z4422⟩⟩,⟨⟨⟨Z139,(R Z4848 u72 72),Z139,Z139⟩,⟨(R Z1409 u123 123),Z5960,(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨(R u109 Z2325 109),(R (R Z7026 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u76 Z539 76),(R (R Z5112 u14 14) u78 78),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1555 29),(R (R Z6168 u64 64) u128 128),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2550 113),(R (R Z7396 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3632⟩,⟨⟨Z959,Z5247,Z959,Z959⟩,⟨Z1815,(R Z6460 u24 24),Z1815,Z1815⟩,⟨Z2773,(R Z7739 u123 123),Z2773,Z2773⟩,(R (R Z4130 u14 14) u78 78)⟩,⟨⟨Z1186,Z5578,Z1186,Z1186⟩,⟨(R u40 Z2045 40),Z6718,(R u40 Z2045 40),(R u40 Z2045 40)⟩,Z2983,Z4578⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4652,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1198,Z5606,Z1198,Z1198⟩,⟨(R u109 Z2110 109),Z6734,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2988⟩,⟨⟨(R Z165 u12 12),(R Z4859 u72 72),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1414,Z5980,Z1414,Z1414⟩,⟨(R u45 Z2331 45),Z7055,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3319⟩,⟨⟨(R u76 Z546 76),(R (R Z5123 u14 14) u78 78),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1566 29),(R Z6188 u24 24),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2555 113),Z7495,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3641⟩,⟨⟨(R Z983 u84 84),Z5263,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1822,(R Z6484 u24 24),Z1822,Z1822⟩,⟨Z2778,(R Z7838 u123 123),Z2778,Z2778⟩,(R (R Z4142 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4767 u14 14) u72 72) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1286 93),Z5675,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2186 u108 108),(R Z6806 u24 24),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3018⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4902 u72 72),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u76 Z1449 76),(R (R Z6026 u64 64) u128 128),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u45 Z2395 45),Z7101,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3412⟩,⟨⟨(R u76 Z605 76),(R (R Z5146 u14 14) u78 78),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R (R Z1627 u16 16) u24 24),Z6242,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2605 113),Z7533,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3799⟩,⟨⟨(R Z1014 u24 24),(R Z5353 u84 84),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1848,(R (R Z6532 u64 64) u128 128),Z1848,Z1848⟩,Z2818,(R (R Z4174 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4796 u72 72) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1343,Z5755,Z1343,Z1343⟩,⟨(R u44 Z2243 44),(R (R Z6855 u64 64) u128 128),(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨(R Z352 u103 103),(R (R (R Z5075 u14 14) u78 78) u84 84),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1488 93),Z6086,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2498 49),Z7174,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3503⟩,⟨⟨(R u80 Z813 80),(R (R Z5176 u14 14) u78 78),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6366,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2671,(R (R Z7587 u64 64) u128 128),Z2671,Z2671⟩,Z3873⟩,⟨⟨(R Z1121 u24 24),(R Z5384 u84 84),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u40 Z1940 40),Z6588,(R u40 Z1940 40),(R u40 Z1940 40)⟩,Z2867,(R Z4262 u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4828 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1366,Z5842,Z1366,Z1366⟩,⟨(R u109 Z2314 109),(R Z6969 u123 123),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3206 u128 128)⟩,⟨⟨Z495,(R (R Z5096 u14 14) u78 78),Z495,Z495⟩,⟨(R u29 Z1505 29),Z6128,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2522,Z7326,Z2522,Z2522⟩,Z3589⟩,⟨⟨Z929,(R (R Z5192 u14 14) u78 78),Z929,Z929⟩,⟨Z1761,Z6432,Z1761,Z1761⟩,⟨Z2752,(R (R (R (R Z7687 u24 24) u64 64) u123 123) u128 128),Z2752,Z2752⟩,(R Z3982 u72 72)⟩,⟨⟨Z1161,Z5459,Z1161,Z1161⟩,⟨(R u40 (R u39 Z2031 39) 40),Z6690,(R u40 (R u39 Z2031 39) 40),(R u40 (R u39 Z2031 39) 40)⟩,Z2958,Z4462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4754 u14 14) u72 72) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1231,Z5633,Z1231,Z1231⟩,⟨(R u109 Z2122 109),Z6738,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2992⟩,⟨⟨(R u1 Z195 1),(R Z4867 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1420,Z5990,Z1420,Z1420⟩,⟨(R u45 Z2337 45),Z7082,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3325⟩,⟨⟨Z551,(R (R Z5131 u14 14) u78 78),Z551,Z551⟩,⟨(R u93 Z1580 93),Z6196,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2575,(R Z7501 u24 24),Z2575,Z2575⟩,Z3649⟩,⟨⟨Z988,Z5295,Z988,Z988⟩,⟨Z1828,Z6494,Z1828,Z1828⟩,Z2782,(R (R Z4152 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4774 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1307,Z5699,Z1307,Z1307⟩,⟨(R u44 Z2197 44),(R (R Z6817 u64 64) u128 128),(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u44 Z3055 44)⟩,⟨⟨Z300,(R (R Z5059 u14 14) u78 78),Z300,Z300⟩,⟨(R u76 Z1458 76),Z6036,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u109 Z2409 109),(R Z7112 u24 24),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3427⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5152 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6256,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2628,(R Z7537 u123 123),Z2628,Z2628⟩,Z3816⟩,⟨⟨(R u93 Z1076 93),(R Z5359 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1866 u104 104) u108 108),Z6548,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,Z2831,(R (R Z4182 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4810 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1348,Z5774,Z1348,Z1348⟩,⟨(R u44 Z2250 44),(R Z6879 u123 123),(R u44 Z2250 44),(R u44 Z2250 44)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u40 Z366 40),(R (R (R Z5082 u14 14) u78 78) u84 84),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u93 Z1492 93),(R Z6096 u123 123),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2508 113),Z7206,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3527⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5180 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1734,Z6390,Z1734,Z1734⟩,⟨(R Z2679 u84 84),(R (R Z7626 u64 64) u128 128),(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3877⟩,⟨⟨Z1133,(R Z5388 u84 84),Z1133,Z1133⟩,⟨Z1967,Z6656,Z1967,Z1967⟩,(R (R Z2887 u104 104) u128 128),(R Z4288 u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4837 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1380,Z5853,Z1380,Z1380⟩,⟨(R u109 Z2318 109),(R Z6977 u24 24),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3211⟩,⟨⟨Z505,(R (R Z5100 u14 14) u78 78),Z505,Z505⟩,⟨(R u93 Z1528 93),Z6146,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2526 49),(R Z7333 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3613⟩,⟨⟨(R Z933 u84 84),(R Z5203 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1789,(R (R Z6446 u64 64) u128 128),Z1789,Z1789⟩,⟨Z2762,(R Z7721 u123 123),Z2762,Z2762⟩,(R Z4028 u72 72)⟩,⟨⟨(R Z1173 u24 24),Z5526,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u40 (R u39 Z2035 39) 40),(R Z6704 u123 123),(R u40 (R u39 Z2035 39) 40),(R u40 (R u39 Z2035 39) 40)⟩,Z2970,Z4502⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4758 u14 14) u72 72) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1250 u72 72) u84 84),Z5644,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u44 Z2150 44),Z6773,(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z2996⟩,⟨⟨Z244,(R Z4874 u72 72),Z244,Z244⟩,⟨Z1428,Z6008,Z1428,Z1428⟩,⟨(R u109 Z2360 109),Z7086,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3339⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5137 u14 14) u78 78),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1590 93),Z6216,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2579 49),Z7512,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3741⟩,⟨⟨Z997,(R Z5335 u84 84),Z997,Z997⟩,⟨(R u44 Z1832 44),Z6512,(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z2786,(R (R Z4164 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4783 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1327,Z5734,Z1327,Z1327⟩,⟨Z2230,(R Z6823 u24 24),Z2230,Z2230⟩,(R u44 Z3066 44)⟩,⟨⟨(R u39 Z320 39),(R (R Z5067 u14 14) u78 78),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u29 Z1473 29),Z6058,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2421 109),Z7122,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3464⟩,⟨⟨(R Z747 u16 16),(R (R Z5159 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u80 Z1646 80),Z6280,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2653,(R (R Z7556 u64 64) u128 128),Z2653,Z2653⟩,Z3847⟩,⟨⟨Z1091,(R Z5373 u84 84),Z1091,Z1091⟩,⟨(R (R Z1870 u104 104) u108 108),Z6558,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,(R Z2837 u103 103),(R (R Z4187 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4814 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1353,Z5799,Z1353,Z1353⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6890,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z455,(R (R (R Z5086 u14 14) u78 78) u84 84),Z455,Z455⟩,⟨(R u93 Z1496 93),Z6114,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2512 113),Z7307,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3536⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5184 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1750,(R Z6402 u24 24),Z1750,Z1750⟩,⟨(R u113 Z2713 113),(R Z7639 u24 24),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3882⟩,⟨⟨Z1140,(R Z5403 u84 84),Z1140,Z1140⟩,⟨(R Z1973 u104 104),Z6664,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R (R Z2891 u104 104) u128 128),(R Z4310 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4842 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1394,Z5954,Z1394,Z1394⟩,⟨(R u109 Z2322 109),(R Z6990 u123 123),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3237⟩,⟨⟨Z531,(R (R Z5109 u14 14) u78 78),Z531,Z531⟩,⟨(R u93 Z1535 93),Z6156,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2531 49),(R Z7351 u123 123),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3617⟩,⟨⟨Z942,Z5232,Z942,Z942⟩,⟨(R Z1812 u103 103),(R Z6454 u24 24),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2770,(R Z7730 u123 123),Z2770,Z2770⟩,(R (R Z4123 u14 14) u78 78)⟩,⟨⟨Z1181,Z5541,Z1181,Z1181⟩,⟨(R u40 (R u39 Z2039 39) 40),Z6713,(R u40 (R u39 Z2039 39) 40),(R u40 (R u39 Z2039 39) 40)⟩,Z2978,Z4561⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4763 u14 14) u72 72) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1255 29),Z5654,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2182,Z6795,Z2182,Z2182⟩,Z3005⟩,⟨⟨Z263,(R Z4887 u72 72),Z263,Z263⟩,⟨(R u76 Z1442 76),Z6018,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2382,(R Z7093 u123 123),Z2382,Z2382⟩,Z3357⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z5142 u14 14) u78 78),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1594 93),(R Z6226 u123 123),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2590 49),(R (R Z7521 u64 64) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3773⟩,⟨⟨Z1004,(R Z5347 u84 84),Z1004,Z1004⟩,⟨(R u44 (R u40 Z1836 40) 44),Z6524,(R u44 (R u40 Z1836 40) 44),(R u44 (R u40 Z1836 40) 44)⟩,(R u39 Z2797 39),(R (R Z4169 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4789 u72 72) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1335,Z5739,Z1335,Z1335⟩,⟨(R (R Z2238 u108 108) u123 123),(R (R Z6838 u64 64) u128 128),(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,Z3093⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z5071 u14 14) u78 78),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1484 93),Z6068,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u44 (R u40 Z2446 40) 44),(R Z7161 u123 123),(R u44 (R u40 Z2446 40) 44),(R u44 (R u40 Z2446 40) 44)⟩,Z3493⟩,⟨⟨(R u80 Z759 80),(R (R Z5163 u14 14) u78 78),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6292 u64 64) u128 128),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2662,(R Z7572 u24 24),Z2662,Z2662⟩,Z3855⟩,⟨⟨(R Z1116 u24 24),(R Z5379 u84 84),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1920 u103 103),(R (R Z6568 u64 64) u128 128),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2841,Z4202⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4822 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1357,Z5808,Z1357,Z1357⟩,⟨(R u45 Z2297 45),(R Z6947 u24 24),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z483 u12 12),(R (R Z5090 u14 14) u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1500,(R Z6122 u24 24),Z1500,Z1500⟩,⟨(R u113 Z2517 113),Z7314,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3566⟩,⟨⟨Z907,(R (R Z5188 u14 14) u78 78),Z907,Z907⟩,⟨Z1755,Z6412,Z1755,Z1755⟩,⟨Z2734,(R Z7643 u24 24),Z2734,Z2734⟩,Z3886⟩,⟨⟨Z1145,(R Z5411 u84 84),Z1145,Z1145⟩,⟨(R u40 (R u39 Z1983 39) 40),Z6676,(R u40 (R u39 Z1983 39) 40),(R u40 (R u39 Z1983 39) 40)⟩,(R u113 Z2928 113),Z4426⟩⟩,⟨⟨⟨Z141,(R Z4850 u72 72),Z141,Z141⟩,⟨(R Z1410 u123 123),Z5962,(R Z1410 u123 123),(R Z1410 u123 123)⟩,⟨(R u109 Z2326 109),(R (R Z7035 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u76 Z542 76),(R (R Z5116 u14 14) u78 78),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1556 29),Z6170,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2551 113),(R Z7489 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3633⟩,⟨⟨Z960,Z5252,Z960,Z960⟩,⟨(R Z1817 u103 103),(R Z6470 u24 24),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2774,(R (R Z7740 u64 64) u128 128),Z2774,Z2774⟩,(R (R Z4131 u14 14) u78 78)⟩,⟨⟨Z1193,Z5593,Z1193,Z1193⟩,⟨(R u40 Z2046 40),Z6720,(R u40 Z2046 40),(R u40 Z2046 40)⟩,Z2984,Z4586⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4751 u14 14) u72 72) u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1199,Z5610,Z1199,Z1199⟩,⟨(R u109 Z2115 109),Z6735,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2989⟩,⟨⟨(R u76 Z176 76),(R Z4861 u72 72),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1415,(R Z5984 u24 24),Z1415,Z1415⟩,⟨(R u45 Z2332 45),Z7059,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3320⟩,⟨⟨(R u76 Z547 76),(R (R Z5124 u14 14) u78 78),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1567 29),Z6190,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2556 113),Z7498,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3642⟩,⟨⟨(R Z984 u84 84),Z5265,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u44 (R u40 Z1823 40) 44),(R (R Z6488 u24 24) u123 123),(R u44 (R u40 Z1823 40) 44),(R u44 (R u40 Z1823 40) 44)⟩,⟨Z2779,(R Z7840 u123 123),Z2779,Z2779⟩,(R (R Z4146 u14 14) u78 78)⟩⟩,⟨⟨⟨Z35,(R (R Z4768 u72 72) u84 84),Z35,Z35⟩,⟨(R u93 Z1287 93),Z5690,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2187,Z6807,Z2187,Z2187⟩,Z3023⟩,⟨⟨(R Z296 u72 72),(R Z4903 u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u76 Z1451 76),(R (R Z6028 u64 64) u128 128),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z7105 u123 123),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3413⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z5147 u14 14) u78 78),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z6246 u24 24),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2613 113),Z7534,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3800⟩,⟨⟨Z1042,(R Z5354 u84 84),Z1042,Z1042⟩,⟨Z1854,Z6534,Z1854,Z1854⟩,Z2820,(R (R Z4176 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4797 u72 72) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1344,Z5757,Z1344,Z1344⟩,⟨(R u44 Z2245 44),Z6871,(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R (R (R Z3103 u108 108) u123 123) u128 128)⟩,⟨⟨Z354,(R (R (R Z5077 u14 14) u78 78) u84 84),Z354,Z354⟩,⟨(R u93 Z1489 93),Z6090,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2505 49),(R Z7176 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3505⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z5177 u14 14) u78 78),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1729,Z6368,Z1729,Z1729⟩,⟨(R Z2676 u84 84),Z7620,(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3874⟩,⟨⟨Z1122,(R Z5385 u84 84),Z1122,Z1122⟩,⟨Z1943,(R Z6596 u123 123),Z1943,Z1943⟩,Z2870,(R Z4274 u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4834 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1368,Z5844,Z1368,Z1368⟩,⟨(R u109 Z2315 109),(R (R Z6970 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u76 Z499 76),(R (R Z5097 u14 14) u78 78),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1507 29),Z6130,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2523 49),Z7328,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3591⟩,⟨⟨(R Z930 u84 84),(R Z5194 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1762,Z6434,Z1762,Z1762⟩,⟨Z2754,Z7692,Z2754,Z2754⟩,(R Z3990 u72 72)⟩,⟨⟨Z1167,Z5464,Z1167,Z1167⟩,⟨(R u40 (R u39 Z2032 39) 40),(R Z6694 u123 123),(R u40 (R u39 Z2032 39) 40),(R u40 (R u39 Z2032 39) 40)⟩,Z2959,Z4474⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4755 u14 14) u72 72) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1236,Z5634,Z1236,Z1236⟩,⟨Z2133,Z6742,Z2133,Z2133⟩,Z2993⟩,⟨⟨(R u1 Z201 1),(R Z4869 u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1422,Z5992,Z1422,Z1422⟩,⟨(R u109 Z2356 109),(R Z7083 u24 24),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3326⟩,⟨⟨Z555,(R (R Z5132 u14 14) u78 78),Z555,Z555⟩,⟨(R u93 Z1581 93),Z6198,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2576 49),(R Z7503 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3651⟩,⟨⟨Z991,Z5300,Z991,Z991⟩,⟨(R u44 (R u40 Z1829 40) 44),Z6496,(R u44 (R u40 Z1829 40) 44),(R u44 (R u40 Z1829 40) 44)⟩,Z2783,(R (R Z4154 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4775 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1321,Z5701,Z1321,Z1321⟩,⟨(R u44 Z2198 44),(R Z6818 u24 24),(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u44 Z3060 44)⟩,⟨⟨Z308,(R (R Z5062 u14 14) u78 78),Z308,Z308⟩,⟨(R Z1461 u84 84),Z6046,(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u109 Z2411 109),(R Z7115 u24 24),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3460⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5153 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6260,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2649,(R (R Z7538 u64 64) u128 128),Z2649,Z2649⟩,Z3823⟩,⟨⟨(R u93 Z1077 93),(R Z5360 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1867 u104 104),Z6552,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R Z2834 u103 103),(R (R Z4183 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4811 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1350,Z5776,Z1350,Z1350⟩,⟨(R u44 Z2253 44),(R (R Z6882 u64 64) u128 128),(R u44 Z2253 44),(R u44 Z2253 44)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R (R Z5083 u14 14) u78 78) u84 84),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1493 93),(R (R Z6100 u64 64) u128 128),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2509 113),(R Z7229 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3528⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5181 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1735,(R Z6394 u123 123),Z1735,Z1735⟩,⟨(R Z2680 u84 84),(R Z7628 u123 123),(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3879⟩,⟨⟨Z1134,(R Z5389 u84 84),Z1134,Z1134⟩,⟨Z1969,Z6658,Z1969,Z1969⟩,(R Z2888 u128 128),(R Z4290 u84 84)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4838 u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1381,Z5861,Z1381,Z1381⟩,⟨(R u109 Z2319 109),(R (R (R Z6981 u24 24) u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z510 u78 78),(R (R Z5101 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1530 93),Z6148,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2527 49),(R (R Z7341 u24 24) u123 123),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3614⟩,⟨⟨Z934,(R Z5205 u84 84),Z934,Z934⟩,⟨Z1799,(R (R Z6448 u64 64) u128 128),Z1799,Z1799⟩,⟨Z2763,(R (R Z7722 u64 64) u128 128),Z2763,Z2763⟩,(R Z4030 u72 72)⟩,⟨⟨Z1175,Z5527,Z1175,Z1175⟩,⟨(R u40 (R u39 Z2036 39) 40),(R (R Z6708 u64 64) u128 128),(R u40 (R u39 Z2036 39) 40),(R u40 (R u39 Z2036 39) 40)⟩,Z2973,Z4538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4759 u14 14) u72 72) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1252 u72 72) u84 84),Z5645,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u44 Z2151 44),Z6775,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z2997⟩,⟨⟨Z247,(R Z4875 u72 72),Z247,Z247⟩,⟨Z1431,Z6012,Z1431,Z1431⟩,⟨(R u109 Z2361 109),Z7089,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3351⟩,⟨⟨(R u76 Z593 76),(R (R Z5138 u14 14) u78 78),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1591 93),Z6218,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2587 49),Z7513,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3756⟩,⟨⟨Z998,(R Z5341 u84 84),Z998,Z998⟩,⟨(R u44 Z1833 44),Z6516,(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z2787,(R (R Z4165 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4785 u72 72) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1328,Z5735,Z1328,Z1328⟩,⟨Z2233,(R Z6826 u24 24),Z2233,Z2233⟩,Z3067⟩,⟨⟨Z340,(R (R Z5068 u14 14) u78 78),Z340,Z340⟩,⟨(R u29 Z1474 29),Z6060,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2424 109),(R (R Z7127 u64 64) u128 128),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3465⟩,⟨⟨(R Z748 u16 16),(R (R Z5160 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u80 Z1649 80),Z6282,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2654,(R (R Z7560 u64 64) u128 128),Z2654,Z2654⟩,Z3848⟩,⟨⟨Z1095,(R Z5375 u84 84),Z1095,Z1095⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6560,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R Z2838 u103 103),(R (R Z4188 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4816 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1354,Z5802,Z1354,Z1354⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6903,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,Z3158⟩,⟨⟨Z459,(R (R (R Z5087 u14 14) u78 78) u84 84),Z459,Z459⟩,⟨(R u93 Z1497 93),Z6115,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2513 113),Z7309,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3540⟩,⟨⟨Z883,(R (R Z5185 u14 14) u78 78),Z883,Z883⟩,⟨Z1751,(R Z6404 u24 24),Z1751,Z1751⟩,⟨(R u113 Z2719 113),(R Z7640 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3883⟩,⟨⟨Z1142,(R Z5405 u84 84),Z1142,Z1142⟩,⟨(R Z1974 u104 104),(R Z6666 u123 123),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R (R Z2892 u104 104) u128 128),Z4354⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4843 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1407,Z5956,Z1407,Z1407⟩,⟨(R u109 Z2323 109),(R (R Z6991 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R Z534 u12 12),(R (R Z5110 u14 14) u78 78),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1553,Z6158,Z1553,Z1553⟩,⟨(R u49 Z2532 49),(R (R Z7352 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3619⟩,⟨⟨Z943,Z5234,Z943,Z943⟩,⟨(R Z1813 u103 103),(R Z6456 u24 24),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2771,(R (R (R Z7732 u64 64) u123 123) u128 128),Z2771,Z2771⟩,(R (R (R Z4126 u14 14) u78 78) u84 84)⟩,⟨⟨Z1183,Z5555,Z1183,Z1183⟩,⟨(R u40 (R u39 Z2040 39) 40),Z6715,(R u40 (R u39 Z2040 39) 40),(R u40 (R u39 Z2040 39) 40)⟩,Z2979,Z4565⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4764 u14 14) u72 72) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u29 Z1260 29),Z5658,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2183 u108 108),Z6800,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3006⟩,⟨⟨Z283,(R Z4888 u72 72),Z283,Z283⟩,⟨Z1443,Z6020,Z1443,Z1443⟩,⟨(R u45 Z2385 45),(R (R Z7094 u64 64) u128 128),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3359⟩,⟨⟨(R u76 Z599 76),(R (R Z5143 u14 14) u78 78),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1595 93),(R Z6228 u123 123),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2591 49),Z7522,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3793⟩,⟨⟨Z1005,(R Z5349 u84 84),Z1005,Z1005⟩,⟨(R u40 Z1837 40),(R Z6526 u123 123),(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R u39 Z2807 39),(R (R Z4170 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4790 u72 72) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1337,Z5744,Z1337,Z1337⟩,⟨(R (R Z2239 u108 108) u123 123),(R (R Z6847 u64 64) u128 128),(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,(R (R (R Z3099 u108 108) u123 123) u128 128)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5072 u14 14) u78 78),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1485 93),Z6078,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R Z2482 u104 104) u108 108) u128 128),(R (R Z7162 u64 64) u128 128),(R (R (R Z2482 u104 104) u108 108) u128 128),(R (R (R Z2482 u104 104) u108 108) u128 128)⟩,Z3496⟩,⟨⟨Z776,(R (R Z5173 u14 14) u78 78),Z776,Z776⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6350,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2665,(R (R Z7576 u24 24) u123 123),Z2665,Z2665⟩,Z3861⟩,⟨⟨(R Z1117 u24 24),(R Z5380 u84 84),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1924,Z6578,Z1924,Z1924⟩,(R u40 Z2843 40),Z4210⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4823 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1358,Z5811,Z1358,Z1358⟩,⟨(R u45 Z2301 45),Z6950,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3183⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R (R Z5091 u14 14) u78 78),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R u29 Z1501 29),(R Z6124 u24 24),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2518 113),(R Z7318 u123 123),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3572⟩,⟨⟨Z908,(R (R Z5189 u14 14) u78 78),Z908,Z908⟩,⟨Z1756,Z6414,Z1756,Z1756⟩,⟨Z2736,(R (R Z7650 u24 24) u123 123),Z2736,Z2736⟩,(R (R (R Z3978 u14 14) u72 72) u78 78)⟩,⟨⟨Z1146,(R Z5415 u84 84),Z1146,Z1146⟩,⟨(R u40 (R u39 Z1984 39) 40),Z6680,(R u40 (R u39 Z1984 39) 40),(R u40 (R u39 Z1984 39) 40)⟩,(R Z2942 u123 123),Z4442⟩⟩,⟨⟨⟨Z160,(R Z4852 u72 72),Z160,Z160⟩,⟨(R Z1411 u123 123),Z5966,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R u109 Z2328 109),Z7039,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3263 u123 123)⟩,⟨⟨(R u76 Z543 76),(R (R Z5120 u14 14) u78 78),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1557 29),Z6178,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2552 113),Z7490,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3635⟩,⟨⟨Z979,Z5253,Z979,Z979⟩,⟨Z1818,(R Z6472 u24 24),Z1818,Z1818⟩,⟨Z2775,(R (R Z7758 u64 64) u128 128),Z2775,Z2775⟩,(R (R Z4132 u14 14) u78 78)⟩,⟨⟨Z1195,Z5601,Z1195,Z1195⟩,⟨(R u40 Z2048 40),Z6725,(R u40 Z2048 40),(R u40 Z2048 40)⟩,Z2985,Z4608⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R (R Z4752 u14 14) u72 72) u78 78) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1200,Z5614,Z1200,Z1200⟩,⟨(R u109 Z2116 109),(R Z6736 u24 24),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2990⟩,⟨⟨(R u76 Z182 76),(R Z4864 u72 72),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1417,Z5986,Z1417,Z1417⟩,⟨(R u45 Z2334 45),Z7062,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3323⟩,⟨⟨(R u76 Z548 76),(R (R Z5125 u14 14) u78 78),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1568 29),Z6192,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2557 113),(R Z7499 u123 123),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3644⟩,⟨⟨(R Z985 u84 84),Z5282,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u44 Z1826 44),(R (R (R Z6490 u24 24) u64 64) u128 128),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2780,(R (R (R Z7848 u64 64) u123 123) u128 128),Z2780,Z2780⟩,(R (R Z4147 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4770 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1292 93),Z5695,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2188 u108 108),Z6812,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3052⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R (R Z5057 u14 14) u78 78) u84 84),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1452,Z6032,Z1452,Z1452⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z7106 u64 64) u128 128),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3417⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z5148 u14 14) u78 78),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6250,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2614 113),Z7535,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3811⟩,⟨⟨(R u29 Z1044 29),(R Z5357 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1860,Z6536,Z1860,Z1860⟩,Z2822,(R (R Z4178 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4798 u72 72) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1346,Z5759,Z1346,Z1346⟩,⟨(R u44 Z2247 44),(R Z6872 u123 123),(R u44 Z2247 44),(R u44 Z2247 44)⟩,(R (R Z3104 u108 108) u128 128)⟩,⟨⟨(R u40 Z357 40),(R (R (R Z5078 u14 14) u78 78) u84 84),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u93 Z1490 93),Z6092,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2506 113),Z7202,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3506⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R (R Z5178 u14 14) u78 78),(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨Z1730,Z6378,Z1730,Z1730⟩,⟨(R Z2677 u84 84),(R Z7621 u123 123),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3875⟩,⟨⟨Z1124,(R Z5386 u84 84),Z1124,Z1124⟩,⟨Z1956,(R (R Z6598 u64 64) u128 128),Z1956,Z1956⟩,Z2873,(R Z4277 u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4835 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1369,Z5845,Z1369,Z1369⟩,⟨(R u109 Z2316 109),(R Z6971 u24 24),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u76 Z500 76),(R (R Z5098 u14 14) u78 78),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1509 29),Z6132,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2524 49),(R (R Z7331 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3595⟩,⟨⟨(R Z931 u84 84),(R Z5196 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1763,Z6436,Z1763,Z1763⟩,⟨Z2755,(R Z7703 u123 123),Z2755,Z2755⟩,(R Z3998 u72 72)⟩,⟨⟨(R Z1169 u24 24),Z5476,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u40 (R u39 Z2033 39) 40),(R Z6696 u123 123),(R u40 (R u39 Z2033 39) 40),(R u40 (R u39 Z2033 39) 40)⟩,Z2962,Z4490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4756 u14 14) u72 72) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1242,Z5635,Z1242,Z1242⟩,⟨Z2136,(R Z6746 u123 123),Z2136,Z2136⟩,Z2994⟩,⟨⟨(R u65 Z221 65),(R Z4872 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1424,Z5996,Z1424,Z1424⟩,⟨(R u109 Z2357 109),Z7084,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3327⟩,⟨⟨Z557,(R (R Z5133 u14 14) u78 78),Z557,Z557⟩,⟨(R u93 Z1582 93),Z6210,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2577 49),(R Z7506 u24 24),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3726⟩,⟨⟨Z992,Z5310,Z992,Z992⟩,⟨(R u40 Z1830 40),Z6498,(R u40 Z1830 40),(R u40 Z1830 40)⟩,Z2784,(R (R Z4155 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4777 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1322,Z5713,Z1322,Z1322⟩,⟨(R u44 Z2199 44),(R Z6819 u24 24),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3061⟩,⟨⟨(R u39 Z309 39),(R (R Z5063 u14 14) u78 78),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u29 Z1468 29),Z6052,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2412 109),(R (R (R Z7117 u24 24) u64 64) u128 128),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3462⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5155 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u80 Z1638 80),Z6270,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2651,Z7554,Z2651,Z2651⟩,Z3830⟩,⟨⟨(R u93 Z1082 93),(R Z5368 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1868 u108 108),Z6554,(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2835,(R (R Z4184 u14 14) u78 78)⟩⟩,⟨⟨⟨Z87,(R Z4812 u72 72),Z87,Z87⟩,⟨Z1351,Z5782,Z1351,Z1351⟩,⟨(R u44 Z2254 44),Z6887,(R u44 Z2254 44),(R u44 Z2254 44)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5084 u14 14) u78 78) u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1494 93),Z6102,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2510 113),(R Z7246 u123 123),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3530⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5182 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1736,(R (R Z6398 u64 64) u128 128),Z1736,Z1736⟩,⟨(R u49 Z2682 49),(R (R (R Z7632 u64 64) u123 123) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3880⟩,⟨⟨Z1135,(R Z5400 u84 84),Z1135,Z1135⟩,⟨(R Z1971 u104 104),Z6660,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R Z2889 u104 104),(R Z4292 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4839 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1382,Z5863,Z1382,Z1382⟩,⟨(R u109 Z2320 109),Z6982,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3234 u64 64)⟩,⟨⟨Z512,(R (R Z5104 u14 14) u78 78),Z512,Z512⟩,⟨(R u93 Z1531 93),Z6152,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2528 49),(R (R (R Z7342 u24 24) u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3615⟩,⟨⟨Z936,Z5230,Z936,Z936⟩,⟨Z1800,(R Z6450 u24 24),Z1800,Z1800⟩,⟨Z2764,(R (R Z7726 u64 64) u128 128),Z2764,Z2764⟩,(R Z4046 u72 72)⟩,⟨⟨Z1179,Z5531,Z1179,Z1179⟩,⟨(R u40 (R u39 Z2037 39) 40),(R (R (R Z6710 u64 64) u123 123) u128 128),(R u40 (R u39 Z2037 39) 40),(R u40 (R u39 Z2037 39) 40)⟩,Z2975,Z4550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4761 u14 14) u72 72) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1253 u72 72) u84 84),Z5646,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u44 Z2152 44),Z6793,(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z2998⟩,⟨⟨Z250,(R Z4885 u72 72),Z250,Z250⟩,⟨(R Z1437 u12 12),Z6014,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 Z2363 109),Z7091,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3352⟩,⟨⟨(R u76 Z594 76),(R (R Z5139 u14 14) u78 78),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1592 93),Z6222,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2588 49),Z7516,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3763⟩,⟨⟨Z999,(R Z5342 u84 84),Z999,Z999⟩,⟨Z1834,Z6518,Z1834,Z1834⟩,(R u39 Z2795 39),(R (R Z4166 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4787 u72 72) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1329,Z5736,Z1329,Z1329⟩,⟨(R (R Z2236 u108 108) u123 123),(R (R (R Z6828 u24 24) u64 64) u128 128),(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,(R u44 Z3068 44)⟩,⟨⟨Z343,(R (R Z5069 u14 14) u78 78),Z343,Z343⟩,⟨(R u29 Z1477 29),Z6062,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2435,Z7139,Z2435,Z2435⟩,Z3467⟩,⟨⟨(R u80 Z755 80),(R (R Z5161 u14 14) u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1654 u128 128),(R Z6286 u123 123),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2659,(R (R Z7565 u64 64) u128 128),Z2659,Z2659⟩,Z3849⟩,⟨⟨Z1102,(R Z5376 u84 84),Z1102,Z1102⟩,⟨(R u109 Z1905 109),(R Z6562 u123 123),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2839 u103 103),Z4194⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4819 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1355,Z5803,Z1355,Z1355⟩,⟨(R u44 (R Z2267 u12 12) 44),Z6919,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,(R Z3180 u64 64)⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R Z5088 u14 14) u78 78),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u93 Z1498 93),Z6118,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2514 113),Z7310,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3542⟩,⟨⟨Z894,(R (R Z5186 u14 14) u78 78),Z894,Z894⟩,⟨Z1752,Z6406,Z1752,Z1752⟩,⟨(R u113 Z2720 113),(R (R Z7641 u24 24) u123 123),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3884⟩,⟨⟨Z1143,(R Z5408 u84 84),Z1143,Z1143⟩,⟨Z1975,(R Z6668 u123 123),Z1975,Z1975⟩,(R u49 Z2895 49),Z4366⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4846 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1408 u123 123),Z5958,(R Z1408 u123 123),(R Z1408 u123 123)⟩,⟨(R u109 Z2324 109),(R Z7025 u123 123),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R Z536 u12 12),(R (R Z5111 u14 14) u78 78),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1554 29),(R (R Z6166 u64 64) u128 128),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2549 113),Z7384,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3620⟩,⟨⟨Z954,Z5244,Z954,Z954⟩,⟨(R Z1814 u103 103),(R Z6458 u24 24),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2772,Z7735,Z2772,Z2772⟩,(R (R (R Z4128 u14 14) u78 78) u84 84)⟩,⟨⟨Z1184,Z5577,Z1184,Z1184⟩,⟨(R u40 Z2041 40),Z6717,(R u40 Z2041 40),(R u40 Z2041 40)⟩,Z2982,Z4566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4765 u14 14) u72 72) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u29 Z1261 29),Z5665,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2184 u108 108),Z6803,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3009⟩,⟨⟨Z292,(R Z4891 u72 72),Z292,Z292⟩,⟨(R u76 Z1445 76),(R Z6022 u123 123),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2386 45),(R Z7095 u24 24),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3392⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5144 u14 14) u78 78),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1604,(R (R Z6232 u64 64) u128 128),Z1604,Z1604⟩,⟨(R u113 Z2602 113),Z7525,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3794⟩,⟨⟨Z1009,(R Z5350 u84 84),Z1009,Z1009⟩,⟨(R u44 Z1838 44),(R Z6528 u123 123),(R u44 Z1838 44),(R u44 Z1838 44)⟩,Z2815,(R (R Z4171 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4792 u72 72) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1341,Z5746,Z1341,Z1341⟩,⟨(R (R Z2240 u108 108) u123 123),Z6850,(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,(R (R Z3100 u123 123) u128 128)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R (R Z5073 u14 14) u78 78) u84 84),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1486 93),Z6080,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2490 49),(R (R Z7169 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3498⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z5174 u14 14) u78 78),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6358,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2666,(R (R (R Z7577 u24 24) u64 64) u128 128),Z2666,Z2666⟩,Z3866⟩,⟨⟨(R Z1118 u24 24),(R Z5381 u84 84),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u40 Z1936 40),Z6584,(R u40 Z1936 40),(R u40 Z1936 40)⟩,(R u40 Z2846 40),Z4232⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4825 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1359,Z5813,Z1359,Z1359⟩,⟨(R u45 Z2312 45),(R (R Z6958 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3202⟩,⟨⟨(R u76 Z488 76),(R (R Z5093 u14 14) u78 78),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1502 29),Z6126,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2519 113),(R (R Z7319 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3575⟩,⟨⟨Z926,(R (R Z5190 u14 14) u78 78),Z926,Z926⟩,⟨Z1759,Z6426,Z1759,Z1759⟩,⟨Z2743,(R (R (R Z7659 u24 24) u64 64) u128 128),Z2743,Z2743⟩,(R (R (R Z3979 u14 14) u72 72) u78 78)⟩,⟨⟨Z1147,Z5426,Z1147,Z1147⟩,⟨(R u40 (R u39 Z1987 39) 40),(R (R Z6686 u64 64) u128 128),(R u40 (R u39 Z1987 39) 40),(R u40 (R u39 Z1987 39) 40)⟩,Z2946,Z4444⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4856 u72 72),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1412 u123 123),Z5974,(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨Z2329,Z7042,Z2329,Z2329⟩,Z3317⟩,⟨⟨(R u76 Z544 76),(R (R Z5121 u14 14) u78 78),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1564 29),Z6182,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2553 113),Z7491,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3637⟩,⟨⟨Z980,Z5255,Z980,Z980⟩,⟨(R u44 Z1820 44),(R Z6476 u24 24),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2776,(R (R Z7767 u64 64) u128 128),Z2776,Z2776⟩,(R (R Z4134 u14 14) u78 78)⟩,⟨⟨Z1196,Z5603,Z1196,Z1196⟩,⟨(R u40 Z2050 40),(R Z6729 u123 123),(R u40 Z2050 40),(R u40 Z2050 40)⟩,Z2986,Z4649⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20132 ok20132)
