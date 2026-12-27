import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s26874 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 783715955963707422) (lf 57349) (lf 57349)) (node (lf 95119098552453) (lf 7084324435803647606824) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259970569) (lf 1130537662861443182) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040902830) (lf 1071965570347876384) (lf 16040902830) (lf 16040902830))) (node (node (lf 40133852274697) (lf 92369177608216) (lf 40133852274697) (lf 40133852274697)) (node (lf 11068532865973856059428) (lf 1008901980485697582) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 9003002017000365523092) (lf 127552476479496) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141304224719085) (lf 130854232637496) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 783713206245908618) (lf 94568603549726) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1107989974287270054) (lf 85221546655756) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 16980353229) (lf 118756785979406) (lf 16980353229) (lf 16980353229)) (node (lf 3457325) (lf 8781623064364780814404) (lf 3457325) (lf 3457325))) (node (node (lf 18143619751945) (lf 14227767368) (lf 18143619751945) (lf 18143619751945)) (node (lf 4228243487) (lf 1130538757541249062) (lf 4228243487) (lf 4228243487)) (node (lf 7449944167) (lf 972859988789952534) (lf 7449944167) (lf 7449944167)) (lf 3375481))) (node (node (node (lf 1597579) (lf 107214061568046) (lf 1597579) (lf 1597579)) (node (lf 11745435815) (lf 7527136365566029725736) (lf 11745435815) (lf 11745435815)) (node (lf 13758931085) (lf 1152999579059339272) (lf 13758931085) (lf 13758931085)) (node (lf 2007157) (lf 6789149506826970382372) (lf 2007157) (lf 2007157))) (node (node (lf 6198790635083801870468) (lf 8264852997332330070040) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11142328850567594852366) (lf 98963563282484) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53332287348761) (lf 8781532959386884407304) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304157438144) (lf 135253218738246) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 12013707411) (lf 11274879016) (lf 12013707411) (lf 12013707411)) (node (lf 12416622761) (lf 10403086356) (lf 12416622761) (lf 12416622761)) (node (lf 12986944728738600517664) (lf 1153049057485979662) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3260741) (lf 9076770970644182138950) (lf 3260741) (lf 3260741))) (node (node (lf 119307280507017) (lf 14227783764) (lf 119307280507017) (lf 119307280507017)) (node (lf 141300197744825) (lf 16846274670) (lf 141300197744825) (lf 141300197744825)) (node (lf 16577781927) (lf 17181098006) (lf 16577781927) (lf 16577781927)) (lf 3408255))) (node (node (node (lf 13221568645) (lf 6198790635077291409424) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999397) (lf 7527055302971760164908) (lf 57728185999397) (lf 57728185999397)) (node (lf 15034056848) (lf 7969669054559328321544) (lf 15034056848) (lf 15034056848)) (node (lf 1135041812513849524) (lf 1153029267752779812) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 9887797105876965343236) (lf 783709903281045528) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 93091568025198314593337380) (lf 138546787516488) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 778333) (lf 1153040260990173192) (lf 778333) (lf 778333)) (node (lf 3211529) (lf 17181818990) (lf 3211529) (lf 3211529))) (node (node (lf 117110136316053) (lf 123156845821996) (lf 117110136316053) (lf 117110136316053)) (node (lf 1548467) (lf 1071941933532561430) (lf 1548467) (lf 1548467)) (node (lf 1876131) (lf 1062930883167911956) (lf 1876131) (lf 1876131)) (node (lf 3391829) (lf 1153049062452035672) (lf 3391829) (lf 3391829))) (node (node (lf 1302559) (lf 7527046288075924013086) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 891820488761327684) (lf 1613893) (lf 1613893)) (node (lf 16040960235) (lf 11006148640) (lf 16040960235) (lf 16040960235)) (lf 11544059948))) (node (node (node (lf 2617434119) (lf 138548129792016) (lf 2617434119) (lf 2617434119)) (node (lf 1044928033423917192) (lf 954857686519414828) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 119311307530389) (lf 90169080578056) (lf 119311307530389) (lf 119311307530389)) (node (lf 7852466233) (lf 17181229094) (lf 7852466233) (lf 7852466233))) (node (node (lf 25840603766799) (lf 83570400493592) (lf 25840603766799) (lf 25840603766799)) (node (lf 9002857884217955877012) (lf 882790748243132424) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728667) (lf 130851279847436) (lf 1728667) (lf 1728667)) (node (lf 3490079) (lf 1153040264211398712) (lf 3490079) (lf 3490079))) (node (node (lf 10671562903) (lf 12080234548) (lf 10671562903) (lf 10671562903)) (node (lf 4362575925) (lf 828752501791981604) (lf 4362575925) (lf 4362575925)) (node (lf 7315693637) (lf 8781541973183208931348) (lf 7315693637) (lf 7315693637)) (node (lf 3490145) (lf 1153056760509939822) (lf 3490145) (lf 3490145))) (node (node (lf 35736342700049) (lf 864777995108745246) (lf 35736342700049) (lf 35736342700049)) (node (lf 56630687948871) (lf 140750777180230) (lf 56630687948871) (lf 56630687948871)) (node (lf 1067481769849749676) (lf 2097184) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 639043)))) (node (node (node (node (lf 77978150488493595035746308) (lf 774711505823563816) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 8264916056523206393896) (lf 125905692565637) (lf 125905692565637)) (node (lf 13758980235) (lf 140754334629998) (lf 13758980235) (lf 13758980235)) (node (lf 1657386792662171752) (lf 1044953867785797664) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 79791760533807327459983364) (lf 105563317338136) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130304812884133) (lf 95665028513838) (lf 130304812884133) (lf 130304812884133)) (node (lf 65426915254295) (lf 135249057988616) (lf 65426915254295) (lf 65426915254295)) (node (lf 9445872513900345000124) (lf 118760409858116) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 9346855575561) (lf 10603790366) (lf 9346855575561) (lf 9346855575561)) (node (lf 1107989973884518550) (lf 891797947766325260) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 794719) (lf 17181032462) (lf 794719) (lf 794719)) (node (lf 3391797) (lf 8707908145663846449220) (lf 3391797) (lf 3391797))) (node (node (lf 48929945329673) (lf 16912449608) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953575599) (lf 16845832248) (lf 12953575599) (lf 12953575599)) (node (lf 7449927719) (lf 1107967979624333334) (lf 7449927719) (lf 7449927719)) (lf 3506553))) (node (node (node (lf 1089541) (lf 105564055650368) (lf 1089541) (lf 1089541)) (node (lf 15503532199) (lf 92364211814440) (lf 15503532199) (lf 15503532199)) (node (lf 61028197556295) (lf 6124985639985762959368) (lf 61028197556295) (lf 61028197556295)) (node (lf 8389566517) (lf 107763145932836) (lf 8389566517) (lf 8389566517))) (node (node (lf 756688309946753158) (lf 756688306053644312) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1071952929991475342) (lf 1008905279020646452) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6510288981) (lf 7969885227341442498568) (lf 6510288981) (lf 6510288981)) (node (lf 3195139) (lf 130856380121176) (lf 3195139) (lf 3195139))) (node (node (lf 14161436819) (lf 11274993704) (lf 14161436819) (lf 14161436819)) (node (lf 12416524441) (lf 1130522263658627092) (lf 12416524441) (lf 12416524441)) (node (lf 15101321433) (lf 1153056754067488782) (lf 15101321433) (lf 15101321433)) (node (lf 3211591) (lf 9076843028238220197958) (lf 3211591) (lf 3211591))) (node (node (lf 119309428007061) (lf 15033172054) (lf 119309428007061) (lf 119309428007061)) (node (lf 1153027620231151800) (lf 16846340214) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7584161865) (lf 7969876227838769135638) (lf 7584161865) (lf 7584161865)) (lf 3539327))) (node (node (node (lf 11074183301) (lf 684626313432203280) (lf 11074183301) (lf 11074183301)) (node (lf 101716168335525) (lf 783720900679024684) (lf 101716168335525) (lf 101716168335525)) (node (lf 16309199059) (lf 1153003977105915912) (lf 16309199059) (lf 16309199059)) (node (lf 7986896983) (lf 1153030367264423972) (lf 7986896983) (lf 7986896983))) (node (node (lf 95117487743115) (lf 9297942723055982067736) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702322573477) (lf 138546787516494) (lf 134702322573477) (lf 134702322573477)) (node (lf 680011) (lf 9076842994153359736840) (lf 680011) (lf 680011)) (node (lf 3244301) (lf 7969876246530466807864) (lf 3244301) (lf 3244301))) (node (node (lf 954862087250813074) (lf 105564793733166) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1564851) (lf 107762541953056) (lf 1564851) (lf 1564851)) (node (lf 1892515) (lf 130851816718356) (lf 1892515) (lf 1892515)) (node (lf 3424599) (lf 1153052360986968152) (lf 3424599) (lf 3424599))) (node (node (lf 86441664369572064459407374) (lf 774706004842872862) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 97926681115941660810297348) (lf 1044942876092203076) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15772246187) (lf 11140382752) (lf 15772246187) (lf 15772246187)) (lf 12080930868))) (node (node (node (lf 11208302727) (lf 9297870661063897497616) (lf 11208302727) (lf 11208302727)) (node (lf 1400875) (lf 864786790799114286) (lf 1400875) (lf 1400875)) (node (lf 134705007239381) (lf 8560027915313891016712) (lf 134705007239381) (lf 134705007239381)) (node (lf 1693418338862694456) (lf 7969885243834116915238) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 81604190059559036492267526) (lf 9298077831044803428376) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 16577405107) (lf 1130522262853320712) (lf 16577405107) (lf 16577405107)) (node (lf 1810525) (lf 1153040261258608652) (lf 1810525) (lf 1810525)) (node (lf 3227941) (lf 9076843020541638803512) (lf 3227941) (lf 3227941))) (node (node (lf 711652314142883974) (lf 12080513076) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8389107765) (lf 11141341222) (lf 8389107765) (lf 8389107765)) (node (lf 6778560549) (lf 8781623037976501747732) (lf 6778560549) (lf 6778560549)) (lf 3195235)) (node (node (lf 10625612834976808763408) (lf 86868935376926) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 15436669122) (lf 1130534362850115672) (lf 15436669122) (lf 15436669122)) (node (lf 1957999) (lf 1044936275599491104) (lf 1957999) (lf 1957999)) (lf 1335382)))) (node (node (node (node (lf 1335429) (lf 107213658587176) (lf 1335429) (lf 1335429)) (node (lf 8412490009117514285188) (lf 783718698971414568) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12249124504285601153092) (lf 140753998405750) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7986913395) (lf 140751984590880) (lf 7986913395) (lf 7986913395))) (node (node (lf 79791760605869320014209028) (lf 116558433779736) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1062952877763674276) (lf 1135002771931398190) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 103367511405016791359471638) (lf 7969822176946659196936) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 210014640652350) (lf 134153572876356) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1224996691971784716) (lf 10603905054) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 4362543157) (lf 10403037198) (lf 4362543157) (lf 4362543157)) (node (lf 6376054815) (lf 7969876223440722624526) (lf 6376054815) (lf 6376054815)) (node (lf 3408193) (lf 1153051260133146692) (lf 3408193) (lf 3408193))) (node (node (lf 48932092911641) (lf 123158993305676) (lf 48932092911641) (lf 48932092911641)) (node (lf 12819226783) (lf 16845946950) (lf 12819226783) (lf 12819226783)) (node (lf 16040927463) (lf 8560027923010472411158) (lf 16040927463) (lf 16040927463)) (lf 3375485))) (node (node (node (lf 4630585349) (lf 13086867528) (lf 4630585349) (lf 4630585349)) (node (lf 1384489) (lf 1134999473396187176) (lf 1384489) (lf 1384489)) (node (lf 61028197523471) (lf 8559955857719852957704) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104664576213) (lf 129753378816036) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11476770955) (lf 774702703623634968) (lf 11476770955) (lf 11476770955)) (node (lf 1482931) (lf 9298113881832055013440) (lf 1482931) (lf 1482931)) (node (lf 53332287234073) (lf 9002902895471056437256) (lf 53332287234073) (lf 53332287234073)) (node (lf 3350935) (lf 129757942218856) (lf 3350935) (lf 3350935))) (node (node (lf 10182981059645284720658) (lf 95669054717996) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 106115288604825) (lf 140747891441684) (lf 106115288604825) (lf 106115288604825)) (node (lf 17248821469) (lf 8559964871516177481748) (lf 17248821469) (lf 17248821469)) (node (lf 3457357) (lf 1153051260267364422) (lf 3457357) (lf 3457357))) (node (node (lf 972878684850667668) (lf 138553498501216) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 565315) (lf 1130512370469748792) (lf 565315) (lf 565315)) (node (lf 108807456308923179341512744) (lf 1153030366324899862) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 13087473688))) (node (node (node (lf 1105927) (lf 98965710602256) (lf 1105927) (lf 1105927)) (node (lf 128105521160359) (lf 810742498443296812) (lf 128105521160359) (lf 128105521160359)) (node (lf 1744981) (lf 882780298318970888) (lf 1744981) (lf 1744981)) (node (lf 7986913385) (lf 1153056755543883812) (lf 7986913385) (lf 7986913385))) (node (node (lf 112711552868493) (lf 7527136356769936703512) (lf 112711552868493) (lf 112711552868493)) (node (lf 101716973625493) (lf 1130481580922486792) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810635) (lf 1153052355618258952) (lf 1810635) (lf 1810635)) (node (lf 3457297) (lf 8560181064089500958776) (lf 3457297) (lf 3457297))) (node (node (lf 1237015) (lf 116559910174766) (lf 1237015) (lf 1237015)) (node (lf 1466539) (lf 118757658394656) (lf 1466539) (lf 1466539)) (node (lf 1990851) (lf 7969822183543728963604) (lf 1990851) (lf 1990851)) (node (lf 3391835) (lf 8781713156148537688168) (lf 3391835) (lf 3391835))) (node (node (lf 999903581552459918) (lf 783713201815928862) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 125908377182341) (lf 1130537660042870852) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129722466349) (lf 13153894432) (lf 62129722466349) (lf 62129722466349)) (lf 13087801408))) (node (node (node (lf 13355835527) (lf 783705505234534416) (lf 13355835527) (lf 13355835527)) (node (lf 11745468587) (lf 864786791738638382) (lf 11745468587) (lf 11745468587)) (node (lf 134704738771093) (lf 7231871349203642138632) (lf 134704738771093) (lf 134704738771093)) (node (lf 2056435) (lf 1153040263003439142) (lf 2056435) (lf 2056435))) (node (node (lf 87420906365063) (lf 1134990677303214104) (lf 87420906365063) (lf 87420906365063)) (node (lf 16577405095) (lf 1130534357481406472) (lf 16577405095) (lf 16577405095)) (node (lf 6241820749) (lf 9529720846) (lf 6241820749) (lf 6241820749)) (node (lf 3211559) (lf 8560181070686570725444) (lf 3211559) (lf 3211559))) (node (node (lf 31337759301653) (lf 12885540928) (lf 31337759301653) (lf 31337759301653)) (node (lf 16980123837) (lf 891803996086911014) (lf 16980123837) (lf 16980123837)) (node (lf 15638241445) (lf 1153049057888632852) (lf 15638241445) (lf 15638241445)) (lf 3309929)) (node (node (lf 1368227) (lf 1008893184392675358) (lf 1368227) (lf 1368227)) (node (lf 48933166964805) (lf 1130534363923857512) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856700463) (lf 140749836845088) (lf 62129856700463) (lf 62129856700463)) (lf 15033172035)))) (node (node (node (node (lf 1335431) (lf 918828892922937388) (lf 1335431) (lf 1335431)) (node (lf 10847144907794660253730) (lf 7822230227550390878248) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 13758980237) (lf 78074452492296) (lf 13758980237) (lf 13758980237)) (node (lf 16443662515) (lf 140753326932000) (lf 16443662515) (lf 16443662515))) (node (node (lf 84122371432581) (lf 138548666662936) (lf 84122371432581) (lf 84122371432581)) (node (lf 1062952877763625100) (lf 864790090273521716) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53332287348821) (lf 7305793433487435923464) (lf 53332287348821) (lf 53332287348821)) (node (lf 141304224555201) (lf 127556637229126) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 9731940489) (lf 94569274638376) (lf 9731940489) (lf 9731940489)) (node (lf 4362543145) (lf 698140415546802196) (lf 4362543145) (lf 4362543145)) (node (lf 15101321375) (lf 1153030365788028942) (lf 15101321375) (lf 15101321375)) (node (lf 3522881) (lf 8560262136579375169606) (lf 3522881) (lf 3522881))) (node (node (lf 84122774184073) (lf 704590) (lf 84122774184073) (lf 84122774184073)) (node (lf 11806208975238779568160) (lf 16846225512) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16577847527) (lf 8560036930209727168534) (lf 16577847527) (lf 16577847527)) (lf 3473789))) (node (node (node (lf 4630814725) (lf 13087146062) (lf 4630814725) (lf 4630814725)) (node (lf 31338833174537) (lf 9298113868637915480104) (lf 31338833174537) (lf 31338833174537)) (node (lf 12322920488879339913230) (lf 1153002877594271752) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104664330421) (lf 17181212708) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 13624500363) (lf 774702706307989528) (lf 13624500363) (lf 13624500363)) (node (lf 1990835) (lf 1008922871206674504) (lf 1990835) (lf 1990835)) (node (lf 123159866671256) (lf 8707836055084459556872) (lf 123159866671256) (lf 123159866671256)) (node (lf 3514795) (lf 134156257230956) (lf 3514795) (lf 3514795))) (node (node (lf 117108257235091) (lf 112161729380396) (lf 117108257235091) (lf 117108257235091)) (node (lf 516147) (lf 10403102742) (lf 516147) (lf 516147)) (node (lf 1892581) (lf 9932374036) (lf 1892581) (lf 1892581)) (node (lf 3457359) (lf 8707908156658962727000) (lf 3457359) (lf 3457359))) (node (node (lf 253979) (lf 756691606333358110) (lf 253979) (lf 253979)) (node (lf 1614019) (lf 1130534360702631992) (lf 1614019) (lf 1614019)) (node (lf 128108541542568) (lf 1153040261929697302) (lf 128108541542568) (lf 128108541542568)) (lf 10603749406))) (node (node (node (lf 4764803079) (lf 116557896908816) (lf 4764803079) (lf 4764803079)) (node (lf 128104447385737) (lf 864785693971841068) (lf 128104447385737) (lf 128104447385737)) (node (lf 102762974726248130400632852) (lf 1062924286098145288) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986815033) (lf 118758396592166) (lf 7986815033) (lf 7986815033))) (node (node (lf 918828891447050372) (lf 864774698855563288) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 6936804533563976614036) (lf 1130494775062216712) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1827019) (lf 1062926485121400844) (lf 1827019) (lf 1827019)) (node (lf 3424537) (lf 8707836081472738623544) (lf 3424537) (lf 3424537))) (node (node (lf 84023517438318590189256710) (lf 138550143057966) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 2056363) (lf 17181138976) (lf 2056363) (lf 2056363)) (node (lf 7315726437) (lf 7969876226739257507860) (lf 7315726437) (lf 7315726437)) (node (lf 3375457) (lf 9076897090125446414440) (lf 3375457) (lf 3375457))) (node (node (lf 53328528793625) (lf 7084360459103108497438) (lf 53328528793625) (lf 53328528793625)) (node (lf 1026937276495052932) (lf 972886381565771846) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 139104127590573) (lf 15838576672) (lf 139104127590573) (lf 139104127590573)) (lf 1597512))) (node (node (node (lf 7305658333200028598407) (lf 864770298527350800) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15772016811) (lf 1135002771931070510) (lf 15772016811) (lf 15772016811)) (node (lf 9003002018649834406084) (lf 101164197019656) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1711436585663037500) (lf 108863999754296) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 96217938911367) (lf 83570400608280) (lf 96217938911367) (lf 96217938911367)) (node (lf 16577454247) (lf 140754333794312) (lf 16577454247) (lf 16577454247)) (node (lf 15101305037) (lf 7969741115451901263886) (lf 15101305037) (lf 15101305037)) (node (lf 3326247) (lf 9076689904751377694788) (lf 3326247) (lf 3326247))) (node (node (lf 48930482233367) (lf 12885819456) (lf 48930482233367) (lf 48930482233367)) (node (lf 1564735) (lf 1071947981182058534) (lf 1564735) (lf 1564735)) (node (lf 16443547845) (lf 1153056754470141972) (lf 16443547845) (lf 16443547845)) (lf 3457393)) (node (node (lf 29140078370853) (lf 1008893185466564638) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933166964745) (lf 140753058881640) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040935654) (lf 1071964470836232224) (lf 16040935654) (lf 16040935654)) (lf 1597552))))) (node (node (node (node (node (lf 90117) (lf 864780749256523806) (lf 90117) (lf 90117)) (node (lf 99517145063557) (lf 774711499716657192) (lf 99517145063557) (lf 99517145063557)) (node (lf 57730333745161) (lf 1108016360619688046) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407344877742) (lf 1098987168514752544) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 40134926016521) (lf 94568200896536) (lf 40134926016521) (lf 40134926016521)) (node (lf 11068532865973856010252) (lf 95665028448302) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 9003002018649834291348) (lf 129751499767816) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 141304224653533) (lf 134152767569976) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 783713206245908614) (lf 95668115193886) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1107989974287270038) (lf 738675560435449868) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1826911) (lf 127552879132686) (lf 1826911) (lf 1826911)) (node (lf 3359023) (lf 9002983993249698086980) (lf 3359023) (lf 3359023))) (node (node (lf 31338296188949) (lf 704584) (lf 31338296188949) (lf 31338296188949)) (node (lf 516143) (lf 140748629696550) (lf 516143) (lf 516143)) (node (lf 7047274567) (lf 1044917583901622294) (lf 7047274567) (lf 7047274567)) (lf 3408249))) (node (node (node (lf 1335443) (lf 107214463893556) (lf 1335443) (lf 1335443)) (node (lf 96218610196615) (lf 864783492666884136) (lf 96218610196615) (lf 96218610196615)) (node (lf 15906480269) (lf 5534689829625983565832) (lf 15906480269) (lf 15906480269)) (node (lf 7852679221) (lf 7969741127546529169444) (lf 7852679221) (lf 7852679221))) (node (node (lf 684626317392527492) (lf 6641584554839210524696) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 131403384938639) (lf 918833287546896436) (lf 131403384938639) (lf 131403384938639)) (node (lf 5973401673) (lf 9002893888271801679880) (lf 5973401673) (lf 5973401673)) (node (lf 17248813248) (lf 17181491270) (lf 17248813248) (lf 17248813248))) (node (node (lf 14161191059) (lf 112161460944936) (lf 14161191059) (lf 14161191059)) (node (lf 12416622745) (lf 16845537300) (lf 12416622745) (lf 12416622745)) (node (lf 1585320401457348640) (lf 8781713106670514438158) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3293509) (lf 1153040265150922822) (lf 3293509) (lf 3293509))) (node (node (lf 119309428007063) (lf 123159530176596) (lf 119309428007063) (lf 119309428007063)) (node (lf 141300197728441) (lf 16375832692) (lf 141300197728441) (lf 141300197728441)) (node (lf 15503777959) (lf 8560117995003019984918) (lf 15503777959) (lf 15503777959)) (lf 3441023))) (node (node (node (lf 10000375941) (lf 6346364587667236257808) (lf 10000375941) (lf 10000375941)) (node (lf 57727112224777) (lf 783720898397323308) (lf 57727112224777) (lf 57727112224777)) (node (lf 1835152) (lf 8559964864919107715080) (lf 1835152) (lf 1835152)) (node (lf 1103514964915290292) (lf 7969885242734605287460) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 81000834017446539126980612) (lf 7822203197156533583896) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 93091568025198314593337364) (lf 123151745466446) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 761939) (lf 8707908112678497615880) (lf 761939) (lf 761939)) (node (lf 3293449) (lf 17181868148) (lf 3293449) (lf 3293449))) (node (node (lf 117110136283269) (lf 11543642156) (lf 117110136283269) (lf 117110136283269)) (node (lf 1548459) (lf 137999849668640) (lf 1548459) (lf 1548459)) (node (lf 1925351) (lf 8781388850795878055956) (lf 1925351) (lf 1925351)) (node (lf 3424597) (lf 8781713147352444665944) (lf 3424597) (lf 3424597))) (node (node (lf 18144022421519) (lf 774706002561171486) (lf 18144022421519) (lf 18144022421519)) (node (lf 46734412161093) (lf 1130512371275055172) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906726091) (lf 828752495148040224) (lf 15906726091) (lf 15906726091)) (lf 13087637548))) (node (node (node (lf 4765048839) (lf 6346391609265000529936) (lf 4765048839) (lf 4765048839)) (node (lf 8560118005452542083208) (lf 1008900880974135340) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 134704470319301) (lf 6789140484234552836104) (lf 134704470319301) (lf 134704470319301)) (node (lf 7047159865) (lf 7305739406784581795878) (lf 7047159865) (lf 7047159865))) (node (node (lf 43432789811215) (lf 918817892102406168) (lf 43432789811215) (lf 43432789811215)) (node (lf 9002857885867424645268) (lf 1130511267736879112) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056395) (lf 134149814779916) (lf 2056395) (lf 2056395)) (node (lf 3211553) (lf 8707908139066776682552) (lf 3211553) (lf 3211553))) (node (node (lf 10268893319) (lf 116560312827956) (lf 10268893319) (lf 10268893319)) (node (lf 4362575917) (lf 882795697320525860) (lf 4362575917) (lf 4362575917)) (node (lf 7315693605) (lf 1153030366190682132) (lf 7315693605) (lf 7315693605)) (node (lf 3514795) (lf 1153056760912593012) (lf 3514795) (lf 3514795))) (node (node (lf 53328528744465) (lf 864777995645616158) (lf 53328528744465) (lf 53328528744465)) (node (lf 98531217785703672605851654) (lf 140754334302278) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1135037413930401964) (lf 882806686598234144) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 1597518)))) (node (node (node (node (lf 1106053) (lf 878297596123529256) (lf 1106053) (lf 1106053)) (node (lf 125906229436549) (lf 774711502401011752) (lf 125906229436549) (lf 125906229436549)) (node (lf 1053954476615417994) (lf 1130538762775740532) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 202317723713644) (lf 1062968266563715104) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 79791760605864921497911300) (lf 10201137176) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130303739076749) (lf 1135002771931185198) (lf 130303739076749) (lf 130303739076749)) (node (lf 65426780905495) (lf 17180983304) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445872513899808129212) (lf 127556503011396) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 18143082831885) (lf 112160789856286) (lf 18143082831885) (lf 18143082831885)) (node (lf 1515577) (lf 1130531059214909452) (lf 1515577) (lf 1515577)) (node (lf 6510338079) (lf 7231952417295469838350) (lf 6510338079) (lf 6510338079)) (node (lf 3424565) (lf 8781695121958818873412) (lf 3424565) (lf 3424565))) (node (node (lf 48932092846101) (lf 13690847308) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953575583) (lf 13154607172) (lf 12953575583) (lf 12953575583)) (node (lf 7986798663) (lf 140747554947094) (lf 7986798663) (lf 7986798663)) (lf 3539321))) (node (node (node (lf 872488965) (lf 105564055928896) (lf 872488965) (lf 872488965)) (node (lf 11745419399) (lf 954855485617012776) (lf 11745419399) (lf 11745419399)) (node (lf 43435743043599) (lf 81372987424776) (lf 43435743043599) (lf 43435743043599)) (node (lf 7852564533) (lf 108862657576996) (lf 7852564533) (lf 7852564533))) (node (node (lf 756688309946753156) (lf 8264898033328603856920) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1071961176664260750) (lf 9298167918430513791028) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5973385289) (lf 8560181037701221892104) (lf 5973385289) (lf 5973385289)) (node (lf 3219847) (lf 134154915053656) (lf 3219847) (lf 3219847))) (node (node (lf 7748434236364146507923) (lf 123156577386536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288703145) (lf 1044920335634071572) (lf 106115288703145) (lf 106115288703145)) (node (lf 141302345490649) (lf 675621310113693716) (lf 141302345490649) (lf 141302345490649)) (node (lf 3293511) (lf 1153049061244076102) (lf 3293511) (lf 3293511))) (node (node (lf 119309428007049) (lf 917590) (lf 119309428007049) (lf 119309428007049)) (node (lf 140750441922748) (lf 2097307) (lf 140750441922748) (lf 140750441922748)) (node (lf 7584161833) (lf 9076680872263355498518) (lf 7584161833) (lf 7584161833)) (lf 10939924496))) (node (node (node (lf 13221666949) (lf 86871082516496) (lf 13221666949) (lf 13221666949)) (node (lf 92919941079177) (lf 7527082324569524437036) (lf 92919941079177) (lf 92919941079177)) (node (lf 14295916691) (lf 747672307484590088) (lf 14295916691) (lf 14295916691)) (node (lf 974935) (lf 8560262117887677497380) (lf 974935) (lf 974935))) (node (node (lf 112709673787531) (lf 7084360455804573614104) (lf 112709673787531) (lf 112709673787531)) (node (lf 134702322573461) (lf 1135023662652112980) (lf 134702322573461) (lf 134702322573461)) (node (lf 12765570287955020955674) (lf 1153049057083326472) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3260685) (lf 8560172056890246201400) (lf 3260685) (lf 3260685))) (node (node (lf 7822230218758660702340) (lf 11677532206) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564843) (lf 138001863180320) (lf 1564843) (lf 1564843)) (node (lf 1990891) (lf 17181081620) (lf 1990891) (lf 1990891)) (node (lf 3473751) (lf 9076897081329353392216) (lf 3473751) (lf 3473751))) (node (node (lf 855771350710796430) (lf 9297933719155262193694) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 97926681115943859833552900) (lf 1130531062973005892) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1941613) (lf 972868784883023904) (lf 1941613) (lf 1941613)) (lf 13087703092))) (node (node (node (lf 13355786375) (lf 6346436645261274316816) (lf 13355786375) (lf 13355786375)) (node (lf 3154485291) (lf 7527136368864564609070) (lf 3154485291) (lf 3154485291)) (node (lf 121510599237781) (lf 1153011673687425032) (lf 121510599237781) (lf 121510599237781)) (node (lf 1693418338057388088) (lf 9002902911963730853926) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 81605370723237347941498886) (lf 954846689524039704) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12819308695) (lf 1044920334828765192) (lf 12819308695) (lf 12819308695)) (node (lf 6510321749) (lf 1153049057351761932) (lf 6510321749) (lf 6510321749)) (node (lf 3309861) (lf 1153051259327840312) (lf 3309861) (lf 3309861))) (node (node (lf 1253401) (lf 138550545711156) (lf 1253401) (lf 1253401)) (node (lf 8389107757) (lf 16845684774) (lf 8389107757) (lf 8389107757)) (node (lf 15906709733) (lf 9002983966861419020308) (lf 15906709733) (lf 15906709733)) (lf 3309923)) (node (node (lf 303139) (lf 918821192918990878) (lf 303139) (lf 303139)) (node (lf 13356253318) (lf 1130537661385048152) (lf 13356253318) (lf 13356253318)) (node (lf 62129856929871) (lf 1071957873766367264) (lf 62129856929871) (lf 62129856929871)) (lf 704579)))) (node (node (node (node (lf 1597573) (lf 1134999476013858856) (lf 1597573) (lf 1597573)) (node (lf 8412526037914533249156) (lf 783718699374067752) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12249052438445024641036) (lf 140754334695542) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 13651122103080490516530) (lf 1071984262045827104) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 84122371432583) (lf 10201251864) (lf 84122371432583) (lf 84122371432583)) (node (lf 1062944631225090188) (lf 7527136372163099492404) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 103367511432038939215052822) (lf 8560117987306438590472) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 210014640521278) (lf 135253084520516) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1224996691971768328) (lf 123155906297886) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 31339638497305) (lf 16845488142) (lf 31339638497305) (lf 31339638497305)) (node (lf 778319) (lf 8781532962685419290638) (lf 778319) (lf 778319)) (node (lf 3440961) (lf 1153052359644790852) (lf 3440961) (lf 3440961))) (node (node (lf 48932092846089) (lf 13691125836) (lf 48932092846089) (lf 48932092846089)) (node (lf 1581121) (lf 14496784472) (lf 1581121) (lf 1581121)) (node (lf 16577798375) (lf 9076536757075279380502) (lf 16577798375) (lf 16577798375)) (lf 3391869))) (node (node (node (lf 2483134469) (lf 13087146056) (lf 2483134469) (lf 2483134469)) (node (lf 31338833174565) (lf 9298077839840896450600) (lf 31338833174565) (lf 31338833174565)) (node (lf 12322920488879339946054) (lf 8707529810309797806088) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 139104664576181) (lf 130852890460196) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13624254603) (lf 7527046284777389129752) (lf 13624254603) (lf 13624254603)) (node (lf 12148170899) (lf 1008911876090413120) (lf 12148170899) (lf 12148170899)) (node (lf 6510288921) (lf 9076689871766028861448) (lf 6510288921) (lf 6510288921)) (node (lf 3416479) (lf 130857453863016) (lf 3416479) (lf 3416479))) (node (node (lf 83418980840614172431630340) (lf 98967589650476) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 864792845361676440) (lf 140754333892628) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 17248821465) (lf 8707538824106122330132) (lf 17248821465) (lf 17248821465)) (node (lf 3490125) (lf 1153052359779008582) (lf 3490125) (lf 3490125))) (node (node (lf 972878684850667656) (lf 16912449648) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 581699) (lf 1130522266074546232) (lf 581699) (lf 581699)) (node (lf 15638249700) (lf 8560262110191096102934) (lf 15638249700) (lf 15638249700)) (lf 810737553325326360))) (node (node (node (lf 1006706695) (lf 105562780467216) (lf 1006706695) (lf 1006706695)) (node (lf 128104447402121) (lf 9297969755648862617644) (lf 128104447402121) (lf 128104447402121)) (node (lf 64327403610181) (lf 891787497707929608) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986913369) (lf 101166210285606) (lf 7986913369) (lf 7986913369))) (node (node (lf 774698310208405636) (lf 864774696573861912) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702591025317) (lf 698139315229851656) (lf 134702591025317) (lf 134702591025317)) (node (lf 2056413) (lf 1153055654153191432) (lf 2056413) (lf 2056413)) (node (lf 3277077) (lf 9002902921859335503928) (lf 3277077) (lf 3277077))) (node (node (lf 47830836387863) (lf 11677646894) (lf 47830836387863) (lf 47830836387863)) (node (lf 1466523) (lf 127553751547936) (lf 1466523) (lf 1466523)) (node (lf 1990819) (lf 8560117993903508357140) (lf 1990819) (lf 1990819)) (node (lf 3473755) (lf 1153051262549065832) (lf 3473755) (lf 3473755))) (node (node (lf 8191210140077751713934) (lf 8264925058224903012382) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1026937276964839618) (lf 1130538759554515012) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 68726792233005) (lf 13288128544) (lf 68726792233005) (lf 68726792233005)) (lf 589859))) (node (node (node (lf 11208417415) (lf 783705507516235792) (lf 11208417415) (lf 11208417415)) (node (lf 11611234443) (lf 864786793483468846) (lf 11611234443) (lf 11611234443)) (node (lf 134705007206597) (lf 7969741112153366380552) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056427) (lf 9076843010646034153510) (lf 2056427) (lf 2056427))) (node (node (lf 96216999387271) (lf 954846689658306584) (lf 96216999387271) (lf 96216999387271)) (node (lf 16577405079) (lf 1130537656016338952) (lf 16577405079) (lf 16577405079)) (node (lf 8389369941) (lf 1071934784021987342) (lf 8389369941) (lf 8389369941)) (node (lf 3227943) (lf 8707755023276515573828) (lf 3227943) (lf 3227943))) (node (node (lf 48929945346069) (lf 116561118134336) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685058221) (lf 972868789379727398) (lf 12685058221) (lf 12685058221)) (node (lf 16443613413) (lf 1153051256911921172) (lf 16443613413) (lf 16443613413)) (lf 3285391)) (node (node (lf 1400995) (lf 86868935426078) (lf 1400995) (lf 1400995)) (node (lf 57729259987013) (lf 1099005862830047336) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449960527) (lf 891820483057057824) (lf 7449960527) (lf 7449960527)) (lf 15033983072)))) (node (node (node (node (lf 1597575) (lf 918841537910636588) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 8264952085320225423400) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130305886871693) (lf 6789041405042750504968) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577880275) (lf 140753461166112) (lf 16577880275) (lf 16577880275))) (node (node (lf 92918464454789) (lf 6420178589958019465240) (lf 92918464454789) (lf 92918464454789)) (node (lf 1433647) (lf 9298023803242437673012) (lf 1433647) (lf 1433647)) (node (lf 5973401685) (lf 7969876220142187741192) (lf 5973401685) (lf 5973401685)) (node (lf 17249042656) (lf 129755660517446) (lf 17249042656) (lf 17249042656))) (node (node (lf 79724123619464) (lf 95668786282536) (lf 79724123619464) (lf 79724123619464)) (node (lf 4362543129) (lf 1130485979774369812) (lf 4362543129) (lf 4362543129)) (node (lf 1843297) (lf 8560262105793049591822) (lf 1843297) (lf 1843297)) (node (lf 3178821) (lf 8707836089169320017990) (lf 3178821) (lf 3178821))) (node (node (lf 101715094462613) (lf 15033172046) (lf 101715094462613) (lf 101715094462613)) (node (lf 1441187619047702560) (lf 15838961772) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 16040911047) (lf 118757322850326) (lf 16040911047) (lf 16040911047)) (lf 3506557))) (node (node (node (lf 9463472261) (lf 138549404860528) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999399) (lf 92366493630504) (lf 57728185999399) (lf 57728185999399)) (node (lf 15101173905) (lf 675614713043927048) (lf 15101173905) (lf 15101173905)) (node (lf 134705544077493) (lf 8560118002699601379364) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7453250302387237781643) (lf 7084333434206809341976) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1482805) (lf 1135023662652096584) (lf 1482805) (lf 1482805)) (node (lf 14564360344) (lf 8781623031379431981064) (lf 14564360344) (lf 14564360344)) (node (lf 3547567) (lf 135255768875116) (lf 3547567) (lf 3547567))) (node (node (lf 117110136283283) (lf 11543363628) (lf 117110136283283) (lf 117110136283283)) (node (lf 516123) (lf 16845553686) (lf 516123) (lf 516123)) (node (lf 1925349) (lf 828743699054985236) (lf 1925349) (lf 1925349)) (node (lf 3490127) (lf 8781695132953935151192) (lf 3490127) (lf 3490127))) (node (node (lf 1302683) (lf 9297915704756752678942) (lf 1302683) (lf 1302683)) (node (lf 1630403) (lf 1130537659237564472) (lf 1630403) (lf 1630403)) (node (lf 15638249640) (lf 9076843001849941131286) (lf 15638249640) (lf 15638249640)) (lf 13087522846))) (node (node (node (lf 1543626759) (lf 9664380944) (lf 1543626759) (lf 1543626759)) (node (lf 128105521160329) (lf 94565516771372) (lf 128105521160329) (lf 128105521160329)) (node (lf 102762974708232082422267924) (lf 1071931485487104008) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986683961) (lf 127554489745446) (lf 7986683961) (lf 7986683961))) (node (node (lf 918828891648401540) (lf 9298023787849274884120) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 9002857885867424759972) (lf 10402988040) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056415) (lf 101164465455116) (lf 2056415) (lf 2056415)) (node (lf 3359007) (lf 8781623057767711047736) (lf 3359007) (lf 3359007))) (node (node (lf 10256777027746147745798) (lf 105565196386356) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 2056347) (lf 17181925408) (lf 2056347) (lf 2056347)) (node (lf 7852597349) (lf 8560172037099036901396) (lf 7852597349) (lf 7852597349)) (node (lf 3408225) (lf 1153055660595642472) (lf 3408225) (lf 3408225))) (node (node (lf 35736342749201) (lf 8264952079822667284510) (lf 35736342749201) (lf 35736342749201)) (node (lf 8412670172895966150788) (lf 1130522267014070342) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139104127393965) (lf 15972810784) (lf 139104127393965) (lf 139104127393965)) (lf 13691543628))) (node (node (node (lf 1122313) (lf 79172354031632) (lf 1122313) (lf 1122313)) (node (lf 8633859947400709554314) (lf 918829986730311726) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8117540287063797563540) (lf 107761266884616) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1711436585662906428) (lf 118759604551736) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 6420178585566483398790) (lf 1008889886931681304) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16577454231) (lf 698136016963354636) (lf 16577454231) (lf 16577454231)) (node (lf 16980386013) (lf 1153012773601722382) (lf 16980386013) (lf 16980386013)) (node (lf 3457321) (lf 1153030369411907652) (lf 3457321) (lf 3457321))) (node (node (lf 31337759301641) (lf 138551351017536) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362592303) (lf 1130534359494672422) (lf 4362592303) (lf 4362592303)) (node (lf 16443547813) (lf 10066591766) (lf 16443547813) (lf 16443547813)) (lf 3482023)) (node (node (lf 88255274378863047984037892) (lf 9298167906335885885470) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259986953) (lf 140754334580840) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407344877742) (lf 140750642249760) (lf 131407344877742) (lf 131407344877742)) (lf 16912769148))))) (node (node (node (node (node (lf 155653) (lf 89620801503262) (lf 155653) (lf 155653)) (node (lf 99517413499013) (lf 7527046293573482151976) (lf 99517413499013) (lf 99517413499013)) (node (lf 12101532535098123517960) (lf 1130538762373087342) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 62129856946281) (lf 1107994367903711264) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 40134926082057) (lf 95667712540696) (lf 40134926082057) (lf 40134926082057)) (node (lf 130303739125925) (lf 1135002771931119662) (lf 130303739125925) (lf 130303739125925)) (node (lf 65426915254343) (lf 130851011411976) (lf 65426915254343) (lf 65426915254343)) (node (lf 141304224653501) (lf 17181376568) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 783713206178758790) (lf 98966650126366) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1107986675349635222) (lf 10403020812) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 6510338135) (lf 130851414065166) (lf 6510338135) (lf 6510338135)) (node (lf 3457327) (lf 9076770969544670511172) (lf 3457327) (lf 3457327))) (node (node (lf 48930482233365) (lf 15033172040) (lf 48930482233365) (lf 48930482233365)) (node (lf 516127) (lf 140754334040102) (lf 516127) (lf 516127)) (node (lf 7047274535) (lf 1062931982679539734) (lf 7047274535) (lf 7047274535)) (lf 3424633))) (node (node (node (lf 1597587) (lf 954870335466537012) (lf 1597587) (lf 1597587)) (node (lf 127005338443943) (lf 864783493203755048) (lf 127005338443943) (lf 127005338443943)) (node (lf 130305886822541) (lf 666607513789169672) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727329415253) (lf 8560036937906308562980) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 756683911430455428) (lf 7084306412609045069848) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 855780147877691534) (lf 9298077846437966217268) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48934106505241) (lf 9076680864566774104072) (lf 48934106505241) (lf 48934106505241)) (node (lf 141304157438144) (lf 127557845188696) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 12013723795) (lf 11274928168) (lf 12013723795) (lf 12013723795)) (node (lf 12953526441) (lf 882790749048438804) (lf 12953526441) (lf 12953526441)) (node (lf 1585320401457315872) (lf 1153052356020912142) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3342661) (lf 8707908146763358076998) (lf 3342661) (lf 3342661))) (node (node (lf 101715094446217) (lf 14227996756) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115624304824) (lf 16846323828) (lf 106115624304824) (lf 106115624304824)) (node (lf 1908841) (lf 8781478923887937257494) (lf 1908841) (lf 1908841)) (lf 3473791))) (node (node (node (lf 11074117765) (lf 6420151563962208682000) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999369) (lf 783720898934194220) (lf 57728185999369) (lf 57728185999369)) (node (lf 1728595) (lf 8707538817509052563464) (lf 1728595) (lf 1728595)) (node (lf 1135041811574325428) (lf 8560181053094384680996) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 9887797121270329483274) (lf 783709903817916440) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 101716973740197) (lf 7516897358) (lf 101716973740197) (lf 101716973740197)) (node (lf 761931) (lf 8781695088973470040072) (lf 761931) (lf 761931)) (node (lf 3326217) (lf 17181884534) (lf 3326217) (lf 3326217))) (node (node (lf 810731505810817156) (lf 138550008840236) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1548443) (lf 1269792) (lf 1548443) (lf 1548443)) (node (lf 1990887) (lf 8781397857995132813332) (lf 1990887) (lf 1990887)) (node (lf 3359063) (lf 9003074076237361938520) (lf 3359063) (lf 3359063))) (node (node (lf 86441664369572614550798358) (lf 7822194193255813709854) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 97926090784102505085681668) (lf 972885282054144068) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906726059) (lf 1071946878649925664) (lf 15906726059) (lf 15906726059)) (lf 11678277678))) (node (node (node (lf 9597689991) (lf 6641539514444890226704) (lf 9597689991) (lf 9597689991)) (node (lf 1044936279962468488) (lf 8264952088618760306734) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 117112149942421) (lf 7305649318299359805448) (lf 117112149942421) (lf 117112149942421)) (node (lf 1693418338862825560) (lf 8560118003799113007142) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 43433863553039) (lf 918817892639277080) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416606375) (lf 891797947497889800) (lf 12416606375) (lf 12416606375)) (node (lf 1663131) (lf 17181016076) (lf 1663131) (lf 1663131)) (node (lf 3178789) (lf 8781695115361749106744) (lf 3178789) (lf 3178789))) (node (node (lf 10671546515) (lf 12080300084) (lf 10671546515) (lf 10671546515)) (node (lf 8389140541) (lf 891802896575283236) (lf 8389140541) (lf 8389140541)) (node (lf 7852564549) (lf 8560262109091584475156) (lf 7852564549) (lf 7852564549)) (lf 3539297)) (node (node (lf 53330676293657) (lf 864777997390446622) (lf 53330676293657) (lf 53330676293657)) (node (lf 98531217821732469624815622) (lf 1044953871208480856) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9298226494919463764140) (lf 891813885987192864) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 14228414548)))) (node (node (node (node (lf 1138821) (lf 810740302842593320) (lf 1138821) (lf 1138821)) (node (lf 6641602578041397330052) (lf 9297933724652820332584) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1679437) (lf 140753864188020) (lf 1679437) (lf 1679437)) (node (lf 202317723713640) (lf 1071975465952673824) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 79791760605869319544422404) (lf 112160387203096) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130304812884109) (lf 1008901981559586862) (lf 130304812884109) (lf 130304812884109)) (node (lf 103367511432038939215151174) (lf 7231952413996934955016) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9335178535360133824700) (lf 129755526299716) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 18143082831881) (lf 10603839518) (lf 18143082831881) (lf 18143082831881)) (node (lf 35737953542185) (lf 140747891376140) (lf 35737953542185) (lf 35737953542185)) (node (lf 6376054863) (lf 8781478919489890746382) (lf 6376054863) (lf 6376054863)) (node (lf 3350935) (lf 1153049061109858372) (lf 3350935) (lf 3350935))) (node (node (lf 31338296188937) (lf 116561923440716) (lf 31338296188937) (lf 31338296188937)) (node (lf 1564847) (lf 16845930564) (lf 1564847) (lf 1564847)) (node (lf 7986798631) (lf 7305649325995941199894) (lf 7986798631) (lf 7986798631)) (lf 3187075))) (node (node (node (lf 1409359877) (lf 1135012670153392192) (lf 1409359877) (lf 1409359877)) (node (lf 15503581351) (lf 92364748685352) (lf 15503581351) (lf 15503581351)) (node (lf 61029271330887) (lf 6789068426640514777096) (lf 61029271330887) (lf 61029271330887)) (node (lf 7852433461) (lf 118758262374436) (lf 7852433461) (lf 7852433461))) (node (node (lf 1006739467) (lf 6420241640352802766872) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176664227982) (lf 1135006070466281524) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5973385241) (lf 8707754990291166740488) (lf 5973385241) (lf 5973385241)) (node (lf 3260675) (lf 135254426697816) (lf 3260675) (lf 3260675))) (node (node (lf 1220629) (lf 11275206696) (lf 1220629) (lf 1220629)) (node (lf 106115288703129) (lf 1130531059751780372) (lf 106115288703129) (lf 106115288703129)) (node (lf 17248821471) (lf 6789077440436839301140) (lf 17248821471) (lf 17248821471)) (node (lf 3342663) (lf 8781713137456840015942) (lf 3342663) (lf 3342663))) (node (node (lf 828746454143238280) (lf 16912449622) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 140750441922744) (lf 2097403) (lf 140750441922744) (lf 140750441922744)) (node (lf 62129453998121) (lf 7969885235038023893014) (lf 62129453998121) (lf 62129453998121)) (lf 13087408144))) (node (node (node (lf 13221798021) (lf 92368640737296) (lf 13221798021) (lf 13221798021)) (node (lf 128104447402149) (lf 7822230229749414133804) (lf 128104447402149) (lf 128104447402149)) (node (lf 16309182611) (lf 9127067656) (lf 16309182611) (lf 16309182611)) (node (lf 7986896983) (lf 9076770951952484466724) (lf 7986896983) (lf 7986896983))) (node (node (lf 95117487743109) (lf 8264952076524132401176) (lf 95117487743109) (lf 95117487743109)) (node (lf 103916265447589) (lf 123152819290198) (lf 103916265447589) (lf 103916265447589)) (node (lf 1827037) (lf 9003074032256896827400) (lf 1827037) (lf 1827037)) (node (lf 3211535) (lf 1153029269094957112) (lf 3211535) (lf 3211535))) (node (node (lf 954862087049461892) (lf 112161863598126) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564827) (lf 108862053597216) (lf 1564827) (lf 1564827)) (node (lf 1925315) (lf 7231952420594004721684) (lf 1925315) (lf 1925315)) (node (lf 3490135) (lf 1153055659521900632) (lf 3490135) (lf 3490135))) (node (node (lf 999886538786652302) (lf 7084333437505344225310) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 125908377247941) (lf 1130533261996294212) (lf 125908377247941) (lf 125908377247941)) (node (lf 68727060930637) (lf 140748628738080) (lf 68727060930637) (lf 68727060930637)) (lf 12886237248))) (node (node (node (lf 10134610055) (lf 9297915697060171284496) (lf 10134610055) (lf 10134610055)) (node (lf 3020251147) (lf 864786791201767470) (lf 3020251147) (lf 3020251147)) (node (lf 134704738771141) (lf 91268592222216) (lf 134704738771141) (lf 134704738771141)) (node (lf 1693417238545760312) (lf 8560262118987189125158) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 87420906365067) (lf 83568655712280) (lf 87420906365067) (lf 87420906365067)) (node (lf 16577454265) (lf 1130531058946473992) (lf 16577454265) (lf 16577454265)) (node (lf 6510321741) (lf 1153052355886694412) (lf 6510321741) (lf 6510321741)) (node (lf 3326245) (lf 9076897063737167347768) (lf 3326245) (lf 3326245))) (node (node (lf 18143619768341) (lf 12885491776) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953559221) (lf 1130504672680280102) (lf 12953559221) (lf 12953559221)) (node (lf 16443580645) (lf 1153040261795479572) (lf 16443580645) (lf 16443580645)) (lf 3342691)) (node (node (lf 319523) (lf 9298077834343338311710) (lf 319523) (lf 319523)) (node (lf 126457193447558) (lf 1130538760896692312) (lf 126457193447558) (lf 126457193447558)) (node (lf 7584211023) (lf 1098979471933243424) (lf 7584211023) (lf 7584211023)) (lf 1597526)))) (node (node (node (node (lf 1138823) (lf 864785697394393132) (lf 1138823) (lf 1138823)) (node (lf 8412526040113556504708) (lf 783718701655769128) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12249124504285601153036) (lf 76974940848136) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577896691) (lf 1099005860212703264) (lf 16577896691) (lf 16577896691))) (node (node (lf 92918464454791) (lf 123155503644696) (lf 92918464454791) (lf 92918464454791)) (node (lf 1062952877763674252) (lf 864790089736650804) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 103367511432038389123694614) (lf 8781478916191355863048) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 210014103650366) (lf 17181474884) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 9731956877) (lf 10604118046) (lf 9731956877) (lf 9731956877)) (node (lf 3825639465) (lf 891797947900542990) (lf 3825639465) (lf 3825639465)) (node (lf 6375989279) (lf 1153029266276384782) (lf 6375989279) (lf 6375989279)) (node (lf 3473729) (lf 1153055658179723332) (lf 3473729) (lf 3473729))) (node (node (lf 84628054252200188107210760) (lf 138552156323916) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 35738356228129) (lf 16846094424) (lf 35738356228129) (lf 35738356228129)) (node (lf 15638257863) (lf 91269531746326) (lf 15638257863) (lf 15638257863)) (lf 3416479))) (node (node (node (lf 4630618117) (lf 138551552344136) (lf 4630618117) (lf 4630618117)) (node (lf 22542605918217) (lf 92366493564968) (lf 22542605918217) (lf 22542605918217)) (node (lf 12322848423038629232654) (lf 8781316786604770230280) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 139104664461525) (lf 134151425392676) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 11476787339) (lf 774702704026288152) (lf 11476787339) (lf 11476787339)) (node (lf 16308936883) (lf 105560633163840) (lf 16308936883) (lf 16308936883)) (node (lf 5973286937) (lf 1153030365385375752) (lf 5973286937) (lf 5973286937)) (node (lf 3449251) (lf 17181769832) (lf 3449251) (lf 3449251))) (node (node (lf 10182981059645284720644) (lf 105564659515436) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 516157) (lf 85222217744406) (lf 516157) (lf 516157)) (node (lf 1153045214564942040) (lf 1153003977911222292) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3359055) (lf 1153055658313941062) (lf 3359055) (lf 3359055))) (node (node (lf 972878684850651272) (lf 7084306415907579953182) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 614467) (lf 1130531062167699512) (lf 614467) (lf 614467)) (node (lf 128108541542568) (lf 8707836062781040951318) (lf 128108541542568) (lf 128108541542568)) (lf 1134996726496591896))) (node (node (node (lf 1543577607) (lf 9664266256) (lf 1543577607) (lf 1543577607)) (node (lf 101716168319113) (lf 864785691690139692) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933972254741) (lf 972852292208558088) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986913337) (lf 107763280150566) (lf 7986913337) (lf 7986913337))) (node (node (lf 918813498284261508) (lf 7822284261949826400280) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702591025301) (lf 698140414741495816) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810587) (lf 1153056753664835592) (lf 1810587) (lf 1810587)) (node (lf 3211543) (lf 1153030368606601272) (lf 3211543) (lf 3211543))) (node (node (lf 47830836371475) (lf 123156980039726) (lf 47830836371475) (lf 47830836371475)) (node (lf 2056371) (lf 138004279394336) (lf 2056371) (lf 2056371)) (node (lf 8929278100447367282850) (lf 1153022669609173012) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490139) (lf 9076870068527682142312) (lf 3490139) (lf 3490139))) (node (node (lf 18144022437905) (lf 783713204097630238) (lf 18144022437905) (lf 18144022437905)) (node (lf 954875284410613892) (lf 140750642962500) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 139104127639757) (lf 14496235552) (lf 139104127639757) (lf 139104127639757)) (lf 1335368))) (node (node (node (lf 13355901063) (lf 9297942718657935556624) (lf 13355901063) (lf 13355901063)) (node (lf 15772000427) (lf 95662746697774) (lf 15772000427) (lf 15772000427)) (node (lf 121510330671253) (lf 8560036922513145774088) (lf 121510330671253) (lf 121510330671253)) (node (lf 2072701) (lf 1153052357631524902) (lf 2072701) (lf 2072701))) (node (node (lf 96217938927759) (lf 8265096191712208519192) (lf 96217938927759) (lf 96217938927759)) (node (lf 12013854871) (lf 1130538755527983112) (lf 12013854871) (lf 12013854871)) (node (lf 8389369933) (lf 91268994875406) (lf 8389369933) (lf 8389369933)) (node (lf 3260711) (lf 8781541999571487998020) (lf 3260711) (lf 3260711))) (node (node (lf 18143619768329) (lf 12885606464) (lf 18143619768329) (lf 18143619768329)) (node (lf 16980091061) (lf 1130522264866586662) (lf 16980091061) (lf 16980091061)) (node (lf 15906676933) (lf 1153052356423565332) (lf 15906676933) (lf 15906676933)) (lf 3375473)) (node (node (lf 1466531) (lf 1134993975838097438) (lf 1466531) (lf 1466531)) (node (lf 40136939708425) (lf 1130537662458789992) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927759) (lf 972885277557686304) (lf 7449927759) (lf 7449927759)) (lf 1335408)))) (node (node (node (node (lf 1204363) (lf 94568939372588) (lf 1204363) (lf 1204363)) (node (lf 10847144904496058220550) (lf 810740299420041256) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14832738501) (lf 7969633025762309292040) (lf 14832738501) (lf 14832738501)) (node (lf 16309182643) (lf 140753863868448) (lf 16309182643) (lf 16309182643))) (node (node (lf 92919001325701) (lf 7084261376612771282968) (lf 92919001325701) (lf 92919001325701)) (node (lf 61026049777679) (lf 98961281581108) (lf 61026049777679) (lf 61026049777679)) (node (lf 48934106603545) (lf 8560172030501967134728) (lf 48934106603545) (lf 48934106603545)) (node (lf 17249042624) (lf 130855172161606) (lf 17249042624) (lf 17249042624))) (node (node (lf 1543675923) (lf 98967321215016) (lf 1543675923) (lf 1543675923)) (node (lf 3825541145) (lf 85222083526676) (lf 3825541145) (lf 3825541145)) (node (lf 53332555800609) (lf 8781623034677966864398) (lf 53332555800609) (lf 53332555800609)) (node (lf 3195205) (lf 8781623065464292442182) (lf 3195205) (lf 3195205))) (node (node (lf 119307280507029) (lf 917582) (lf 119307280507029) (lf 119307280507029)) (node (lf 1441187619047669792) (lf 16846258284) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16040911015) (lf 127553416003606) (lf 16040911015) (lf 16040911015)) (lf 3359103))) (node (node (node (lf 10000343173) (lf 83572547584016) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241161) (lf 1008898683024703528) (lf 57727112241161) (lf 57727112241161)) (node (lf 1835212) (lf 6789077433839769534472) (lf 1835212) (lf 1835212)) (node (lf 1135041812513980628) (lf 7969876235535350530084) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1155085) (lf 783709902878392344) (lf 1155085) (lf 1155085)) (node (lf 64325255864357) (lf 7516897352) (lf 64325255864357) (lf 64325255864357)) (node (lf 15034163352) (lf 9002983960264349253640) (lf 15034163352) (lf 15034163352)) (node (lf 3383707) (lf 17181802604) (lf 3383707) (lf 3383707))) (node (node (lf 99516071190661) (lf 116559775957036) (lf 99516071190661) (lf 99516071190661)) (node (lf 417835) (lf 1044920335768289302) (lf 417835) (lf 417835)) (node (lf 1990885) (lf 972858889278324756) (lf 1990885) (lf 1990885)) (node (lf 3539279) (lf 9003056061838852423768) (lf 3539279) (lf 3539279))) (node (node (lf 1269907) (lf 7084324430306089467934) (lf 1269907) (lf 1269907)) (node (lf 1663171) (lf 1130538758749208632) (lf 1663171) (lf 1663171)) (node (lf 15638233256) (lf 1153049058022850582) (lf 15638233256) (lf 15638233256)) (lf 11275624488))) (node (node (node (lf 2617368583) (lf 123154966773776) (lf 2617368583) (lf 2617368583)) (node (lf 828755251310133384) (lf 94565516820524) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 119311307530437) (lf 140746615422984) (lf 119311307530437) (lf 119311307530437)) (node (lf 7852597337) (lf 129753513033766) (lf 7852597337) (lf 7852597337))) (node (node (lf 1171471) (lf 83568655663128) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759956) (lf 16845438984) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728715) (lf 108861046964236) (lf 1728715) (lf 1728715)) (node (lf 3440927) (lf 9002983986652628320312) (lf 3440927) (lf 3440927))) (node (node (lf 87421443301523) (lf 12080185396) (lf 87421443301523) (lf 87421443301523)) (node (lf 9224227824150015983770) (lf 11007123492) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7047258181) (lf 7969885233938512265236) (lf 7047258181) (lf 7047258181)) (node (lf 3440993) (lf 1153056760107286632) (lf 3440993) (lf 3440993))) (node (node (lf 53328528793617) (lf 810734801861902366) (lf 53328528793617) (lf 53328528793617)) (node (lf 1630279) (lf 1044943975603830854) (lf 1630279) (lf 1630279)) (node (lf 1135037413930598604) (lf 16375513120) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 13691805772))) (node (node (node (lf 40133315338245) (lf 1134986279256702992) (lf 40133315338245) (lf 40133315338245)) (node (lf 1417261) (lf 9298077843139431333934) (lf 1417261) (lf 1417261)) (node (lf 9003002018649834406036) (lf 108860778528776) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1711436585126035516) (lf 127555697705016) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 711647915559436422) (lf 9298167903037351002136) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 16577257623) (lf 1130484879725854732) (lf 16577257623) (lf 16577257623)) (node (lf 14832804045) (lf 107761669537806) (lf 14832804045) (lf 14832804045)) (node (lf 3375405) (lf 8560262135479863541828) (lf 3375405) (lf 3375405))) (node (node (lf 48929945346057) (lf 13690830920) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362592287) (lf 1130537658029604902) (lf 4362592287) (lf 4362592287)) (node (lf 15369543845) (lf 828744798566613014) (lf 15369543845) (lf 15369543845)) (lf 3391859)) (node (node (lf 88255274414891845003001860) (lf 1134993975838375966) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57730333745221) (lf 140754334613612) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407344877742) (lf 972886377069330464) (lf 131407344877742) (lf 131407344877742)) (lf 16913031292))))) (node (node (node (node (node (lf 90119) (lf 107212987547678) (lf 90119) (lf 90119)) (node (lf 125906229502117) (lf 774711500119310376) (lf 125906229502117) (lf 125906229502117)) (node (lf 5302231115) (lf 140753461534830) (lf 5302231115) (lf 5302231115)) (node (lf 1657386792662171752) (lf 140750776483872) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 79790579942186610048679940) (lf 98966247473176) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 130303739125901) (lf 1008901980485763118) (lf 130303739125901) (lf 130303739125901)) (node (lf 48934106488855) (lf 134149546344456) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445872513900345131228) (lf 108864805060676) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1187857) (lf 105563719991326) (lf 1187857) (lf 1187857)) (node (lf 1107989974287171734) (lf 882790748511567884) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 6510338127) (lf 134149948997646) (lf 6510338127) (lf 6510338127)) (node (lf 3522863) (lf 1153040265016705092) (lf 3522863) (lf 3522863))) (node (node (lf 31337759285257) (lf 917576) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581247) (lf 12349300792) (lf 1581247) (lf 1581247)) (node (lf 7449927751) (lf 1071939182068498454) (lf 7449927751) (lf 7449927751)) (lf 3449251))) (node (node (node (lf 7158066364012550996100) (lf 98966986162228) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342766215) (lf 864783494948585512) (lf 11342766215) (lf 11342766215)) (node (lf 8707854107422429315212) (lf 6051198663690790535176) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389566549) (lf 101166076067876) (lf 8389566549) (lf 8389566549))) (node (node (lf 756688309476966532) (lf 756688305516773400) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1071961176664260774) (lf 98963563331636) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5973401625) (lf 1153029265873731592) (lf 5973401625) (lf 5973401625)) (node (lf 3187075) (lf 129756868477016) (lf 3187075) (lf 3187075))) (node (node (lf 14161207443) (lf 116559507521576) (lf 14161207443) (lf 14161207443)) (node (lf 12953526425) (lf 891797948303196180) (lf 12953526425) (lf 12953526425)) (node (lf 1585320401323098144) (lf 1153055654555844622) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3162439) (lf 8781695123058330501190) (lf 3162439) (lf 3162439))) (node (node (lf 119307280490633) (lf 138552693194836) (lf 119307280490633) (lf 119307280490633)) (node (lf 1153027620231151800) (lf 16510050422) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7584161893) (lf 7305793441184017317910) (lf 7584161893) (lf 7584161893)) (lf 3506559))) (node (node (node (lf 13221601413) (lf 7084234350616960499728) (lf 13221601413) (lf 13221601413)) (node (lf 10920940896786378424328) (lf 8264925065921484406828) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 5839167571) (lf 8781325793804024987656) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 9076689887159191650340) (lf 2023543) (lf 2023543))) (node (node (lf 9887797121270329483268) (lf 8264925054926368129048) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 101716973740181) (lf 123152819290190) (lf 101716973740181) (lf 101716973740181)) (node (lf 778323) (lf 9003056017858387312648) (lf 778323) (lf 778323)) (node (lf 3195149) (lf 7305793459875714990136) (lf 3195149) (lf 3195149))) (node (node (lf 954846693886673028) (lf 98967723868206) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 2056381) (lf 2056224) (lf 2056381) (lf 2056381)) (node (lf 1892547) (lf 118757188632596) (lf 1892547) (lf 1892547)) (node (lf 3408215) (lf 1153051261475323992) (lf 3408215) (lf 3408215))) (node (node (lf 86441664369572614550798350) (lf 774706003098042398) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 97926681079912863791333380) (lf 1130522266879852612) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040943819) (lf 140748494503968) (lf 16040943819) (lf 16040943819)) (lf 13087653934))) (node (node (node (lf 10134560903) (lf 7084261372214724771856) (lf 10134560903) (lf 10134560903)) (node (lf 1044936279962452104) (lf 810743597954924590) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 134704470319253) (lf 7969732104954111623176) (lf 134704470319253) (lf 134704470319253)) (node (lf 1693418338862825528) (lf 1153029267886997542) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 43433863667727) (lf 918817894384107544) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416606359) (lf 1130512367248523272) (lf 12416606359) (lf 12416606359)) (node (lf 9224371956932425629850) (lf 7969885229540465754124) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195173) (lf 9003056044246666379320) (lf 3195173) (lf 3195173))) (node (node (lf 10671546503) (lf 123157382692916) (lf 10671546503) (lf 10671546503)) (node (lf 4094074925) (lf 140754334023716) (lf 4094074925) (lf 4094074925)) (node (lf 7852564517) (lf 8707836061681529323540) (lf 7852564517) (lf 7852564517)) (lf 3162467)) (node (node (lf 53330676293649) (lf 86866653675550) (lf 53330676293649) (lf 53330676293649)) (node (lf 98531217821735768159698950) (lf 1130531064315183192) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1135037413527748780) (lf 972878680487821344) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 14228676692)))) (node (node (node (node (lf 1204357) (lf 92363808899107) (lf 1204357) (lf 1204357)) (node (lf 8412526040113757855906) (lf 7084333443002902364200) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 59928551661581) (lf 140754334679156) (lf 59928551661581) (lf 59928551661581)) (node (lf 202317723697256) (lf 1098997064119549984) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 79791760605869320014209030) (lf 10201186328) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 846771849111306380) (lf 9298167915131978907694) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 103367511432038939215151126) (lf 7305739390291907379208) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 210014640652382) (lf 130855037943876) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 18143082815497) (lf 116558836432926) (lf 18143082815497) (lf 18143082815497)) (node (lf 35737953542169) (lf 1130494775464869902) (lf 35737953542169) (lf 35737953542169)) (node (lf 778327) (lf 1153022669206519822) (lf 778327) (lf 778327)) (node (lf 3375425) (lf 8781713136357328388164) (lf 3375425) (lf 3375425))) (node (node (lf 48930482233353) (lf 13690912844) (lf 48930482233353) (lf 48930482233353)) (node (lf 1564831) (lf 13288824902) (lf 1564831) (lf 1564831)) (node (lf 6912794663) (lf 7969732112650693017622) (lf 6912794663) (lf 6912794663)) (lf 3219847))) (node (node (node (lf 2483101701) (lf 112163272884296) (lf 2483101701) (lf 2483101701)) (node (lf 8486285992611741450374) (lf 1008898681950765096) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 52232104501263) (lf 7969660047360073564168) (lf 52232104501263) (lf 52232104501263)) (node (lf 68727329169461) (lf 127554355527716) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9597722763) (lf 7084324427007554584600) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 105560633098304) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510288969) (lf 8781541966586139164680) (lf 6510288969) (lf 6510288969)) (node (lf 3293443) (lf 17181638744) (lf 3293443) (lf 3293443))) (node (node (lf 46732801155093) (lf 138549740404776) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973658265) (lf 1130538756333289492) (lf 101716973658265) (lf 101716973658265)) (node (lf 15101305049) (lf 7969669061156398088212) (lf 15101305049) (lf 15101305049)) (node (lf 3457353) (lf 9003074066341757288518) (lf 3457353) (lf 3457353))) (node (node (lf 972861642219094152) (lf 15033303136) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 140750441906360) (lf 1130511270958104632) (lf 140750441906360) (lf 140750441906360)) (node (lf 7047028777) (lf 8560181045397803286550) (lf 7047028777) (lf 7047028777)) (lf 10939990040))) (node (node (node (lf 7231862348606289805445) (lf 95667175669776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101716168335497) (lf 8264952087519248678956) (lf 101716168335497) (lf 101716168335497)) (node (lf 1089987672217763986) (lf 828737101985218568) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 16577872102) (lf 9076843009546522525732) (lf 16577872102) (lf 16577872102))) (node (node (lf 112709673787525) (lf 864774696171208728) (lf 112709673787525) (lf 112709673787525)) (node (lf 103916265447573) (lf 138546787516502) (lf 103916265447573) (lf 103916265447573)) (node (lf 1810643) (lf 1153051256106614792) (lf 1810643) (lf 1810643)) (node (lf 3244303) (lf 7969885253729721565240) (lf 3244303) (lf 3244303))) (node (node (lf 954862087250813060) (lf 11677581358) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 2056383) (lf 138001997414432) (lf 2056383) (lf 2056383)) (node (lf 1925283) (lf 7305739396888977145876) (lf 1925283) (lf 1925283)) (node (lf 3359067) (lf 1153056759033544792) (lf 3359067) (lf 3359067))) (node (node (lf 999903581552459926) (lf 783713201413275678) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 117111747289221) (lf 1071964473856475204) (lf 117111747289221) (lf 117111747289221)) (node (lf 68727060930605) (lf 12348489760) (lf 68727060930605) (lf 68727060930605)) (lf 12885450816))) (node (node (node (lf 11208351879) (lf 774698305979777040) (lf 11208351879) (lf 11208351879)) (node (lf 7181017131) (lf 7822284274044454305838) (lf 7181017131) (lf 7181017131)) (node (lf 119311307415701) (lf 6789149491433807593480) (lf 119311307415701) (lf 119311307415701)) (node (lf 2072827) (lf 9076770953051996094502) (lf 2072827) (lf 2072827))) (node (node (lf 96216999387275) (lf 1008889885857792024) (lf 96216999387275) (lf 96216999387275)) (node (lf 12416508055) (lf 1130533257969762312) (lf 12416508055) (lf 12416508055)) (node (lf 8389402717) (lf 82472901722126) (lf 8389402717) (lf 8389402717)) (node (lf 3162407) (lf 7969885260326791331908) (lf 3162407) (lf 3162407))) (node (node (lf 13745439023113) (lf 112163071557696) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559213) (lf 882796796832153638) (lf 12953559213) (lf 12953559213)) (node (lf 15638241477) (lf 8781695095570539806740) (lf 15638241477) (lf 15638241477)) (lf 3211625)) (node (node (lf 1351843) (lf 86867190595614) (lf 1351843) (lf 1351843)) (node (lf 126457193447558) (lf 1130533264412213352) (lf 126457193447558) (lf 126457193447558)) (node (lf 7584210991) (lf 1107986671322202144) (lf 7584210991) (lf 7584210991)) (lf 15033720928)))) (node (node (node (node (lf 1204359) (lf 107213927022636) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 7084360464600666636328) (lf 1368103) (lf 1368103)) (node (lf 13758980293) (lf 1152998479547695112) (lf 13758980293) (lf 13758980293)) (node (lf 16443662547) (lf 140753058463776) (lf 16443662547) (lf 16443662547))) (node (node (lf 92919001325703) (lf 10201464856) (lf 92919001325703) (lf 92919001325703)) (node (lf 8707709974640019669132) (lf 7822284277342989189172) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1777753) (lf 1153022668803866632) (lf 1777753) (lf 1777753)) (node (lf 1720439936224313406) (lf 118760544075846) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 9731956873) (lf 138549069316126) (lf 9731956873) (lf 9731956873)) (node (lf 3825639449) (lf 140747891392526) (lf 3825639449) (lf 3825639449)) (node (lf 778271) (lf 7969885230639977381902) (lf 778271) (lf 778271)) (node (lf 3506497) (lf 1153056757691367492) (lf 3506497) (lf 3506497))) (node (node (lf 84628054252200188107194376) (lf 14227767374) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1441187619047702584) (lf 15570526312) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638257831) (lf 7969741119849947774998) (lf 15638257831) (lf 15638257831)) (lf 3441021))) (node (node (node (lf 4630683653) (lf 10939662414) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241189) (lf 1134999473396236328) (lf 57727112241189) (lf 57727112241189)) (node (lf 12322920488879339945998) (lf 9076464691784659927048) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104664461493) (lf 135250937036836) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13624270987) (lf 8264916047727113371672) (lf 13624270987) (lf 13624270987)) (node (lf 1466515) (lf 7516831816) (lf 1466515) (lf 1466515)) (node (lf 123709622493337) (lf 8560262102494514708488) (lf 123709622493337) (lf 123709622493337)) (node (lf 3482023) (lf 130857722298476) (lf 3482023) (lf 3482023))) (node (node (lf 99516071190675) (lf 11543314476) (lf 99516071190675) (lf 99516071190675)) (node (lf 499755) (lf 738675561106538518) (lf 499755) (lf 499755)) (node (lf 106994141370981130044981282) (lf 747678904554356756) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408207) (lf 1153056757825585222) (lf 3408207) (lf 3408207))) (node (node (lf 1269787) (lf 756691604051656734) (lf 1269787) (lf 1269787)) (node (lf 680003) (lf 1071957876786708536) (lf 680003) (lf 680003)) (node (lf 128108541542568) (lf 8781623039076013375510) (lf 128108541542568) (lf 128108541542568)) (lf 10940039198))) (node (node (node (lf 2617319431) (lf 9664315408) (lf 2617319431) (lf 2617319431)) (node (lf 128105521160357) (lf 864785692227010604) (lf 128105521160357) (lf 128105521160357)) (node (lf 64327135043605) (lf 1044909887320227848) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986815065) (lf 108862791794726) (lf 7986815065) (lf 7986815065))) (node (node (lf 918828891648401546) (lf 864774697110732824) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 134702322458773) (lf 85221278220296) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827027) (lf 9395503116) (lf 1827027) (lf 1827027)) (node (lf 3277079) (lf 8560262128882793775160) (lf 3277079) (lf 3277079))) (node (node (lf 47830836371463) (lf 11677859886) (lf 47830836371463) (lf 47830836371463)) (node (lf 1400987) (lf 135250333057056) (lf 1400987) (lf 1400987)) (node (lf 1876069) (lf 7305793440084505690132) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 1153052362060709992) (lf 3318163) (lf 3318163))) (node (node (lf 35736342749209) (lf 9297942726354516951070) (lf 35736342749209) (lf 35736342749209)) (node (lf 1026932878448541828) (lf 140754334285892) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 139104127639725) (lf 15570108448) (lf 139104127639725) (lf 139104127639725)) (lf 589891))) (node (node (node (lf 13356032135) (lf 810727102998806544) (lf 13356032135) (lf 13356032135)) (node (lf 11745452171) (lf 95665028399150) (lf 11745452171) (lf 11745452171)) (node (lf 134704470204565) (lf 1153012773199069192) (lf 134704470204565) (lf 134704470204565)) (node (lf 1711436585663037532) (lf 107764488110136) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 96217938911371) (lf 1008889885857857560) (lf 96217938911371) (lf 96217938911371)) (node (lf 16577355943) (lf 140747891343368) (lf 16577355943) (lf 16577355943)) (node (lf 15101305045) (lf 7231871352502177021966) (lf 15101305045) (lf 15101305045)) (node (lf 3309863) (lf 9002902928456405270596) (lf 3309863) (lf 3309863))) (node (node (lf 31338296188951) (lf 123158187999296) (lf 31338296188951) (lf 31338296188951)) (node (lf 16980091053) (lf 1130531060959739942) (lf 16980091053) (lf 16980091053)) (node (lf 15906676901) (lf 1153055654958497812) (lf 15906676901) (lf 15906676901)) (lf 3408241)) (node (node (lf 1351717) (lf 954849988193189918) (lf 1351717) (lf 1351717)) (node (lf 57730333745223) (lf 1130538761970434152) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449731119) (lf 1044942872669356064) (lf 7449731119) (lf 7449731119)) (lf 917571)))) (node (node (node (node (lf 1335435) (lf 107214061289518) (lf 1335435) (lf 1335435)) (node (lf 10847144907794593103878) (lf 9297969753449839362088) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15906480325) (lf 8781289765007005958152) (lf 15906480325) (lf 15906480325)) (node (lf 9224480056519836713138) (lf 91270471270436) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 92919001391241) (lf 711652309242986520) (lf 92919001391241) (lf 92919001391241)) (node (lf 11142328850567594852390) (lf 954862082686779444) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 6510288983) (lf 8707745983091911983112) (lf 6510288983) (lf 6510288983)) (node (lf 141304157438144) (lf 134153707094086) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 10134659219) (lf 105564391079976) (lf 10134659219) (lf 10134659219)) (node (lf 12953526453) (lf 747682760227078164) (lf 12953526453) (lf 12953526453)) (node (lf 1585320401457348696) (lf 1153040261392826382) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3227973) (lf 9002983994349209714758) (lf 3227973) (lf 3227973))) (node (node (lf 101715094462601) (lf 16912449614) (lf 101715094462601) (lf 101715094462601)) (node (lf 1441187618913452064) (lf 15973179502) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 16577781959) (lf 130851950936086) (lf 16577781959) (lf 16577781959)) (lf 3383707))) (node (node (node (lf 11074084997) (lf 5829855753602429288464) (lf 11074084997) (lf 11074084997)) (node (lf 31338833158153) (lf 1134999473396514856) (lf 31338833158153) (lf 31338833158153)) (node (lf 1671312) (lf 7231799291609604079624) (lf 1671312) (lf 1671312)) (node (lf 1135041812513980596) (lf 8560172045895129923620) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 42334217707533) (lf 7527055291976643887128) (lf 42334217707533) (lf 42334217707533)) (node (lf 64324987297813) (lf 123152819290184) (lf 64324987297813) (lf 64324987297813)) (node (lf 123159866671256) (lf 9076770936559321677832) (lf 123159866671256) (lf 123159866671256)) (node (lf 3178761) (lf 135255903092846) (lf 3178761) (lf 3178761))) (node (node (lf 117108257235077) (lf 11543429164) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564861) (lf 1130531059885998102) (lf 1564861) (lf 1564861)) (node (lf 1876163) (lf 1044916484389994516) (lf 1876163) (lf 1876163)) (node (lf 3375445) (lf 9076843038133824847960) (lf 3375445) (lf 3375445))) (node (node (lf 1269899) (lf 774706002158518302) (lf 1269899) (lf 1269899)) (node (lf 1728707) (lf 140754334187576) (lf 1728707) (lf 1728707)) (node (lf 7449976939) (lf 1153051257046138902) (lf 7449976939) (lf 7449976939)) (lf 13087604776))) (node (node (node (lf 4764852231) (lf 9664593936) (lf 4764852231) (lf 4764852231)) (node (lf 1044936279962468516) (lf 1135001672419491884) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 134704738771155) (lf 6125057697579801018376) (lf 134704738771155) (lf 134704738771155)) (node (lf 7852597305) (lf 134151559610406) (lf 7852597305) (lf 7852597305))) (node (node (lf 43431850270731) (lf 1008889885857742872) (lf 43431850270731) (lf 43431850270731)) (node (lf 9002839869819446395028) (lf 1130504670667014152) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056403) (lf 118756651761676) (lf 2056403) (lf 2056403)) (node (lf 3473695) (lf 9076770962947600744504) (lf 3473695) (lf 3473695))) (node (node (lf 10268893331) (lf 112162266251316) (lf 10268893331) (lf 10268893331)) (node (lf 1548349) (lf 16845668388) (lf 1548349) (lf 1548349)) (node (lf 7047258149) (lf 8560181044298291658772) (lf 7047258149) (lf 7047258149)) (node (lf 3473761) (lf 9003083094431732973676) (lf 3473761) (lf 3473761))) (node (node (lf 53330676293663) (lf 7527136360068471586846) (lf 53330676293663) (lf 53330676293663)) (node (lf 47834058006599) (lf 1130531063107223622) (lf 47834058006599) (lf 47834058006599)) (node (lf 1135037413930598572) (lf 16509747232) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 1335374))) (node (node (node (lf 22541666230281) (lf 86871619387416) (lf 22541666230281) (lf 22541666230281)) (node (lf 59926403915789) (lf 95663283617838) (lf 59926403915789) (lf 59926403915789)) (node (lf 9002984002601856041108) (lf 118756383326216) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 14020088509751603462204) (lf 129754720993336) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 783705509597364358) (lf 92369580261406) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 855785096216887446) (lf 698140415009931276) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 16980353237) (lf 108861181181966) (lf 16980353237) (lf 16980353237)) (node (lf 3391789) (lf 8707836088069808390212) (lf 3391789) (lf 3391789))) (node (node (lf 48932092846103) (lf 639048) (lf 48932092846103) (lf 48932092846103)) (node (lf 532543) (lf 1107976778201088038) (lf 532543) (lf 532543)) (node (lf 1892455) (lf 891795194289324054) (lf 1892455) (lf 1892455)) (lf 3252619)) (node (node (lf 99517413531813) (lf 6641602578033813061672) (lf 99517413531813) (lf 99517413531813)) (node (lf 48933166948361) (lf 1099009161364930670) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040935598) (lf 1044943972181000224) (lf 16040935598) (lf 16040935598)) (lf 774708756708950046))))))
set_option maxRecDepth 524288 in
private def p26874 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a7e337869ea0eb176c34d507387124022838c34b05210f6e1dc84f709f20f6a816d02d112a0754489506f8a7217ea345c68b03ce078c444506da0da07840ed887ea0db22240ea8906a0d706fc06a506983e609cc013478d80b21e32833cf6f06620512832c5910bf1418e1c483a49e97163c1f1c3b307c53b7e7a5865f0cba3b7a7a5ceed0cc63d2a830c59b0bf1417e158835ca0bb19543298ed6a0b70d141ab828ea0b307c42ce8554a0af1bbc35f479d824e113a373c08b0dce1e3c360478d87660f8c04587278e4e1e3435f473f8f3a1e7c39f50558f2e1d0e3c38742a0a70ee402083d8a0a31554338861b09cd413e2c885b48f270dec1cb46b38f261acc3ad8520a09b16bc51347858f2e19a435ac6b50f09412e1b28678a0930ec41e350478f1a1c9a822cdc11bae08dc6e44d2d83d607ea59ec96d1212075c4454b2b80ce028a58cc18102ea06346964aeb854a17f256acb53165606040b68aeb00ce2cf2569cb1915aa05b45694b19830205d458c504386d219e2820c5910b6540fe338903e96af2d5c5a8865716a51ba636486e8a07f185c273503d8c721a2206dc11f028d035e06b800d01b53e861c78fa0a06740cc290503b83720e0407381c6a0370dec80d50398c961a3a81bc36b0ba619f281ac52320670e6c818c7610ec61c5a0e7c1bb039d3e2627a85cd1f1140be44b81d5122940b60f181dd10fd1a2e44a81e112ed0ebe280868a829f19bc344868b0c2a15cc2aa41498292003c0a743ad83de00fc2bd82d304aa084a055c3af067e0eb2054c0ab001602a2355c04b07a91aa600486ab0d510fbe03a83eea057148c34a90299ef21d6236cc7870db10fbe1dd859f07dd409e2b783d2a04b15c412685b6a043016408790211ba5408e2af81faa043043c02b805120063722239c46308e6139a80fc56d0b690ae615c835ca03b0ac4180501b86ca0e6a80cc3b903de0134013501784e20a3a80ac57d009a0f5a391c7570e45404e3c786e68ddb165480346b18d621bb205dc1bf01750fae1dd83eaa01b168c15346dba01a1b6a808c5e905553e7635b86de8e733e7439c500f8b8217e2806c79f0eb1402e09c813f004d402613882aaa00f0eec1f750059ffa148a801c3bb0b460fba364c77f0d911cd63cf87348da71dcc36950018c2a18f27ffc66f0d151c763c7871c8e8b1e7c3a246b78d6e1ce237fc7950dfd3ff67c3875a8e9b1d8c3a647498d6a1d227fdc7230eae1baa7fac501084d3fce0dd81bf01f93f9e2d58eb29fc318a41b4867a8d731ae44c349cf86da0c7c1d246b98a5a10ec35c89cf0d323f9c7f0830b074a0d141b7885512fe262449b8ff50bda1af47d080e312113f8635c89cf0d323fcc7f04ff590aa25fc4c48937111617b435e81d501ba3fd27f0c3a5064a25fc4908fe11ff3192c4c14ff78b5607e47174ff583a224227f9c36f074625fc4c489370bda173c7408e7f1fba3fc62e085de9fdf3f543054feb84e20a9a7f4c5930b653f9e4e786990d7214cc6ea8fe71ede3fac6eb8fed1bba19847f44fed8ada18fc2a285b29fd7198c7f4c3251b9d3f9e4c385bb1bae3f962d589209fc73f644bf45bd8b7a197432f8de68b7b37a43308e088b7716ec29c85bc9fc316ac7ec4ded9bda383c3318e149fbf15142a585f89fbb14e429d85f89fb7144c7c847778f26173c35987770c1d3f662f68fcf1faf18347eac79d0f3e1dd27e9c5910b751de635b87789fa33de43c84fcf8a2617b43474fcd86de0e927e5c33107493db61968f6c939f1ae421d852d139e25b442a8fa703b63e8448449cf8a6625b44e789869f930d4415749cf92fe144c1bf85ed0d2a1e744e78dd49f8f07cc0fa835c9f873f0c1cc4fc584e20a527e1cf670d293dae2f68f6a9f8310242734fbf86860a9a7dec66f06ee176c3464fbb8b5618327dcc6530ca238227dbc065014a003407e41118d6e1b440884fb59f520e5a7d9c1ff06e60a3a384c7950e113ec61de83bf09cd3ebe1588faa9f5b0d944c44fab84e20dcc1ae4fa99f0e1c4235ec36b0b9e182c3ba87770d7a1acc39a87930cfa13047b84fa79116078442a4fa5865206ca7d1c14103693e860dd8161039d3e7e2b685b294ef15e41ec49e98dca1bbe3c686ee8d7310ec7cf86b910a91b8607386e08d730e3c35c49cf8d7a1c3c3ba839d0cc6183235cc6b9071a273a300cf67073917fe2ff85430c011b862f88cf28d730de455b89e90372038c28a81c70dc21ae43d383790d2a17dc1c68a7693cf166430049cf82023e844e789e701ca33c27d0c10314ea0384678410381c63dfa080c101002a040a7cfc43b070e21547cf81db12d93e7e1c789088e331ea41cb86bb8d761c62383c6bb0e0d1d9e28986948d4f1a9c3b385369f3b1dec3d24f9b812e058c0d94f998d2a3e5e15087a50e0b1dec3824f958bde3e4e28b86949f2317b434a4f8f85421dd4381c79f0e053e3608f80269f1706ec0e84f898c1619f43bb8f878f2a1e4a7c2c1b906fa0e6c0e38f838e1e3e063cf86da9eff14540dc85ed070a1a540e38f7d8f4e3dee3b186e09ef31e7c3ce4f77874a3dd61a083009ee71e743d286bd0d6e1e4439c867d1ee3131421b4f6f86563db61b683a49ed70dfc28986951ed30e6c7b3c79d0f3e1c3a1cfc5070a450e761cf833507393d960dc850b06fa0712293c5f10c19149629384c10a49) (q (ReplayFast.packedGroup 6 0x15c410751458b5e261a8a1c387064e0ea2393c05707f2163c046872707c921260cc907c908b212442280e7107d1e1e26784670f0d3e360368f8ca283163c10d513f823e053289ec123028940860469021000144ee03890cca1bf115c86f513983520522894c57d225144de12885baa26b010c0a65133809215ec16b8212a263011c1ea512f870e3db2896c031011944ae2a5853b0c85431e0158053218d44a602683d8a2431574890512788de1aaa892c57d0ed5448e2b7876aa0bb012c82e476b808e1daa890c3c9209213c422384cb882a1cc4265511f85a2084a2b3c2bd0acd44762ca90c4a0af1624015810920ad159e2b381fca2370ac41815057853a022c82b821aa23308c42dd45b98b2a16e288bc5a3045d44562cb85b4a2271c9c044511180d2029a887c1a116554436030821ca21715ec109510985620e3418151078a72401a882c3731f89440e033819f014d44061c48f6ea1ff096c05350fd88aa0f2287dc57d042543e61b783a521ef0d2c14a50f58afa0842879c03f0419002601b83b1023a002409950f1a02607f2877c0410149364e35f8d8f8dde0872235cd8f090e364a230c46b08c10a1e19383a481630a1c2e280b0a1db0ac416c4e478b4208ba13cc2790aa927be0e1848b13dd09ee2a185dc816302c413d4d8d9c8e3632875c38b075543a626b847aa1cf1644872c56b0b69438e27d8686a1c313dc23d413b827604aa86fc5650791437619f8308a1b7010486cc56f07ad39361c581ca9b27122c7264d8f9b1e12146c950d18b2642a2849c593212d1e3e3c78e269c8f121c2448e46a10314640e6505d88ee1dca81ec06b07d540e620480ba91bb127c25988dca04715ac2d94f858aea0f5a366c0c10d8e1b326f6cfdd2081232e7ef90c88f3f0e3c3cac5191f151e3e717823b1c3d002636980088f0f3ec4840477d83be232a3bdc1db1f090f1e1d883c68edb161c84945bd8b7a37b23b5c3b921a11bd61d986f48597048416547638ca241723b0c1eb2045064e0c681928eaf19bc81e47558a1e40e20e3c1b9038d07f60f581fc878b0ec41e243cb87620f2a0e4c1b9039107160dc81c4843f07b410f43e587660f9210dc1ed043508660f6821887cf0ecc1f347518ec61d4239dc7630ec11cce3b1873a8e1b1d8c39946c58e1a1b12357c7570d5d1cae3ab872a8e631dec398472f8ef61cba37dc77b0df51b463bd86d08e171e1c38546138f2a184a356c7950d591d3e3cf874e8d8f1e3c36346138efa184a29bc76d0a6d1d4e3b5853689971d4c265474f8e9e132a3a8c75509951ab63a884ca80131ab400446af8d5e0022846c6810ae6423286bc59b05c542560319094a10707bc84141fb8ac607ea3cec3bf0f393d2e0318f4a875f19bc1d7503b8a2a40ea355c3b90d553f361c48fcca1ab01d41f550278772409a869c075200d40962cb9024825706f4095461f8ce2187a13dc1f304f508be0f8822e88170ef42054f6583be3d9210ac1ef0429084e0f78212841f07bc107421183de08421eac3b907a91a2633786888d0f19bc343444f877e113a106c1ef041907360dd81cc83a706ec0e941cb8376072a346c66f0d190f5e1dc83d687a70ee41e95015877240527dec5011f79434621083d685330d441a5830085270a4c1a18298a19f01ac866c59b200d0c1e1dd8306a19717042ee46198aea18627d7c38d1f5d1be638686f881b700f406d43c7806a02fc1e350c98b32193a815c50920551d063ca8740a10340fc3ce84e688eb11d484050af83da0a7410d43c987620f2210ec1ed0439424e0f690af053a424a863c109011542762b9909ca18b01c480350c38b42193a860c5c309cd42fe2e090bd8d02177285dc6f90a6e1c343b650b980ea1bb2230c46109cd42de27e847ca16b1654182c3bb0609056e02c816f023a122c0ad9094a167069c01e80a6a16316548444133823a05cc22a8037026542be2c3843107c5120e0d3803d014511fe23f84cf090542b61b7828e87b30ee41ec50ab8b2616d2854c5b9214f14f432750a5870e0bfc1a083a48c330ee430c42cf85aa11c432142c7859e0b1c1ae50a38a8e152401350a185ce0d72847d08f0e551866023842507ad0be630c835c85ef0bdc17c835c8ed31e3c3b48536812316542b785b8811f17042f04001811e0004048509f876200c41e4508ba116177284ec6150d0218f284dc27906b942660f6858d0439425e30a864ea12b07b42c7821ca1271cac847821a8b170ecc2c5848507c9424623781468e531c74394508f8eae1bda846c5df2117152c31e4a7780ee400a3bfc57908da414a3b9c3b914ed1bd62c5848b07c91b0e3ab86c28daf06841f6c067014d0c1e2cf830580d60fb20acc30506920c1a02dc05b03860562367c77f0d9d0fa6005816885c70eec1f4415b82b61bd43b986d685bf0b8c1a082dea11315bc2d95087832634ec0c48de68327061c0c98d3ca10b07bc022820c91970df428590328c8b0c7418c88ca82ff05fc69e8de702e236020bfc6451a7605fc6954645831605cc6be4641823e05122f3c6450a7a19022f1c5e70a76178a380c77b0e012ac6314862d1561420e2be8214a103119427342ed8b8217ea0e8c345067e14640e842e985da0ba41ae507f871a0bfa83ec11f02d141ee29c90798a7617ea83bc4a911210b2e165814483f707ac019827f03f5) (ReplayFast.packedGroup 6 0x88415351c789d612a428f51c59c76470e107857b0aee1a328e0c32d015540de27a903686730e5c7b38fda85870ce41614415880e10528dfc4470936123a8dec5d123770dfc8dcc5ed1fdf144c7f747438e8611628dbc151091d1d4e115907e8d5f1abc3a951b586fe0e5a8d9c37f230f143c8c351b18c9646be1bf86928fab1f544844287870e0a1a8d6cccd091d467e19283a4a2b31cec3c447d5a2b21f544b6473f888e126c32584590e7e1a4a8c6c5111ef2462e1c29186a30303348c04f919ef23a0e28a83851f211f568c6915906fa2cf48c28e830c421f544ae862913120ddc27d868d130e172c4bf8517233d3f8e18683968fab076c42a91852316261c3ea8e7b0cba194c7f1518b8c420df40dc84b71306260428884470c4e26247de897d09e2192c34987a10d5a101c4bf4e8383b621548ac8b3d231a462c741895ca30707fc16c4e8386e63a0c18c89210562027c8c151ab8b2e16ca8d3c5ef0d29460606480269d073a0c8d3809f230146960ff825c8fab1f543ec831912420ac404f81b5036604f409b8163234a009c0648fb2a3533e8c04f83191241462e188918aa34f24844c385bb0b5639f28d2c34b20d2058c8d1c22705fd46867d4867ca33f17b47f7519d9faa181a8cdc57907ad46660ed8854a32f2cf4191895ca31b456459e918d12d94656225812aa32708d472d5191845603cc152518f82320a528c6c30b064625748c5c36123151e2e35d878aa3170df44bf8515130e0e5c3878f791f2146267c3867a9f6b3ed48b451878c961a4a8c2c96d03be26128c1d17d230307fc133825d0b2e3e7a8bfc5ab0c1d45f60ff82daa2f70dbc56051798c5a19a28acd15922cf0c9c8b35177880e10da8bac43b12f9459e1b79166a2e7050416e51718b56199a8b7c5ef1fdd29d62f785ed14e9152e29e854aa2b3456444551658f361cec28f515982d607648ac915d22ca2cf2470c25511c145b60688294a2cb459421d8984a2d726248b4c4f31fc145964be8985130e457c28b83850d2a1e847c39164a2cf0e1c1d25165a2c21a644c484f51fc2458e4e7895ca2c30e1c1d5515f8bda25fa7f7cfef0d2945760ea8854a2b73e7421b515986de2cf28abc5191f4145561b88ac094b70e4452d5153870a1a4c7be81c6a2a3167c171514d8a26452e20385c8a293172c14a51458bee1a5289ecf871fc13b6676c899c946b28d42fb8a148b931a5439c843681730a5405c85c908153d1e83883a49dc713cc313867a9db317dc4ab4d239fa219ea686c669159f1ad43d147518ea21e9a560c38907552af62518f2094c30e241554a5d88be139a52dc0f50f29287625b89dd89ee14d245cc33101551c1e07a82aa88271c1c39e441188760e1c20984110a660eac055836f06e20c9445c48e1807e029a45cc5e31286348c4c98a911ea510461c38a610f2a273c209843b1a1a1a6447083a506860dbc4c985e30822297444b89dd1dae2af48a687311171277618e8317143a27743988a5a957b3b64548c5d31365297621d83870826273c53087951a1a1a6447083a506820dbc1a189930822178c55e8ac10f2229742e98ea694bb3de47c08a5d139214541c28a910d2a40448a54ac189ea40dc7f08a50957b2b244fe8ac10a2a0e1455e8151159e0f7c3258693092633363a687a6957b06cc689809f199910462f18abd1dc6104456084a3159d104644b894309ea174c81b870d08213b8e2038ab709462b12208c415082202f408d898712d2027c1fe892d062a3b8a470c32711c23d1a386c70d0f35429e2bd820e9ebf1e5c35a866c9e8f104c1928ea51a4745144964d0d870e0eac055836f06e20c9c1928d0c9a27346c70481c31b65343647085e31366264c7a08f470ba6453260fc40b09cd29864e78413070e10ec08a8117183e344c34c85310a5a29841b783a5064e0c946918d0c9e8b0a3c13a85dc9e5f11f423c8ed180963e1247cc0492279238655e88e1094623e255ec4a7096a2af2691cd1d052a0a4c05a82750af60d5c205903f0c7d34762b9863f0a97152c2ee4d0d930e24b44d98969112e02142d78629198d298621d8413022e307c68985310d3214cc4e785e31a1a0c9413282670442405468e85ff1286267453089689a3b179c2bd82150c7e012430b847a939f0e1c4e74d0d9a261a642f18d0d064e06cc86a8987125a26744b489ab062a16bc1ef8ed09a270e1c1d580ab06de0dc419383250bc634364c3892d128626cc44b80850b5e174c6614ccd8b5e28fa60fc43b13252a9e024820c88270e1c21d914f01560e9429986990a6216ec1a0834306da0dbc2098117223a2a9c4c94a91870a2a42553cfed0bc6250c4c389b312d2174c3148ccd1e8a0fe47974a9183921a4c533c1510c8e0c0a530c95714c226ca209cfed0876178c3ca8d0d017a046489189930e6217fc20989d513e627244ee89fd14c317dc2e986291ebd104e2098a5b8bfe299c5288aad154e039c2fb85d31a451cc611082a48827104c52e8ac90ba618a475c44138bfe06e428a840708262b0454891490bee347468983ff183d104e27a8fe10f221e643a78731088a104c20a84790ba6296c1e18a609a1b046c12983011493164c85385b2917317fc52e89c92296292452888b9062e34328a7c3250b75453650585af14b529262fb8a48a29729240738a5ca2932b240738a90a28f))) (q (q (ReplayFast.packedGroup 6 0x2e2c1a284d506a6138401e8b2109020b8422b82bf12c51b3e5ae8ba3048208dc5c38b6905e21b3a54ec231048a090c5c3911f16b903ae07d8b97000e1ffc5c581bf037a03ac01383bb171e280e1f986c881d7001c3ff8b8b0de603ec5cb8b0503de07c45ae8b69046e1b241f98b8f21a643348628b4516722e7c588810b00c203aa404c2610f791ffe2ba8727883e0f5a38fc46f08da2c8415f8ba28d9f19445d340fb81f61b3c379c1bd037e428a07dd11901f5139659c82ef16d103ee2728b8b160a0d5c1a686cf0b22165c2ca8b9f16d20a9c5c786f315b603ec5a28b110b76042c14e809b109d1bce03181bf03760fd482b88088d9f408c00344e5800e15ac026804100962d7456d84e50e3e1c9c2d940eb8b1202b414e821b0de61b3c0758431200e2e3a393cb2115b6165c2ca859316d22e3c5d3815b1672068e0de834d06a606ec0b481a306011c7e0258b2100822b6c0148b93031242242cb85950b262da45c78ba7090a1c9a364c1bb006a2d12272c231046a44545b440078ffe001c5c5804d00822d7456d84e50462090c11a8b9716d215bc88a44e5868a0d5c14a87ff17362c140038b8b009a012c5908041005213945cb8b5d03f61bac361827f15b61b241058b8f07f624da105d0d3218a082a364cb9716ba07ec37286ef15b615fc36483fb171e168c5b4805704391b265ae827f153a280a272c04d16ba2e6c58281fb0dd61b0c37286ef00962c840208adb005213948448b8f0b2e16e684a8b6889cb42e488e820b96722c440849018800f2c145cd87ff068a0d5c14a84e509aa0f042b0840f084e465c13f8b5d00922c8401f8adb078200a426a84e1000e082c82487250d8a16e4107857b1746120422b898c8b730124590803f15b600a40de81bb046240840b5816f02d22ce2105c40107ea462c5cb4007807e2b6c101820b000e10041fa8b970b722e3a003c03f15b600a4824871f0e4a1b2436291a9000e03060878b44800f022400380c0a3530124590803f15b646660c08b44a32f135427283c1084e2c145cd840f068a0d5c14a8938a3171bb45c7501980aa05bc0434b61969a0fcc5a94b378b22422240ec5710b6520660c3816f16c20bbc59b46af8a161aba07dc1bf037603ea404c10516211ffe1a28357052a13940de84d5037e06ec5cd8b0520322d7413f8819084e0ee401381f10a921ffc5b488090462401c0fd8b8f0dca163c03186ef04360a6c082881d01ce2c42404c1f116d215242a08809046e16dc5cb481996ba09fc0de81bf1032103c5c583b9004e15041eb5019960a2e6c27281bd09aa06fc0f79019004e109c5c5840f0fb946160de81bf042207bc29f802690370df41cc4819837a06fc40c881b004d45e608b8ff281f7045c07d50558a9a17e23abc4ff06ea1d5a309c1e70c253aee2ba857308f12cf60f2883c953b08a41304a7584ee0aaa31bc6330c6e1552089c07f02251f5613580e50e811f4e2a285390c851d461c7816103951d061c185f71f311c2e1c7816703951abe0e3867f8db61482309c1dd120d00d653a803516791166279862f0cfe415422c45a78b86102a22cc447093a116222dc385239d00d653a8909006a4612156c329044e0972154c2ad06960aa21f0c1c3091d0cf6288918a806b1c2c53a89090faa00d214cd03f089d0a0e74886611d1109be110826d85320a9a0abc571042905563498acf02a900d601a898682ab0c448bc4035a33225b449b837d153a465c25b89811306111c288849709f60d8c32587510d260c643d087a30f4a24843a486b70ef2027c246848f02a2070c0ab8155035a25fc096831112ba0dd43a083191242260c32589371302111c1b187d30fae17b41f091a9006a172c34686211ee2116201ac12d06ea0ac43a086ff0c12169432f85a708b63aec16d81f705020a0c19e826f04da00d430986ae9d7718cc84682d71d76098c114864ea3530dd47ff85cb2375465e1b1837d12fe145c4c38e830f461ea43a486bb072e0c4418c895d1242027c8d481b3130205444c18aa18c9646fa54ec93712fe26244b689871453173c8dd470b8e160aec53a91968e1729d448487d50e151d461be83970e1e3de47ed897e89e3192c223840709e21d44349470b8e16466449b8987087617444be470b92da1c2c1b0837d0616145c1cb870f0e2a3de43bc8695130e17b430785ab065228a2385caa123762a72380c5f705410b06314836b0b9e19e43cb87990e161c0416051e79ece1a4a8ccd19912d92aee314862d157529d653a8986a3a713ec8e951e587120a9a8f1c4ef1fc13dce28b838501c63dca8a1c3710d32450a8f0c3711ffd28c62d58a309ff30dc434c83aa94eb29d448487d51ff224da8efc4b71f453fe67fc8286a3bb0fbc8018300a3b71d0c3cb4ff986be0dc41b689890b9e257431483850a2e19e43c88f791ff21a4a7c9c3851f25476634d80aa9f2b0e047ca4f738bda3dcc7ed44138542104c21b51d787123db28e9c6991ffd472e27a867ca2bb048c30dc61b089d2b062d58eb094eb261c48487d5070a472c49b915d13120dc434c8ac112fe29d44a58fdb04d6039c7cb515da39645741b585cf23a61e847c3867d09ea45d28eacf7923a73a0c4bf51d18cd22b3c34951cf9efa0722808c0dd202147362bb820ea397222c0ec8984a2bb457444542c183f20a0419e82c0a393) (ReplayFast.packedGroup 6 0x2e5c105802b1609082e0038051001216145f28d93011503ee2728b8f1606001c028800b17ca00245cb83fb0b0616e403983ed0056022c3c686c10d7e1c748238b11000e01cc5cd843101f61cb45a040fb80a21bd407d82170416002c5cd87ff201e2f3a07dc21704162e6c2bb800b00360d4c270855d20920f24206845101f610ac124821305a60bc430f804f180503ee1058b9b0cbe03ea215d00f176d0fb62c183fb00122e6c0db8afb07da1b0435f871d208e0f8c1f2842b085e1ffc5d59121160d16e6003800b173616e43ff8baa8b730fec003805117ca002404586bf0dde16e2581c00706ae0d345818b7384560a92581cb0309ca2f940048b73170f42fc5c78b11172e2e7c2c084310f192dce2728b0320b6001c0288be500122e6c2e08615217e2e5c5c5808b0aba1b0438e90490bfa103429c808e89cb001c03b84e5069a01c41ab82a5001600245cd80890ffe2da45cf8b03000e01445f28b650dee1b0c0458b71972e10045c54b658b12086c5abc29d16210fb600090c707d913965cb8b05000e01c4588807716d201440048b9b16ae415c2728b9e96af100454e8b8a964f401433e4a9d883e4052272c34d000e01c41ab8077054a2e6c044c5c10b3617f2004cb9b04624464004901909ca2b9400380772232002480c823109ca2b94003806f00e62e3c588808908622e7c396c59d201d13965cb824316b900260048ada8113446458f8231217e2ce45c78b9709ca090c2c18b5d07c615dc572872d000e2f9458286c5001600ac0448a9d02de2c8258fcb97048a2e1a572c04515c92c265b48b5d046a2b6a580c04b21212bfe0ec899a87db2c040ba8afe818316bc01a400987da0d34034800906a6030417f4ae58aee0a2c10843ed800e08c48e740c1968a08c40de81bf00ce001c01d8b1f15ca03040f88c11004e0eec1f681bb03422f62572c067000e00ec36786f315c9002611881bb001206ac5938b0903e20bc46088b6520062f1401a8b5696df108c8354b658ad64452584cb09216a2c9c58483bb17fe0302584cb27001208c45b28b0901321bcc8724b09961202925b2c009168a06ac0dd80350e4e2f12593c009033e08c40dd806901262c9c5a290a300692c9e1a683530ad642ac18449ef886227ba004c009164e019c59c4b278462001c01d811901412c7e1458f908013002458ac00b161300ec00348f3a0da20f2367c1bd037e403222ac34509aa178c2f085730d1103065cb80c116d10026118872716ca0464003806900d611542bb821305a2002222ac2310b7606ec5a28035172e2da447983f3163d00265b28119000e01ac03481170e4e08c426a84e10aee0eb4109848100122c840dd84bf168a14cc0b686cf162d0026003805108aa07b45c982bb16de2c545e08b27161202b40044b6f83762dbc5928b1d07e200d25b7c48702e6224a5b2c23101512c7e5ee823716c923ce5b182371791115627084d508f62dcc5b88b6f163e121c22a817311e5280e2bc8a0293d327a469651cf823200ec05251bf8076034a8d4c1bd037e07c403b80268dcf15a401c86e71a59465e11a808a97ff06f40df8bfea3170b4423e51858de6401a8bcc517038d44e60058104a22f156411e85b0a2273e0c1cc50bf972e0fec5c750a38e4e01ac05481ab1789427603b9116a12306f4848501996d208f45cb4be5968a001c582810f02162b6c0328b1097b300d45e2cbc517ca0fcc1fe8bd8978b2f045e483f717892f965f28bdca01b14fc2a080268e4f15d4020872696c32d845a44be587e22f927c8c03f230911660978458982306f40df83b90082009a5ffc1ef007e009a4ffc2bd13fd2eae0158031160d2e9e1a2834d07492e0e12b85ba8dd30e7c7c8875881871ba40614b03805e00ac5814ae5846216d2570cae507e62b825bfc357069a06fc0dd8105201a4312501c46d07a518562e08575083e1782105c20b0b3a16645bf420b980616845bc40fb81f6403c5ff40fb8ae603ec60190bf182103ee2b98615213a301c5c1804f8b824162003c0fb172e013c0038663170d030611b8b5c800f03ec5cb8007009e030436483fd01d71ffc5c540c1809e03ec5cb8007092e0d5c1a284d509c2195c5d3865d17462eac2b986150d02427431f814305a611ec14783cf0bc5013e07d8b97160a03ac027820b171e030456d80410e3f280c5c540c1848609141fd823d16ba2e1c5b4804905e22c845d38059005203041778b390dea05bc889420b809e03ec5cb820b0e3e2b6a105c04f01d603ec5cb803f16ba08dc105471f847a082e8018b68809f03ec5cb80eb0abe013c0148b93160a001c1ab83450d92406456d840107f62e2c5c7804d0096107c1478b5d16420f4c38f81fd0dd61b0c10590218a86178280cc03d16422d148bc8b110216406404e8099109940660dd86b1167205b4367c1c310fd1ac60de81bb02d1157e2ae855f171601345ae43c7840a0a3a027c0eb00522e4c07d8b97160a001c1ab83450aae14e42ba85770ae62e2c1478b5d17461b3c80c8adb009e10041e3845107921c9436286b10ace2e1c060808b09cb015c02a84e4878f2e5c56d840116ba40841e386eb03fa159c15d9139170d0f1e3618723078e022c02c8055171e434c59c43c7878e2462810cadb16ba099c13081a905de052459c82bb03fa1bac361902102ea2d1280ccba316ba)) (q (ReplayFast.packedGroup 6 0x336a84dc6732135059e0b38165004d0ad633882b4a30b002c07f517d999a12328b7c3630735299e28b83851f023de45335057871e415a5b7c2b116dd2e8e16d85771745454e1b58ee2a28b1e9c7bd86f4a2830dfc1cd4701870603943804f978bde0e0c7cb8b3c85430e0c2f782a0a1230e2c7b64c758482396a637d0910605317e6378c5f048231d2890c4df09a611ea88bc6a30ead41563518ffe9c3f387c71791931901387e82a823d0486387a2e4c5130b9143f60328069054940364e7900c8ea7058c3a942c986a20b2414850f59916398411a8e38a0ab318411b8c6c9a07151c82a43a987160ea259cc64702a2340a58fc64b16712b6e58f8adaa0b70e1482d50df85620bfa866cd4b02de3682863c173187137260e7806d1f1533c66e48cf1053a376a85fcadd171209145cc50ab86a20a3a851c03b014542767bc8690a1231684037822ea11b16a4306508b9ef61e9c3b050838706461a563c5f7158d2e5e1c08b96a0b709c41528feb01ba17a482d9178a0d73aa475286051d4d2e5e2f78b9720b73df47c9505782ce468a824c50f167941061b2867aa0470d8c4a05019a376266a808c5ef0bfe376a806c6a31bc140160a082dea00707fc1494ff38b221552088cb8f01c604427d5c31912553e462d58dd69dbf144c8a24b7987be128c74b413586fa2e3a098cb790f51001609a80050261340e3b08f7d0389299e3b08a670389133e26784dd084d33d67c9901122f130663508de0972f145c5cb4b9f86ca2e7c1cd4bff80ca0292088c1110dbd05760ae9194886b0f7c21a4be5836a06c403380a497bb06f41598faa978b03e45e24bd99f1602bc5c94bcf85be2bec23f427986a20d0c1ab827897930d441a182da978b03dc0134bb7826e009a5d5cdf11c2e198c7084ba385b60b74024821084f33f1c13c835c973f1c447c3842e856b0ad41ae4b9781c2071a5b1cb6305c12e1e1b98b869727073c7c5806d01fd2e3e0718515038d2e2e1028292970f0a44162c2c506b92dfe224847896f31aec1cc45118a22071a5b8c6bb07352dbe1c7835c96d317348e54b6584ee16e25b1c351052d2d76138829096af0e0c8b7478789ba1e1a1d3c389074d2d062c29116967b0e0c8d3421583aa085222cc36908b10ab604b82ac8fab144c3ea4ae183ce2cf2160c3150581082e1058ae09673145c8a94b2586e645f2590c03721f9237625788dc8ec3145c3b04b1580d6473a588c06322811ac603a86b0960f00dc86f484980ce2122582c38b0f292c0e76f86510cb2195c76e4afb809a43d2572c37123a528460269082903313b4291478d8a3212dc29a476da02a18641474761870a1a4a398c375028218e416e472d844241fa395c50f06fe192c8f3871f86360e7237ac51102a60712373c1e5094214921d3cfbf074d1b26285852320561d642f48f8120e603740e3461f8a4240a434945b9871a1cc22afc4c309820dfc32591ad0d2513960b0838f05fd11567c58034885f0d9477143af8bb60eba216c38f039d10ae01c85690791109660c8d03047a33d21f6c57321150f9634083e38a661a6a10ac1d910b9082e1fd8401178103ee036810481d70cc412e400996922d441f88b4c80030004004806b162a4612044c0d10bb900060008ada8013000456d800917361c9c38f8b8e80132e5c5cd856b23562e6c2b59041173615ac000800906ae0d341538adb171e2da404480eb000e00ec37985b281d72e3c0318b9f037601940338b1116ca2ce4218829d0dee2744509872b012e0f9c0a988c08113161c2c78b7880032e6c07d8001171e1b241fa80ea800300040448b9a836f077c43f40fb9736000400580070ad6108c81185430bc20334211843e8117002c37640898b2a408a000cb9b01f6000430c8b7080032e5c07d807b1736022c1dd8001005200c4017802d235218640db400181f600045cd86191715000607d8009173606fc000800b00a2108c5b780d9020e09f4145820a8003000404580fb173608541ab834d011210ac15242158002022c1dd80fb00f600241ab834d054e2da45cf8057042a01141308b7f16ae284210acb9b084600240de81bf16de009c06c810703de09f4105c6e716b900060458001020e01dc7f98b11021a2d12000c0fb01160eec8d480431642002404580fb0aba01dc00086c10e3a404c1e490cd00ee0eec8d480450aba082c03d8357069a10ac155909d04ce0ca44454001a3320002105c819025e07f20dbcb63164a15dc572828b042a0b44132408b81f62e6c10585c100122e6c0df8b8f00b206dc1f1808b0d821c7480983e50846036402380430abe2e2c59083c921be11445d1908d08a90f960048b9b04fa0a2c3b08b5c87c706fc1f641b780b22e6c0df8107036e00a401880d5084a2e2a0dbc10717362dbc0838583017a00240db8047008a157c5c58b5d085a035c13e87610dca1bac823872307c60f9482484070a1a4482216c4231735082e07d8b9b0416041c5c78b9f00b22dbc0148583017a00245cd81b7008e01145c58b5d0846035c13e87610dca1bac823872307c60f9421684292241082e10580fb00122e6c0df842f170e0fb601483ec885f01bc215c1151fe5082e07d800906ae0d341538b6900ae2e3c5cf876d04162c421f6c031005e2e2c5ae842505160362105c1bb022a040207dc00701f601bc5b484e5217e) (ReplayFast.packedGroup 6 0xc1c84a8b909647095412c866f0e362e645c4865f174a15ec32c8ba90cc62e543bf8b8d2002157422883c908e200dc59152d58a72193a969c6730ce207bc1dc857d0aa9301632c8c04a5a30f945eb52cf97be2f2c1fa8aec8ab715742ad8bd0a1830dc4860424f80d2093c05252cd85de10b217ac35105e94b2e2f7902aa5930df42859034964f0dac2e78b268db7142c27786daa58f073c01a52c18a320e2c0e74561806215841e452bfa57e4b0465a52c586a60d3417f52c39d5e3a8c1f88e94a5833bec1ff8f22a57f4afc66083f51e0d4afe1f883f9194d4af603280a2a32f00bc8cb45878b0e1a9a27ec4fd084d4aee63d83f118f94ae60fc83131c4d4ade27e8478a397005c8e552b581a20a4a7fdc0390ace3fec1e54a0d8ba22832959c4b30a49430634c86889d773aec2ee8673218147ee8fd839ca5630cb48ec517385620c8c8b952af8f0a4102956c5ed073e4aae30592a98ef21d7a953d0310a491e2628d84428e9b1d343c452a58b2a0b8a951c3110e31481e1b09206a543146c94fc6a3075d4a762d58de8a3b7141424f85208c5f45a431791da83930e140e4529b8c96124a94cc3830c3d4a1e943840107f63a1a7bbc3251eed1bd60eb86f4a40b0ca4902415d8272057276fc3831dbd1e3627b878ca52f0d5c00085cb068a0a52364c3850d911cfe287873e964f13bc59351dd80ea47720aac37f02a94a563dd81d90f614a4e47f81d911014a4616d905d05b1494e68092531cb14a3e1b5867aa51b005400580d8a517193c0ac52898fce189c3fe46f586fa1bd283ec07320f9168e2d18554a50f3a2c1fa8e9896c72d8c1ea5271a4de326c9388cb6a50b320463d83f318f9497e92f848089a31374268847ca5070dd434652818a1246ba93fc50906fe40d293ec52520620e7293dc123028d49ce0f79272a4f30dfc815527789de262293ac4bd08f5085628d82148277112c09d4b6f83762dba937d26f1dfa0fd478c527383e60a42938c3f3195149be1fd84011ddd49b61b29140a4d7172c0005269895e1f62933c4af1295499680a83d30d5615e416f502d8ade0f625b1c04d16c5085681682150a3640b44254215842a20f24fbc49f095227da164c3730591187e284861ea4c738b472c823518fd4986567866c9c4b07bc712525fa02a0b7a159c0cf004d04ee159813aa4b7496c0ef925d893e25d292dc49f122149661be839a94bb13bc276899488d311a452e5077923e077c47f4e6589de13ac4d34e2583e20972710c96f03be242a0dbc1b71c42241c0dbc1e5036d38860ec888898c715d41e94bb7807a2edc0534c5f85660b8233fc36306ca2512166c4b320ed0b16035803f0149090e285867f038908fe16682c4847308e4631823f046e090c62f4c638472091411d8c5e847f318c11e8e20847308e47128233047e317a712ce65046a324a11cce3b1c4a08e46344e23a4b2388c11b824318e5388e633823d1c4549667258cb7046a39b2570c51b15c21a2c4294b6386e6011c0258b629cb70d441a182e098f331e47298e5b048a31b263cd259190208ec63c5259847a08e473e52578a8a113a037c06d00de437a309c61310a6077c42552559f520e72929c29d1d5149462a285390c79337e66f827f1c59493e285837d0db7148c36d81c6a49b12cc335471986fe1c648c351a3a3463f8283cd04f0b2241e2925cb3d1fa22da2924cfd10cf90b961ae82e505493fc62b58ff0a48f15ec31f5185801a4612922c5ab062a38ea101c32f0406027412e52318a260394918520582be48128a5c5130bda452a921c4a72092192c2d59241959e19aa91fc327015548f62c89044a477268c44a4f9d9f3a45da91cc1f91b8119e62e78678a46f0a7473050bb80920a3a10cc1ed2176086291ac3650cf948ce63f8c8107ee31f2828c59f20a119e63148678a46317dc8bb5145870a45148c34b399f0e2da2396c38d04420e1428b872d16720c021d7c377075d48be1bb835ca45b0ddc2ed91ed1f7948ae110838d20b548a6110838d1fd53f0e1bf8fc2a44f041c2215225872215242a785f92325488e2a4854f0bf133d67c08f7919e9488634d917aa43f0d84907521d8bfe341290dc387233d268e09789a2a4330da45b44ac783de07c412f4a8d958e2a3490bc5ed15012b1e2f78ac69f970e2c7e55215856e0c0a909c38b24230dbc1d551fba3f61c3a907c37f240d4836387862b9ef2461a311c6230c5614da905c5950aa948267bc8b3c84c708a4131426d871a088419292091ef61e9c3b08f930c8e17a41365209864a0e1428b8ab9038a03740a885b906a21cb2903c3110731481615b872ca4070c940555201854e0d0c1d24f7784420e2c7bb4c6f8ea2058463784e4a3f30a3c2bb91f885eb0bd415251ff856e0d72022c2711f8a0a4402291fd8ae2084a8fdcf81157147e601f8212a3ef3f448c351f58ae20a4a67ac38519e947ce01e8144a3e314e431f51ef809a43ea050c00f002e02828f6c2950522011488551eb803e004406a51e9808a010c16c51e786fe3f6a8e9c3630501472e005814697470dd45d1868ca35b0b7402482da8043008400980d2a353145c1c281c4a2f30dd431c84ff0d192ae61c2917891bf237c25a84ad1571237e47a84ab11bd469e1b69062a347130c24746df8ef21b7a8ccc3df1d9d464e0f981f1054d336e73f8e2704fe)))) (q (q (q (ReplayFast.packedGroup 6 0xdc1e487250d8a016457c86d70b474b1c5ad405980b22bf211dc21f0cb208ec5de930700620d3c1aa8b6d047a2b7c36b82fe8477001401884db069e091411d85a315b21b5c96d45a38b464c1c57a45a3800a00c426d834f0dae16869638b46843f2b9c97a821f0b0700b4607421f95ce196410f802d1825087e338864f15ce00b42d08b850b32001429b8ae90e362b9c97a802d043e1c74378421f80c62b9c2c1802d000a168c10f471d8e3a2ada2d1c5a318111c6e5e58b2d160e1c6c377904725ee15fc2d0859916ee2fc40318ae31e952ba601889ef0a724bda573c6590a6e0014018867117ce2f1c5f6858325ea2fac5738b2925aa27ba573c67121862dd40318b070e361bbc8238f4b11962fa4571c5f7043d028601f82d1034a02840a54ad197d601de2bd80768cb31b0432c8ad10d97194401686ca95a3198c36046d7807e1b5a32cc53717f6191c32c92f525ad2ade6078bd726022cca4f7c049223d1b2e97a8bea8d8314dc5f3802d17f5198e32392f125ad19665fd8651181d01de01886710cde44cc03b45a38bee17bc55b43e586b20d1c8c74077a24218f2002c537000900b6299866f0d3500162d183e500ee00c49678aed17be2bec8f7901522520fe413e82bb081a1144574912508de2c2c596802d16aa043c0c080c7000a1b4c36545e5a5d62b9c1f98ae28b470f942d183fb07e6198a2d1c07707ca2b9c20085e517850f9603b803106b20d1c01f83e50b4647f410691ef042615dc32c8bdf17b61b048c780a88d8301a4033834f06aa06ac3608bb08cb300c42d191ef007e47f45c683f31731168e03b803106b20d1c2d180a902322e4432c83f3171a4b7c57d465980ee0f94032806900ce00c400d86590b762cfa32ccb91069e136c0e986730ce207bc32c8b77161e2d0c2b885550b2616445c089ef16f5196658986730ce207bc56881c30cb20a745cc8ba10ae23fca568c34f0ce619c41aa81ef16aa15c42aa8593061119661a78359054a0d3c26d81d31205168e03b8b9107ca0d3c033806906aa168c1f986590d830c2c17f4659868e0d5432c81ab034e2ebc3bf82dc8cb301dc26984df17b64b9c89483ad2315168e5cc8537806216ea1f2c03f00ee00c41ac83470b460ee429f85470422084c8e7829507ca2f6c2db8be717be0fc45e543e5814e151c1a383550a6e0f9480f8bfb25c20ee45c645a3806200fc052835909c619648e785a28cb300c401f80a706aa137c0f78027239e19645db815f025519660188359068e08341098577052901de03b82490cb22f2c124803125f22bea32cc0770bca19c432c92ff17a5196632c8651175e4bd45e8466395c617960188561a5f62bea03bc3bb0ce6138c1ad84db069e134c1aa81ef00ee158482885e500ea0c222f2c24d080201dc1fe8add03de0eec018835909c60d5426f803f058a08445ca86d7216604ac01391810b47045c05d4537a16606ac16e4077849a10042bd85770a7215741d890c5220e014403b806b15b22bbc5798ad10b0a2bac57885bf053a14dc9818af48a6f07b430885370df2087a126cb99049307bc2b8920a806309240188b9080ab01540bd912c849307bc89d85610af609241268b991712197c5d245618ce619c41dd85a280634bb41ee913b04920934591834706aa198c01883f9259e44a45f3846d08de0b7497e43c5868e0d3c29983a50d3d00c689d824d0492198c5da80310af60f12018d13b049a09243318bb500b22c6c5e58031078b2fd432a930717ed00c6018913b049a09245da82310ce619c433792470c7a07fc16b8451165a061c04686c10e3a15841e28bef081a179258dd13b049a09245da86710cde4b4c2d092ef17ed198e89d8b1b25a61684597865f0cc619645f692d918152cbe89d8b1b25a616841248bbb17792c6e89d824925e64c1489d8249171a2c6c9728c0e9637016489d82310ce219bc2bd930905ae2c6c89686c10e3a18f4228909e9637061c0bd8b1b05fa196459753098ce219bc9235305a276092498253078ce2430a982c65f25e54c0e33892fea6030fcc58352ff8b3e193a84fc55d0802427a97eca1125f701341ac834725f54bd6338866f25f944ee89d92f507c719c433783e325fa2e921f1c66f0cba2e541f18baca5fb0b4c923513ba5ea095c5cc4aeb8ce60d641a7859b22762baa97dd1250ffe0a5297cc57d25f21dac58552f986b20d1c05e8a9d05294bde338864ea5eb4bd45918264a5eb0d3c1aa881d0b260c0222dc51708b54bb65918adca41719cc33883bb24152bf60c3912c805b00ac0168afca5b315f4338866f25d949462ca8264977719bc32892d9177611b492852f3a5ca2efa978c66f07c64b62977c6550cb62fd45f392ed88da18f2830c67320c144b6200912ca5d70fec2008bc295d32f9c1fd8ae8a5d32f5c1fa8af8a5cb0d1c1a7866f074a1a72591c24b04aa2c8c97252e797660fdc5d852e586aa0d3c17f52e388e218f296ec1b7112a244c0eb8976a5af2efc32c8c1296474354125825516464b7496b52e187e62e4296ec34f06aa4b7418052df8e4e0a5296ed2dd17220fdc5ca4bdb97b60fcc1fb8bc697b72f6c1fe8bc2a5bb2e4433883f30c9e00fc88781a10a7212f45c6843b07ad2c8e59192d784b22e62591cb2304aa092c11892d6a5b74b1c5a152d98cb2195c5d952d78dde2dac5c486591752) (ReplayFast.packedGroup 6 0x1fe47fa84b30b96203c57942338f1e2ca41198c748cb3006c3c487f28ac33f8424f91648027153400986631171004e009854d86e20a1a009c54d0a7e177c009821100361fcc3df8659102e204441a856110662c9c2e78e31006a07e41c58f6d10451efe00d87f3092e1efc40b88350ac220cc277916507611efe29f85470b6e15342ef87f90f7e16b457c8eb0965f0e2c68180f505563934154834305de0e92578c7e31dbe1f1a417cf870ffa19f41b587c28cc71a6c00dc74f0a66006a2f2c35915e1006e3a7852f00362b942e5866f0e9e14a40008fb08417038c58f401b965e1d3c2a3801b002614a40128f9f0bca028c3ec83bb0772082a2f2c5470e9e14a4012853f0aa23e7c31f8b2f0776006c00983b90876198c41780a7041717941058fb0965f1d3c29f8551096e18f42948024965b1d3c29f855125c528ae2798447025e18ba012c02514551f9e3fe842f0fcd2ca672982371cf92c8e291851f006a125c32c4b2186923db258dd07124212c4e1ef8f3695fb329c57e8cb48ab703d42ad4b0fa4923e4a585c34305de0a92583c37d22dd2bf61f98cca95f31f0c2e787fc89fb0ef41dc84fc95eb06a421e420b84162fe2418c8310f752bce955852495e300141484aef87760ee45aa8b4b07e62d3a2f2c5e5259d2bb60028359068e0a42575c1e30f592ba61b28b6895cf13bc1b292c882970ee40a58dfa95c70f7c2194adf862218a432392ae95b312fc32c4ad1a0620e62565c1e50f612afe28f913d0eb52aee3ac8524900f141c2858806956f3f842599164954f13b43ee4a9fa2b219b2240c145090128f62f78dda945f07e492248259f52206a331c32b015516c63c5866c857f0dfc15f45a3813e06b21dfcde5189e0fec6f442db87ea315a15fc361241a483a0d4c3bd0772176c0688ff4834f0da47da419d85620c7c1c382fe82970eec70385b107e6385a012c0251f622d641dc8bd507762f840dd85470a7e00d41f985b317f100961aa8347000a1d3c012814b033a00145b383b917ae0efc59984810cc506761dd8be3069e0ee40d3819d25d2168a0a5c2e103520b6a012c14b08a2009400983b917ae115c0a38b32829700141a38355004a004c15f814b104a051c17042bf877200141a38355077e120415f82db145b1f641dd8be307722f5c00d801307e64ba487f8bfa857f00940098144829700145b3802500260aec15f814b166528ae1de83bf181a303c2734a1ba052147a418c7d103ae1ec2417c82f1066153429f83bd077e20d42ee85cd17362ff4273471b89f619bc1de83bf0e35203e2f687e2885310a401a471b83761c6a3b8c38523711dbe1268d808e9f19643ec47259d3638ac13f8cdc8da70dbc7a346598da619641fb874f0a8e14fc1dc85b31d1519663a787250da60eec1dc8bc31782196493487f28e9f1b4c1f883fd0a8e14fc1dd85b31d311c961dd83b925851c8674c83fd1d0d1c6e28c84e68da714fc38d8547077216cc369471da52a1fca38dc3bb1d2d1b5e74b86d39d4a0fcc74446cb9d120fd474b46c5a4de0fe420183ff1de11b061f883f71939198e22b82bf1049197e1fe8caa8c9b37d46fe83f518a9157633a869a8ab70e447c540098fb20eec1dc855b0cbe19342ae80088cbf0eec5a783f30b622d52326c64d0cb30ef41df852d0a62139a326c55b0776381c1f8855d1c2116c62a3853f0b65160e1588373230516061c881ce8ab7156c1dc852d0a622d2c5a48fb08abb14cc5ac855c8ac3141c418455d8a6614a42978b5b1f61156e1dc8dfa8ab3115c1e5453783b2225a271c5392041134e0978926821348ec50d40878212021a214c5190a690f966808c7f021a37521f1d28725090f1631c917287630dac2e784ef0cf90d6e2d785a9137109361268d7f09123812126c487090a3622124c47b233611f2122d077125508ee05583a5043f0dc434d41339bae09046e740a18b8241bc2ee407780ee28f42d48a2e80ef16ac2d78abe806313ec860400580621584002405997222ea42428b9480ab27bc85b400580b2093402c800500aa4bd48308c01181200b432e8be880ab0014830834f06aa2ee402a90d314ee0bfa02ac59f1809001603b85590b4a001401885bf0c0a1604050805907c62e3456e8b89217e0ec409985b10ee21b0c02a8b3b101e0fbc51687690c9a2ea2099c5810c0a1564002876f0b622d041228a7716d9016602c8b908143016481e8b9080ef01645c8824917320eec33984e306b6136c26981ef173a15dc8288ba90cc62eb432b86ca80b3016424b8077043e028402c84970a6e001401884d309be2f2c099847917ea114c515413380b2125c03b40a18a6e02845e58059092e0014269866f09be01dc23c8bf5157619842298653153e2ed45fb82d10e3502860508059092e19c432e865700ee2bcc605823d21862df2050c059092e01dc02c84970a6e134c26f8479043e2f2c5fa80a10cc22ed2050c4530aca001433780a1165a2c8439086d304762cfc24381330c522b2a11dc03f0062440a10fc21f1749028601889ef05a202842bb83e5154d087e32e8059843e0164360823b0cbe2eca11dc6c100b2087c1e2823a879310a43a743c5843e0f1211dc65f177d016636080590aba15642ad8bc725a22f3202ccad1043e0014018867109b60d3c33785830af644cc11d802d0c7a11445eb8bbf1666)) (q (ReplayFast.packedGroup 6 0x3aa57acaad0f812bce0008fc706da15042a9863f0a9e177c75c87c915e318a43fd4aef8022006400f80d3000d20ee0f981f506de49cc935835c904f209c314883a95d7176c1bb927295bb060c6114193832606140c781911859064e0c98c91030630ba0c9c19303023542414c82915ba05d40c08d2e95bb20a4617816d188120a60c2818f02f2308a14bc54f0a8207cc0f791eb0bba0a5a34fcf670f25193634f864c900720ac401810310512b6608388310f6d2b2e2428e068b6f15242a081f103de16dc11948379dbe20da265c1b90a2a132a562c7c1017e1f6a235c46b1b1a390a418c7cd03b61eaa265c4070995204e2a481f10aa64a2a3dac83107391ece3d986290f692036406862910252af615f87c8955b3764553c27f1b812a963db80e30fbd2a8e19f82fe9513088480e42ab8556013c1524a7f8d823262529c38b1ff1294688981c494970ac419182dc8d731ae41f583df157928b66f78de70cae37a250bc3910f2910e628683df087127a60a984a10485228e1c880f5039520e67c1903a906b0d8495148338942148232cc4990cb120c68188520905f0d948d0839a8f6309c43d8482384e240243d8c2a51f8a1ec414745c181c6076c8fd45998a321e5400481ce843b0dd4344402f805e08d402b89e904390a26142828906b9053e05780430011021e2cc8fff0b82053a029c07107d500ae029802b010d20862758520903f057c0b182b2902f15e434645c38b8602cc205400980123e320b3c00902cd203e0048bc484f3002413c404f8012013a405c009201518de0048636900f00248c047fd801241a23fcc00920b1053e004814e8aab00242aa40278012009a2c3c3b30b0d1fce803854308151fb64f785bc8fc7045c5ff469f8d3e314c1f88c508d3f0ffc1fc8df28ce73e9c4b6462f89e618ba2d0c04107a91616723830280b301642c28a4b0b9a29422c2c5d30b9e2a8a02ccaa514a61744556402d975a4b9401680591731115602b9196869f1c1c4a0408d8a6612f2016cbad011a2dac178802d1752195c5ca408d8ce60d3c56e802f00ae08dc2c28b47005a2e54201818f1b2602321a7c66f069e1a6c22a85a90a6610445ca83f707fa2e445c6806b008243bc19480a288ab1a7c2998b9507ee195c5c8830717510d3e2d084db069e2d1c22a811701523e9c192896c8b43136c1a7819f0b4119ce0028b5e8bcb00141ac8347051e18642f24059a26e2eb426d834f00b21654016911d211216ec7c5825b172a2e345a38add07fe00d202ccbad005a19cc83287e306b22e841a782a700b21f9e3f385f70bda2a223f3ca7f0bde2b123f1c6710b26193a3eec11921451f6601e80670332028a037c009071a09c41588faf17ba06fc94b91e9004e01bc5b947d1809a2bec88290fa8e371c6c4a042b38012032c15947c78f8e35f4627816f1a751f1e58c8c2d02da30f23ddc7bb114a0c4445147bb862e0c6c50b44d389a624723d8c0090aee013a1f4c00f07d11d3e0da82e7035d1cfe71089908e3b25042e889ae8e3724040ef89348e0f24040ec88828d933b7c7be903a8aa30c8c884454786320e7229fc48b1bf90eee1b08fe282ab0e3c0b083232235004e32581548013004c3a78009096e14fc68187f90fc617b48f387a11f0e1f9c33784fb0a6614a46038fb08027004c2a383bb0aa21f643f687e30d46193c3258b128cc703d43a846598c960f26287844709d6147c3ac8f790e8a1a4c347848d06760f2229fc0130fa10ee631384f30e7d0d5607a8391201106a61b0830f0731052e1c88706804b0d943be401b94362cf2004c7d900361fcc3a785470a7e16cc1dd83b900122bbc5b0852f0a523ec2004c01b0fe6004c0d4874f0976006c3f980130d3a002428c88308013002427b853f0aa200947d8863f165a0d541a38005145a0b6200dc51b0fb2006c00986a3029506a638d88308013004c0dd88310011006e0098acb0fa1004e009801b0fe614240d440138d921964009801b1a0641cc07a86630e3906a63fc87c7035248243ac41a980361fcc3d881a916451ec600986590036484c57a869a8d9306a400d87f30f62201c29187591ef21fe400987bb167a1b243e341a98cb2004c00d87f309de13b43ee81a90ff91f2e2458dd28f63006c3f986590a12004c40781a9154e148c3ac8f790f96202c3d887c690171964009801b0fe6142440781a9154e148c3ac8f790f96340c2a3853f0b6a2cbc410881f101617b42d58e128f972cf43e5480f8036004c34d92128f973b7c41c478f870e1e3a3e1c31f20391efe2848b3c8f630e2400987ad86de467a3aec3832595198e8b3801289fb342491b8ec089630e247f543bd892e147a010c5090a45004e00d87f3002612c43ae87ad0cc6006c3f9801309621fe43ae84fd00420ef41dc84410fc6140421385cb255913f6258801300361fcc27e875d95d61ec227ec01b0fe612c401085090f861ff4277836b0a461d6c7c3882f206e19ec2e587dd09fa4a22258c01300361fcc2589295165e1f8c3fc85ed15e21e943bc860d0b521f62258c01b0fe6004c3d887bf0ff21f6425887c30a122c9c29287fd0ebe1d741b887790d6a16a43e585cb101e181a3e5c4ff22f21a343e58621062e19b2408c5ed0ea91efe00d801315b21f623c7c31f2235198e00d87f309de041c00983bd077200843d88aa70ffa) (ReplayFast.packedGroup 6 0x1a1457a44238f7a1f343d581a68113180c044874300461f32044c60301121f34011836f03de07cc1488b09084647aa044c6030f9a008c1b780888c07034c1c987bd03e207bc3018af30bf60982301c0d310121f142a785490aa61f7c301864f0fd217dc3258ebe8f5b1eb40118b128f5b1ef41bf87cd06f21eb2589c37f0f992c260f981ef215a008a41cc8392035104e2f880e708261eda57cc0e7054309ac1504033815a00ca579c7bd013e08ca578cc1704fe333a575c4ef22ca45a256fc64b1bbd2b6621787911ef246ca568cd2306792b161c885fc957b2bec024847e955b1404346433986fe0ce2552c64b230e129c9204a898d020fb241dc25b0b7520de02590d8906315f44f7478589de18a43c28fe0904b0f5c1ec841d883a105c22e84e690470b4c8854813807e444202ac3ad04aa0152402c36b24aa19f23fac1bd100e4a5a3f2c88111fe075c48f422b871a09c4152822b0cde0ddc3f28807037a47fa3f2c3770cde0e3413892970572208a3edc50f25350a2600282888f8714248d84559806e1562360c3f90d810bd61a482f48f0f135c3c345c3870e1f0a1e2c3750789072628b81c884f30d2c13c441b8836170a172c38d05c91f066318b628f6f077c927467986ce19e221ac50d08691e1e2708786847f001411f427986b209e239ec4ef125d10de225847a88270dec26084c5086e104c39e833716e11ece56885208ef70ddc2ed916c8e870ddc3a181f303ea04442fe46e1834e1f322fec66f245d034e06981a68bf715242a085b2852f17dc70d40c3a446386c0f78111067e07cc0618023051e02249398423052d030e088869c8113153c2a081f303de0a3c0449272806700cc0618d2c89ab0d8c3e0411182221f3437086010222034c2a4854103e207bc26a88090ef608ca26ac6010f7a1354185833f022217ec3f292728bf717f408880d30d4610ec2a787c50a8217843e087db06c61e4c3878f790bf6174441b45fb8a9e15242fd87fb1d6d1b86370854f0a92034c40485fb0ff6376a370c54f0a9207c42fc86e1055203743fa87df1efe1eda370c019003e04142a785490bf21b822fecde10f66044406985fd101208ca2fec54f0a9217f43fa87c50fbe17c4760477b8ef61ef23d9c6010f7a1eae06985490a8207c40f7877b813e16cc13045b58b6a07c457c8e61046e3ad2300c1ef03e208c43d983a3208a18040f881ef1c3e06ac2a48019071e00d480387df16f21fa2300c231022215242a081f103de16d4822838f04671f343db81d70f5d04462a4854103e207bc088877b046216d430083a1046513562a4854109a91dee08885490a8218041d084d50f79180633782af9076008a088c37122c1034e06987aa81ab18047ca40d381a6035433781f303ea2014412811103760e441ae835f0f9a1fd47b587de822320c440987b70a1604441578a89154a1dea157c0bd03e607bc1578ac4951320c41b18aeb0f81044606980d5100a20c43db837d02221f7a418c0d30f99209606a80d3100a153c2a485fb0ff61a8c70d481381aa1fba402c7ef03ce1f32401c389107520061ba8b6e8f17113c60f47719ece1c7a07ec5a90f15034e06980fc855f0ddc14740fd83e607bc1b8828f004503569118019003e041c06a80fd03e207cc3b882af07122b643db87f50fbe2a947bf477181aa204c4018ae50b961fd440087710fbd20064008805070646e2401cad91005204e9118019003e041c07e839315b21b8206ac1070a32007c912838f1725034e0838011003e034c57580d48ff71f142f787f48dc31fd43e287b70dc21f7a3f2c5cb0f9a1fd48dd87de8f9346747c94797a4e643940754743a4d649ca31fc321151118f628c81ce834f1fec1b281a70f5e0c6c38c87e8834f069c3f444e589de077c1b28311104a3f820d3c7fb03e207d40d387b709ca455c0b0838f06461fbc18487c909de127c56f41a78ff60d941c9837d034e0c8c3e48af10c7a1fbc31f88310e8647dc33d47438ff613d421d87da8c7f069c1918abc8c7b077c2778af31ffa476a0d3c37d0ff6204c0a881a70fde077c277849f0485069e1be87fb0a92150400c85530c7a18fc3e4831115e2069c3f284b71dba401c76984850c9e3bb20d3c311034d18f63fd85410aa607bc55687e50c7a13cc223842f0c4e126c16f8797025a1d0a556c54903e2154c0fa81ef02820b6419f864f06012a9e5568cd9154e335a579c4ef20812bbe6608db902de35b2563c7af0f8a1c7c3878f791dbe1f7a413c4a9104120260f881f307222c4a3c5c3990f1619aa011c387004513562d98ac6804700b401140eb83e207bc5cc8b5f046e2daa011c02303e607d41b8835d09aa00042e5868d0a923e7c01181f303ea0dc41ae8aef03e207bc0758b09101103ae00c8119000d008e2a0855315e6008c3e08b2706da18fc00881ef003e03ac3fd85cf104d03ae075811901a52c9e01181f3003207d41ae800702322bba406c3151c4d1ece0f781f10b6f08cc11883a38a9215042da40eb99c609fc71a4023874616dc055836d004603ac2a085530c7e3b0a075c1f103de43d440640238a820044011855301d6419c31f8ec30f66352c6f08181191516de1d583a383e607d41d1835d03de07c458487bd233e0e8e1d18e250f7a38942db4b239c6a397c11a8c86962703d41524af983de38e2075c1f103de))) (q (q (ReplayFast.packedGroup 6 0x5740e3897482bb057425c885b22ae25d40f08892897326ac4ba885b09720dfc4cc85ed0ecd12e64ba815d09721dc433844b9a2ae224a166c2cd0971079e8498dde82bb216c0f38ab302ba079c5668ab3201a2aa41b0879a83cf216c3ea81e712e91f564d5802112ea1f543fb893e8fab4a7c3ea87cd13311fde1b18f6b13311f56276898e8f373dac56146b38eca1aec90f468b8bb2175c06943a38be245da0e3c1db122105760f389a8804300844d640f989f214b43cb402180420e8c07c885b02ba455c48889ab070a266407181c71d0507767e88e82838f193c3d084c51f0e475c3fb415d80420e8c42d915712a62444070810112a626642fb921c81f325d41d1802110b6455c1bf89991222144c07181db038e3e0c936402193521acc1c9868b071200841d1885b09de077448885091eda1fdc3cd873b02c20c9c14387510a3e471c1a080f901ee125c4d0815d004e04fc0d846b3935225d442d81e724da079c359468b92ea216c4a987d522ce0e8a010c68b183226a41d184ef07123db401087fb0eb51f5649f87d513311f7e1b587de8d171a6c34543a3935a224c42d881507451d9e4078f7d0ecd20561b281e113323dac4d547678ece2662409cf790ce3479c4cc42b98ce20ae2407c911171e26623f5cedf13310cee3f583d884330cec10c46238676188a3b4c33b0ed11a9e19d86a68d530cec35443a391260e8c4ba480b8b5219aa35ec38906de09c48508fcc874726ac42d83a312220754081899887470e8c4d581bb0a320e2c58292c101ba26642f686bd127e0dbc40582711f9a0b9c016835c90170dbc4cc85130716254c5c98bd916ae02d48a447378bda144c20391770c9e1cdc19a8b38901317347c4860b066e0cd47c748079bf620162998df487470e8c4d4468b8bfe1f9c70d43a3935a0e8c42d868b10091ace27786b2900b13bc4ba880386ca49fa359c7170e760e7c4cc43a3874626a21dbc3b724610e8e44983a3135a216c0f185090dc21aca3c2c3170f090e8e4d6885b0746224a359c4ef0fee12cc35943a392a613bc0f183a313311fee7c387f79fc225923fac0dd02a239323f8c2b118dd1e3e3c7907d0b85145628a85f101ce3e7481d47ef8a12101c81d80e70bee456a3f5c00f089d12e625c8e108fd30dfc7b48b3c8b6f0c6c2db47e18bee3f0a3d9c31b0f650c26184901a8fbf3b8c7fe88268faf0dec81a47cf8bee49e23e6c5ed24f11b6e1c080e70db51f1610690a715791cb615883210e591ef667a870e8f731a648bd47af861249b23a5c5a90a4d1d0e32d8dde8e1715e41e946e1863e469a1dac0f11f150cee19d83b48d5b02749028097004d1a162448ef886770cec24f87ea8b17173c402455584d6007a1dbc6b70f4a3b7a19dc33b0fd503c607880ed004d07c61c881f103950ece078870a86770ecc19d858b0e921e8c1db44358c961eba1dbc7f70c963f3c3f043b5876a1fc219dc3b706761b821dac3b50fae1fac3dc83850e850ed63568555160a4b0406e81510fd61a143a586b70fd61f5c1da84350fc11ebe18b86688aab143c3f543b7876e0ecc1da850f0aa90ebe34c83ae8d5b1ab43e747ad89f61a6429a47ab8c723ef23cbc02d09cd1d1e17183eb0a72002c1eb474389461b82356c6ad0fed1ca6020806b01451ab61bf86ad0fc11b861db83b30dc11bee325917d230d1b8632591870a1e45f2356cfdb0e721ab2368c3830b911ab628983b3076a17b42194685876e0ecc32584948c9f17b42e4463786ca206a306c4f50b9a20ba301c6030b15155635685548c071d243d1833c8aab1d1c2aa46018c02039407089f28c032a0c07189d48bf7188494745df83e2074a2dbc4b324f916d68668c8a8b33166478683f51e55166620083fb1df5162e26184c10aab192c24645538bee17222a7c60d1faa3e4a2a4cde31bd20fcc6f2454189f61a32215c06307e2162c394842a89ab14640b381ce84df107c631424786c60e5a089c38d064a09ba03fc7790df61b442d5807f02260c748bf827f048d108e0b08751035a03b407881a687470e0c2fb902a874309dc05d439986923f22184c7170e761424277852285f303d415442b3a3ce17b48ce424b9fae3f6a115c24b10250046008822a855f00443fa414f8022053a119c011103d021e008808683eb00442cc406f802201ba0f9c01105650026008800882cf00440b341f18022203a0f7c0111821069e008880a8223004431b40eb8022201a069c0110aa9009e008802681870a24108406180c24262011c2f90d1100462fd801101d6034c061823100460ccc0f981a716de07bc0f88110834f034c06180110462008c199854f0a820dcc1ba81a70bbe2054415882d0b9e00440f881ef1d6238c411b8e5c822308cc82240c38186034e0f8801103de16da061c0d300470044118854900460dbc3cb80c281a7034c3e640c381860e8415740d383de07c4069801104620e8c70f40d3834e00440cf81f103ea180418485490aa6193a061c011046215242a085b4811313bc2578507157d007e1c18f98803304641304011811200440118b47055e200c3fd80c2802302243d6842300221f3437087ef0e86006426a87af06360e643878f790a121a5456385e9232500661c68ac680231f34008801f034e1d0c06980190876036200cc1a70032001c3a1866f03de04447e38de119ae) (ReplayFast.packedGroup 6 0xa2c1304a89a41a45ba51ec26917351e6e3cd82e291d70edc45a4131826246ba28acb8111dd006600c889485670ac417040198a2a006444b88eb0d320aca475c69922a9006600c88971112223c5c0888291d30c6444048d5842e4692011cafd108d006644b888d0a2a0064011476d9bbe3ee470786571c290f0e1bb868d22f247b2164c2c923d90b6e1bb85d90ada1a3200cc019078622142d48dd705b6164451e43c3a02222f216dc3770b663e7c2ec8540803310fc299876d07861db400c837704e22d5446a888b02320b6c2cd88e891ab2d141bb82710cde3f141478a8911aa080400882cb17311db600c837704e219bc3b685cb0bb2175c54480010b6617e491488d491d3045408c82a914ee0b6a46ac5bd0fdb2e6c199476d80320ddc13884fb0cde1a347e2829101922d143b68b9b23d91db62bd81ff0c8644ac205852d207d00661bb827116aa1db400c83c38b76164491440198eda14e4138837709f60f0c340847f08f200643f68225851e0454008401984e2089446a828b003123561478fb311f11e6e02988e88edb13ec3b683c389f60f0a3b6c68116fe1a2a1e1c27106ee45e43468fc523da04542dc42cb84e20e343cd402380460ace2ff88e31c35008e28a843f09f609c41bb8fff0bae172c344876d1bf6008c159852905950ace44583c311aa0acc47542cb96b219bc234840b01de0042011c4fb004609c45ac83770d1219bc29a84d705962e6c3e942cb84e22d641bb868908f60e3400885fd022a42ec165402384e22d641bb8fff0cde1a2c1c6802294ff49c43628a7e969f0ffc78548e98b3629dc15448d1917646ec460482f8bfe20262f78ec0856716a41594515912a22344178897113214542f185cd1bb11cde76f888e817f20f405f88828a2b223444b88990a2a1cdc44285ef101221fc06e8b048a2b1cdc28a88d091c717bc5a748d1910a2e5c41e47379132234443f8b0501ba1cdc44748d191a2226228ac88d112e22644718515110a21fc1c185ef160a239e44780dd22991fee44d8b051182037428987fa8a2b226447188850a2a223a471ca5b10fe2346138838919ea1e4490c86e1110d1b4620386d08ae72c9c1a88572905f20bc47388e911a20d94471482f9132225c27a85cd11120dfc41741dd83ba48623dac4b306361ed23c2c4a10f092bc65788c6a906714144194bb386e62dba166c51b05992ec64b2812f13412ebe13b8b9a971b0d441a182dc8ebf2e343af47858c961e125d6c5af1c950a0613582809753192c94c49e9870227a2471cf6b11c52e967c383b0850307e41404ba18d6a49323d9c50906fe1eca4fec9c90ba627f25cec37f22dd2e6e1c6905e973303bc0798026972b0d9448b4b91960e24ca5c7c36312011eee1998df10c8b1eec1898644971b1de48bf4b8983b2240a5c3c0dd03912e1628386948d1f142450d868e9523174454849cb813609823efc5070fbd08262e685d11395034e075868b052a0a4c13a87fd0412034a59fc51b087927462f6894e918717b44e845778952230a209c04b167d064e0ef8412818715dc061418b8326062a2dbc1e50b6d13561c784d497030d8c7b54a2b8ad63fa224ec49d145504d60ed81348c7f09c42dc4565871a18fa2acc5650ab11e1e26f8786847f3f341388389252e0dbc11f4a5186fa29421e4c49907912bb65768b8693d307644f4406f86e601ba573c1df15cd2df606e801e96f313bc5bc4b7b81ce1aba5bcc3650f6712cc3d94b7786ea04443444b758b9a48d25b9c4ed12992dc6276890a96db141c4e84b6b84e609d42054b6786f645ba5b1d1e712ad1f3e27687ce90f700f408d4695870617dc50d869490e321ec2f78870955f17bc5574b6184be099401f80a296bf2c0c79e475d89da1d725adc36f24352a6e069868b15352d5680a876d052115ce2b982e087cf163c1f342b9870e0ae258dc36f16351a0e34185d7183d08fe11f828e969f17b44604b4b8ad647d25a4c35102561ff25a3c4cf256d2d0e00e8144968309cc05d4b3f9f0a41743464b3b808200f423d4b3994ee494440ec265103a0972599ce2d1cb208dc7524b2f8402405a596c17b1849062e8438c25189e062c62a427b8a7209ea594cdfd1c120fcc6fa4b279e8a0a4a589c0e101ca227a561cac31c2d2c26254897295fb234c081889c957f2bf455f89e095fb038c07289cc8f830f4c2bc87c095eb12bc254898095e712bc4c44acd9f06481a563c4ef12f52b16275897295870fcc7034abf81c229b255ed12905252ace1388ac4956301047c242db95622acc1f982da956737fc2008c52956337cc6fb83fb18a12aa6020804b035d0efe1df80410a912a6e13a8294952f0df49034a838c5221da11cd0150ade08e2416c295052601243fe482b8af6098240fc0b70815206e54280e313ad20565588a9b0c4e2a5a407cbc9051d1fee2f691768fef1ff405d45df8722177a2ccc59915f91f563b286bb240d1e6e15b85fc8ee3028c887806503991d9e1a58dc90ff919c62d4803489734aa47dd4441895e147a03fc15d00421a644d4802102ba0dc4143885b0972216c0ae802108820dc41c3893f1356224c959875f00fe467c49444b983c6224a220c15d00421a6425c89cf04e23f34192922d088112e6010815d0d32216c4d491671356254c44987bf03c640a495941c794ce1d620aec85b0972)) (q (ReplayFast.packedGroup 6 0x26bc4aa892b248626a2319cfd51f7518262ea804f014205ac1bb801101ea03bc07986a325ba0abc3dd82cb01d62cbc01340b989ce1a0c05c45f996d6139a2eac6a3135e20bc4aa45c782c6057c07540a1814222540278377050d168e12e91ab04cd0f0e27f83c28143013c94f80a0872b2554364899a86f7171c3fc42e586822a8a15bc2b702724652027c04f135d098e84290f30235013e131804e848b16ac18a824485b30c540fc85ab048907de1b8921a82133f4c17782f880ef01dc0c68177188d01de64a81751b49013e02789cf03ee01dc1bd834e80ef0b642ad84d7114603d40dd804f06e2418c21e85010cde486c1d982e502ca0bbc8e1827703e6009c17c811b1fba413c01e804100ee12f423d88df166604246b2437b809e0dc490d81f7009e10f44b3850106e2470c1ca892b1fee3f4c1bd8632872b22ac7fb88ef0bda3f4c31942d9809e0e5445b8a4707060b621cac04f087a14041b8921b23860dc490d8967125607e47fb9079010e38ca1bdc5ed15fe27c217ac09f1f490b661b8921b14c60b6450441f783ee273c02742d9863a089e2d58aa483ef089c027838b06e206ec0fb90630ab603d445184cd05ea0bbc90d909b05f224ac8e1923d0bf109b625388be844f089c131c54d009d091673e91471c4d089e4a08913009e273c02781f712ce09b444a8371044e13fc8e192391255089e0a489a31a7107de2ff8ddb010f17bc90b404f92ee26bc4a0804f2046266c1bf8fdb0f521aec18d91b4809f0914043804e82230dd482a4087914605442ad850301ea0e4c811875111ee23bc1bf8fdb0f461ea43a486bb072e202c07a8751119d013e088837f048a0e4c050850120460e344f88fdb0f521aec1cb830b0ff6276c0fb8fdf1fba1a8c1ba80871ffe013c80e41f78222089c12288a106fe0e4c05089f10bda3f6c3d287790f521aec81187fb13b61e8437f8375072619bc35181f7180e28f2122c227204622541228751071e0ecc0b080ed04c60c8c09e85a30fe1098e7d085030ea20374131839506f60b6459e8a8686f71e943d487050d761fec1508a6485b30c444594263a36a1c3c381871905422a1a122c895044e04441c980a12046274c2f7826b0e6a276c16c86fd0e1e1dd40fbc32306ea0dfc28083930d463ffc1bd85cb0baa091430491d316ee027c2d281f704c51cd64e9902305b21c3c39a480b8d461d5c55088f48a2b128c40542278222089c46480f50ea21452113c111044e2322463c37f151122ce8248a64844f408c4598fa10a061fa411348b3918e143c47b40fd894603f2088c393014222cc46b839303824b7481189a911b20dd428083930d463ffc34487190baa04441858fab045a159404f88d091b326a441a896691af408c7b5899a916722cc4aa48c78fd2231a468c59304c9233e18888cc91932e044f842ad855a09cc09e47398e722b8a45fc64b1a1a420a45ac0ed013e04f40d648b3817e266a458c6a1105d04de7d087510a062df2050c99112ee04dc00c88b1014222cc33189f89167198c4fd84f516ea0b643c840a1935e04dc35088b309ea17345ba87911ef2479c540880901423af2459c82f151d22c609b89af136213d42e68365161e17b44cd463383f238ca09bc977003226bc09b863306fe22be00880dd2296266a319c6a3026e0ddc31989131f4213347ff85cb203104de09b89ae8e3b03748a5463386fe25545de899a85b33de48f389f0844f2e0454040d3844e08a406941378e3a4062069c32906ee07fc1588b2505b218cc09b80d2915b024c01343a381ce0e8a446c6bb0ff70c44123473586221e4a09ec137027a009a00cc019087d1b4658988c101c6226a293c62906d22b421b5c36b1105006600c88950a4e07045828a5b14a6037444b8843111a238c36887fb0e69210e287851311d91fee19a8b448e6b2da492587910e6a1fea39bcf131e920ff47ab4527912e227c293888d10fe226439b86e110851cde2e684f516d22c3c3c885ed1ef21cda293c88d10fe238c1c285271109227e1c38ff890870da444346d191c623c436888c88e8313d45874737913e0cf447645c9840a009a278c5990069101e1358740876f1e447bc873686f70c641cb41b9837213c205fc26b0a2e2eea00cc88d112a006405f837b0b92211c46c840711a60edc2f685131176285c06e91770d6e1e943aa815c8b930dec44a8019017e101c52d88bb11b217bc4698edf0f4a1adc46b8ae3119d0dee00c8895017e225c203837b0b920e4444245c986fe1724303c5ed111d0dee203837b0bde0e3c2e4c8e70f29101e47988971112101c446836516d21e447bc91e7111d101e4448899111a181c442887f111e0df420385ed0b9219c606e80108c0f0dec2f7887f0a4f2ee444740bf912a181c44b888d0a4e222405f8a1701ba0dfc8a5888e817f02fc42188eb115902fe2e885ff11a2035c05f85ef19c1149e52d8527116622fc13585ef14b622fc1c788e50f2a143c5be45278a4e296c45d85ef070622bc2e88fef11a5149e52d8bbf0ba222b445a8edf0f4a1de429385a91161181e446889700322f0445785d111a617b444e83851fb61e943bc86710c0d2f0644185d1177f46ec4474bbd8bde2ee62038bb8977717dc073801e8d3f0d84188869e95c714342038ae29773039c2e44bb78c96224a5dac4f708f92d168a6888e95fb) (ReplayFast.packedGroup 6 0x1d9435d821316ce25c2109c2bb01fa2bd42bb838111921aba0e3c2bb01fa0dd44058409065a2bd415883872436071c27484eb10422e8c49386210c96299c2d587810cc9071e15d880b070e0ac457a8409065a14140e3412b857603f440585f50aed03f607e822d0256084c12184cf9176200c48b4243878a1022109c0fd081204ac8eb890681fb1024116824304260df41e2867f099e45bc3878f811eca05442a886470bf613bc457873d24ee26cc18c80fc8bf708b420483230282084c121837d078a133c8b787111f0e1df424b8af30bf62f3a267c6c5127e246436085468427102411691d7078a2b1c10991db12e9084e1098408895312bc4c3424388121e24101c32f0562088490287530406009c0778b648427084c3ac422d8a1204ac1168243138a102441387591ef2271c3e191d71379090e116893d09d60e14267893e845b04ac12188b3045a241c4fb812b1169090e121837d095245bc3878f790f862682121c243045a25ca30fc6e912e1090e275840923ae102458483850c3e090c32381510aa1084e1588323042512a627584a90ef922d6284837f11691df61b1877c91b31ba44cf47b1895224f2362c4ef128908b68eb840883e30ac43a9813d02ab06fc5d7412b881203de158816102aa0c8c3a9907f045a3e843a884d701ee04f40d6812b03e200fc84b82de8d831c5c39d91da8813146c46e86c0819709dc0778409019602ea360c4bd1ba910562e684148cbf49c453f86c50d82197a366cf5d1e56122c6de43c782e22cb217ccf05091636a2074c6cd01d109e607a839114ee0be41528fdf1fba166c13c42b581ea0e440dd827106e60d5406882b50f610b361388373078d06de08882cd139e06da166c9cf05992116368884491af13bc44c48338a36445a36dc4eb0be90b3640587fb02220b3441986db10fe127c01288988db7227446d86db11a520ce46b883313d213bc4d98193133d20ce45d88330eca1aec80d891691af2b1c4f48906859b146c35182cc9017273c40542cd8eae0b32468c6c913391dde3bb83b0915b026445648cf8bee17bc4f948c981ce24ea45fcac707021abc0738970896712cc44448bb89de245a45acb8f206522ce275890e915f13bc4d648ab8132009a450c6c912e1226e4ba81df122121ee5c2890c901726ac3fd880b12ea064c4cc482f8f5e26ca410c4eb1349202e08889108faf0d943eb44b98be212e23fdc577128d1fc604f91a48aef15dc89787f08ff3146c95847f182221fc43fc84ef100625223fcc5770222256448192670a160f143ef85b712a51fc648181df12911f7e27589508b3b146c2ce47b5a062151a2bbc577128d16de50d833c8aef04442bb88851712240c259838705620c7c5338aba838f071c290457782221e2428d857725ba252444285b70a160df45bc89588b6f275c5b684ef0f6915de59f851b25ba16dc3d580d10bb63ef480186210aee2214481850b12a213ac3da45778aee22ec5398a6f141e1424410831d0b562a7a2dbc51b222e15dc29287650d7625242db8b07126116de2db889a804b13bc0124577896615da2eac9d10d1d044608885d5128e25241c58f6f12ae253c48d85ab1fb2192c4a947b38a8a47c2088c1110fbe1ecc4b085f71dbe1e943bc89690fe20dc47dd8fcb12391ece59f85090fbe04443c487b306de0e2c1d292130a3603444b08edf0bee1e9c34d90751f7a4ad41d6811b01ba237433447b392c225944998edf0f4a1c143d187490a12221c4b484a10542192c3d947f192c225944b585f7093e192c277868e8fbf04442ea895a8f671a5406e84c3236e39323b4d1852579078e44381e310a11d2e4bd8971126a1f7c4b94111822217cc3c447338bee2aba334c73b0e663dc428f46099dbe1822088c5d5139e222459f85090a3619a4280811112f2172c5ab46698a1225ec27784b3003625e2315c64b135518263df899c8883141c22045d58baa251c2ea896112d23b7c3d287790e9625722fac49f175117563c485f5167e17cc2ea888503ca0e4c28d911712a213ac3d983630b3a24c22eac88503ca17522fac51b07261a8c2ff88091d8217dc4ce45f3871e0ac43a8832302c231bc1d988b48bbf059409d45d58f5e25622cec5010bb60442267d1db0c561d6225fc48b1c0d11de021887a872b18a433487810f061d147c391a2859317cc2fa87688447057c90a4213871a299a075c34121b9028669e8d2b02fa3092039c04b07ad013e00691388013013c1bb80730bb63ef407592b50ef60d2c00482d307490026027807301d61dec139834b06ee03442ed8fc50a022a342ff92b51f7a02840b5821321f20eb408d800904460c948f784cf24e9088e0b584bf11be35a465d81811c1900260a4804908ee00247fa84d9039d084e027807301d61dec1398fbd0bb64ad42bd837701a23f1411183ad0236041400583250425088e027807301d61dec1a58377074903ae027929f00e7013c1bb866f0c120e540dd85d504e2052c07a839115660ad43d882a517ba0334075859d044601cc34585df0592133494145d58c12273c2ea47758bde18ca39ac18918951c0e0668b8a872b182402786fd139e0e5237ec66f00223ebc07982ae872b02840b592dd072a244a304c04f0c121bf407a80108dfb18244c8804f135e244c1c288ae8c130284027860906ee486c1c383a50616))))) (q (q (q (ReplayFast.packedGroup 6 0x22c20e4d2a1003503f63ac8f7900522cf44a440e98aa203f202fc01b05761544710859d12f6077c48b401b803614744a2801f126624dc044893a803703a428d801b085e006c0fb80e88037006c0e4805f003e08b41b384af095224b439e892f0b9e0e0458744af806a261c93b851e8953006c00f851b095228441069147041e43cc0058539200e1a6c2cc44a9803e03a400d822d0b7612ba116c96912d62474254895c803703a40e4801b003e0dc427f91c3045a16da257c1f9062a3fdc4c385af064e38ea116c5bb045a12bc4968921124a16a40e344af83f23fdc4c384af175908b62dd84970baa2484492822d125117567fb8987133a26ac116c22d07be180a2dbc96912ba16a40e389608a4b470c292421383f220320e4c0e90392017c48a80e906e2486c00d84ff01d20dc4109805f003e470c2dd8ff711fd14762a680e88037006c49e801b0baa14742db850b00361ec457589448a3b006c2ea894301d20dc4074801b0f6218b4193921b20c6246428e89308bab007c49945b780be006c48045ad8b56071a2afc8cf1185154e3c8916a8a47337c753401b95ea006a28fc6e912fd13ae2f689608037006c07481c98a3604ae34d923e815b3e040e4401b81d20dc428f801b01d2007c4d2862d064e486c49689870b7607e418a85af1c76429c773401b8a46142c0748371003613b42e8812b16ae0c9c90d90631235006e28f80e906e2007c00d898d0a020c9c90d8927238616ec517401b81d20dc400f84eb064e486c831801b0b762534056894b123614042d48315238914962dd8ff68a3f03a400f896912c60dc4275851e8a47017c074837111660c9c831887b1205006e284801a8a3f1424193906300361fea28ec3150b5649843df4507a31a1c3a274d13f036513961c2864e895316b43bb42b782be0ada24cc10312e10f864508948877b1b244bf430d94ba200c4ca429b8a160a6c29140e9877a4974074413789da187a074c3bd01d2017c09b40e981d20ef492e40e9861a0ef44bc850b00be0a844b880e9098a17b43d280350d6e10cc1ef889a861b0ef418643c989ca26ca1dec3bd09520f221dec3bd07c2007c499893b08470d847b543e187920f841de8b070e1e3de474184af12fd0f8602f8915077a0dfc02f801f120a0d841cd870f1ef213a21e4c3bd07920f8414d852487c3007c9538b9087930ef402f801f0a4a1acc48243bd83be017c48a801f01fa146c38d890d07630dfc7ed888d0f510c3602f8906854303a44b887a70e7609aa14dc37d0fa9084e02f821284d7141c28f4213803e241209bc1370a49080e1ad8908826f1d647bc80e881fb256c0ef890481d325c44bc8e83120d017e3c4805f0cc624fc4cc80e912a5017e09b805f0cc603f44b8893501d2252209bc137106a044209bc37f0a0a228c0a8849f230e157c50d40fd8ea20ecc0b0832701da0adc455842281ef21c42fb85ed10e503a613585f7026d017e02f878909d6265c73280e90a9a2b12074c37f098a1d4433180dd0aa61f7a067c5ed0d1d017e02f89a51342127c4d085090a3e1d647bc8811132d017e02f838b0a36033a02fc05f02ba1264284851f0eb23de43259281079225c2067c3270475017e02f80cf0cc6153430487a11f0e03a44d2893d0762269a074c6090f4a1c143d08f8702221d4406e9169128a0a844d940cf8cc625444a9849912a6255c32585d480bf198c088875102c2037428480cf00be25ca067c50900521e943d387a90e0a1cec35d80cf077a0bd2067c37f06c20e5c186891b125a0a8448c40ad926207e448d405f92e2252434a849912e900a63048b63129d007e4e780fd003e00a4277805f11ae07944bd405f9066007c07e802909d622440f289cf1589007e3c482bb019e044407e802909d613bc02f801f015a1fe41968b210e6102b628d80ac803f0aec40581110aee03f4014851d09d6130c26088b3127a09ac84188210c961e8c2f7874907c2007a02fc51b0726077c02f40cf81fa00a48eb866309d613bc28d805f03be2b14056d117158d017e48b9117121d00a64e7802901ee2b8407e4029967e0aec07b81b70a3603f44e792dd01ea228c065840d020e0a6c10981670052033c25e88dd21aa1a8c68f8ce91e4602b402f80e881ef080c07b82bb0aa3198c088420381fa084c4e782bb0406496c43d85768407273c07e80f70426080c83b851b0d4624542d5854f8b763ad2290c37f09d33f6c48640f781fa0aec4e7861301ee0442220c64b1d5910be34d88b8870317b449242438bda25c2109c213038203f40ef82430f4e1cec01a844112e1090e19e8974842703f410982bb036e44040ec88810a6e16ac0e3888e8427084c116c49f0a1616da109c32d0576469c40541c78bda153a095c5d10ebe147a07ec2bb01fa04440e38213117604aa109c2bb01fa202c24f822d09de084c0e382bb01fa15dc56386c516ce1c3c7c0903b133d08b615d80fd1016141429087650d7615dc1c086af01ce084c0e3893b16ce22fa0e3c409078a071c15d80fd1016399424f8213057603f42bb81c710161414290875b0eca3e1c35d822d16ce1d2a116c945127a10bc49a4213a25e10220e3c2bb01fa202c08881c70aee1b6c48741c7857603f42bb81c7042613ac562893d16ce1c3c7c0903b132d084e15d80fd10162bd40e3857707021414357852101ce) (q (ReplayFast.packedGroup 6 0x34c04480cf11250226125888f011200d2069c0ef0712092c28d82150376034c0f1801f04e23f348bd8aed20ea2cfa069c1370a1213bc33a80d3004103be12580ef03b206dc0ef81110325077e077878512a6478c3c88f790fd506de12580ef036e078c09bc675026d03be442839f01dd059e1c080030496146c57092dd1112077c4ad878512e904de3c2802080070e6400141098e660eda05fc4350f021e0c7bc870905861a4a001c24b017e21844bd8003167e04dc0ef899f0212032c21188a301ea09e44d683b302ca059c0f9898902360f7c01f809b052e38aa084c99f135a092c00181f7026d02fe20483710f122cfc28080bf20c6072400f81e9114603d41398965061a26ac90d91c302123fdc49442738f1207a41f0855b09ae03d44518b3f0392007c1b8906301961404001851b24360ecc0b2816705de470c08481f3097a046c5998b3b124e196449241e986e2486c1258003167e0724383801f056a12a41b885010a36149421740bf86e2486c05f81e91356254c49487e70c661efa0f4c3c90706033c0f4811104e60c4c113427383ee249205fc24b06e2486c00181b7167e146c254842f04e61c1c05f8b890eea1efa05fc00310fe221405f836684e70e1c1b8921b01a2176c7de83a50ef64ad41d68273221644e408d440990a6092c28d800325ba12cc1d9897512e225b41f583df0a361a8c25e8f2283bf000c0ef81b684970e0420441f18cde092c0f844239146156c26d81bb0d790f8625080ce879307dc4a743b794e617b4536439f89de0da431483b70cf50e6608387888703000c3c443678006223a1a8cf7b0f4e461a0f8c373064605540f882b121da1d4c2e4430d802224fa184c75b174a24ca15ac88703b22412072c81b01ca03844fa40e790ae039c42740c5818a0e62150c59702b1072e0338168826f04dc44c407187d6435403881ca853704bc4b94297928a25ac0fc892e850340f41f5823f80e2046a116c4c9086507de2ff81e903ee033c25080030a3608b44ac869b0be208fa116c5ff03d2033c08880030942146c1d9822d0be20a041b8921b097a0fac2dd8f1d1e760f7c7f242818006146c351823f897a3d22116c94906e217b418b864b24361d5448d87a30b562e820fbc0cf03ca04441bf81a90e2e1cec37341e9819e04444ce8785019e044459f81e9136625e44ab83711dbe1e8490d86ff125a0c5c13686211f7a2ab44a185cb06ce0a020f4c505061e0d840f287e112ad033e00180cf0222221c0efcb3f056a007a0e4c0d10bb60ddc7e240cf906a1414001889711122edc24f888f019e17b47e784c30f461e9c3a486690fea123a0c9c0030a364b744e78904826f076448b40fd81a208fa077c1b7110d034e2b0889880df233c2af89d480bf09c41c680110bfa03bc07981a70e9d009627f847d082611e200dc32300dd000e00d9167004a017c48389790006034c1f0801b04e21dec09b896e81a72b1c30f405f804a198c4a4897900061d743df896f0f4e072439d8971158e0e7a012c02500be034c48a83c900be034c48a80250006006c1bb829b09da264c06885db1f8a255c1be899d159a40ea069c0d300be198c4ab80030a361a844ce85ff052d034e02f80030392264c33189570f9e267202fc003004a017c21180fc80bf000c012805f05360d8400d819309da142c28d929f01a5064e00d82710ef613b44c586711efd03f63d7899e81a71fa44a6405f8006034c02f84ef03ee017c2768003004a034c0e4890b07022dca02fc00301a6017c3e68309129d017e07e800301a6142402f881881fb000c3e681c91315034e00d82710cc6034c5b8877b1175034e33180fc804b009400180d306fa20bc4b4801b0326264c15087fb0fde26720c9c37301a2176c3d58fc503d22084116899d093e2dea012c00301a6077c012850b10321d6c7c38ae909da2362012c1df0006034c0128ae712d500960ef800301a60c343fd822d0326267c24f802486130c244cf430d8006006c1388373061a034494b828f000a2e6a0efc00301a6077c1a8875d0ff50d4600180d303be13b43db80dd0022006a0efc01b03be257c15087fb0326262a150c6fd0035077e1bb850b01a2176c7e287fb032625843d59003132e24943da882681a7154448a890503be08b40f4850501a622ec3eb891681a7077c0f4822d0a0a006c150890b10321d9435d854711fe034c1a842a181a21eac2ed890f2006209c48684b911fd077e267801b04e21dec5b880fd8f9a2432001c003167d03a68a5894e80bf142407e4003881a017c00184ef01d2497415040e98a36103402f86750d42000c0ef8915121a0dfc7ed87a11f0e03a42ff8809120503a61b284ef0cfa172c00d80d1220a3f840744003881a000a009c49b002507c619181f0895314dc48a40a190520282217d2931255031698380c486a30cbc3f842f78a1e2a82166c1db160d0b2e06682cc8577198c2f9424b837a0b2a0dbc2bb036d08b615d880a83d30aec2bb40c78cde1a0a062c35105ed00a62f6824a8007006c33181c101a2017c33a810704fa05ac28d86a10bfe00a44bc81e912e2252437185f10d8e33b40638003018900a602f85510cc60da427786290cf61e447bc802880bf146c02f80e9045a1cfc4b789930cc625341c0c7bf0cc61a7c4a6422d839225ec0ef89170cc607de4ac89b30a36) (ReplayFast.packedGroup 6 0x111e4d2898706fe143c25c849b088e1bea25cc3df133911f64d981b70726225c009847d06160c64496809f15b2477c4d2447d8726004c191847d15b2269223ec141096e06d44c3899d207a128c8cc435188fa0d4448a44af92d204bc4d2447d836e0e3c31e847d02a20dfc2539187199a1f6a23ec99d07be261a098c37f026108ee18b8394845718a41b2863714a211f4388421d89f60872001c22b000603d645180f50716002434d823b16160eaa1aac0090d35000e004869b000508ae00486a10456000a155cf131eae100481e8cd084570024350839101ea0d547ee8fdf097209c415282ab14ee04ac076822b256a10f2115c22b204a12ba1aac355097300240f281d9011228a415b44af99163a8c1fd8eb4880f17b415b42bb8d423b02095d1570576002409542bba2ae0aec0ef4003800617fc760430f9dea0fe4650426984d24aec63f42698d960ffc1fc8e8682cf48cc0b38e9708063a620b3c3f907f63a92076c0ed12fe00b4186838f0f2a03748ab824b23ce144c3d484071f2e1aec13483370f26059c4458bb3061e2572076c30d12da092c25785191f42486c1b783250bde296c2ff8b0501da135404d80dd011232146ed8e810aaa063442144af849612e42f784ae897316a47f244af94b64b0458285191f4212e42ff85bb1c26045c6628397031a3b9417984ae897317fc2dd87e71fce24a2257c64b1ea90d9e6318abc849710ec125838b00e20d9c8ab8a5b0032253c4a985ff094e252c1ef85ed0a663c721b3c24b14a6296c21d92130bc60d9c5428a791516192c25c8a7c86cf12bc75e424ba2ae12f452d837f06ce2314460824b11790d9e4a9837f06360d9c55244bd94b629a4538864b087629ac53684b98bda1ce47e74397887600621b3c5a912950bde32582f7199a3f3a044c4c306ce022425c89010a32059c49a87ad128a4b040a884cf110612f449f83958a1e192c253839482cf133c44184c306fe0d841878943072e1c3c7bc8fdb127502261b38533092e130c1b384b91202250c044878d110624fc49b84bd0b521324552837f1269022649e84c3099e220c097893f0a1e130c25c890106ce059c044893514a62512267c4b91202455c1b344c9897224041b392c102a2130c49f8a53097a143c32583951289130e49d84c3126a0dfc4a185ed1fb61e943bc908d126d130e4e78932897b12e44808367062e455c44144b9928624dc2d481c71275092e325824a86a30df41a886f4873318a43138a4c87030e641c082c1074512ce0db82c101e512be2e785cd1481061e3e3818715ba30ea0c3c187163234aa254c9390b9e2652104c2091382173c4f644a193fa27aa24fc9431522264a247cad3163a2b5c0b78b34891b376c68281c31b3d11f6260918888f33d7c33b445580ee37aa21ac38306360762219c0090d4910be1a090aa88530fe411a84550d7e108e3779094881338242438dfe810f10444bc40038006021a004c00300110066001801887c3000c45b43c9800626a21dbc00312250ece0018a4e8747000c466439f80062aaa1ccc00311f50e0e00188948703000c47e436780062502186c00313090c260018990859b000c42e42c3800624aa15bc00313350ad679d8d1300dd092e2f683df0946092a156c4a71e4509e64bc81d7122909ce7a08f0707e63c8a135c97b03ae245a126c3850bda192c125c50d0d2e1e8c3d287490d6e08b424642479e92232c7a742158ffa3eca0fbc1ff06e63ecc15690ec83e702dc23a41e9867e43da0f2c0031361078e001895483bf004c0ecc00312ed07261f1803481fb027c08c91f880270724009896506220dfc4cc80fd135507260dc800300120dfc0798311136218a4325850f23a2128c4c241b9a2ae20d40dc801306c624141bf864b0a1e461c38c87a30f4a0c2c18c87490e0a24740e48963088e126c246895d07be25820e4c09f096e3e6c0da8961034e46f457c895f0196251a0dcc83512d1017e126853f1bbd004e02f8013037220d44d688350392204c3c841c9800626a490c843b131d06e6001896700be004c4b2837f230e1e847c3896b06ca2da40ec4013802606de00189ae81e7000c4b3401392d2017c4d583110d3a0dfc325850f057e461c00989a50f4612dc27b86b50852128c8e8866b1dc218a42d78329147d017e0db800301e600248ab8965000625a400481b90876017c1bf91870f4a1adc287894712c224141d1895e83732594001800922ae25a4287837f03be07244b08963120a06e44af41df80060dfc8c387a50d6e143c004894712c224141d181d98876257a02fc003001212dc15b805e81e70d84188883513560ce44cc405f80222e640798099055e017a0dbc933000600248ab837f036e271c4e4864b230e0c443d186b50a2a26fa0dbc93f0622192c15f833d006a1e8c4a186b50a29059e009893e819f033c1664137826e059a0c9c7431459059e5af8b031dce196c7ac41378c421d8c5818f3f0cc23ba2088c5d113bd03f67ed87a90d76091a077c0ef147218a450c40ef8c4e18b450f40d38b524132067c70f1f0204d2044c447093618ba00fc5ef0bee2b22001c24b000607941c088930f120e04125800303ca0e4c28d80cf25b9000e125800309de0e040b380ef01a6022400f82b512c225941f0842312d20c24135401f967e03f400f4089811214242778ab68113))) (q (q (ReplayFast.packedGroup 6 0x3b44848035061a02b44c4812d12da450c4459145130504b609680ed006a257415f8982825b03b401a812d1be20c340568989043a1d5c19183210c4226044458921095a14944c3412d81da242401a8319062224844ae872d069d03b61869157061a02b44c480ed14a625b44458673130e1c7c3878f7923ce25fa056c13112da458c18680ad121204b48ab888a825b04c44b6830d015a242496081510476260a056c1c1006a260c098896d0cea0c341c2833d228a192c3d087a71ef2222c7c38f7b064e46a46ef8151025a260425b81b303620c1c0a0895d015a18a470784871c0504b64c1864b1bbe016433a84510772154c7719001025a25741af8a4a869f0ef44a54313a2524a42098c987026219d47d68f6b12fd04c61c981310ce60c348ab80348263146c4c18313111619d47d6850f0c960c6c098434192ba1cb44904313861a455c484898722ae00d41be860d22e90c0e0eb884a844f0f7436b83f107ee3a2a022c36f008a439c2b5822685b3489c16642c18c72396a15cc4f5082a1c3457442af81e60d840ec42a58a920efc3b942978726004a13bc00923b1098e18b8968843f0c94055821f243509161c78b6f039e05943b3423384ee29d405d82a51fba3f7c1bd413382660062113d1150961088e2918aa70322336a109ca9109510836314862d134d07760ba8c328297052423089dc80b314f496a403f80b200fc20841338292062a056c7b3212d00fe02c843b139e0e2402c8ff9029604cc0ee8fcd007e0e941a180ad125e0a5c12241dd82660e2402c8ff9064a24bc099832700320c2c1c480591ff2296c01f86470b56245c3b087a30d6a19ac25a89888267016421d8389007e04cc90d8343015904ce01f813306de09c47e6859d05e20abc0ee4133829618a402c8a5b007e191c10683150baa410c3c88f790265083602c803f0c8e296c0a5820d02671d847e78132841b18a41b487a10f463e1c35a8b690cf245c450241dd87120a9c15c90c88297273c1c480591ff225ac02c8a5b007e191c4e789050ec21e9c7bd814b123a0884192921b214a0d0c0a88b870b71052e4e7805914b624144b485ab02963f3404485cf09d61f220a5c9cf12d216ac01f864700b2296c48287610f461ad418583270cd6221c25a895c815b232c8e4405980b202b429b405980b214dc4e782c30966022202cc355240500fe02c8009007e079202cc41100b20c9401f83891ff2296c193830b02960e5c48b8385154a26b20a5c5a91461044e27d8008815b19d4910403f80b20c9c056843b003200fc8a784110a66296c192830b139e044c0a5890912ba25fc0ee897c829716ac25a8ea48227247449089230c5216a425a85cd09ea11e201fc0ad14b6016419283270616273c1c6917b075602241a18113041a28440248263007e47348a3820f0a723f74208843b218a0a9c2e7801905de13c40b741138226052c47f88811252054c1ca414b83f20b043158e50822725a448e8905110e25941c2822681eb0fa405340ad80b215744e78325058612cc8bd808880b3273c1c680590226418c7e6834106860dc4181814b14c2054406e808901ea02b425982c2815b1044056890501962582056c67905821e4405688fe81eb25ac07a89b2826726dc16089c281eb03d42f680cb13760c5474040f594be0b6451b40cb88b63a0a02cc38d139e418c1a0837106de0c0418182210546098c02c80cb0876084c161813301ea088a099c23306260e7c1d989690b9e37646e08ff102650c4e1898dc303f20222119c3a324720f82111c34f07024ae407942138466088c456811a80b3273c1c6906306820c04151836f0442098c1b8835f0bd2178c21e85c900b23f4c2db40598bd2418c1a0835f06e20dbc1c68301054610f42e489cf0442098c02c8213011117261c68301044217242e9c5d30baa283451945d58b9e173450245d39326282c2e98a3e8b93296c1c68301044217244c98a3f0e8226e22e4ca5b071a0c0411088ff1f261e847c3892f16d2248a2dbce7f1c620904758459d871a46422c1c589215d15de0c081751a6915ce61c816d18910a6e14d895a8ac3339c78d840f1ddd156e2ad8d571abe0ff46ae455b8ab635941f88d5a8ab70fdc2ad455f87a6318c40b45558aaa060c0c28ec91dae0fcc76745558aaa35746b2855b87e635622aac1911a9e0fdc6a945519b961cd469b420586e61c0c1028573051d0aee2ff82ba8a7f0c842c1453780120792292c5ab0b62151a28fc5ed0bde284a25ec4bd13251326264890a8a3b24340eb89708a3700d4076c0ed130d14561f88cae8a1b1434289c06f03ae0422286c50d032205dc6db450d9db605e46d2450b9b4605b46a9450986e60aca282c01d081508de11b8e228a0319143dd8d550302325a27fce691cde122c6cb44ef890a121c6dd44ed9f7a1a72060c0c10fc905be6c2816f18b11356358848e82df05bc6a0426d92ea09b44a444cf83ae2a9448844c983ae25ba11bc185031e30a46188237184d028641480a1099205bc0c48d80899331540b98c3a898715e42a044bd8bde17b453d4087887614cc04344b981e2420224dc3570bf111f60098814810f021c00c91c10372217c0ed897886a3024c04c8119022e1fdc45641b992f206e44d54087836e075442f81d7010d06e624d8351088e0e4c23e81b7078a06e224dc351112d) (ReplayFast.packedGroup 6 0x2400983770876041408b81190922044c058847f08f610dc296868109ba0d447e281e90526006407685ff039e0eb4098c50d02fd041602083b881db019c3cf816881633ffc29a872721d1004e058801314ee43548a881588027044c1bb8009087602c407681610826041424880350cbe0b6c7f485bb0b660f842d185970b22080409880130c820562009c139002604245cc82a8826304c418783ff0a29041607680b1001200d421d811306ee157c08285190a5a3ffc34485d902c20bd40a1865f035a13a409941ad85ae168c2dd414387d643540d991ca820b044c00483770876157c076866f020a1a342e585d70bb2000420d814309cd041607680b1001210ec0828161836a062c00c410582c21a04004811306ee10ec2af80ed016219bc08281b30f0e126c13a8291044a0b5c3e9410582c21a0400480ed016210ec08983770cde04cc08282d70246126c14841618226002429a80ed8162002421d811306ee19bc29985291ffe1a242e585d70002106c2738469207e1e742278123035a03b400c41058162002421d8377003204cc0c58147019a01243818681101d02c6004843b02260ddc33781050d1a1a242e585d70bb214b429980010836139c058855f02870304074d257044903060918127025902c6004837702260414344852d0d1a172c000866f0876175c20d84e70a66124422580b116aa11fc0748143051e0454060863f0fd9050e16888f8818310ec5aa80cd022a051416382eb003200d425c832105d216ec0a180c10ed9050e2ff82b5095212943f340e996aa00d40a08013027e066c25c82d3254a014c3cd810912f216a425440b182260ddc082868d00121a2429685cb000219bc21d85d70836139c224868b0a6612441a5827101620a1408d828101ba09b47c2841302860b0431e80e902c20062074c5ff0876041c0b5833304520aac08484bd06fe06e42f780e885570aac25885511c1a316c70084291b890aae6b08d451a8630d42148d6884db14cc12bc269006904c678e8cbb07ea3c02082c491001200d421d811306ee0414098827504da18e412b85190a5a3ffc155827101620a1408d828105820ee495f42ab8a5a146401a843b16aa11ec17a849305550bd602482c108ed0aae21d8b550a5a051400982d314ee0a04952879b051625e413082aa85a700d41e3865e84af04c413a826d0c720414004843b02260ddc337849b16aa11ec12b85cb0bae1a040008a1d09ce102c0068b4284af04c4089810504ea09b4004843b06ee19bc24d8b5508f618e401a83c3052a0a4412b80cd0cbe0fac86a801705ea051213ac0090876044c1bb866f0bb215ec7ff82910a5a126a136c11300120ddc21d855f020a08943e982d5098600d432f853f0b75089601a85b305c6197a098c009087619bc26b84dd09c204c4239870a826304c413a811306ee089430b84d7020a188418580350cbe19342d285bb05b6095c5ae864305220a4c22580cd0ece0ca40048491087609b400c413184ea00240898617020a124421d866f14ee131c321912b05a604c2263c46709874354096c1af02590b4e08982db105504c630b84e109ae0ccc09890d508ce06ba13ac00902260ddc112861709c2135c0828035087619bc31c87c105aa0b4c14882750a7e16ec098865e896306040c28cba844b135c082800902261a0429a4105801210ec08983770cde14cc2948fff0b96175c2ec8001083611a481f81050c8609c416982248837106c20580b7023504160898377001214cc7ff85cb000210ec294866f09620d2c5b5849b016211a481f879d0236073c082844e8963044c1bb80090a663ffc2ec843b140614a4337803509620a3c1408b830b3112ce234903f0f3912c62e58001083611a481f84bb0646190a155c5bb006a197c53b82ab21ea147a155c5bb006a197c2ff82aa895317fc6628b4f0569124e00b83eb257d124644f800887bf04641d6828e80df0f7c03744798b5200d2223c447063228ea22dd297073e0a3c5b58469097511464ab88d1122910f60638294882b052493d849b1f6501be08487e700de1bd436e86d9094e0c6c0ca43e38c622dfa1f0c1ff0b450f7e03781530fcd0f1e19485ba820b007400b8104877f002434c80aa8583033480b804e8287050c16043bd9bb632140c08d4884db09b41bf84ce87733e1426183d68767002416c43a3822613ec16c439f84b216ea1cac035158637ea1c9c3e300690e061ef803486f70e34900435f8c96216a042c08500690d3e52d8341800606da186c65f00690afe24984c709210a7e25a8034817f0c5c253864b0a1e02fa113c64b02b908761138f5b043a3d8a113c2270ca219747a742279eba194c7a0421d8cae3d320d4cd771af219446b841879ef20cf40ae413187d6005400b878a825b028400c40ed8f8e061c0bb83c681ab052400c813302fe40f42aa40ad844e1c8436b4035861a02b44c480ed006a2424096869912da261c28b80d512ba0d84188915f1f85035606a80ed12120c340568989025a0e1428b89870d3225b401a832302621cb44a58f950fd217bc5cb87a5066e0d8c42a8705053e24dc04f88d482630c340568989025a261c34c896d01da00d449085bb06324a7206ac0ed1212261c44580d523aa1c3a06ac0ed12120c340568989025a261c01a869912da0c6c06a894b070a06a42a38340825b)) (q (ReplayFast.packedGroup 6 0x67c104803701320c8c14b80a70b7608cc34e8f411b7a40f4795848712e9029e00885bb046643cc81e824b014e191c02c88cb07ae09541318269144e26d45118a21023a0e1438e426983f225a47ec8a9484c7296452a85ed07023c9a12ace4b1c8a04cc71f424ba1e616ec54c8a25156a3fdc52b423388f206e208ec9b5144a057c68940df97320e8201bc1df087600da02dc43b03bd00de0d5819f006e0574104883b1f6e057c6898051818a00ee23c892c806f08240d58fb70076243401b815d207a0e040af8ce70216345a01dc209109500de1048037109605740d5803710ae00ec0cf903d02be0e0402881c31b5900de01d81ab006e076c4b880e302ba01465ff903d02be0e0468b4037807606ac104819f034a05ac115883b162a10845ff80a5049e01441018efd1aca36cc68d8e6d006e04740f6890d1e32037c1c086a90daa016a115c15f02b908a67458e9902663a92112ce89027a3a1a10ac2f91ddd08260cf81df040308048408bff033e077c1008519039e0e448c290808403045c84041f78812360a0efc32703be057419181d9055e0c2c38c41df86460c9c0ef41e39cae04cc72a4035880a00d20d6c3ff0069064e200803482ff0ff401a4083810600d203ec07d006905c6255803482cf129401a415f894600d20a3c3fb0069050e1fc8034827b0fdc01a413b87ea00d209cc3f3006904ce1f880348263100c01a40c58b5e00d2056c3530189029e05680a6825315dc2b94125862208aa090c3590935044e19781f6820b0a6c44440fda2620d9a02ec05d0b05000e125800281eb0e8c94140d587d21902069c03504d2409c0b340b983c60edc41c82b6816301fc0ae91e1004102b62778db309163cfa02fc05f0edd029e6d78f1909123ca2040c081006900a62d58028810f10e401a406f8412128200ed01524ca4014231863b07ae2cec7d14013a0da0c0c4294011802640f41bb80090876004c2488035022619bc00885330a523ffc34485d900de007404f81ab096e16ec05680a706b6021c15280d30b52111a043c0350b52021a056c093013203f4321849b089a1ff2053c009002214cc009801d013e153a00ec3770226002400885330d1214a40098119087619bc00e8471239603d200ec66f06ee044c004843b0026046400885290a661a247ff85d708b600640829297022e00d4056845f08d2126c20583df003a03b405880a70a161522058c3770226002400885330d12004c21d85290cde02b422f849b07be046422d801900de04142488035016215242d482788163002400880ad0a6610ec3ab8019006a16a413140a7814e34fc0b88d82815b12ec00840a7830605dc698406f8012004c08b879e8023004c08b80090f3e004c0048377087604140088095004b02b401a401186ee004c058806f0172212401e8119014e004409d82148023002421d8377002602c403780b90032044c08283e31092046494b8491006a19bc8f9801d0896009431a8a9b0a86102c273852d002209c42ff81211076035428987368243048406a909304a60562008c00900de004c1bb80b1017247cc22581190876041401280191092045c2488035051e0f7c1cf80d5002204862ff850c81ab12d459440b9807a04640498141027220b43fe80fc80df02c4009884900120ddc08b8119022602e426c852d16823ffc037809f012606941a8813d024203f41a582710b0a0bfa037c3770226002405c852d0d1202c400988490876041408c807b092200d400c814905aa0b5c80b85ff0a1a01bc7068df907e2380205cc013016200f400481130a6a02e406a81468173004c08c9297001210ec08983770cde007409180b881eb00f420a80a681ab0024009837708760414063c0d5006902c6004801306ee044c06386890a6a135c26c80b106a2057c049809903622d241ef40b18162002421d80190026044c06385350a32045c2488035002217fc098883b028606e2058c009087600640098113018e14d428c83770d1202c40828117006a03b407a81250a7e04a41a5813304b6094c84983008267156c5d884a504e504a6009811306ee1a24004843b020a046494b8035051e0f7c2fe82590aaa0bec0c98b28818f00240098117018e1e7c0098067001214b408c9297022e10ec08983770cde04cc07683e9003a049c094843c8267004c03380090a5a046421d811306ee19bc04c8129052a1a0409940f580ce03d2099c067013204a452580fc8253126c09387fc818f002400983770876041401a80c70032035604f80ad8b7602b2063c0090026045c840811909220ddc06385411f8a0a4c1d68130818f004c004816b0266005c00e843b0162124408b9081037214b41bb810502324a5c01a8681018e04a406a90170bfe04c441d8143896a16a415a40d5873e238406a41338012004c21d80b10922045c84081b902d614b41bb810502324a5c01a866f02661a040a1834906960a3c1cf80d504aa1fb42d485ff096a0ad206ac03505ba03520a1c0b1001214b4099816b0026045c8408119252e124421d811306ee19bc0a1849b018e0a3c00a823311c204c62ff8130828702c4004852d02661a042ec8013087612440dc8377020a046494b8035089e186c2a2861d0b660a242ad82e105360dfc18d876d0b52133a099c01302324a5c004843b02260ddc3378541052a2dac14c849a8163) (ReplayFast.packedGroup 6 0x161c391801f162101ee13a80651d463a5474282bd026600e40fe830f0dd6120c39185591a95015e03d807d05b2015c1b5cf1502763cd202bc55700ae3b347208efb0437159c21186e480af015c0f6813b1e663b5472485890b7e159c37286eb0dde1a9c391821b003f0f2c312801e83d737b42b5856d005e15c42b7855704620dec1c181eb19a2334c6678ca706d631aa0f5c07d021a387470d8e1903d6371a1c1cc211a1e3454693813b0caa34648a88d2886f737b42b5856d0ae215bc2ab827506ef342475e8e951d863b041b5c03903d50d9e6488ec902763b3a1b1c363028606b477d4363996a04cc653435986b2328c0998cb086b704ec7914359828606b477b43559e063c7c09d8cbc86a739dc73c81331cf50d2e6808cfd026633fa1a4cb0503a2150434e43419bda1a742a0833f1f7d0ce61c483a51bda3efa157c019087620fa031c06307cd00be15785710ade096c952802e855f4a941574309a1c60c2422142638a66098a157c25b0ade0abc299827c855f096c2b7844306aa09f2017c02f055e3a5a197c13b1d2d0c3e34e8eae8613002429990e2860714cc10442ff92ea075c48842b385660cca17dc64b1eb90bd61868f8505b907e60fc8a571402057c71141f985ea0bec71180c503f239140a18c6885f7289c2e88a2085f3364462182351b310bd64b485d115250ba63259187159e1992088c9e313ca04444e6850f16ad0b7616e82e9027a051c65c42e9995a04c478d42e19966064c77c42dd99863ce40a18f2485b731746fd813b1c0d0b666678f3102763c4216bc2d71972327c0bf8cc285af0b5c77f81311e110b5e0c981ad1e7104464de811113c90aee1698f08856f16840d3811c85330e0451142138a760f3420541dd893e084c044416f82de07740c0816d188907760ee8d32843f0d8c04441e5825e24120ecc533196e061462b41b798aa04f4629419d98ae0a6462a4113921e075c4b940f3833a0fbc2e140d188f2057c33540c38702158205cc21f05b2002416b808901e60dcc16d81e503b206dc06884070186044c0ff92dd202e02e2061c00901860aea079c21f03b203cc18881b7043e0b6400482b703b207941b2833881a30adc16c800903ca0b5c044821f03b202f406882b906110b6e1a082d8857f0e040b382be85af0adc10f81d90766079451481b6832b02040ca419f853e067a161c139191d087e15b821f058606dc2d58fd90c960f2216ac23b02da02fa169c17f02663c92168c1391d350b2e0af84791d4909f674a8ea30276322a09bc2fd026d023631483110b620e72014c88f112e0e0c01482c7011a4b0416585cf04fa0dac41e8f7310fd0b2e44b8383112617b43aa87a50ef2226457285cb0c150b1e1cb838280530e0c00c843b011220f41c1808d258200641d78021112e21fc07184e5070a226426280290a4e0e1c4408f6f110d0236449888f02be0e0486a82c7011a225c2f68f1d11962edc79042c7a1aa0b061c08ea2856b105c23a42af98fe0aae09d8e88845308a4112c225027205fc74b42a5864a08841bd429b999605fc653429982fe314214accc1199604f465a428f98a604cc628428992f2076c48a4171816605c2128c25118a2315c09c8c52850b24340ed897084d30c1c134425184a237dc09d8dfe84a3051c0c98df283f70cbc2dd41718832102a017c24d254a16ec118825b04a20a240b88143035a3a841428e571d0e15b42c691231d463e7c2a1828f1d361c942b1802e82e305c46368c7d191210ac3298c7b1916321c2b791231f3e30542a181fb19060a3e20f90bc83f7163c03181fa85130934515828918da31f464180630b1e04cc63d9123182a07ee0fd8d8f0dc90a262c98143035a422474342859d3e194c75041eb83d6162402e85bf0de21be431190f0849b0934716827518c204c40a181ad1c5e38ac8588e2884eb093471682751c5604f471782851076389a142c24d1c5a09d4715813d1c5e04cc714856f1fd2196c71b4273808209ca13ac305049a38b42ca859f1c5e195c71b427387ae14e4182406d820203fc03692c084d329dc0ac424d849a09a2136c09f0b7509a671c826386aa110a127c5cf011109362998e38845f002c1ec420187020afa0bdc1751c2d01de03b845518b605ec6c341df9b2a367c14e8cee81870ac41b9929704e20b2c882838d01860a3a0d2c4790c1d067e062866a81bf057c1c0824c817714b4123405b864e00da02ac47910bd00de0ef819f040216ec02a80370406375a02ac5bb006e09a402081ab06161c9c02d843f049e09b421084d701760a4c55e91ef040e015205dcafb04c5016e13480410fc61c9c01b81df03560694049805b023216841eb901505262a9c05385390af2137422588ad01be02ec1178e5b208a0a5c500426d84d21c9c01b8041061610fc127842104da44a4139426d8356077c01b8269087e13e429a84210082093c393830b079a09b402a82738526098a136c46306460c2c8f784ed04c509a62dd8037035640f41044263954e41145038a010b8221aa104c2091bfe38240998df68413082409e817f1be508266fe81391be900de104803704ab092412a826310ae16b442f4255921a245412a890684c709240ed89710b5a25e212ac37f0051092612488fe849725cc48781db10b1092642681db123d047602083d5014f13dc12440378356)))) (q (q (q (ReplayFast.packedGroup 6 0xd5629880b8869714bc05c43498a5a02e21a0c4f90171078e04f805b1cf202e421d809f00b604f4099811903c616ec76541e38e4e405466d81e2865f06c40d7809f00b50c3e05c843b061a0bd476883e901410b4e2d2806d028e064c74342d185a23a240c98c7e85a304c40bf8c7a859b138c008827a857b02e421d82251d2e40540988725023231f2139c0b90876433c1398e8d0c0a3a3a15dc381111d0ab657782ad218e3122156c18902fa34d2155cdb3031e360a150c59b047f401c035823e853b0e1c7ba828684cb04c474c425d989231740bb8c96815b232c05641579af6063c6cd404984ba09940248156829f0c740a7869285370c9c34e428f8512217a141c5bb0652002413a427f826206b478642778536330213aca49054216ca10dc32900b5085e35583d7042611d20fed00702361a74008928c83d736c42448f36831b06340c18177196a358c3ec8db083c70a4c044419f801216ea0a7c7a30d6a067a083cea302723a5207fc381055900d622b803481e70d8c783835b1981039674487471d2d02be27b846f08ba11b492f402f8a6600ba03eca7701e501ee8f385ed1fad01de1a78003142901b663d8c7d02723202032c417009611d4816405d828604f40998c4d1bae436c6e8405780ba16ea019c03300ae164402ec0090b65015e2dd8033a19e3a341688eb0805f00bc16982bb027a3bca017ceff1e7204e478d40159e263ccc09d8cd08013005402b82530066002429c8305005e15c42b7856b0ada155c1188ded059a438c21f840d015609d4761807b06ee398201cce951d4604cc7574009802a00cc166843f0a72015c1828253005e15c42b7856b0ada14cc0048065059a13e442f803906921b4c437886301be02c2004c01500660b34299843f09f2217c004853900ae0c14129802f0ade15ac2b685cf00ba01b40188339007237b4929887480db0b34299825300cb0b346f6834101ee07aa02ec15f016100ce019805702322d2c004802f00ba0efc34d83bf0876077202ec03300ae04645a5809f005e15c42b58433087614cc03b403380ae046408b8009002a15c42b7855704623a5413a8ce51a12103c13f8032801315ac2b7802f002a015c1298539060a0024032805d015614cc19c8ded01ee3d0c79681331e1d0176017856b0876027c0558e7f00ba0062032c56d0ad615bc017801500ae14e4182800900da438c299806480ef0064111808880db15ac34e8ebc80cb3a3474d81331d4d01762998dd903223a9a004c2cd0012027c13b86a5086a3baa02bc0b900ae14cc0728a770ade09f202bc56f01ca29dc02b805d028606b4743405d805e15bc02e8c8d0266323a02ec56d0ade198403b405798fe29dc0324039867201b200fc36b19a500562b780150072007c02b805c80cb0aac74b405d80ba29dc13e405d98ee33ec0868dcc80af007c00a8064803f00e400a8107087e1034221802f0ae215bc2b685390aae14cc00f8253060a078c72c401f8a6608c402b801f19f2372c0868c72803f4a9429980af003e33dc0868c7080af14cc1188a7707ca007c63d81431d0d00e608384430a72431401c805700ba14cc03e832f18fd01f6083844300ba14cc01c801504a6396202ec01500ba01961298e6080bb15bc29c90c504f9015e29c90c5002a15bc02b8e6704a609f202bc039020e110c2b785331d1100e629c90c50ade00e4743856d0ade125c29c90c5007200bc02b80770286053a02bc0150ade094c72a40398a72431400a8107087e103401785710ade15b42ab82310266007c1298e630cc239aa00fc1ad092e01f403b4015820e110c017856f0ada14e4118801f0a66005402e90c500723aac74f81331d2100e62b5856f020e10fc22184f900ae085c2b6803900ca0d0407f40398a724314083843f0ae215bc01c81fd035a050c3308ec683fb14e4862840d0aae01f40a7c661191901f6099845318ca3fec64740398ade041c22185330a724314057857106ce01f464d8c67195200e410d407d8a72431408384430a6610fc20685710ade01f4087814f1c7a086c777414f8a7243142b8813b1c86339c2b386e50dd61bbc3918ded0ab23c746ae8589029e44346d640af815e3154403813b1bf902be14781ad028637ca02ec01f020e110c299802f0ade15b429c805d1a0e02bc182834a815f02bc60e8d1102764a9468b40af815e06b43308d0a815f198460d407786b20d5202ec56d0ad6041c221801f0692017400a82170681017600a81070886007c299802f0ae215bc2b685390aae08c483d8abf00ee01743789013015e0a7413a8353062207f401c8282853b085c072c02f0a722072057c305167101de0f58305217206cc03b4015820e110c00f8533042e10fc017856f0ad615b429c8ded067201b41a480af002a401c1a5860101ca07ae74e8e8f02663aa2072c29d13a102be2b5856f020e00bc10b833900da15b401880ae80ef01dc36840af805e15c42b7856b0ada14e412e830506960d4c072921b020e0dbc1b691bf168e02bc671810b1bb902be3308523073101b627c805700d9007e10b8107088610fc27c802f0ade15ac6f681eb003e015c1d3806c80af02dc0578426803f14e40f590c51bda041c221856b0ada438c0f6843f081a00bc2b8856f0aae08c402b8ec300f60b6464b8cd1194e31ac65a85bf0072159c37286eb0dde) (ReplayFast.packedGroup 6 0x12cc34440d986b60b3494690070232011c0e4825080871e5c00085cb0f2e03941ac8345037e011c08c835b026600441e580d9008611ec0b0807700ae16ec19087d2826706fc1ad813301b21a741a283570522011c08c8ba7170601da099c00106b604ca072c79700020d141ad82631ffe0394099c0cd03b903963cb834504c60d341d58357037a06fc0dd811906b6009c06c82910312063c1e480e503fe16ec09989ef033a2b6c3f28b5281cb098c0c783c90f2e06fc0de8027068a3ffc02380e5028a3fb4099418f8f2e0d141ab81bf06b6036414882631ffe12ec1a2834d04c60eac0c781ff0b762fe40cec345069a0eac119419b832637ea0c7c47d0bce30320c4c797068a0d5c0df835b01b20a440de802704c63ffc1a683ab008e15c4103857b01ca44d4099847d04662fca099c79704c604641ad82c70266063c56a40e587921202023c35b0ed644c480a80470c3214ec1b5817101ca0dec22e8797068a0d5c0c486ce831f3a8c0a38c8a81cb448c1ad811901c90626148928c81cb03946408ea502861d1c74c40e58782039463f813d0e8e31f2072c131028e03920c0c5e920d6181474c8143190100961ad8377004904de665813b1e1904ce26a801881db0684273812701d903c600685a681db03b407881ca807b212401e8111871e05941da407584c601d203cc053072d01d621f811102660d8c13d80570bc60c1403c8074822304cc1b1827b00ae04441144133887e0444166810f0336043c1668111061a43140fe4111a02a3b447c28ab1022204b421f8075021e0bbc4e5412b9d4a31fc0a38e96823b32fc79f81471e4104467688ab102c102e61f48b2a80f3431453b8afd023501d613185bb00ea10fc166807880ef0b447458ea5035a320203ac1a704c602e403a81b70032069c2dd8263153a3b440b0812d087e0b34095834f05de08dc1768077023a044205cc5bb061a10fc16682e280eb00640d385bb04c604cc09b8cb7017205e46188075188504de00c813302ea063c0c082ab1aca01d6768830d00ea10fc16690068267315c704818902663b4469f412b84c6069c09585bb059a431408d8619053e04dc0ce41b7887e00640d385bb04c6172c16682e3061d069e13185bb087e2ac4166819b860a08a20ccc215033212142438daa83331a146d3413f83b6252209bc19307b504ce70481ad1bed04ae0db8131028e37f2090c1111c2638340988c5a823b17bc51a4111896235bc6b481311869043e16680568027004c479410981f203f41c08f3281fb03e42f6828e81f7043c41e405b8662016a07cc28510ad03d620b80f88197180442f40c9813210fa063c479051d0296020806b014902ce79d90b51e39029e6a681331a9d027e10f914081330d040df8fc08127032c42b407985c6009600e830d202a00941948266804b00942a68025003a0c34008807905ea0b740068aa9008e012c2ba8615023606d417785e10b8a0e9c17582a701f501e600e830d004a00442e58079065e06d404991790e1603d2049c30d202a0bbc14b81f880f30e8c33786ab20ba104c025846507e20d141a4821709ce02dc059811a804b00741869015004a05840d9807320ba3b4416e80790ba604dc11c4079803a01e40d94025803a0c3480a809301fa00941a4809905ea0b7455483d1008e432c17785dd02362c9c2e2833f054e04ac027409981fa0dac2f290150b960a4c3b580c904260264197846508ea04841a28b548133172c03cc5c7052500960498025003a0c3407e83c909ae0dac17a82dd027e011c79782051a39009600e830d012603f41e484d7202a172c14981150ed6011c0648579014e00940cd807905e20872049c01d0bc6077416e4025834e029a00ec09f0b76024c1f5801d0e4e08a200ec09f00b600941a480ab023202643f1835b01260fac1b384d9099a135c114901507ae007408e82b705263f7414b8199074204242468110804b024c1f58024807f05fc139402586b6027c04981d90232001c063836b079200941cc83630b7600fc83585e31d76137415e402586b6031c08c809f03b2016c0128e7b052e16ec1148ea50e4e4054149824d0a46090450040c786b6031a0ecc35b03b2031e2d080c6807f00fc2ff41d9813e076409e81e306b6016c1e48299004a0a5c136815f062a2a62012c36b013e016c00e80248533027c1cc803f0b7617fc75982cb0fcd09b61368299144909b608c813d073200fc1b185bb0bfe09b439390f90ba6147c7a8426d8bfe04cc09e851f1e1507660f1835b04da076215ec44b06a1076608c809f00b602641148e990b421c9c80a83d7057a0dac149824d0af2007412089ff1d3d02e60ec80b8855f0abc05c43f1a1c602e2017c02f01710ade15b80b886070c0c05c40af815e02e205dc0bb0171029e05380b8823b047405c43e7a1c202e2076c0ed01710f965da80b88297052c05c43e394a602e21f0c7b9017103e607c80b887bf201c05c43db900a02e21e6c7ad01710f2e2a080b88793287405c43c38d7202e20fac1f501710efe96080b8806300c405c43b99ff202e21dbcb0501710ece3c680b8875f2b9405c43ad8f2a02e21d3d15701710e6620880b8872f420405c439187b602e20e8c1d101710e0e29580b886f714a405c4377896e02e21b5c4f701710d9e28c80b886c71a6405c435b887602e21acc5350171)) (q (ReplayFast.packedGroup 6 0x26e1618c8c80674354019409599920bcc649408f86ee00040548c3121a230da03ac00106be015400083770c960574010802907c601ce0ea891080ab00041bb805500e6377c1af80810106192c4544073805e0ddc00080a921a24544128405586ee0004054826318b900be1318377005e00a4237800101520dec0168043083a16ec0dd81bd15ee123c0b4808100aa2b52017c46f08ba11b41bb800101520dac1bd8075003240540398333056614241a280650f2e00bc06b8af1011101d6016837b06ee000420e81bb00262d62039c00108de0ddc0548019015e1402032c0850102213202ec02d06960dec893804b08de105c41287970a7a048c227404f889e1e5a023c065106d010e000843e807f0ddc17183eb0a7208ba01ec34b06f6105c027879707d60b8c00b9256804b00946998d4102f2359c1318d72804b3764012816d04c636fa012c025030a05b46da40259b0a05cc705401180220a7c012811c80670b8409c8147194900be07887fe804b098c79b8263028e3352008c29f1e7e098c7ae400f9e2e3cdc09d8cd4800f3224749813b1d41000e08c812a8003010c1408003008e0d6c00090db00821c9c1eb80071fba0172003c03f00060d6c00090db004a0b1c393804704c6001c14f906a800f00041ad8171000500060008263045200346f68006801b165c02b40078006000441d8263003a0b1c1ad8075022e010c1548007073e0a4c1118a43148a290414f80c2800f0004001883b04c600741638349022e494c6788191030a05e4053803d03bd00060018117008e001c006800f00ba00e402b8597026600fc023805d000620ec01685bb012a026c02b854306f60ddc000836b06b600440b4850501d9004602b853904e9003e1ad82cd00ae0512006c00700060d6c09b8032800f001c6f6818e800f172c0178eb48007000c07280bd04ad000e0088047000614e42b785750222001c131805c80070044021811b007e011c1ad807307ae00340058003103e1fcc2d38543001e098c02b805d83123af2007c4d11f3e001e08c906a8007010c1ad83d70016001c0078073007e1d1c027816100ba0f1c1ad8073007e010c1eb800b000e013c007812d0022011c1638169000617bc1de405d86b604b4008803f06d6011c01282c702d20d9c1ac80750242060416e404f86d60dec22e87968023010c01f835b024e013c2dd8025058e017480a8fdd00e600441eb82930bfe0d3c1f480a102de098c236830903b90176093804f0b760e4a027cded024e010c08d835b009e0a8c13090150725013e093804302360d6c83d8393202a0f5c08a804e807f00fc6f6805d06b60b3402b803e80bb00fc047810704c600fc1ad80d307a6095c41d801d06a60b1c0cd80db0322017206dc01d1baa05dc0c18d9b01b6351a0cdcdd303223a5a083cebd020e0d6c06983d3031f010c13e8ec11d2a33947518117081e3424218835b1315041e01f808f808642d488e811a807f011c01f808f020e063c13181270335063e083835b01a60f4c81e8076820f0d6c06983d30452098c01f8eb4811f00fc1ad80751d6900fe1ad80d307a600bc03a82cd031d00461ad90cb0022023a017c02f007e049c083403f84c6049c112402f808e00bc0c4860504c63a3c0bf906a805f011c75e8263005e0b5c01f906a833706247a940d381a6067c75a80471fba034c0cf81890a723af4137818f8222041a0c4ceb50c0a3b02069c53906b6098c08880d300ae08a2069c5a101a505c60208fdd07ad05160838eb4826f0b34807412780860a8208cc1190286099208ccc7d027a320208ac36704c24b34133411396a204f45a64111808608fa074c26301b103960218280808f0e640dc404380860dec023811901ca4a941a480f281cb010c1a4837b01c9010e021834b06aa011c08c80e901d74a9407940e986960d54072c047023201b613b827f1e82064c7834043808605c42a182e300d9030670b819b18b901b6021806d04c605c42a18119008e015c06c406d82e2150c08c804700da015c186406d82e2150c17140438086011c08c80570b2a01b405ec26304f901b602b85950232011c12b404381ca098c6f080e504c6030416380bd00860454036812701d61a1c08880e902260e3c1d6413389fa000a089c35b099209e42e6826a822304541ad80ab076e0bac0b483ab06de4a32075c4e109be12ca074c11901ca098c05e804701d20b62036c0e901820b1c08c804700da0b4c0ba8d9c81d3039413180c1058e010c27084df0232435417183eb0a8a005c227846102510396023811900ed030605e8043008e04641ad80e506b203041868a7701d2113c86a9151025a06cc23380eb07960a6a074c53d089203a2072c0470232098c0728545021f0b8c06c40e586ee098c0238119089e005c1f580d99d46033609b8139028e329a05ec0cd017a03641ad80750bc60dbc8b040d9819a02f41c383b8819b0d6c08740bd822a036406680bd0222073205ec0d900220d6c03a82cd0b96010c2228047023202f4171825101ca0f24163851d04d6132413c82b909ea132c48340e586b60b3417180110a960a2c14680750b961114227812307da04640238251002202f462f80e508fa007a072c01106b60b1c28e826b0226132413c82ff057213cc22c84cb13b103661ad8075008604542f180d906b2138426f81d1039a) (ReplayFast.packedGroup 6 0x435402a802f0002012c0ae402f801200ba02ac231001a00bc0068029207a29dc14f8e2280970154711804b091205fc0988ca4809b08c40488001083e435c047823100ea29dc63c83410ed6025c894804d0422208c41887d1000e07a41f284d700a64354058842503a6032c8358167035e211204bc23100ea29dc70f408f94ee08c403a857d1c3d01d600080a480bf0a7c0ca4033806200cc591405b82ae05d40be8dd4807f00fc0008009001a057402d815f1d49016e004903d000200340ae805b1d2e0e0406d405b8002016a01fc001001a05740af800914921102004c00104c6002200ec28f04960bdc07c4009887e0024000808f003a017c0234009801a00040ae808f007e00741bb85bb00ae292400485450b2e01d4325800e80eb0dec1a5902d00ea002c0d1408fa1aa00fe01f8a491bda0034047800102ba192c04b81bb01fa300a04bc00d00020574325803f00ae151495285bb0012292400e83770696098c1bd843f001e01d619d8074811f00fc0008a49254a02ba01fc01d04c6023c04b803f0181025e0478263003a011e0238c5c811f000402fc3a700bd00760d0801c80bf098c006815d01f20b04006815d018e454417d405b801a08aa025ce2305f212246648e73046a393a023ce17028e381a01bd03d002e00b400e8001074e00341a48355087e057402380e503ee017c1818113006e086c0d84047800200340ae8017069200b400e83a70b4a20ec6f685bb00ae0e7c52481b10462027404b82530afe1bcc235805f008e03e414781990702057c2b480b309fe3c842f885eb0c92086201bc41709ce0ad48ae401d84c6005e00e801706ce160200bc02d000200740218341006e012c1bb81ab06f6016c04c808f21de01a496280168133292481e839480b740f402d408f8d5a481430d809880970034000815d207a012c02cce111c0e121c6c5404ba07a0034000804a80a307ac7914037a07a0034000815d006e37b408480ae806f40f4006800102ba00dc072805e806f40f4006800102ba0ddc01b90531fba04240474037a07a0034000815d001a0e5406386cc803b00041d3801d00a2003401b80590b762eaa02cc00d04a901461d3800d003a05741bb85bb00a20c1c4f3805920a604241ca4051803a16ec006803702ba09a402886cc815f0034057815c803b40f41d3801d00b70034025c15d018a0034063815d0c963cdc5248f2a803b0ca41348283003a0ca40d8820920ba16f200ed03d003a0ddc025805920a60e52025c00d01790076006815d149202ba006c00d04c648fa006c00d003a016c81e916700960e248d383a5068643f406480571bda165c8f240c984522844877822104bd012e006801d00b602ac03f85ff01d2057c754400d864e02ac1a4800d064e06d44e7804b0366047c0a6846502c6009c143834700020322006c00d061a29dc19390a507de0a72024c04b03760edc0f981f4801b0124193800d053901262c98327050e06d40d9836f05fa42a44e7804881d33b642f685ef129d030e1e280ed005a010c07483cf06ee00040a0836b01e20c8c0d880c300ce07bc1a484170842139c239844b171a009c81c869d2202424408040f182820ddc0da832d0d3a03b6191837700021d5c01083b301da3e8c81e80ab01ca384470b813d1c0d03b60748377000205040fd8fa3018603b481e825907661d5c16f80ab00422cdc84981091bbe2b2c70840ed81d2010c0a083771f4606c4061825900ce0b7c0f7846301e903a60a0837706d60f9c26b835908fe18e44e7869c81cb000406380f90702057c78c40db88f2267206bc90d03aa215a069c62906d20b52066c97103c2215a062c38101f10156711805502620be2061c001036a01045f240af815e377a05ec15d011f023c6ef404f8b021da41cb4017802e002c1ec83d50a7a105c027405d96020172057c7cb1af5026e0c68ed4812b0004009408f897e362a041c0410ee101ae054806b216a29dc5b04075882e1e5a032c4af049e25ac09789a680ab310461f817f188500ce10689630c4e25aa017c007097500461588a7723ba437a003c05500660ddc0038029010200bc00080a9002205dc2dd826300ca435406c40658b760144621401180aa00cc1bb800700520754040801104c616ec1bb800111fe03140548cca802300cc0038075014e0ddc0148081005e000405490d50b76025400882f30135001e019807500aa00bc1bb80010152019404081e10026247c04180a7063a031404a90d1000d020e02a803300ca0784040807506ee00040548013123e029c18e80c521720252032c00102ba00cc03a83770152125c047806511d2229404182631915023e062888080cb143c33587811ef21d14349833d235e0de444e8367039e234c0a88200806701d40008377092e216c01980291082211c18c91b3018a4902019c05506ee0004019801300aa00cc03280750002023c057803108e20d8c0178377000202a42dd8cd501b20fbc094408f8002213403a8055006601942dd800110b6143c1bb80a9018a053c18e8385017a05b40478471198e324c314831f10c902f642d850f029e0e1411d89cf10c902be42d850f10d221b41c2814e80cb0004042884c806700040328001005e0ddc0548033014e16ec86a8cab04c60332053c367085900ce1b38075005e0ddc00080a9085a169401983ef01d1))) (q (q (ReplayFast.packedGroup 6 0x82027c0091b9101363808024808f2e5c0124043800200245c9403f83aa009201ec001014500e60f08024806f00241ac4029801200a201ac00100ae165c2dd800d0ed2096c19c4025804a010a014c05321aa0732012c029004a000442f847900f500a60008856804b0004014885b0c96143c42f88790bda3f3c06f87a30f4a219c3a486b7004a029a018ca4907de012a012c151004900a60048001070e217c42d809d0c96129c01883cd08f2273c01b8035014e37240388151007221f44b58317005100e6000800910be11e41a08359094e192c11d887707020f0c5248f18806f000442f8479070a037c1748a8310f900d6000885b094e192c434886501a618a404b8e0e806300bc192802b84c602aa014c2bf0e9a0342012c381045a125200ec2630619006e3378800802700343c7400f800e1f12004c0010036004c42f800f001200341b380910039004e000800f06ce002404e800d01ae40bc2f68012803b002404e864b094e0dec05d401386f60d24009801b8002003c004809d06ce01cc42d400f80020024007802106e20e1c03f83aa8027002404e864b094e091a007c37b06923844026800980020d9c004815d122a243432584791fb1002600080090bfe0d9c080800f01ee039c1a48d24801f000400485ff06ce0404007801b01c217bc679800102ba006c00785ef06ce004c07c401b801204fc00780090206253a007c001001205741b3828f01962ae47bd87a7001e46cc539400f80020d9c147800901962ae47bd87a721060572004c001001e136c1c28009003a214c011870f173a022400d922b10a20eec42640238002061a00ec001003a008c004810302ba003c28384db24b2027c1b0801b12c1008e0048499003b2674000800904160572004c00102ba0d9c14780f901fa0024009c0e3070a3f6c3d286b7010d0026000800f06ce03e414783850012214c8f387a90d76004c0498151006e06cc194832304920eec42840138002070c06e800f06ce03e4147885323ce1ea435d838502ba0074061885107760ec4124863f0111003e000802902ba00948a2800100260094015801f006200a41c2800f06ce140c44b876100461e9c3d48f7b0d7607142a3815100ee088442080e3114d00ae000802902ba0d9c422802b2289004e014801f21160004014838502ba0d9c00985108063000406e802902ba009458f402b8002075c0ea8852805300040ae864b06ce004c6ef88cb005222744f089e5094e17b405d83831c3500a600080130e5621fa012c00106ce004a007c00f0692000a00fc001044d003e000836705e6003c0ae4019800212240ae4017801212ea00ac00110b207844b9400f80262b7a005c31b073a1c54389872f0db21ad4256808108f2065c01a866c8007003c0058003207a0512007c003216a00040058003006e00e41bd804f0152096c05580988017000400180170006010495e872900161c9c1cb843f068202c402c8013005203fc06b400b80061c9c0208da100121dfc1bd872900ba0fc4041800b0032436480a8031011e00940a98b1b00dd002e00180410012017495e802d1b4210840058b0d16622d6458b816d021620f2005c37b0012107425d40039b42002c004803d0a72003c02e876b0b6a006444b8003002a007c59b92a51492165c3038d751cea3ccc7b0815b19a1007e00488970002332c0238e16802b002c004800f00ba16d423c8896801f002c0048da1001e00542d280d900f2014c0284015801600240078897007a000400a80d91c2e166c03c80911ead00560058009001e225c1bd8001254a37b416d801511c61604048400f807a14e42a2800b1b4216d4015806d254a29246f685bb0b2e0b6c0078015046205d4653825d196a31dc5c182cf091607b40308c6b003e00fc37885690c220b22015c00b0b6a00f429c8545092e36842d2808b01b209742cf82cf0056335201ec057007a043a045c19302ea0f7a036c17b1995014644b84791996385c690810d03860aba01ec00b00ae0004004805d0b6a006444b8421007a011c23c8cca808f11e407d8cea807b011c5ac803c80571944669400b9b42002c036808b00a233047a081471e46026c7a78043084229dc6748e71047a018437b86c30056014c68f409b9982051c8a88f2280a3002c0289151052a04c40a18f2a80a3022c00580011b42026c2448050813733540988f5c8117002c03682ad20ba0a7c6608f4d1e82051c79191510ca23d3a005c00100160f74079808b055a417401881670135022e00580010116014404dc09b14923d3a045c00b000236842438051813a0572005c0011b42002c0458cb502fa02740ae8a4900a1027600680288117022c04e400b813a002c3768f22813b03ac000856f21b2107c1c892a514920144058409b891612146dc4099801202546f0409783ce3822048c6070bda035a047c08f0002057404880130576381a048c0010026059c708408f801212ec016804b00020dec131801316b2107421f406381360e04066404b8452098c0a2403182ba00c4010403fa12a423c0314003a23200fc047804b0005023e118802e807f00fc118807480ef056483f82e5015901d600080a8803b0004006801c807f4464025803f0012000a02ac4af112d013600684a70051012e000823100960b14952804d005e01da025c04d254a29dc118903d22a2) (ReplayFast.packedGroup 5 0xedc1c5802d00e600dc05b800700863ddc46582a4800700440b580d500050046000836d002200bc00b846f06560ea400a8a4900250056000807d0095004603b829f1982002e0b5800b010e01d4000832500d642940b5807500d2094c01e80410095002e00083b702d601fc0208029006a012a000c03f00160a7c00a80510032192c185831712b60e3c008800112f2008c5248ec4801700fc34e802d002a002c4bc80510a1e0064185831d062e247c4ad837522f218e415885df20ae172c8d6802716ae05544a4401992f2014432580d10f023de47e78970802b003401889068017002c00a80890032011401c831b073a1c3c38887151ef23e1c3bc801b0b9e162c825860f098219448d7401b808a006c01c89a7095a0092022c0150112006400d8973011225ec2e791530f321de4121860a8033006c4bc89a5136600e418d925522a5005600d801500720c6c00c804902a21a7400140198db21c4c1ce4015802a25cc256801b12f205ac00c401580a200541c783ad06e606ec0168faf00ba01c200ac01b007200544ad849d12f500c618d8039073a1c3c7bc800d0a42245200dc00b00360a7c01f803100a100fe02880390e5500c60b5897312b60414287864b062e18b405f833523a1002e006816b120e243c48a80950015006e1ba803f071e029c00d832105620eb418980b500621594021403f80ee0a7c0b58075002e31fa00cc0770d3a008c02b8597149216ec0018c5d010e019c41d8259071e0c043ee842e801b00640068479038d003603180190382225c006897900f201bc03680891f021c3c2a3892d24561142011c4791c2e11e41318e0880330064011800d111d008e023803f0cea4514010401981020064023899d011225c42e78b070e2a1de40d240198046223c006808112e22674023836524b21c4c35a837d173e265c061847912c2023409283110c5200643334023804600fc4ce808b071200fc4ce905b04421b8449280451f21011e4cf805f011e0034447899d011200fc02383e1129d023e047802392e2020418d839d00461c3a047c08112e2223c044808f04e207c41c689610f7a2a5a047c99d0117011c4a7405f80be266404088c712e102060e0808080bf003402f88f100c700fc14f802480bf00341b183af133a223c00185cb08f200fc0a8860f0dbe46a2012cdd504c63782005c00b0049012602f802480030004031400980120122043c0010171020e00080c680d700040354081850a009203fc001257901e6144802480ef020401240738012052a038c009048901be067802480db04d4012406180121d9a02ec00123090166000807e80a300040ae40218002)) (q (ReplayFast.packedGroup 4 0x241c0068005000e17b44864007801a2452002c00506fe1a443d287050002003443f800d06fe0e6c19b921f013e2e5448281f112060134486400586fe42743874003813a0006001800b00020e1c002800906de2d6c003818b014200b4173800f03760edc0b28014801f00340058003000a00240008b5b000e062c14f8077229e080c65b40098002273c002800100120c94007800b000600140008325000e0284177829f00ee453c931803b196d0026001800b00120002002c0010006002c00280098056062a002c005000200241f180130bce00842538387009e0efc001800b064a0bbc17980170066004426985bb0351005e2f38003001605ac8f7820f239a451c29c8017035201540328ac109a5005e803801c800b004c000800907c600842538387077e05941db81bb06de2d6c87583a505de0b9c0088005002b0d7435e805d00c100462f380010006002c01984d301de098c6b540098002273c0068009121e00040088015064a0034001800b11fe02146154015801a243c0018011001601dc6164011801a0792004c001139e003418b89048007004c004800300b2129c008805b001631fa004c00902d60352004c0090027273c0004009800205ac0a4801100160e2c0168009076e014c12b401184c6000e000816b002205241b580030376) (ReplayFast.packedGroup 1 0x41d380048003000444780030002225c23c8889000201ec44b40058006007c00380050006003403c808300f62432003c003001a241a002c00d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26874 : (runProg 6 (evenMask 217) (s26874,get4 s26874 0) p26874).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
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
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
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
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h60 h63 h64 h78 h80 h88 h91 h100 h103 h104 h107 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s26874 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4198,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z921,Z5316,Z921,Z921⟩,⟨Z1834,Z6692,Z1834,Z1834⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z7457 u80 80),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z159,(R (R Z4905 u14 14) u78 78),Z159,Z159⟩,⟨(R Z1117 u24 24),(R Z5561 u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2187,(R (R Z6823 u24 24) u88 88),Z2187,Z2187⟩,⟨Z3195,(R (R Z7639 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z5058 u14 14) u78 78),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u91 Z1408 91),(R Z6042 u80 80),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u109 Z2363 109),(R (R Z7111 u24 24) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3531,Z7750,Z3531,Z3531⟩⟩,⟨⟨Z576,(R (R (R Z5150 u14 14) u78 78) u100 100),Z576,Z576⟩,⟨(R u29 Z1567 29),Z6444,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2576 49),(R Z7300 u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4408 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z967 91),Z5364,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u104 Z1963 104),(R Z6747 u64 64),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2946,Z7490,Z2946,Z2946⟩⟩,⟨⟨Z188,Z4932,Z188,Z188⟩,⟨(R Z1172 u24 24),(R (R Z5613 u100 100) u120 120),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2249,Z6844,Z2249,Z2249⟩,⟨(R (R Z3314 u120 120) u127 127),(R (R Z7658 u24 24) u88 88),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5078 u14 14) u78 78) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u91 Z1441 91),(R (R Z6186 u24 24) u88 88),(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R Z2458 u64 64),(R Z7162 u64 64),(R Z2458 u64 64),(R Z2458 u64 64)⟩,⟨Z3637,Z7780,Z3637,Z3637⟩⟩,⟨⟨Z600,(R (R (R Z5172 u14 14) u78 78) u107 107),Z600,Z600⟩,⟨Z1639,(R (R Z6480 u24 24) u88 88),Z1639,Z1639⟩,⟨(R u113 Z2616 113),(R (R (R Z7342 u24 24) u64 64) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4735,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1004,Z5422,Z1004,Z1004⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u120 120),Z6772,(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R u104 (R Z2080 u103 103) 104) u120 120)⟩,⟨(R Z2995 u124 124),(R Z7530 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4971 u103 103),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1329,(R (R Z5784 u100 100) u120 120),Z1329,Z1329⟩,⟨(R u45 Z2297 45),(R Z6868 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3352,(R (R (R Z7684 u24 24) u64 64) u88 88),Z3352,Z3352⟩⟩,⟨⟨Z501,(R (R Z5097 u14 14) u78 78),Z501,Z501⟩,⟨(R u93 Z1485 93),Z6278,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2510 113),(R Z7197 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3708,(R Z7822 u64 64),Z3708,Z3708⟩⟩,⟨⟨Z724,Z5213,Z724,Z724⟩,⟨Z1712,Z6534,Z1712,Z1712⟩,⟨(R u113 Z2708 113),(R (R (R Z7399 u24 24) u80 80) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R (R Z4130 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4766 u14 14) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1038 u88 88),(R Z5490 u120 120),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2166,(R (R Z6794 u24 24) u88 88),Z2166,Z2166⟩,⟨(R u60 Z3068 60),(R (R (R Z7577 u24 24) u64 64) u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z308,(R (R Z5017 u100 100) u120 120),Z308,Z308⟩,⟨Z1358,Z5990,Z1358,Z1358⟩,⟨(R u109 Z2324 109),(R (R Z6978 u24 24) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3465,(R Z7717 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R u91 Z544 91),(R (R (R Z5119 u14 14) u78 78) u103 103),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u29 Z1501 29),Z6358,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2528 49),Z7261,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3762,(R Z7851 u64 64),Z3762,Z3762⟩⟩,⟨⟨Z794,(R Z5260 u103 103),Z794,Z794⟩,⟨Z1782,(R Z6598 u64 64),Z1782,Z1782⟩,⟨(R Z2783 u120 120),(R (R (R (R Z7433 u24 24) u64 64) u80 80) u88 88),(R Z2783 u120 120),(R Z2783 u120 120)⟩,(R (R (R Z4159 u14 14) u78 78) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4254,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z928,Z5322,Z928,Z928⟩,⟨(R u109 Z1906 109),(R Z6700 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7468 u80 80),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z163,(R (R Z4910 u14 14) u78 78),Z163,Z163⟩,⟨Z1139,(R (R Z5573 u107 107) u120 120),Z1139,Z1139⟩,⟨Z2199,(R (R Z6827 u24 24) u88 88),Z2199,Z2199⟩,⟨Z3207,(R (R Z7645 u24 24) u88 88),Z3207,Z3207⟩⟩,⟨⟨Z354,(R (R (R Z5063 u14 14) u78 78) u100 100),Z354,Z354⟩,⟨(R u91 Z1412 91),Z6066,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3564,Z7754,Z3564,Z3564⟩⟩,⟨⟨Z580,(R (R (R Z5155 u14 14) u78 78) u100 100),Z580,Z580⟩,⟨(R u93 Z1581 93),(R (R Z6452 u24 24) u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2588 49),(R Z7305 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3863⟩⟩,⟨⟨⟨Z35,(R Z4522 u103 103),Z35,Z35⟩,⟨(R u91 Z971 91),(R (R Z5374 u100 100) u103 103),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1989,Z6751,Z1989,Z1989⟩,⟨(R u60 Z2959 60),(R (R Z7502 u24 24) u88 88),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z192 u100 100),(R Z4946 u107 107),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R Z1197 u88 88),(R Z5638 u107 107),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u60 Z2254 60),Z6849,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3319,(R (R Z7669 u24 24) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5082 u14 14) u78 78) u107 107),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u91 Z1447 91),Z6208,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u104 Z2466 104),(R Z7172 u64 64),(R u104 Z2466 104),(R u104 Z2466 104)⟩,⟨Z3644,Z7785,Z3644,Z3644⟩⟩,⟨⟨Z607,(R (R (R Z5178 u14 14) u78 78) u107 107),Z607,Z607⟩,⟨(R Z1655 u80 80),(R (R Z6488 u24 24) u88 88),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u60 Z2645 60),Z7355,(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4743 u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1017,(R Z5427 u120 120),Z1017,Z1017⟩,⟨(R u109 Z2115 109),(R Z6778 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z3002 60),(R Z7538 u64 64),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z276,Z4977,Z276,Z276⟩,⟨Z1342,(R (R Z5833 u103 103) u120 120),Z1342,Z1342⟩,⟨(R u45 Z2306 45),Z6872,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3375,Z7690,Z3375,Z3375⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z5104 u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1489 93),(R Z6310 u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2514 113),(R (R Z7234 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3719,(R Z7829 u64 64),Z3719,Z3719⟩⟩,⟨⟨Z750,(R Z5218 u120 120),Z750,Z750⟩,⟨Z1736,Z6546,Z1736,Z1736⟩,⟨(R u113 Z2726 113),(R (R (R Z7411 u24 24) u80 80) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R (R Z4138 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4782,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1042,(R Z5532 u100 100),Z1042,Z1042⟩,⟨Z2174,Z6800,Z2174,Z2174⟩,⟨(R (R u60 Z3075 60) u64 64),Z7598,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z321,Z5027,Z321,Z321⟩,⟨(R u91 Z1390 91),Z6004,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2329,(R Z7021 u64 64),Z2329,Z2329⟩,⟨Z3491,Z7721,Z3491,Z3491⟩⟩,⟨⟨(R Z560 u107 107),(R (R (R Z5123 u14 14) u78 78) u120 120),(R Z560 u107 107),(R Z560 u107 107)⟩,⟨(R u29 Z1507 29),(R (R Z6402 u24 24) u88 88),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2532 49),Z7274,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3767⟩,⟨⟨(R Z798 u14 14),(R (R Z5273 u100 100) u120 120),(R Z798 u14 14),(R Z798 u14 14)⟩,⟨(R (R (R Z1812 u100 100) u103 103) u107 107),Z6640,(R (R (R Z1812 u100 100) u103 103) u107 107),(R (R (R Z1812 u100 100) u103 103) u107 107)⟩,⟨Z2787,(R Z7438 u80 80),Z2787,Z2787⟩,(R (R (R Z4166 u14 14) u78 78) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4276 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z932,(R Z5330 u100 100),Z932,Z932⟩,⟨(R Z1945 u40 40),(R Z6710 u64 64),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u49 Z2895 49),(R (R Z7473 u64 64) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z167,(R (R Z4914 u14 14) u78 78),Z167,Z167⟩,⟨(R Z1143 u88 88),(R Z5582 u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2213,Z6832,Z2213,Z2213⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7649 u24 24) u88 88),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R (R Z5067 u14 14) u78 78) u107 107),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u60 Z1426 60),(R (R Z6122 u24 24) u88 88),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2395 45),Z7130,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3615,(R Z7762 u64 64),Z3615,Z3615⟩⟩,⟨⟨Z584,(R (R Z5160 u14 14) u78 78),Z584,Z584⟩,⟨(R u93 Z1593 93),(R (R Z6460 u24 24) u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2602 113),Z7314,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4560 u100 100) u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z989,(R Z5380 u100 100),Z989,Z989⟩,⟨Z1996,Z6758,Z1996,Z1996⟩,⟨Z2978,(R (R Z7507 u24 24) u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z226 65),(R Z4956 u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 (R u91 Z1281 91) 93),Z5736,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2260,Z6853,Z2260,Z2260⟩,⟨Z3328,(R (R Z7673 u24 24) u88 88),Z3328,Z3328⟩⟩,⟨⟨(R Z482 u14 14),(R (R Z5088 u14 14) u78 78),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1456,(R Z6230 u64 64),Z1456,Z1456⟩,⟨(R u104 Z2475 104),Z7182,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3675,(R Z7790 u64 64),Z3675,Z3675⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z5185 u14 14) u78 78),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6500,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2651,(R Z7369 u64 64),Z2651,Z2651⟩,(R (R Z4052 u14 14) u78 78)⟩⟩,⟨⟨⟨Z88,(R (R Z4755 u14 14) u78 78),Z88,Z88⟩,⟨Z1024,(R Z5439 u120 120),Z1024,Z1024⟩,⟨Z2136,(R Z6783 u80 80),Z2136,Z2136⟩,⟨(R u60 Z3054 60),(R Z7566 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z289,Z5003,Z289,Z289⟩,⟨Z1347,Z5960,Z1347,Z1347⟩,⟨(R u109 Z2315 109),(R Z6880 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3395,Z7699,Z3395,Z3395⟩⟩,⟨⟨Z512,(R (R Z5108 u14 14) u78 78),Z512,Z512⟩,⟨(R u93 Z1493 93),(R Z6322 u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2518 113),Z7241,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3735,Z7833,Z3735,Z3735⟩⟩,⟨⟨(R Z774 u80 80),(R Z5227 u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1758,Z6560,Z1758,Z1758⟩,⟨Z2750,(R (R (R Z7424 u24 24) u80 80) u88 88),Z2750,Z2750⟩,(R (R Z4148 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4818 u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1070 93),(R Z5536 u107 107),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2178,Z6808,Z2178,Z2178⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7617 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z331,(R Z5034 u103 103),Z331,Z331⟩,⟨(R u91 Z1395 91),Z6016,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u45 Z2334 45),(R (R (R Z7070 u24 24) u80 80) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3500,Z7735,Z3500,Z3500⟩⟩,⟨⟨Z568,(R (R (R Z5140 u14 14) u78 78) u103 103),Z568,Z568⟩,⟨(R u93 Z1530 93),Z6414,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2552 113),(R Z7282 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3799⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5287 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1820,Z6660,Z1820,Z1820⟩,⟨Z2797,(R (R Z7443 u64 64) u80 80),Z2797,Z2797⟩,(R (R Z4171 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4334,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z958 u27 27),Z5345,(R Z958 u27 27),(R Z958 u27 27)⟩,⟨(R u104 Z1954 104),(R (R Z6736 u24 24) u88 88),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u113 Z2928 113),(R (R Z7482 u64 64) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z178,(R (R Z4919 u14 14) u78 78),Z178,Z178⟩,⟨(R Z1147 u88 88),(R Z5602 u107 107),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2243,Z6839,Z2243,Z2243⟩,⟨Z3306,(R (R Z7654 u24 24) u88 88),Z3306,Z3306⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z5073 u14 14) u78 78),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u60 Z1431 60),Z6170,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2412 109),(R Z7144 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3619,Z7776,Z3619,Z3619⟩⟩,⟨⟨Z593,(R (R (R (R Z5166 u14 14) u78 78) u103 103) u107 107),Z593,Z593⟩,⟨(R Z1629 u64 64),(R (R Z6472 u24 24) u88 88),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2612 113),Z7326,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4636 u103 103) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z997,Z5401,Z997,Z997⟩,⟨(R Z2002 u40 40),(R Z6763 u64 64),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2991,(R (R (R Z7511 u24 24) u64 64) u88 88),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z239 65),(R Z4962 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 (R u91 Z1293 91) 93),(R Z5769 u100 100),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R (R Z2291 u107 107) u124 124),Z6864,(R (R Z2291 u107 107) u124 124),(R (R Z2291 u107 107) u124 124)⟩,⟨Z3337,(R (R Z7679 u24 24) u88 88),Z3337,Z3337⟩⟩,⟨⟨Z489,(R (R Z5093 u14 14) u78 78),Z489,Z489⟩,⟨(R u29 Z1473 29),(R (R Z6246 u24 24) u88 88),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2506 113),(R (R (R Z7190 u24 24) u80 80) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3684,Z7818,Z3684,Z3684⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5204 u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6520,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2678 u100 100) u124 124),(R Z7382 u64 64),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩,(R (R Z4123 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4761 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1031,(R Z5460 u120 120),Z1031,Z1031⟩,⟨Z2159,(R Z6788 u80 80),Z2159,Z2159⟩,⟨(R u60 Z3061 60),(R (R Z7571 u24 24) u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z298 u78 78),(R Z5008 u120 120),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1354,Z5980,Z1354,Z1354⟩,⟨(R u109 Z2319 109),(R Z6941 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3434,Z7713,Z3434,Z3434⟩⟩,⟨⟨Z534,(R (R Z5113 u14 14) u78 78),Z534,Z534⟩,⟨(R u93 Z1497 93),(R (R Z6346 u64 64) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2523 49),Z7250,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3758,Z7840,Z3758,Z3758⟩⟩,⟨⟨Z784,Z5236,Z784,Z784⟩,⟨(R Z1762 u100 100),Z6574,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2778,(R (R (R Z7429 u24 24) u80 80) u88 88),Z2778,Z2778⟩,(R (R (R Z4152 u14 14) u78 78) u100 100)⟩⟩,⟨⟨⟨Z139,(R Z4851 u103 103),Z139,Z139⟩,⟨(R u93 Z1083 93),(R Z5549 u100 100),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2183,(R (R Z6818 u24 24) u88 88),Z2183,Z2183⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7634 u24 24) u88 88),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z343,(R (R Z5043 u107 107) u120 120),Z343,Z343⟩,⟨(R u91 Z1404 91),(R Z6028 u64 64),(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u109 Z2357 109),Z7100,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3506,Z7739,Z3506,Z3506⟩⟩,⟨⟨Z572,(R (R (R Z5144 u14 14) u78 78) u120 120),Z572,Z572⟩,⟨Z1553,Z6434,Z1553,Z1553⟩,⟨(R u113 Z2556 113),(R Z7292 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3829⟩,⟨⟨Z894,(R Z5303 u120 120),Z894,Z894⟩,⟨Z1827,(R Z6670 u64 64),Z1827,Z1827⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z7449 u80 80),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,(R (R (R Z4176 u14 14) u78 78) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4210,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z923,(R Z5317 u100 100),Z923,Z923⟩,⟨Z1838,Z6694,Z1838,Z1838⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7458 u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z160,(R (R Z4906 u14 14) u78 78),Z160,Z160⟩,⟨(R Z1121 u24 24),(R (R Z5562 u103 103) u120 120),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2188,(R (R Z6824 u24 24) u88 88),Z2188,Z2188⟩,⟨Z3198,(R (R Z7640 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z5059 u14 14) u78 78),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u91 Z1409 91),Z6046,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨Z2382,(R (R Z7112 u24 24) u88 88),Z2382,Z2382⟩,⟨Z3536,Z7751,Z3536,Z3536⟩⟩,⟨⟨Z577,(R (R (R (R Z5151 u14 14) u78 78) u100 100) u107 107),Z577,Z577⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z6446 u64 64),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2578 49),(R Z7301 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4432 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z968,(R Z5365 u103 103),Z968,Z968⟩,⟨(R u104 Z1966 104),Z6748,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u60 Z2950 60),Z7494,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z189 u100 100),Z4939,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1193,(R Z5621 u120 120),Z1193,Z1193⟩,⟨(R u60 Z2250 60),Z6845,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z7659 u24 24) u64 64) u88 88),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5079 u14 14) u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1442 91),(R (R Z6188 u24 24) u88 88),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R (R Z2459 u40 40) u64 64),Z7163,(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,⟨Z3639,(R Z7781 u64 64),Z3639,Z3639⟩⟩,⟨⟨Z601,(R (R Z5173 u14 14) u78 78),Z601,Z601⟩,⟨Z1645,(R (R Z6482 u24 24) u88 88),Z1645,Z1645⟩,⟨(R u113 Z2617 113),Z7347,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4736,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1005,(R Z5423 u103 103),Z1005,Z1005⟩,⟨(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120),Z6773,(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120)⟩,⟨(R Z2996 u124 124),Z7532,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z270,Z4972,Z270,Z270⟩,⟨Z1330,(R (R Z5823 u103 103) u107 107),Z1330,Z1330⟩,⟨(R u45 Z2298 45),Z6869,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3357,(R (R (R Z7686 u24 24) u64 64) u88 88),Z3357,Z3357⟩⟩,⟨⟨Z505,(R (R (R Z5098 u14 14) u78 78) u120 120),Z505,Z505⟩,⟨(R u93 Z1486 93),(R Z6300 u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2511 113),Z7211,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3710,Z7823,Z3710,Z3710⟩⟩,⟨⟨Z729,(R Z5214 u103 103),Z729,Z729⟩,⟨Z1723,Z6536,Z1723,Z1723⟩,⟨(R u113 Z2713 113),(R Z7400 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R (R Z4132 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4769,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1039,(R Z5494 u107 107),Z1039,Z1039⟩,⟨Z2170,Z6795,Z2170,Z2170⟩,⟨(R u60 Z3072 60),Z7579,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z309,(R Z5021 u103 103),Z309,Z309⟩,⟨Z1359,Z5992,Z1359,Z1359⟩,⟨(R u109 Z2325 109),(R (R Z6979 u24 24) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3470,Z7718,Z3470,Z3470⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z5120 u14 14) u78 78),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u29 Z1502 29),Z6362,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2529 49),(R Z7264 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3763,(R Z7852 u64 64),Z3763,Z3763⟩⟩,⟨⟨Z795,(R Z5262 u107 107),Z795,Z795⟩,⟨Z1788,(R Z6600 u64 64),Z1788,Z1788⟩,⟨(R Z2784 u120 120),(R Z7434 u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩,(R (R (R Z4160 u14 14) u78 78) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4260,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z929,(R Z5323 u120 120),Z929,Z929⟩,⟨(R Z1920 u103 103),Z6704,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),(R Z7469 u80 80),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z164,(R (R (R Z4911 u14 14) u78 78) u100 100),Z164,Z164⟩,⟨Z1140,(R Z5575 u107 107),Z1140,Z1140⟩,⟨Z2209,(R (R (R Z6828 u24 24) u64 64) u88 88),Z2209,Z2209⟩,⟨Z3208,(R (R Z7646 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨Z355,(R (R Z5064 u14 14) u78 78),Z355,Z355⟩,⟨Z1413,Z6080,Z1413,Z1413⟩,⟨(R u45 Z2386 45),Z7118,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3566,Z7755,Z3566,Z3566⟩⟩,⟨⟨Z581,(R (R (R Z5157 u14 14) u78 78) u103 103),Z581,Z581⟩,⟨(R u93 Z1582 93),(R (R Z6454 u24 24) u88 88),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2589 49),(R (R Z7306 u64 64) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4538 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z979 91),(R Z5375 u100 100),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1990,(R (R Z6752 u24 24) u88 88),Z1990,Z1990⟩,⟨(R u60 Z2961 60),(R (R Z7503 u24 24) u88 88),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R Z193 u100 100),Z4947,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R Z1198 u88 88),Z5645,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u60 Z2256 60),Z6850,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3320,(R (R Z7670 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨Z455,(R (R Z5083 u14 14) u78 78),Z455,Z455⟩,⟨Z1450,Z6210,Z1450,Z1450⟩,⟨Z2467,(R Z7173 u80 80),Z2467,Z2467⟩,⟨Z3649,(R Z7786 u64 64),Z3649,Z3649⟩⟩,⟨⟨Z611,(R (R (R (R Z5179 u14 14) u78 78) u107 107) u120 120),Z611,Z611⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R (R Z6490 u24 24) u64 64) u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u60 Z2646 60),Z7360,(R u60 Z2646 60),(R u60 Z2646 60)⟩,(R (R Z3978 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4751 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1018,Z5434,Z1018,Z1018⟩,⟨(R u109 Z2116 109),(R Z6780 u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7546,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z277,Z4980,Z277,Z277⟩,⟨Z1343,(R Z5841 u107 107),Z1343,Z1343⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6873 u64 64),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3376,Z7691,Z3376,Z3376⟩⟩,⟨⟨Z509,(R (R (R Z5105 u14 14) u78 78) u100 100),Z509,Z509⟩,⟨(R u93 Z1490 93),(R Z6312 u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2515 113),(R (R (R Z7237 u24 24) u64 64) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3721,Z7830,Z3721,Z3721⟩⟩,⟨⟨(R Z771 u80 80),Z5220,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1737,Z6548,Z1737,Z1737⟩,⟨Z2734,(R Z7416 u80 80),Z2734,Z2734⟩,(R (R Z4140 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4784,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1044 29),Z5533,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2175,(R Z6805 u64 64),Z2175,Z2175⟩,⟨(R (R u60 Z3077 60) u64 64),Z7602,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z323,(R Z5029 u103 103),Z323,Z323⟩,⟨(R u91 Z1392 91),Z6006,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u45 Z2330 45),(R Z7026 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3495,(R Z7726 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z565,(R (R Z5125 u14 14) u78 78),Z565,Z565⟩,⟨(R u29 Z1509 29),(R (R Z6404 u24 24) u88 88),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2549 113),Z7275,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3773⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5281 u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z6644,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨Z2790,(R Z7440 u80 80),Z2790,Z2790⟩,(R (R (R Z4167 u14 14) u78 78) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4306,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z933,(R Z5332 u103 103),Z933,Z933⟩,⟨(R Z1946 u40 40),(R Z6712 u64 64),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2916 u61 61),(R Z7475 u80 80),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z172,(R (R (R Z4915 u14 14) u78 78) u107 107),Z172,Z172⟩,⟨(R Z1144 u88 88),Z5599,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2214,Z6833,Z2214,Z2214⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7650 u24 24) u88 88),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z5068 u14 14) u78 78),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1427,(R (R Z6124 u24 24) u88 88),Z1427,Z1427⟩,⟨(R u63 (R u45 Z2396 45) 63),Z7133,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3616,(R Z7765 u64 64),Z3616,Z3616⟩⟩,⟨⟨Z585,(R (R (R Z5161 u14 14) u78 78) u120 120),Z585,Z585⟩,⟨Z1606,(R (R Z6466 u24 24) u88 88),Z1606,Z1606⟩,⟨(R u113 Z2603 113),Z7318,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4576 u100 100) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z991,Z5388,Z991,Z991⟩,⟨(R Z1998 u40 40),Z6759,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2979,(R (R Z7508 u24 24) u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z227 65),Z4957,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1286 93),(R Z5738 u107 107),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u60 Z2261 60),Z6854,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3331,(R (R Z7674 u24 24) u88 88),Z3331,Z3331⟩⟩,⟨⟨Z483,(R (R Z5089 u14 14) u78 78),Z483,Z483⟩,⟨(R Z1465 u124 124),(R Z6232 u64 64),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u104 Z2478 104),Z7183,(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3677,(R Z7793 u64 64),Z3677,Z3677⟩⟩,⟨⟨(R Z616 u80 80),(R (R (R Z5188 u14 14) u78 78) u120 120),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6508,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z7377,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩,Z4070⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4757 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1025,Z5441,Z1025,Z1025⟩,⟨Z2150,(R Z6784 u80 80),Z2150,Z2150⟩,⟨(R u60 Z3055 60),(R (R Z7567 u24 24) u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z294 u78 78),(R Z5004 u103 103),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1348,Z5962,Z1348,Z1348⟩,⟨(R u109 Z2316 109),(R Z6882 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3417,Z7702,Z3417,Z3417⟩⟩,⟨⟨Z519,(R (R (R Z5109 u14 14) u78 78) u107 107),Z519,Z519⟩,⟨(R u93 Z1494 93),(R Z6326 u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2519 113),Z7242,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3738,(R Z7836 u64 64),Z3738,Z3738⟩⟩,⟨⟨Z776,Z5230,Z776,Z776⟩,⟨(R Z1759 u100 100),Z6564,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2754,(R (R (R Z7425 u24 24) u80 80) u88 88),Z2754,Z2754⟩,(R (R (R Z4149 u14 14) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4822 u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1076 93),(R Z5538 u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2179,Z6811,Z2179,Z2179⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7621,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z332,(R Z5036 u107 107),Z332,Z332⟩,⟨(R u91 Z1396 91),Z6020,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R u45 Z2335 45),(R Z7078 u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3501,Z7736,Z3501,Z3501⟩⟩,⟨⟨Z569,(R (R Z5141 u14 14) u78 78),Z569,Z569⟩,⟨(R u93 Z1531 93),Z6422,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2553 113),(R Z7286 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3823⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5288 u103 103) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1821,Z6662,Z1821,Z1821⟩,⟨(R u63 Z2801 63),(R Z7444 u80 80),(R u63 Z2801 63),(R u63 Z2801 63)⟩,(R (R Z4172 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4336,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z959,Z5347,Z959,Z959⟩,⟨Z1960,Z6737,Z1960,Z1960⟩,⟨(R u113 Z2933 113),(R (R Z7485 u64 64) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z179,Z4923,Z179,Z179⟩,⟨Z1148,Z5606,Z1148,Z1148⟩,⟨(R u60 Z2245 60),Z6841,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R Z7655 u24 24) u88 88),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z5074 u14 14) u78 78),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u60 Z1432 60),Z6172,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2435,Z7152,Z2435,Z2435⟩,⟨Z3632,Z7777,Z3632,Z3632⟩⟩,⟨⟨Z594,(R (R (R Z5167 u14 14) u78 78) u103 103),Z594,Z594⟩,⟨(R (R Z1630 u24 24) u64 64),(R (R Z6474 u24 24) u88 88),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u113 Z2613 113),(R (R Z7336 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4714 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z998,(R (R Z5404 u107 107) u120 120),Z998,Z998⟩,⟨(R u104 Z2071 104),(R Z6764 u80 80),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2992,Z7516,Z2992,Z2992⟩⟩,⟨⟨Z244,Z4968,Z244,Z244⟩,⟨Z1307,(R Z5772 u100 100),Z1307,Z1307⟩,⟨(R (R (R Z2292 u100 100) u107 107) u124 124),Z6865,(R (R (R Z2292 u100 100) u107 107) u124 124),(R (R (R Z2292 u100 100) u107 107) u124 124)⟩,⟨Z3339,(R (R Z7680 u24 24) u88 88),Z3339,Z3339⟩⟩,⟨⟨Z495,(R (R (R Z5094 u14 14) u78 78) u103 103),Z495,Z495⟩,⟨(R u29 Z1475 29),(R (R Z6248 u24 24) u88 88),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2507 113),(R Z7191 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3686,Z7819,Z3686,Z3686⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5206,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6524,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),Z7386,(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩,(R (R Z4124 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z4762 u14 14) u78 78) u107 107),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1035,(R (R Z5469 u100 100) u120 120),Z1035,Z1035⟩,⟨Z2160,(R Z6789 u80 80),Z2160,Z2160⟩,⟨(R u60 Z3062 60),(R (R Z7572 u24 24) u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z299 u78 78),Z5010,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1355,(R (R Z5982 u24 24) u88 88),Z1355,Z1355⟩,⟨(R u109 Z2320 109),(R (R Z6971 u24 24) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3460,Z7714,Z3460,Z3460⟩⟩,⟨⟨(R Z536 u27 27),(R (R Z5116 u14 14) u78 78),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u93 Z1498 93),(R (R Z6348 u64 64) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2524 49),Z7251,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3759,(R Z7841 u64 64),Z3759,Z3759⟩⟩,⟨⟨Z785,Z5242,Z785,Z785⟩,⟨Z1763,Z6576,Z1763,Z1763⟩,⟨Z2780,(R (R (R Z7430 u24 24) u80 80) u88 88),Z2780,Z2780⟩,(R (R Z4154 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,(R (R Z4879 u103 103) u120 120),Z141,Z141⟩,⟨Z1091,(R Z5551 u103 103),Z1091,Z1091⟩,⟨Z2184,(R (R Z6819 u24 24) u88 88),Z2184,Z2184⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7636 u24 24) u88 88),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z347,(R Z5047 u120 120),Z347,Z347⟩,⟨(R u91 Z1405 91),Z6030,(R u91 Z1405 91),(R u91 Z1405 91)⟩,⟨(R u109 Z2358 109),(R Z7106 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3512,(R Z7740 u64 64),Z3512,Z3512⟩⟩,⟨⟨Z573,(R (R Z5146 u14 14) u78 78),Z573,Z573⟩,⟨(R u29 Z1555 29),Z6436,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2557 113),(R (R (R Z7295 u24 24) u80 80) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3830⟩,⟨⟨Z906,Z5305,Z906,Z906⟩,⟨Z1828,(R Z6672 u64 64),Z1828,Z1828⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z7452 u64 64) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩,(R (R Z4182 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4222 u103 103),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z926,Z5318,Z926,Z926⟩,⟨(R Z1844 u40 40),Z6696,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2841,(R Z7459 u80 80),Z2841,Z2841⟩⟩,⟨⟨Z161,(R (R Z4907 u14 14) u78 78),Z161,Z161⟩,⟨Z1128,(R Z5564 u103 103),Z1128,Z1128⟩,⟨Z2197,(R (R Z6825 u24 24) u88 88),Z2197,Z2197⟩,⟨Z3199,(R (R (R Z7642 u24 24) u64 64) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z5060 u14 14) u78 78),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u91 Z1410 91),(R (R Z6054 u24 24) u88 88),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u45 Z2383 45),(R (R Z7114 u24 24) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3540,Z7752,Z3540,Z3540⟩⟩,⟨⟨Z578,(R (R (R Z5152 u14 14) u78 78) u100 100),Z578,Z578⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z6448 u64 64),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2579 49),(R Z7302 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4444,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z969,(R Z5367 u107 107),Z969,Z969⟩,⟨Z1969,(R Z6749 u80 80),Z1969,Z1969⟩,⟨Z2952,Z7495,Z2952,Z2952⟩⟩,⟨⟨(R Z190 u100 100),Z4941,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1195 u88 88),Z5623,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2251,Z6846,Z2251,Z2251⟩,⟨(R (R Z3316 u120 120) u124 124),(R (R Z7667 u24 24) u88 88),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5080 u14 14) u78 78) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u91 Z1444 91),Z6194,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R (R Z2460 u40 40) u64 64),(R Z7169 u64 64),(R (R Z2460 u40 40) u64 64),(R (R Z2460 u40 40) u64 64)⟩,⟨Z3641,Z7782,Z3641,Z3641⟩⟩,⟨⟨Z605,(R (R (R Z5174 u14 14) u78 78) u120 120),Z605,Z605⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z6484 u24 24) u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2628,Z7349,Z2628,Z2628⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4737,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1009,(R Z5425 u107 107),Z1009,Z1009⟩,⟨Z2083,Z6774,Z2083,Z2083⟩,⟨(R Z2998 u124 124),Z7533,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4973 u107 107),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1335,(R (R (R Z5824 u103 103) u107 107) u120 120),Z1335,Z1335⟩,⟨(R u45 Z2299 45),Z6870,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3359,(R (R (R Z7687 u24 24) u64 64) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z5100 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1487 93),(R (R (R Z6302 u24 24) u80 80) u88 88),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2512 113),Z7223,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3716,Z7824,Z3716,Z3716⟩⟩,⟨⟨Z747,Z5215,Z747,Z747⟩,⟨Z1734,Z6542,Z1734,Z1734⟩,⟨(R u113 Z2714 113),(R Z7407 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R (R Z4134 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4771,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1040 u88 88),Z5516,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2171,Z6797,Z2171,Z2171⟩,⟨(R (R u60 Z3073 60) u64 64),Z7582,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z310,(R Z5023 u107 107),Z310,Z310⟩,⟨(R u91 Z1388 91),Z5994,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u109 Z2326 109),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3488,Z7719,Z3488,Z3488⟩⟩,⟨⟨(R u91 Z550 91),(R (R (R Z5121 u14 14) u78 78) u107 107),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u29 Z1504 29),Z6366,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2530 49),Z7272,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3764⟩,⟨⟨Z796,(R Z5264 u120 120),Z796,Z796⟩,⟨Z1789,Z6630,Z1789,Z1789⟩,⟨Z2785,(R Z7435 u80 80),Z2785,Z2785⟩,(R (R Z4162 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4262,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z930,Z5325,Z930,Z930⟩,⟨Z1924,(R Z6706 u64 64),Z1924,Z1924⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),(R Z7470 u80 80),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z165,(R (R Z4912 u14 14) u78 78),Z165,Z165⟩,⟨Z1141,(R Z5577 u120 120),Z1141,Z1141⟩,⟨Z2210,Z6829,Z2210,Z2210⟩,⟨Z3209,(R (R Z7647 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨Z358,(R (R (R Z5065 u14 14) u78 78) u103 103),Z358,Z358⟩,⟨Z1424,(R Z6098 u64 64),Z1424,Z1424⟩,⟨(R u45 Z2393 45),Z7124,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3613,(R Z7758 u64 64),Z3613,Z3613⟩⟩,⟨⟨Z582,(R (R Z5158 u14 14) u78 78),Z582,Z582⟩,⟨(R u93 (R u91 Z1590 91) 93),(R (R Z6456 u24 24) u88 88),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u49 Z2590 49),Z7311,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4546,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z980 91),(R (R Z5376 u100 100) u107 107),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1994,Z6753,Z1994,Z1994⟩,⟨(R u60 Z2962 60),(R (R Z7505 u24 24) u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u1 Z195 1),Z4952,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1199 u88 88),(R Z5648 u120 120),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u60 Z2258 60),Z6851,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3323,(R (R Z7671 u24 24) u88 88),Z3323,Z3323⟩⟩,⟨⟨Z459,(R (R (R Z5084 u14 14) u78 78) u120 120),Z459,Z459⟩,⟨Z1451,Z6212,Z1451,Z1451⟩,⟨(R u104 Z2469 104),Z7177,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3651,Z7787,Z3651,Z3651⟩⟩,⟨⟨(R Z612 u80 80),(R (R (R Z5181 u14 14) u78 78) u107 107),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R (R Z6492 u24 24) u64 64) u88 88),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2647,Z7363,Z2647,Z2647⟩,(R (R Z3980 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4752 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1019,Z5436,Z1019,Z1019⟩,⟨(R u109 Z2128 109),(R (R (R Z6781 u24 24) u80 80) u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u63 Z3011 63),Z7550,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z285,Z4986,Z285,Z285⟩,⟨Z1344,(R (R Z5853 u107 107) u120 120),Z1344,Z1344⟩,⟨(R u109 Z2313 109),Z6875,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3384,(R Z7696 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z5106 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1491 93),(R Z6314 u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2516 113),Z7238,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3722,(R Z7831 u64 64),Z3722,Z3722⟩⟩,⟨⟨(R Z772 u80 80),Z5224,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1755,Z6552,Z1755,Z1755⟩,⟨Z2748,(R (R Z7422 u64 64) u80 80),Z2748,Z2748⟩,(R (R Z4146 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4797,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1050 29),(R Z5534 u103 103),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2176,(R (R Z6806 u24 24) u88 88),Z2176,Z2176⟩,⟨(R (R u60 Z3078 60) u64 64),Z7612,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z328,(R (R Z5030 u103 103) u107 107),Z328,Z328⟩,⟨(R u91 Z1393 91),Z6008,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u45 Z2331 45),(R Z7033 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3496,Z7730,Z3496,Z3496⟩⟩,⟨⟨Z566,(R (R (R Z5138 u14 14) u78 78) u100 100),Z566,Z566⟩,⟨(R u93 Z1527 93),Z6408,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2550 113),(R Z7277 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3774⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5283,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6648,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u63 Z2795 63),(R Z7441 u80 80),(R u63 Z2795 63),(R u63 Z2795 63)⟩,(R (R (R Z4168 u14 14) u78 78) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4326,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z934,(R Z5336 u120 120),Z934,Z934⟩,⟨(R Z1948 u40 40),(R (R Z6719 u24 24) u88 88),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2921 113),(R Z7476 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z173,(R (R Z4916 u14 14) u78 78),Z173,Z173⟩,⟨(R Z1145 u88 88),(R Z5600 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2215,Z6835,Z2215,Z2215⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R (R Z7651 u24 24) u64 64) u88 88),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u104 Z383 104),(R (R (R Z5069 u14 14) u78 78) u120 120),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u60 Z1428 60),Z6134,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2397 45),(R Z7136 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3617,(R Z7767 u64 64),Z3617,Z3617⟩⟩,⟨⟨Z590,(R (R Z5163 u14 14) u78 78),Z590,Z590⟩,⟨Z1612,(R (R Z6468 u24 24) u88 88),Z1612,Z1612⟩,⟨(R u113 Z2604 113),(R (R Z7320 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4584 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z992,(R (R Z5393 u103 103) u120 120),Z992,Z992⟩,⟨(R Z1999 u40 40),Z6760,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2989,(R (R Z7509 u24 24) u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z232 65),(R Z4958 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1287 93),(R (R Z5739 u107 107) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u60 Z2262 60),(R Z6855 u64 64),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3333,(R (R (R Z7677 u24 24) u64 64) u88 88),Z3333,Z3333⟩⟩,⟨⟨(R Z485 u14 14),(R (R Z5091 u14 14) u78 78),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u29 Z1468 29),(R Z6234 u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2484 u80 80),(R Z7187 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3680,(R Z7795 u64 64),Z3680,Z3680⟩⟩,⟨⟨(R Z617 u80 80),Z5197,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6512,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2676 u120 120) u124 124),Z7378,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,Z4114⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4758 u14 14) u78 78) u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1029,(R Z5456 u103 103),Z1029,Z1029⟩,⟨Z2151,(R Z6786 u80 80),Z2151,Z2151⟩,⟨(R u60 Z3056 60),(R (R Z7568 u24 24) u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z295 u78 78),Z5005,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1349,Z5966,Z1349,Z1349⟩,⟨(R u109 Z2317 109),(R Z6883 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3424,(R Z7704 u64 64),Z3424,Z3424⟩⟩,⟨⟨Z525,(R (R Z5110 u14 14) u78 78),Z525,Z525⟩,⟨(R u93 Z1495 93),(R Z6328 u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2521 113),(R Z7247 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3739,Z7838,Z3739,Z3739⟩⟩,⟨⟨Z782,(R Z5231 u120 120),Z782,Z782⟩,⟨(R Z1760 u100 100),(R Z6566 u64 64),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2768,(R (R (R Z7427 u24 24) u80 80) u88 88),Z2768,Z2768⟩,(R (R (R Z4150 u14 14) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4824,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1077 93),(R (R Z5543 u100 100) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2180,Z6812,Z2180,Z2180⟩,⟨Z3158,(R Z7629 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z334,Z5037,Z334,Z334⟩,⟨(R u91 Z1400 91),Z6024,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u45 Z2337 45),(R (R Z7095 u24 24) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3503,Z7737,Z3503,Z3503⟩⟩,⟨⟨Z570,(R (R (R Z5142 u14 14) u78 78) u107 107),Z570,Z570⟩,⟨(R u93 Z1533 93),Z6424,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2554 113),(R Z7289 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3826⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5290 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1822,Z6664,Z1822,Z1822⟩,⟨(R u63 Z2804 63),(R Z7446 u80 80),(R u63 Z2804 63),(R u63 Z2804 63)⟩,(R (R (R Z4174 u14 14) u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4338 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z960 u27 27),(R Z5348 u120 120),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u104 Z1961 104),Z6741,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u113 Z2939 113),(R (R Z7487 u64 64) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z181,Z4926,Z181,Z181⟩,⟨Z1167,(R (R Z5609 u100 100) u103 103),Z1167,Z1167⟩,⟨Z2246,Z6842,Z2246,Z2246⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R Z7656 u24 24) u88 88),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z5075 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1433 60),(R Z6174 u80 80),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2448,Z7154,Z2448,Z2448⟩,⟨Z3633,Z7778,Z3633,Z3633⟩⟩,⟨⟨Z595,(R (R (R (R Z5168 u14 14) u78 78) u103 103) u120 120),Z595,Z595⟩,⟨(R (R Z1631 u24 24) u64 64),(R (R Z6476 u24 24) u88 88),(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u113 Z2614 113),(R (R Z7337 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4733 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z999,(R Z5408 u120 120),Z999,Z999⟩,⟨(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120),Z6768,(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120)⟩,⟨(R Z2993 u124 124),Z7524,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z247,(R Z4969 u100 100),Z247,Z247⟩,⟨Z1322,(R (R (R Z5775 u100 100) u107 107) u120 120),Z1322,Z1322⟩,⟨(R (R (R Z2293 u100 100) u107 107) u124 124),Z6866,(R (R (R Z2293 u100 100) u107 107) u124 124),(R (R (R Z2293 u100 100) u107 107) u124 124)⟩,⟨Z3341,(R (R (R Z7681 u24 24) u64 64) u88 88),Z3341,Z3341⟩⟩,⟨⟨Z499,(R (R Z5095 u14 14) u78 78),Z499,Z499⟩,⟨(R u29 Z1477 29),Z6270,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2508 113),(R Z7195 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3688,Z7820,Z3688,Z3688⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5211,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6528,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),(R Z7387 u64 64),(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩,(R (R Z4126 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4763 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1036 u88 88),(R (R Z5484 u103 103) u120 120),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2164,(R (R Z6792 u64 64) u80 80),Z2164,Z2164⟩,⟨(R u60 Z3066 60),(R (R Z7573 u24 24) u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z300,(R (R Z5015 u100 100) u107 107),Z300,Z300⟩,⟨Z1356,(R (R Z5984 u24 24) u88 88),Z1356,Z1356⟩,⟨(R u109 Z2322 109),(R (R Z6973 u24 24) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3463,Z7715,Z3463,Z3463⟩⟩,⟨⟨Z539,(R (R (R Z5117 u14 14) u78 78) u100 100),Z539,Z539⟩,⟨(R u93 Z1499 93),(R (R Z6354 u24 24) u88 88),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2525 49),Z7258,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3760,(R Z7842 u64 64),Z3760,Z3760⟩⟩,⟨⟨Z786,(R Z5243 u120 120),Z786,Z786⟩,⟨Z1765,Z6578,Z1765,Z1765⟩,⟨(R Z2781 u120 120),(R (R (R Z7431 u24 24) u80 80) u88 88),(R Z2781 u120 120),(R Z2781 u120 120)⟩,(R (R Z4156 u14 14) u78 78)⟩⟩,⟨⟨⟨Z154,(R Z4881 u103 103),Z154,Z154⟩,⟨Z1095,Z5557,Z1095,Z1095⟩,⟨Z2185,(R (R Z6820 u24 24) u88 88),Z2185,Z2185⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7637 u24 24) u88 88),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R Z348 u103 103),Z5049,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u91 Z1406 91),Z6036,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R u109 Z2360 109),(R (R Z7108 u24 24) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3527,Z7748,Z3527,Z3527⟩⟩,⟨⟨Z574,(R (R (R Z5148 u14 14) u78 78) u100 100),Z574,Z574⟩,⟨(R u29 Z1556 29),Z6440,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2558 113),(R Z7296 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3835⟩,⟨⟨Z907,(R Z5308 u120 120),Z907,Z907⟩,⟨Z1832,(R Z6688 u64 64),Z1832,Z1832⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7454 u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,(R (R Z4184 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4224 u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z927,(R Z5319 u103 103),Z927,Z927⟩,⟨(R u45 Z1873 45),(R Z6698 u64 64),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z2861 u40 40) u64 64),(R (R Z7460 u64 64) u80 80),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z162,(R (R Z4908 u14 14) u78 78),Z162,Z162⟩,⟨Z1131,(R Z5572 u107 107),Z1131,Z1131⟩,⟨Z2198,(R (R Z6826 u24 24) u88 88),Z2198,Z2198⟩,⟨Z3205,(R (R Z7643 u24 24) u88 88),Z3205,Z3205⟩⟩,⟨⟨Z353,(R (R Z5062 u14 14) u78 78),Z353,Z353⟩,⟨(R u91 Z1411 91),Z6062,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u45 Z2384 45),(R (R Z7115 u24 24) u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3543,(R Z7753 u64 64),Z3543,Z3543⟩⟩,⟨⟨Z579,(R (R (R (R Z5153 u14 14) u78 78) u100 100) u120 120),Z579,Z579⟩,⟨(R u93 (R u91 Z1580 91) 93),(R (R Z6450 u24 24) u88 88),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u49 Z2587 49),(R Z7303 u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4454 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z970 91),(R Z5369 u120 120),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1975,Z6750,Z1975,Z1975⟩,⟨(R u60 Z2958 60),(R (R Z7501 u24 24) u88 88),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z191 u100 100),(R Z4944 u103 103),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R Z1196 u88 88),(R (R Z5628 u103 103) u120 120),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u60 Z2252 60),(R Z6847 u64 64),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3318,(R (R Z7668 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5081 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1445 91),Z6198,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R (R Z2461 u40 40) u64 64),(R Z7171 u64 64),(R (R Z2461 u40 40) u64 64),(R (R Z2461 u40 40) u64 64)⟩,⟨Z3642,Z7783,Z3642,Z3642⟩⟩,⟨⟨Z606,(R (R Z5176 u14 14) u78 78),Z606,Z606⟩,⟨(R Z1654 u88 88),(R (R Z6486 u24 24) u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u60 Z2639 60),Z7353,(R u60 Z2639 60),(R u60 Z2639 60)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4740,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1015 u24 24),Z5426,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u45 Z2084 45),Z6775,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2999,Z7537,Z2999,Z2999⟩⟩,⟨⟨(R Z273 u14 14),Z4974,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1336,(R (R Z5828 u103 103) u120 120),Z1336,Z1336⟩,⟨(R u45 Z2302 45),Z6871,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3373,Z7688,Z3373,Z3373⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z5102 u14 14) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1488 93),(R (R (R Z6304 u24 24) u80 80) u88 88),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2513 113),(R (R Z7231 u24 24) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3718,(R Z7826 u64 64),Z3718,Z3718⟩⟩,⟨⟨Z748,(R Z5216 u107 107),Z748,Z748⟩,⟨Z1735,Z6544,Z1735,Z1735⟩,⟨(R u113 Z2719 113),(R (R Z7410 u64 64) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R (R Z4136 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4773,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1041 u88 88),(R Z5517 u120 120),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2172,Z6799,Z2172,Z2172⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7596 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z320,(R Z5025 u120 120),Z320,Z320⟩,⟨(R u91 Z1389 91),Z5996,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u109 Z2328 109),Z7002,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3489,Z7720,Z3489,Z3489⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z5122 u14 14) u78 78),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u29 Z1505 29),(R Z6400 u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2531 49),Z7273,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3765⟩,⟨⟨Z797,(R (R Z5269 u100 100) u103 103),Z797,Z797⟩,⟨Z1791,Z6632,Z1791,Z1791⟩,⟨(R Z2786 u120 120),(R Z7437 u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩,(R (R Z4164 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4273 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z931,Z5329,Z931,Z931⟩,⟨Z1943,(R Z6708 u64 64),Z1943,Z1943⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),(R Z7471 u80 80),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z166,(R (R (R Z4913 u14 14) u78 78) u103 103),Z166,Z166⟩,⟨(R Z1142 u88 88),Z5579,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2212,Z6830,Z2212,Z2212⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7648 u24 24) u88 88),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z364,(R (R Z5066 u14 14) u78 78),Z364,Z364⟩,⟨Z1425,Z6120,Z1425,Z1425⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z7127 u64 64),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3614,Z7759,Z3614,Z3614⟩⟩,⟨⟨Z583,(R (R (R Z5159 u14 14) u78 78) u107 107),Z583,Z583⟩,⟨(R u93 (R u91 Z1591 91) 93),(R (R Z6458 u24 24) u88 88),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u49 Z2591 49),Z7313,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4556 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z985,(R Z5377 u100 100),Z985,Z985⟩,⟨Z1995,Z6757,Z1995,Z1995⟩,⟨Z2965,(R (R Z7506 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z221 65),Z4955,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1200,(R (R Z5728 u103 103) u120 120),Z1200,Z1200⟩,⟨(R u60 Z2259 60),Z6852,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3325,(R (R (R Z7672 u24 24) u64 64) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z475,(R (R Z5086 u14 14) u78 78),Z475,Z475⟩,⟨Z1453,Z6228,Z1453,Z1453⟩,⟨(R u104 Z2472 104),Z7181,(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨Z3656,Z7788,Z3656,Z3656⟩⟩,⟨⟨(R Z613 u80 80),(R (R (R Z5183 u14 14) u78 78) u120 120),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6496,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u60 Z2648 60),Z7364,(R u60 Z2648 60),(R u60 Z2648 60)⟩,(R (R Z4050 u14 14) u78 78)⟩⟩,⟨⟨⟨Z87,(R (R Z4754 u14 14) u78 78),Z87,Z87⟩,⟨Z1023,Z5438,Z1023,Z1023⟩,⟨(R Z2133 u107 107),(R Z6782 u80 80),(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨(R (R (R Z3046 u107 107) u124 124) u127 127),Z7555,(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R (R Z3046 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z286,(R Z5002 u100 100),Z286,Z286⟩,⟨Z1345,(R (R Z5858 u107 107) u120 120),Z1345,Z1345⟩,⟨(R u109 Z2314 109),(R Z6877 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3385,Z7698,Z3385,Z3385⟩⟩,⟨⟨(R Z511 u78 78),(R (R (R Z5107 u14 14) u78 78) u103 103),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1492 93),(R Z6316 u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2517 113),Z7239,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3733,(R Z7832 u64 64),Z3733,Z3733⟩⟩,⟨⟨(R Z773 u80 80),(R Z5225 u100 100),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1756,Z6554,Z1756,Z1756⟩,⟨Z2749,(R (R (R Z7423 u24 24) u80 80) u88 88),Z2749,Z2749⟩,(R (R Z4147 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4805 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1051 29),Z5535,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z2177,Z6807,Z2177,Z2177⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7616,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z329,(R Z5031 u103 103),Z329,Z329⟩,⟨(R u91 Z1394 91),Z6012,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u45 Z2332 45),(R (R Z7056 u24 24) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3498,Z7734,Z3498,Z3498⟩⟩,⟨⟨Z567,(R (R Z5139 u14 14) u78 78),Z567,Z567⟩,⟨(R u93 Z1528 93),Z6410,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2551 113),Z7279,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3794⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5286 u103 103) u107 107),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1817 u103 103) u107 107),Z6656,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u63 Z2796 63),(R Z7442 u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩,(R (R Z4170 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4332 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z936,Z5341,Z936,Z936⟩,⟨(R u104 Z1951 104),(R Z6730 u64 64),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u113 Z2927 113),(R (R Z7478 u64 64) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z175,(R (R (R Z4917 u14 14) u78 78) u120 120),Z175,Z175⟩,⟨Z1146,Z5601,Z1146,Z1146⟩,⟨Z2242,(R Z6838 u64 64),Z2242,Z2242⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7653 u24 24) u88 88),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z5071 u14 14) u78 78),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u60 Z1429 60),(R Z6166 u64 64),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z7138,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3618,(R Z7768 u64 64),Z3618,Z3618⟩⟩,⟨⟨Z591,(R (R (R Z5165 u14 14) u78 78) u103 103),Z591,Z591⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z6470 u24 24) u88 88),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2605 113),Z7325,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4634 u103 103) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z993,(R Z5395 u103 103),Z993,Z993⟩,⟨(R Z2001 u40 40),Z6762,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2990,(R (R Z7510 u24 24) u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z233 65),Z4961,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 (R u91 Z1292 91) 93),(R (R (R Z5764 u100 100) u103 103) u120 120),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2281,Z6863,Z2281,Z2281⟩,⟨Z3335,(R (R Z7678 u24 24) u88 88),Z3335,Z3335⟩⟩,⟨⟨Z488,(R (R (R Z5092 u14 14) u78 78) u100 100),Z488,Z488⟩,⟨(R u29 Z1470 29),Z6238,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2505 49),(R Z7189 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3682,(R Z7796 u64 64),Z3682,Z3682⟩⟩,⟨⟨Z618,(R Z5200 u103 103),Z618,Z618⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6518,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2677 u100 100) u120 120),Z7379,(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩,(R (R Z4122 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4760 u14 14) u78 78) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1030,(R Z5458 u107 107),Z1030,Z1030⟩,⟨Z2156,(R Z6787 u80 80),Z2156,Z2156⟩,⟨(R u60 Z3060 60),(R (R Z7569 u24 24) u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z297 u78 78),(R Z5006 u107 107),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1353,(R Z5970 u80 80),Z1353,Z1353⟩,⟨(R u109 Z2318 109),(R (R (R Z6934 u24 24) u80 80) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3427,Z7712,Z3427,Z3427⟩⟩,⟨⟨Z530,(R (R (R Z5111 u14 14) u78 78) u120 120),Z530,Z530⟩,⟨(R u93 Z1496 93),(R Z6342 u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2522,Z7248,Z2522,Z2522⟩,⟨Z3756,(R Z7839 u64 64),Z3756,Z3756⟩⟩,⟨⟨Z783,Z5233,Z783,Z783⟩,⟨(R Z1761 u100 100),(R Z6568 u64 64),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2769,(R (R (R Z7428 u24 24) u80 80) u88 88),Z2769,Z2769⟩,(R (R (R Z4151 u14 14) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4830 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1082 93),(R (R Z5547 u100 100) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2182,(R Z6817 u64 64),Z2182,Z2182⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z7633 u24 24) u88 88),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z340,(R Z5042 u107 107),Z340,Z340⟩,⟨(R u91 Z1401 91),(R Z6026 u64 64),(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u109 Z2356 109),Z7097,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3505,Z7738,Z3505,Z3505⟩⟩,⟨⟨Z571,(R (R Z5143 u14 14) u78 78),Z571,Z571⟩,⟨(R u93 Z1535 93),Z6428,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2555 113),(R Z7291 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3827⟩,⟨⟨Z883,(R Z5292 u107 107),Z883,Z883⟩,⟨Z1826,Z6668,Z1826,Z1826⟩,⟨(R u63 Z2807 63),(R Z7447 u80 80),(R u63 Z2807 63),(R u63 Z2807 63)⟩,(R (R (R Z4175 u14 14) u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4392 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z962 u27 27),Z5350,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R u104 Z1962 104),Z6744,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2942,(R (R Z7489 u24 24) u88 88),Z2942,Z2942⟩⟩,⟨⟨Z184,(R Z4929 u103 103),Z184,Z184⟩,⟨(R Z1170 u24 24),(R Z5610 u100 100),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u60 Z2248 60),Z6843,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7657 u24 24) u88 88),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5077 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1440 91),Z6182,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z7157 u64 64),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3635,Z7779,Z3635,Z3635⟩⟩,⟨⟨Z599,(R (R (R Z5170 u14 14) u78 78) u103 103),Z599,Z599⟩,⟨(R (R Z1632 u24 24) u64 64),(R (R Z6478 u24 24) u88 88),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u113 Z2615 113),(R (R Z7339 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4734,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1003,(R Z5413 u120 120),Z1003,Z1003⟩,⟨(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120),Z6769,(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120)⟩,⟨(R Z2994 u124 124),Z7525,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z263,Z4970,Z263,Z263⟩,⟨Z1327,(R (R Z5779 u100 100) u120 120),Z1327,Z1327⟩,⟨(R (R Z2294 u100 100) u124 124),Z6867,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3351,(R (R Z7683 u24 24) u88 88),Z3351,Z3351⟩⟩,⟨⟨Z500,(R (R (R Z5096 u14 14) u78 78) u107 107),Z500,Z500⟩,⟨(R u93 Z1484 93),Z6272,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2509 113),(R Z7196 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3707,Z7821,Z3707,Z3707⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5212 u100 100),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6532 u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2682 49),(R Z7391 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R (R Z4128 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4764 u14 14) u78 78) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1037 u88 88),(R Z5486 u103 103),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2165,Z6793,Z2165,Z2165⟩,⟨(R u60 Z3067 60),(R (R Z7575 u24 24) u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z304,(R Z5016 u100 100),Z304,Z304⟩,⟨Z1357,Z5988,Z1357,Z1357⟩,⟨(R u109 Z2323 109),(R (R Z6975 u24 24) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3464,Z7716,Z3464,Z3464⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z5118 u14 14) u78 78),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1500,(R (R Z6356 u24 24) u88 88),Z1500,Z1500⟩,⟨(R u49 Z2526 49),Z7259,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3761,Z7843,Z3761,Z3761⟩⟩,⟨⟨Z787,Z5259,Z787,Z787⟩,⟨Z1770,Z6580,Z1770,Z1770⟩,⟨(R Z2782 u120 120),(R (R (R Z7432 u24 24) u80 80) u88 88),(R Z2782 u120 120),(R Z2782 u120 120)⟩,(R (R (R Z4158 u14 14) u78 78) u103 103)⟩⟩,⟨⟨⟨Z158,(R (R Z4904 u14 14) u78 78),Z158,Z158⟩,⟨Z1114,(R (R Z5560 u103 103) u107 107),Z1114,Z1114⟩,⟨Z2186,(R (R Z6822 u24 24) u88 88),Z2186,Z2186⟩,⟨(R Z3183 u61 61),(R (R Z7638 u24 24) u88 88),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z5057 u14 14) u78 78),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u91 Z1407 91),Z6038,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u109 Z2361 109),(R (R Z7109 u24 24) u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3528,Z7749,Z3528,Z3528⟩⟩,⟨⟨Z575,(R (R (R (R Z5149 u14 14) u78 78) u100 100) u103 103),Z575,Z575⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6442,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2575,(R Z7298 u80 80),Z2575,Z2575⟩,Z3854⟩,⟨⟨Z920,Z5314,Z920,Z920⟩,⟨Z1833,Z6690,Z1833,Z1833⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z7455 u80 80),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩,Z4194⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26874 ok26874)
