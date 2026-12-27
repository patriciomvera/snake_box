import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s32940 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440925) (lf 8560172032700990390284) (lf 57349)) (node (lf 97318390292645) (lf 900825483422728227) (lf 97318390292645) (lf 97318390292645)) (node (lf 125908377215173) (lf 1008901980485435432) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564517) (lf 1130537656418992142) (lf 7852564517) (lf 7852564517))) (node (node (lf 3020136461) (lf 3359055) (lf 6789077440436839301140) (lf 3020136461)) (node (lf 132504104607917) (lf 1080980471888609364) (lf 132504104607917) (lf 132504104607917)) (node (lf 59928820162629) (lf 8265006130714777223212) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016824881924623630630988) (lf 1130511270958104632) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 954848892909928580) (lf 89620666974236) (lf 8560118002699601379364) (lf 954848892909928580)) (node (lf 135802505322647) (lf 12885426216) (lf 135802505322647) (lf 135802505322647)) (node (lf 117112149942421) (lf 8855401025763917086774) (lf 117112149942421) (lf 117112149942421)) (node (lf 112434676557187077582258228) (lf 9395339272) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 810742502000967812) (lf 94568939094056) (lf 130854232637496) (lf 810742502000967812)) (node (lf 4362575901) (lf 117660629778496) (lf 4362575901) (lf 4362575901)) (node (lf 1663131) (lf 9372062998708729348180) (lf 1663131) (lf 1663131)) (node (lf 136905775554745) (lf 936856480001851400) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 1335443) (lf 3326251) (lf 6124994650483552600078) (lf 1335443)) (node (lf 91276186993368266130636814) (lf 1135012667535679552) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 118210990497927) (lf 900825483422728232) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798663) (lf 137998642282516) (lf 7986798663) (lf 7986798663))) (node (node (lf 7527046286980775231620) (lf 3195235) (lf 8781587009179482718228) (lf 7527046286980775231620)) (node (lf 64324987412517) (lf 1135039060579942512) (lf 64324987412517) (lf 64324987412517)) (node (lf 990906280989720716) (lf 8855301942174068244526) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 140203773485231) (lf 1130538759554515012) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3825393685) (lf 1134996726765027356) (lf 9076590809066900946982) (lf 3825393685)) (node (lf 8120639543) (lf 112161729380396) (lf 8120639543) (lf 8120639543)) (node (lf 65426780905495) (lf 9150593972437638709312) (lf 65426780905495) (lf 65426780905495)) (node (lf 134705544077493) (lf 828743699054886920) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1035923583015338118) (lf 123156241842216) (lf 13288439878) (lf 1035923583015338118)) (node (lf 16980091053) (lf 117661435084876) (lf 16980091053) (lf 16980091053)) (node (lf 14832804045) (lf 90170355646472) (lf 14832804045) (lf 14832804045)) (node (lf 2056435) (lf 884744) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221798021) (lf 3506485) (lf 8560036925811680657422) (lf 13221798021)) (node (lf 131403384938639) (lf 1144024264971190339) (lf 131403384938639) (lf 131403384938639)) (node (lf 7047028807) (lf 954875276826345512) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642281) (lf 1044925283906158628) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5435940873) (lf 3375473) (lf 7305658333195195957270) (lf 5435940873)) (node (lf 101716973625493) (lf 131951865233436) (lf 101716973625493) (lf 101716973625493)) (node (lf 62128917192783) (lf 9298276001523035996206) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722695729) (lf 13959299099) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10478164980977407000588) (lf 12885450816) (lf 135251071254566) (lf 10478164980977407000588)) (node (lf 1116998273120780468) (lf 117659421818926) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 8120967255) (lf 9371900862525073948744) (lf 8120967255) (lf 8120967255)) (node (lf 136905775538391) (lf 792723697592205320) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 31338833158153) (lf 918841537910636588) (lf 134156391448686) (lf 31338833158153)) (node (lf 11806208975238779568176) (lf 136353669906516) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1843297) (lf 138004682096648) (lf 1843297) (lf 1843297)) (node (lf 14093884496544365527102) (lf 6051198665889813790732) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 73735) (lf 3178821) (lf 8560172033800502018062) (lf 73735)) (node (lf 62126769446959) (lf 1144026468625399884) (lf 62126769446959) (lf 62126769446959)) (node (lf 128107132035271) (lf 1080981565829988392) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117024664621465828) (lf 1130538757541249062) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 7748434236364146507923) (lf 3416479) (lf 9076734915458884042774) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 9371729701549977747484) (lf 65424633159703) (lf 65424633159703)) (node (lf 131956429430988) (lf 1008905279020580916) (lf 131956429430988) (lf 131956429430988)) (node (lf 1990771) (lf 16375832692) (lf 1990771) (lf 1990771))) (node (node (lf 15033958556) (lf 15033720928) (lf 130853695766576) (lf 15033958556)) (node (lf 1548443) (lf 139650057355316) (lf 1548443) (lf 1548443)) (node (lf 778267) (lf 9150593979034708475980) (lf 778267) (lf 778267)) (node (lf 9372063017957968363702) (lf 828759092217905160) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 15772016811) (lf 918833290969448500) (lf 15772016811) (lf 15772016811)) (node (lf 680003) (lf 139654620758136) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 1130517865075179532) (lf 1892547) (lf 1892547)) (node (lf 3416479) (lf 7305658327697637818380) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 9076689873965052117004) (lf 1106053)) (node (lf 97318390243469) (lf 918839882200670272) (lf 97318390243469) (lf 97318390243469)) (node (lf 117111747289221) (lf 900818886352863272) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 698140415546802196) (lf 15638241445) (lf 15638241445))) (node (node (lf 81000834017453136196747268) (lf 3359067) (lf 6789140490831622602772) (lf 81000834017453136196747268)) (node (lf 131954281685166) (lf 1144030862041055299) (lf 131954281685166) (lf 131954281685166)) (node (lf 100344827939109294114947140) (lf 8855337969871575646252) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129856897103) (lf 1130531062167699512) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 954862087519248516) (lf 878300893853155356) (lf 9076689887159191650340) (lf 954862087519248516)) (node (lf 9076653869361651925142) (lf 14227767336) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704470204565) (lf 9372026953419035902006) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641320661) (lf 828740400519954440) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 8412526040113556504708) (lf 98966985670696) (lf 108864805060676) (lf 8412526040113556504708)) (node (lf 8389107765) (lf 139650862661696) (lf 8389107765) (lf 8389107765)) (node (lf 8389402717) (lf 9372026971011221946454) (lf 8389402717) (lf 8389402717)) (node (lf 1121531563521933496) (lf 936857579513495560) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 2483101701) (lf 3506477) (lf 8781325797102559870990) (lf 2483101701)) (node (lf 91277957943850287122137102) (lf 109956397858883) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 963880284776317062) (lf 1080969471201902632) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577798375) (lf 738675561106538518) (lf 16577798375) (lf 16577798375))) (node (node (lf 5301723143) (lf 3342691) (lf 127553281785876) (lf 5301723143)) (node (lf 64325255864341) (lf 1144052856904466556) (lf 64325255864341) (lf 64325255864341)) (node (lf 61028331806735) (lf 8855355985369596788782) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080995317913796782) (lf 1130531063107223622) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 466967) (lf 1597480) (lf 828753598149492774) (lf 466967)) (node (lf 3825639465) (lf 123156845821996) (lf 3825639465) (lf 3825639465)) (node (lf 122609976533143) (lf 7822338331533634011208) (lf 122609976533143) (lf 122609976533143)) (node (lf 9150688575524852891828) (lf 9932275720) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 31338833174565) (lf 138549404860456) (lf 127557308317776) (lf 31338833174565)) (node (lf 4362592303) (lf 138552156323916) (lf 4362592303) (lf 4362592303)) (node (lf 14832738461) (lf 138000520839176) (lf 14832738461) (lf 14832738461)) (node (lf 14020088513050675216444) (lf 5460875833932270125068) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 4764803079) (lf 3391803) (lf 6789194530728616263694) (lf 4764803079)) (node (lf 8781442908838841073806) (lf 954875276826345539) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 57729796874309) (lf 1117004865827602472) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205487820840) (lf 792724804284579878) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 5436219405) (lf 3506545) (lf 7674638250666331865110) (lf 5436219405)) (node (lf 134702322458773) (lf 774704900767809564) (lf 134702322458773) (lf 134702322458773)) (node (lf 62128917192781) (lf 7379517383576880857140) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488242360368) (lf 1130537662458789992) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10537312397) (lf 13423370312) (lf 9076626843361478115376) (lf 10537312397)) (node (lf 136352328261812) (lf 138550143057966) (lf 136352328261812) (lf 136352328261812)) (node (lf 6510256201) (lf 9371909869724328706120) (lf 6510256201) (lf 6510256201)) (node (lf 140204444672183) (lf 1071946878649925640) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 57728186064937) (lf 1080958479508570156) (lf 57728186064937) (lf 57728186064937)) (node (lf 1441187619047669808) (lf 131955757547606) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 123709958095056) (lf 1269768) (lf 123709958095056) (lf 123709958095056)) (node (lf 1148555360443678942) (lf 9002677717688710758412) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 598025) (lf 3293509) (lf 936826795067047950) (lf 598025)) (node (lf 62125695672361) (lf 117660831105102) (lf 62125695672361) (lf 62125695672361)) (node (lf 1044949476249747652) (lf 1135030259721961512) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1117024664621449416) (lf 1130511270421233712) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 5704491029) (lf 3539325) (lf 10067214358) (lf 5704491029)) (node (lf 101717107957911) (lf 7379562406379015110684) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430150867) (lf 9298239976024551850036) (lf 14430150867) (lf 14430150867)) (node (lf 16443662547) (lf 666609712007053320) (lf 16443662547) (lf 16443662547))) (node (node (lf 1351843) (lf 16107462768) (lf 7674737348549831868472) (lf 1351843)) (node (lf 1564827) (lf 12214452278) (lf 1564827) (lf 1564827)) (node (lf 1810643) (lf 1080981565829988430) (lf 1810643) (lf 1810643)) (node (lf 9372058511608756486326) (lf 96764271394824) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 26941055131685) (lf 954870335466537012) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728707) (lf 864785690750451752) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 1130537656284774412) (lf 1925283) (lf 1925283)) (node (lf 3383707) (lf 7305703363693911605260) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 114358605185036) (lf 1597573)) (node (lf 846773498580123788) (lf 954868679756505152) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 8412670170696942895236) (lf 864791188308672552) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1099005867796758692) (lf 792718756500865044) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 95118293049477) (lf 3318163) (lf 6789194534027151147028) (lf 95118293049477)) (node (lf 3691405331) (lf 1080981571400237142) (lf 3691405331) (lf 3691405331)) (node (lf 114912724082829) (lf 9371900847131911159852) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856700463) (lf 1130538758749208632) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 118209782145159) (lf 900827138327379996) (lf 127554355527716) (lf 118209782145159)) (node (lf 1515577) (lf 16643981352) (lf 1515577) (lf 1515577)) (node (lf 1098995421161226388) (lf 7896107289032050409536) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104933028069) (lf 1044913185854963720) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 88859811084653856798556166) (lf 109962102112296) (lf 127556503011396) (lf 88859811084653856798556166)) (node (lf 12953559221) (lf 117661166649416) (lf 12953559221) (lf 12953559221)) (node (lf 6241820701) (lf 85221546491912) (lf 6241820701) (lf 6241820701)) (node (lf 136905574121656) (lf 114356457701384) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 2483200005) (lf 3457327) (lf 6493992582353198022670) (lf 2483200005)) (node (lf 105015240155303) (lf 963880284506996808) (lf 105015240155303) (lf 105015240155303)) (node (lf 1646665) (lf 954873077803057192) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 137998776500246) (lf 16040911047) (lf 16040911047))) (node (node (lf 9597698182) (lf 3342697) (lf 6125057705276382412822) (lf 9597698182)) (node (lf 93091568025198314593337364) (lf 98966515908636) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 100949364581849158054887438) (lf 1080959575597367342) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1974385) (lf 13288824902) (lf 1974385) (lf 1974385))) (node (node (lf 1261038683465875464) (lf 11677491246) (lf 8560226090190170095654) (lf 1261038683465875464)) (node (lf 66524816023593) (lf 139649520484396) (lf 66524816023593) (lf 66524816023593)) (node (lf 1108007568553951382) (lf 1080973869248528456) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 69827109511283) (lf 828744798566531080) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 26940786663433) (lf 783720904101576748) (lf 1071984262045859944) (lf 26940786663433)) (node (lf 8523341871) (lf 15033172046) (lf 8523341871) (lf 8523341871)) (node (lf 6510338127) (lf 138001863180296) (lf 6510338127) (lf 6510338127)) (node (lf 139105000128700) (lf 6789041407241773760524) (lf 139105000128700) (lf 139105000128700)))) (node (node (node (lf 4765048839) (lf 3350935) (lf 7305739393590442262542) (lf 4765048839)) (node (lf 1450033) (lf 1008918479804039244) (lf 1450033) (lf 1450033)) (node (lf 57729259970569) (lf 123151745400872) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205353373736) (lf 1130511269750145062) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1225023082331226120) (lf 3252619) (lf 7674674279463350894614) (lf 1225023082331226120)) (node (lf 9002839869819446395028) (lf 918820090991149084) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7583965257) (lf 9150449850652492824628) (lf 7583965257) (lf 7583965257)) (node (lf 132507191877809) (lf 138004682096748) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14832345229) (lf 1335374) (lf 936845486764720176) (lf 14832345229)) (node (lf 516147) (lf 112162266251316) (lf 516147) (lf 516147)) (node (lf 991317) (lf 9372081006510169096264) (lf 991317) (lf 991317)) (node (lf 140204310421719) (lf 828753594659684360) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1400875) (lf 900827139535339566) (lf 1400875) (lf 1400875)) (node (lf 12953559225) (lf 131956428636256) (lf 12953559225) (lf 12953559225)) (node (lf 106994141370981130044981282) (lf 698140415009931276) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9408965512754617893054) (lf 675616917167456268) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13624254603) (lf 3293511) (lf 1044913186124136462) (lf 13624254603)) (node (lf 4362477609) (lf 136352529055822) (lf 4362477609) (lf 4362477609)) (node (lf 1663051) (lf 8264925065921484406828) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 1130531061630828592) (lf 15772246187) (lf 15772246187))) (node (node (lf 99516339626131) (lf 3441023) (lf 6494001601647080685604) (lf 99516339626131)) (node (lf 135802505339063) (lf 1144000075715428380) (lf 135802505339063) (lf 135802505339063)) (node (lf 14430134419) (lf 8265006136212335362102) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 828739301008310280) (lf 2007157) (lf 2007157))) (node (node (lf 1351717) (lf 16643981379) (lf 8560226100085774745656) (lf 1351717)) (node (lf 2056371) (lf 131953610063926) (lf 2056371) (lf 2056371)) (node (lf 1827027) (lf 1144046255204073550) (lf 1827027) (lf 1827027)) (node (lf 8121147497) (lf 882806686598234120) (lf 8121147497) (lf 8121147497))) (node (node (lf 59926672416805) (lf 1135006070465912884) (lf 59926672416805) (lf 59926672416805)) (node (lf 46734412128261) (lf 1008900880973791272) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876069) (lf 675618011243266062) (lf 1876069) (lf 1876069)) (node (lf 3408145) (lf 9076590794773249785868) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1597575) (lf 3309863) (lf 9396125708) (lf 1597575)) (node (lf 26941189316623) (lf 1080969474624847936) (lf 26941189316623) (lf 26941189316623)) (node (lf 56630151012359) (lf 1008906378532012072) (lf 56630151012359) (lf 56630151012359)) (node (lf 7047274567) (lf 891797948303196180) (lf 7047274567) (lf 7047274567))) (node (node (lf 774704907278172292) (lf 3490145) (lf 9002839851673342902292) (lf 774704907278172292)) (node (lf 12282388627) (lf 1117015865977405536) (lf 12282388627) (lf 12282388627)) (node (lf 8117504253868195217548) (lf 7527091332868290822190) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192090799) (lf 1130517868833275972) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 963870385950048390) (lf 954852741669879836) (lf 6789194543922755797030) (lf 963870385950048390)) (node (lf 35737953558569) (lf 98967589650476) (lf 35737953558569) (lf 35737953558569)) (node (lf 5839151175) (lf 7822338327135587500096) (lf 5839151175) (lf 5839151175)) (node (lf 136905641205941) (lf 675621309442588680) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 127005875364007) (lf 13086867496) (lf 936857581392625734) (lf 127005875364007)) (node (lf 12685058221) (lf 138551887888456) (lf 12685058221) (lf 12685058221)) (node (lf 15101305045) (lf 85222083428360) (lf 15101305045) (lf 15101305045)) (node (lf 1007731) (lf 1071984262045827080) (lf 1007731) (lf 1007731)))) (node (node (node (lf 11074117765) (lf 3375413) (lf 8781388847497343172622) (lf 11074117765)) (node (lf 131404458762415) (lf 1117002666804314179) (lf 131404458762415) (lf 131404458762415)) (node (lf 40136939708425) (lf 1117002666804314152) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 792723704772952100) (lf 15503777959) (lf 15503777959))) (node (node (lf 1006739465) (lf 3260781) (lf 9076536757075279380502) (lf 1006739465)) (node (lf 99517816152213) (lf 112160655638556) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750412365) (lf 9371909855430677545006) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856913489) (lf 138002668814416) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1269907) (lf 13087703092) (lf 9076843010646034153510) (lf 1269907)) (node (lf 136901614297269) (lf 109962840309806) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510272597) (lf 8265096218100487585864) (lf 6510272597) (lf 6510272597)) (node (lf 69826975260727) (lf 82470620020744) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 57727112241161) (lf 864785697394393132) (lf 135255500439656) (lf 57727112241161)) (node (lf 12819292335) (lf 17046683726) (lf 12819292335) (lf 12819292335)) (node (lf 8523604047) (lf 138002668584968) (lf 8523604047) (lf 8523604047)) (node (lf 2089087) (lf 639588120148426764) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11208417415) (lf 3473729) (lf 9002839848374808018958) (lf 11208417415)) (node (lf 35737416622121) (lf 1117004865827602499) (lf 35737416622121) (lf 35737416622121)) (node (lf 7047028745) (lf 1080980466318344232) (lf 7047028745) (lf 7047028745)) (node (lf 136905372803301) (lf 1130531060959739942) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 12013707411) (lf 3187075) (lf 107762206408726) (lf 12013707411)) (node (lf 31339772698647) (lf 7084324429206577840156) (lf 31339772698647) (lf 31339772698647)) (node (lf 132506252353741) (lf 8265042163909842763828) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085498367650955440) (lf 1130537662861443182) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1573020) (lf 14227767363) (lf 1044931877821808688) (lf 1573020)) (node (lf 94905178124558540946620442) (lf 123157382692916) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778333) (lf 1144026463994495052) (lf 778333) (lf 778333)) (node (lf 140204310323383) (lf 91266713174024) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 11745468587) (lf 1144009973803499566) (lf 11745468587) (lf 11745468587)) (node (lf 1597507) (lf 136355548954736) (lf 1597507) (lf 1597507)) (node (lf 1876163) (lf 1130504670935449612) (lf 1876163) (lf 1876163)) (node (lf 3293443) (lf 6789140486433576091660) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7453250302387237781643) (lf 3391821) (lf 9076870019049658892302) (lf 7453250302387237781643)) (node (lf 91882494649641645491191848) (lf 963886874261880899) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 13758980235) (lf 8264952087519248678956) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930637) (lf 1130538758212337712) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117108525670533) (lf 116561319460899) (lf 91270471270436) (lf 117108525670533)) (node (lf 100617327796375) (lf 11543085096) (lf 100617327796375) (lf 100617327796375)) (node (lf 5704818709) (lf 7896107283534492270646) (lf 5704818709) (lf 5704818709)) (node (lf 68727597867061) (lf 1044912086343319560) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 88255274414894044026257412) (lf 16913031292) (lf 114361557975096) (lf 88255274414894044026257412)) (node (lf 9224227824150015983770) (lf 109964048269376) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728715) (lf 9150593983432754987092) (lf 1728715) (lf 1728715)) (node (lf 66528306077753) (lf 101162317971464) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 90673421238059478307651620) (lf 954870335600754742) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 97926681115941660810297348) (lf 864786790262095912) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 1130511268139532302) (lf 7047258149) (lf 7047258149)) (node (lf 3424537) (lf 828739304498331660) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 286725) (lf 3473693) (lf 107761535320076) (lf 286725)) (node (lf 97318390292621) (lf 900825489529700416) (lf 97318390292621) (lf 97318390292621)) (node (lf 117111478853765) (lf 1080959575597105192) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 9529679886) (lf 6778560549) (lf 6778560549))) (node (node (lf 5167620109) (lf 3408207) (lf 7674521155976508391444) (lf 5167620109)) (node (lf 105564995961004) (lf 1117009263874179139) (lf 105564995961004) (lf 105564995961004)) (node (lf 44535388872717) (lf 8855301941074556616748) (lf 44535388872717) (lf 44535388872717)) (node (lf 110016382146554406048989228) (lf 1130512370469748792) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 954862087519248530) (lf 774708756574732316) (lf 101166076067876) (lf 954862087519248530)) (node (lf 135801968320663) (lf 13422362664) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704470319253) (lf 9150548930943806783542) (lf 134704470319253) (lf 134704470319253)) (node (lf 112434528969722038816768052) (lf 738668406630367240) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1026919682631049378) (lf 107213926793256) (lf 134152767569976) (lf 1026919682631049378)) (node (lf 8389140541) (lf 131954281152576) (lf 8389140541) (lf 8389140541)) (node (lf 9224371956932425629850) (lf 9372081013107238862932) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775456441) (lf 1044942872669356040) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1597587) (lf 3375405) (lf 6789077437138304417806) (lf 1597587)) (node (lf 91277957943850287122169894) (lf 1144019869408149568) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 127007083520135) (lf 918839882200645672) (lf 127007083520135) (lf 127007083520135)) (node (lf 7986798631) (lf 1130534358286712852) (lf 7986798631) (lf 7986798631))) (node (node (lf 918828892453707908) (lf 3228003) (lf 9002947938064399990804) (lf 918828892453707908)) (node (lf 64324987412501) (lf 1135043453861691459) (lf 64324987412501) (lf 64324987412501)) (node (lf 61028331806791) (lf 9371810776238875213870) (lf 61028331806791) (lf 61028331806791)) (node (lf 140203773452463) (lf 13154607172) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 188437) (lf 1135014318951071772) (lf 96768163708966) (lf 188437)) (node (lf 35737953542185) (lf 11543363628) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804116164807) (lf 9298167925027583557696) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298276040563618513108) (lf 936830091722391560) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1035927981061849222) (lf 131952334995496) (lf 135253218738246) (lf 1035927981061849222)) (node (lf 16980091037) (lf 123158993305676) (lf 16980091037) (lf 16980091037)) (node (lf 16980353237) (lf 91269867290632) (lf 16980353237) (lf 16980353237)) (node (lf 2056427) (lf 15972810760) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1105927) (lf 3359031) (lf 8781397854696597929998) (lf 1105927)) (node (lf 131404458745999) (lf 1144024269602144328) (lf 131404458745999) (lf 131404458745999)) (node (lf 4899528713) (lf 963882476215304232) (lf 4899528713) (lf 4899528713)) (node (lf 62129453998121) (lf 1130537657895387172) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 5436219407) (lf 3408241) (lf 8560036930209727168534) (lf 5436219407)) (node (lf 134702591025317) (lf 136349911810076) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510223439) (lf 9372062977818008420398) (lf 6510223439) (lf 6510223439)) (node (lf 62129722499121) (lf 16846028880) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10478164998020038606868) (lf 13087801408) (lf 7305739412282139934768) (lf 10478164998020038606868)) (node (lf 1116998273120780468) (lf 123156980039726) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 794711) (lf 8855401035659521736776) (lf 794711) (lf 794711)) (node (lf 136905775538359) (lf 828752495148040200) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 57728185999397) (lf 94563235029036) (lf 135255903092846) (lf 57728185999397)) (node (lf 11806208975238779568176) (lf 138552693194836) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1585320401457348688) (lf 138005084798984) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 115457101795695841518534718) (lf 6493920523659648335884) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 73733) (lf 3195205) (lf 8560181040999756775438) (lf 73733)) (node (lf 7583703087) (lf 116553870327875) (lf 7583703087) (lf 7583703087)) (node (lf 128107132035269) (lf 1117010363385823272) (lf 128107132035269) (lf 128107132035269)) (node (lf 1080992019110461640) (lf 11141341222) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1220629) (lf 3441021) (lf 114359276273686) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 7084360458003596869660) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 131956429430984) (lf 9371900851529957670964) (lf 131956429430984) (lf 131956429430984)) (node (lf 7986913395) (lf 16846323828) (lf 7986913395) (lf 7986913395))) (node (node (lf 303139) (lf 15033172035) (lf 134152230699056) (lf 303139)) (node (lf 2056381) (lf 105565330604086) (lf 2056381) (lf 2056381)) (node (lf 614427) (lf 9298167931624653324364) (lf 614427) (lf 614427)) (node (lf 9372063017957968232630) (lf 891809487940616200) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 15771984011) (lf 918833285130903604) (lf 15771984011) (lf 15771984011)) (node (lf 1614019) (lf 139654889193596) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 1044920335097200652) (lf 1892515) (lf 1892515)) (node (lf 3482023) (lf 747674511205515276) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 108861046964236) (lf 1138821)) (node (lf 6936768500368374268044) (lf 918841539252813888) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8412670172896167502018) (lf 954862082686615592) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547845) (lf 1130493676355878932) (lf 16443547845) (lf 16443547845))) (node (node (lf 95118293049483) (lf 3391835) (lf 738671709997269012) (lf 95118293049483)) (node (lf 131954281685164) (lf 1144030866671910996) (lf 131954281685164) (lf 131954281685164)) (node (lf 100344237589254090412032012) (lf 9298059827641410191404) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129856897071) (lf 138001058201656) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1237015) (lf 878301993364799516) (lf 114360215797796) (lf 1237015)) (node (lf 9076626847213796245654) (lf 14362001448) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098999269653364932) (lf 7527172407557188288576) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905641320629) (lf 882783596853706760) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1368103) (lf 100066497314856) (lf 8560226106682844512324) (lf 1368103)) (node (lf 4094009373) (lf 112163608428616) (lf 4094009373) (lf 4094009373)) (node (lf 6510321693) (lf 9298240000213807661152) (lf 6510321693) (lf 6510321693)) (node (lf 136905708437688) (lf 1044943972181000200) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 4630585349) (lf 3522861) (lf 9076473702282449567758) (lf 4630585349)) (node (lf 97318524510375) (lf 109964249645128) (lf 97318524510375) (lf 97318524510375)) (node (lf 1035937878814244998) (lf 1116998268757737512) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257863) (lf 792718756635082774) (lf 15638257863) (lf 15638257863))) (node (node (lf 5301985295) (lf 3178857) (lf 130851816718356) (lf 5301985295)) (node (lf 64324987297813) (lf 10469310492) (lf 64324987297813) (lf 64324987297813)) (node (lf 61028197523471) (lf 9371864819434403758126) (lf 61028197523471) (lf 61028197523471)) (node (lf 1144046262788374702) (lf 1130534361642156102) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 172041) (lf 11544059948) (lf 101166210285606) (lf 172041)) (node (lf 66524279119913) (lf 131952938975276) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804116066455) (lf 8855355999663247949896) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298262528114529304756) (lf 738672804676943880) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 22542605918217) (lf 138551552344104) (lf 13959528528) (lf 22542605918217)) (node (lf 8523358271) (lf 139651667968076) (lf 8523358271) (lf 8523358271)) (node (lf 16980353181) (lf 101165472088072) (lf 16980353181) (lf 16980353181)) (node (lf 14020088513050138345532) (lf 5534662810227242549260) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 4764852231) (lf 3473723) (lf 7674638246268285353998) (lf 4764852231)) (node (lf 8781505959783715651726) (lf 954875284275494988) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535120437257) (lf 1135019264605519912) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807456308923179341512744) (lf 1130500274633703462) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5436219401) (lf 3195253) (lf 9076590800270807924758) (lf 5436219401)) (node (lf 6936804533563976614036) (lf 810733698323644444) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510223437) (lf 8264961099116549947444) (lf 6510223437) (lf 6510223437)) (node (lf 13577312604388730732592) (lf 1130538761970434152) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12684861589) (lf 13691543628) (lf 101166881374256) (lf 12684861589)) (node (lf 516157) (lf 139649654702126) (lf 516157) (lf 516157)) (node (lf 8120967253) (lf 8855446071655795523656) (lf 8120967253) (lf 8120967253)) (node (lf 136905775440087) (lf 1107975676205760520) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 57727649128457) (lf 1080971124496269356) (lf 57727649128457) (lf 57727649128457)) (node (lf 1441187618913452080) (lf 136353804124246) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 843877) (lf 2056200) (lf 843877) (lf 843877)) (node (lf 1148555360443678910) (lf 9076464693983683182604) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 4899282953) (lf 3342661) (lf 8781587005880947834894) (lf 4899282953)) (node (lf 4362477613) (lf 123158389325902) (lf 4362477613) (lf 4362477613)) (node (lf 127556839325892) (lf 1135039055815114792) (lf 127556839325892) (lf 127556839325892)) (node (lf 7449976939) (lf 1130512369932877872) (lf 7449976939) (lf 7449976939))) (node (node (lf 5704687637) (lf 3359103) (lf 130851950936086) (lf 5704687637)) (node (lf 135802102669491) (lf 7527172387765978988572) (lf 135802102669491) (lf 135802102669491)) (node (lf 16309199059) (lf 7379562420672666271798) (lf 16309199059) (lf 16309199059)) (node (lf 16577880275) (lf 675616911396012040) (lf 16577880275) (lf 16577880275))) (node (node (lf 1368227) (lf 16107044931) (lf 8781541992974418231352) (lf 1368227)) (node (lf 2056383) (lf 116560447045686) (lf 2056383) (lf 2056383)) (node (lf 1810635) (lf 1144031961552699470) (lf 1810635) (lf 1810635)) (node (lf 2039929) (lf 1071953475719790600) (lf 2039929) (lf 2039929))) (node (node (lf 59926403964965) (lf 1008913530995081268) (lf 59926403964965) (lf 59926403964965)) (node (lf 1613893) (lf 900814488306286632) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 1130538755796418572) (lf 1990851) (lf 1990851)) (node (lf 3195149) (lf 7674638245168773726220) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 1044912086612508684) (lf 1138823)) (node (lf 846771849111306380) (lf 954870336271843392) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8412670172895966150788) (lf 900819985864507432) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 1130500273425743892) (lf 1892455) (lf 1892455))) (node (node (lf 112710479093893) (lf 3375457) (lf 792714905525813268) (lf 112710479093893)) (node (lf 12282405043) (lf 1117010368419266646) (lf 12282405043) (lf 12282405043)) (node (lf 112713566560397) (lf 8855446056262632734764) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438324303) (lf 12349300792) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 100065692762246) (lf 918823944650850332) (lf 11006738468) (lf 100065692762246)) (node (lf 35737953558581) (lf 16912449576) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002017000365523092) (lf 9298059838636526469184) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104933028053) (lf 1071934784021839880) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 88859811120682653817520134) (lf 109964249595944) (lf 13154222148) (lf 88859811120682653817520134)) (node (lf 12953559213) (lf 123158724870216) (lf 12953559213) (lf 12953559213)) (node (lf 8389369933) (lf 137998104625160) (lf 8389369933) (lf 8389369933)) (node (lf 2056315) (lf 1107999865461932040) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630683653) (lf 3506479) (lf 6789140487533087719438) (lf 4630683653)) (node (lf 97318524477583) (lf 1008916280780783688) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535120453701) (lf 963880277192015912) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911015) (lf 10403102742) (lf 16040911015) (lf 16040911015))) (node (node (lf 95667109314694) (lf 3178861) (lf 6789140491931134230550) (lf 95667109314694)) (node (lf 93091568025198314593222676) (lf 100066027552796) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 100949364644900102929465358) (lf 1116988373153202222) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856946281) (lf 16845946950) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 237595) (lf 13087653934) (lf 8781587019075087368230) (lf 237595)) (node (lf 8120705081) (lf 98967723868206) (lf 8120705081) (lf 8120705081)) (node (lf 1108003719927611542) (lf 1117002666804363336) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 69827109511255) (lf 891795194289242120) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 57727649128487) (lf 810742501865848876) (lf 1099005860212736104) (lf 57727649128487)) (node (lf 12953575607) (lf 16107044942) (lf 12953575607) (lf 12953575607)) (node (lf 8523620447) (lf 108862053597192) (lf 8523620447) (lf 8523620447)) (node (lf 1139548161054572732) (lf 7231763265011608305676) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 10134610055) (lf 3375425) (lf 7674674275065304383502) (lf 10134610055)) (node (lf 26941189365801) (lf 1080976068271767619) (lf 26941189365801) (lf 26941189365801)) (node (lf 7047094345) (lf 131948912164904) (lf 7047094345) (lf 7047094345)) (node (lf 136905372803303) (lf 1130512369261789222) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1225023082331209736) (lf 3277175) (lf 8781478923887937257494) (lf 1225023082331209736)) (node (lf 9002857884217955877012) (lf 954848888546983964) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7584096337) (lf 7527172400960118521908) (lf 7584096337) (lf 7584096337)) (node (lf 132506789224625) (lf 138005084799084) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 103914386137229) (lf 639043) (lf 8781587024572645507120) (lf 103914386137229)) (node (lf 516139) (lf 12080234548) (lf 516139) (lf 516139)) (node (lf 794697) (lf 954875276826361932) (lf 794697) (lf 794697)) (node (lf 140204310421687) (lf 891803990382395400) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 3154485291) (lf 95662746656814) (lf 3154485291) (lf 3154485291)) (node (lf 12953559217) (lf 136354475212896) (lf 12953559217) (lf 12953559217)) (node (lf 1892581) (lf 1130494775330652172) (lf 1892581) (lf 1892581)) (node (lf 3187075) (lf 82472767504396) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11476787339) (lf 3342663) (lf 9003056021156922195982) (lf 11476787339)) (node (lf 62126769446953) (lf 138551552344142) (lf 62126769446953) (lf 62126769446953)) (node (lf 5302231115) (lf 8855220876281263800364) (lf 5302231115) (lf 5302231115)) (node (lf 1126030764498567338) (lf 138000521330736) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 117108525670547) (lf 3473791) (lf 6789149506826970382372) (lf 117108525670547)) (node (lf 101717107859607) (lf 8855392004271011168284) (lf 101717107859607) (lf 101717107859607)) (node (lf 8929188018558074372242) (lf 8855301946572114755638) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727597867123) (lf 882782497342062600) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 29140078370853) (lf 16644595832) (lf 936849884811231288) (lf 29140078370853)) (node (lf 1400987) (lf 136351656640566) (lf 1400987) (lf 1400987)) (node (lf 1827019) (lf 1144050653250650190) (lf 1827019) (lf 1827019)) (node (lf 66528440295481) (lf 891813885987192840) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 59926672416781) (lf 1135014320561684532) (lf 59926672416781) (lf 59926672416781)) (node (lf 97926681115943860034904130) (lf 1080958476085461032) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315726437) (lf 1130494775464869902) (lf 7315726437) (lf 7315726437)) (node (lf 3457297) (lf 96766418878476) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204363) (lf 3326247) (lf 7674512145478718750734) (lf 1204363)) (node (lf 61026184060967) (lf 1116998271643877440) (lf 61026184060967) (lf 61026184060967)) (node (lf 98531217785703672605851654) (lf 1080963973643681832) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274535) (lf 1130512368053829652) (lf 7047274535) (lf 7047274535))) (node (node (lf 918820095354028164) (lf 3514795) (lf 101165002326036) (lf 918820095354028164)) (node (lf 16308953267) (lf 1117024659922944112) (lf 16308953267) (lf 16308953267)) (node (lf 936861435992506508) (lf 9297978763947629002798) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140203907735783) (lf 138001863508036) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117659959222406) (lf 954870333855924252) (lf 7674638259462424887334) (lf 117659959222406)) (node (lf 4362543159) (lf 100067101294636) (lf 4362543159) (lf 4362543159)) (node (lf 7986667591) (lf 1116998268757852224) (lf 7986667591) (lf 7986667591)) (node (lf 136905641074869) (lf 738671705165299720) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 127005338427527) (lf 116559171977256) (lf 9076734941847163109446) (lf 127005338427527)) (node (lf 12685058205) (lf 139651399532616) (lf 12685058205) (lf 12685058205)) (node (lf 15101305037) (lf 137998641561608) (lf 15101305037) (lf 15101305037)) (node (lf 1007723) (lf 1108013059601661960) (lf 1007723) (lf 1007723)))) (node (node (node (lf 13221601413) (lf 3391797) (lf 6494001589552452780046) (lf 13221601413)) (node (lf 131403519221903) (lf 1117002671837872200) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436416071) (lf 1135017065582231592) (lf 5436416071) (lf 5436416071)) (node (lf 1908841) (lf 1130500274499485732) (lf 1908841) (lf 1908841))) (node (node (lf 3288457229) (lf 3309933) (lf 90170020102166) (lf 3288457229)) (node (lf 134702322573461) (lf 10469621788) (lf 134702322573461) (lf 134702322573461)) (node (lf 62127843434573) (lf 8855446057362144362542) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856913457) (lf 1130534362313244752) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1269899) (lf 12215148598) (lf 127554489745446) (lf 1269899)) (node (lf 136902151184567) (lf 112161863598126) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120885333) (lf 8855392028460266979400) (lf 8120885333) (lf 8120885333)) (node (lf 69826975031351) (lf 1107967979624251400) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 31339370061861) (lf 900814488306286627) (lf 15972810860) (lf 31339370061861)) (node (lf 17114325175) (lf 117661971955796) (lf 17114325175) (lf 17114325175)) (node (lf 15101321431) (lf 127553751547912) (lf 15101321431) (lf 15101321431)) (node (lf 14093884496544902529118) (lf 8781289767206029213708) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13355901063) (lf 3506497) (lf 9076626824669780443150) (lf 13355901063)) (node (lf 3288719401) (lf 1117004870861127756) (lf 3288719401) (lf 3288719401)) (node (lf 99135754491495030974873608) (lf 1117009263874179112) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 132506789388489) (lf 137999850242086) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14161191059) (lf 3219847) (lf 7674737329858134196246) (lf 14161191059)) (node (lf 65424767508519) (lf 7379472334386467536924) (lf 65424767508519) (lf 65424767508519)) (node (lf 132506252353737) (lf 9298059832039456702516) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507124760752) (lf 1130538762373087342) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1835164) (lf 14362632278) (lf 9076843016143592292400) (lf 1835164)) (node (lf 1564861) (lf 131953475846196) (lf 1564861) (lf 1564861)) (node (lf 761931) (lf 9298113888429124780108) (lf 761931) (lf 761931)) (node (lf 140204310192311) (lf 1071947978161569800) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 11611234443) (lf 864790095440904244) (lf 11611234443) (lf 11611234443)) (node (lf 565315) (lf 138554572243056) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 1130511268005314572) (lf 1876131) (lf 1876131)) (node (lf 3318163) (lf 738667311950757900) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1155085) (lf 3457357) (lf 130851414065166) (lf 1155085)) (node (lf 106114751783085) (lf 963886881576763476) (lf 106114751783085) (lf 106114751783085)) (node (lf 15772246155) (lf 7527091331768779194412) (lf 15772246155) (lf 15772246155)) (node (lf 68727060930605) (lf 11811553307) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117110136348821) (lf 10940022812) (lf 6789194542823244169252) (lf 117110136348821)) (node (lf 135801968418983) (lf 11677319208) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852433429) (lf 9298059833138968330294) (lf 7852433429) (lf 7852433429)) (node (lf 66528305913909) (lf 76973061799944) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 99517413499013) (lf 17046986878) (lf 1044936275868319800) (lf 99517413499013)) (node (lf 1548349) (lf 112163071557696) (lf 1548349) (lf 1548349)) (node (lf 2056403) (lf 9150666041026793046100) (lf 2056403) (lf 2056403)) (node (lf 8121131065) (lf 1107986671322202120) (lf 8121131065) (lf 8121131065))) (node (node (lf 90673421184014633310388236) (lf 1135007169977540662) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 117111747322053) (lf 900815587817930792) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852630117) (lf 936833944174329870) (lf 7852630117) (lf 7852630117)) (node (lf 3490073) (lf 9002839847275296391180) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 548871) (lf 3490077) (lf 8560181039900245147660) (lf 548871)) (node (lf 95119232770189) (lf 900825483422752832) (lf 95119232770189) (lf 95119232770189)) (node (lf 125907571875973) (lf 819754091852234792) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443580645) (lf 10403037198) (lf 16443580645) (lf 16443580645))) (node (node (lf 5167751181) (lf 3457359) (lf 9002686729286012026900) (lf 5167751181)) (node (lf 131953275027628) (lf 1117009268907638868) (lf 131953275027628) (lf 131953275027628)) (node (lf 59928820162573) (lf 7527172396562072010796) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 1130517868027969592) (lf 1957999) (lf 1957999))) (node (node (lf 954862087049461892) (lf 878297595318222876) (lf 107763145932836) (lf 954862087049461892)) (node (lf 7010591510958326464662) (lf 13690830888) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134705007206597) (lf 9150666024534118629430) (lf 134705007206597) (lf 134705007206597)) (node (lf 112434676557187076642734132) (lf 747675606019325960) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1026915284114751620) (lf 95668450738216) (lf 7674737355146901635140) (lf 1026915284114751620)) (node (lf 4094074925) (lf 136352327729216) (lf 4094074925) (lf 4094074925)) (node (lf 6510321749) (lf 9150666042126304673878) (lf 6510321749) (lf 6510321749)) (node (lf 136905641238713) (lf 107759387836424) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 7158066364012550996100) (lf 3391789) (lf 7305586271203111387150) (lf 7158066364012550996100)) (node (lf 91277957880799342247591950) (lf 918844280247222339) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 127008023044231) (lf 954868679756480552) (lf 127008023044231) (lf 127008023044231)) (node (lf 6912794663) (lf 1130537656821645332) (lf 6912794663) (lf 6912794663))) (node (node (lf 1171471) (lf 3260771) (lf 114359142055956) (lf 1171471)) (node (lf 31339638464533) (lf 1135043458626453624) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535523106831) (lf 900815588220796974) (lf 44535523106831) (lf 44535523106831)) (node (lf 1144046262788374758) (lf 16845930564) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 3825393673) (lf 1144021518205829148) (lf 7674674288259443916838) (lf 3825393673)) (node (lf 4362543157) (lf 116559775957036) (lf 4362543157) (lf 4362543157)) (node (lf 118211661586583) (lf 9150666030031676768320) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298276040563618513076) (lf 81371108376584) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 8486322024707295297670) (lf 131954482479144) (lf 1044949470007853136) (lf 8486322024707295297670)) (node (lf 1564735) (lf 131955086458956) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 137999849668616) (lf 14832803997) (lf 14832803997)) (node (lf 2072701) (lf 16375513096) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1543577607) (lf 3424567) (lf 9076545759876487626766) (lf 1543577607)) (node (lf 7010555477762724118670) (lf 112155421147203) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 57729259986953) (lf 1008918473160097832) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500509225) (lf 11007123492) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 3288440841) (lf 3457393) (lf 91269531746326) (lf 3288440841)) (node (lf 134702591025301) (lf 138548935098396) (lf 134702591025301) (lf 134702591025301)) (node (lf 7583965263) (lf 9372080992216517935150) (lf 7583965263) (lf 7583965263)) (node (lf 111225344864161882050265136) (lf 138004279427176) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10478164998020038606860) (lf 13423108168) (lf 7674674293757002055728) (lf 10478164998020038606860)) (node (lf 136351858475188) (lf 131953073193006) (lf 136351858475188) (lf 136351858475188)) (node (lf 712777) (lf 9150548940839411433544) (lf 712777) (lf 712777)) (node (lf 140204444672231) (lf 1044925280483049480) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 57727112224777) (lf 107213927071788) (lf 57727112224777) (lf 57727112224777)) (node (lf 1441187619047702584) (lf 139652204838996) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101321425) (lf 138005219033096) (lf 15101321425) (lf 15101321425)) (node (lf 140204310388959) (lf 6789068428839538032652) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 40134925950981) (lf 3227973) (lf 8781541969884674048014) (lf 40134925950981)) (node (lf 35737416605737) (lf 116561319460942) (lf 35737416605737) (lf 35737416605737)) (node (lf 1044949476249747652) (lf 1080987063388209192) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1117020816129425608) (lf 16845684774) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 29139004465171) (lf 3473789) (lf 1044917584170647574) (lf 29139004465171)) (node (lf 93696104730989123407855638) (lf 7379508363183486566428) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728595) (lf 8855446060660679245876) (lf 1728595) (lf 1728595)) (node (lf 7852679219) (lf 16846340214) (lf 7852679219) (lf 7852679219))) (node (node (lf 319523) (lf 15033983072) (lf 135251742343216) (lf 319523)) (node (lf 1564851) (lf 109963377180726) (lf 1564851) (lf 1564851)) (node (lf 104576584825608356753915930) (lf 9298239989218691383372) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9150697582724241866934) (lf 936845484885409800) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8633859947400709554314) (lf 98961281540148) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1630403) (lf 783720896249823272) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 1130531059214909452) (lf 1990891) (lf 1990891)) (node (lf 3514795) (lf 6789194529629104635916) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 936825695555420172) (lf 1204357)) (node (lf 846773498580123812) (lf 105564055650368) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 7822338331541218279556) (lf 1008905279020367912) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547813) (lf 747682760227078164) (lf 16443547813) (lf 16443547813))) (node (node (lf 112710479093899) (lf 3490139) (lf 6789149498030877360148) (lf 112710479093899)) (node (lf 1466419) (lf 1080981565829988387) (lf 1466419) (lf 1466419)) (node (lf 100344827939109294114947084) (lf 8265060173910305767468) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826572574799) (lf 1130534360702631992) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5838921751) (lf 864780749122306076) (lf 1044925280752042020) (lf 5838921751)) (node (lf 9076653869361651826838) (lf 15033172008) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 990909030104334484) (lf 900825483825446976) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104664576213) (lf 891790796242665480) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 30239724216359) (lf 105564055535656) (lf 936856481880997956) (lf 30239724216359)) (node (lf 8389107757) (lf 13422411848) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 9372063014101892137072) (lf 6241820749) (lf 6241820749)) (node (lf 1121531563521933496) (lf 13288128520) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 2483134469) (lf 3359023) (lf 82472901722126) (lf 2483134469)) (node (lf 97318524510351) (lf 954873077803057219) (lf 97318524510351) (lf 97318524510351)) (node (lf 8486466154191170060422) (lf 918844280247222312) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257831) (lf 1130504671606538262) (lf 15638257831) (lf 15638257831))) (node (node (lf 9961593105863866925062) (lf 3211625) (lf 9076897043945958047764) (lf 9961593105863866925062)) (node (lf 93089501971846011145191444) (lf 94568469331996) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 100949364644900102929465414) (lf 963865983540903982) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1144046262788341934) (lf 1130537660177088582) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 466965) (lf 13087637548) (lf 8781541983078813581350) (lf 466965)) (node (lf 8120639541) (lf 136350985551916) (lf 8120639541) (lf 8120639541)) (node (lf 1108007568553951430) (lf 963880277192065096) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9298276040562678857908) (lf 747680004065902600) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 57727112241189) (lf 139648916504616) (lf 130855843250256) (lf 57727112241189)) (node (lf 4228309039) (lf 14227767374) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 138001057775624) (lf 1826911) (lf 1826911)) (node (lf 114852565098911132447113276) (lf 6051171644292049518604) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 2617434119) (lf 3506491) (lf 8560081961807954444302) (lf 2617434119)) (node (lf 8781505959783715618958) (lf 963882483530252364) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7047028805) (lf 1144026463994478632) (lf 7047028805) (lf 7047028805)) (node (lf 108807751456828358694338600) (lf 828753601303609382) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1225005487863463944) (lf 3277173) (lf 96767089967126) (lf 1225005487863463944)) (node (lf 9002857885867424759972) (lf 864776894657396764) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7583965261) (lf 7379562419573154644020) (lf 7583965261) (lf 7583965261)) (node (lf 132507192074449) (lf 15570526312) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14832345237) (lf 13690830915) (lf 108863462883376) (lf 14832345237)) (node (lf 499755) (lf 105565196386356) (lf 499755) (lf 499755)) (node (lf 794709) (lf 9150593976835685220424) (lf 794709) (lf 794709)) (node (lf 136905775440055) (lf 11006148616) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 57728185999369) (lf 1135014320024813612) (lf 57728185999369) (lf 57728185999369)) (node (lf 12953575609) (lf 138552827412566) (lf 12953575609) (lf 12953575609)) (node (lf 942181) (lf 698136016963354636) (lf 942181) (lf 942181)) (node (lf 1148555360443547838) (lf 6493929530858903093260) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1006739467) (lf 3162439) (lf 9076734911060837531662) (lf 1006739467)) (node (lf 62126769446957) (lf 131954482479182) (lf 62126769446957) (lf 62126769446957)) (node (lf 127557309112518) (lf 1144050653250650152) (lf 127557309112518) (lf 127557309112518)) (node (lf 16040943819) (lf 1130517867491098672) (lf 16040943819) (lf 16040943819))) (node (node (lf 29139004465157) (lf 3383707) (lf 134150485868566) (lf 29139004465157)) (node (lf 105015777091751) (lf 7822320292945868685340) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295916691) (lf 7822284278442500816950) (lf 14295916691) (lf 14295916691)) (node (lf 16577880243) (lf 747674506507681800) (lf 16577880243) (lf 16577880243))) (node (node (lf 1400995) (lf 16107724912) (lf 9076689898154307928120) (lf 1400995)) (node (lf 1466539) (lf 117659958689846) (lf 1466539) (lf 1466539)) (node (lf 2056413) (lf 1080987063388209230) (lf 2056413) (lf 2056413)) (node (lf 66528440393833) (lf 1107982273275625480) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 59926403964941) (lf 1080962877555081268) (lf 59926403964941) (lf 59926403964941)) (node (lf 46734412161093) (lf 918828887084204072) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990819) (lf 10403020812) (lf 1990819) (lf 1990819)) (node (lf 3326223) (lf 792710507479302156) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1204359) (lf 3227943) (lf 9003056020057410568204) (lf 1204359)) (node (lf 846773498580074636) (lf 963875884313002048) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1630279) (lf 100060793061416) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 1130504671472320532) (lf 7449944167) (lf 7449944167))) (node (node (lf 112711552835717) (lf 3408225) (lf 9002803822876323872788) (lf 112711552835717)) (node (lf 12148170899) (lf 1135024762163740739) (lf 12148170899) (lf 12148170899)) (node (lf 114912724033677) (lf 9298167914032467279916) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438094895) (lf 16845832248) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 117657878806662) (lf 918841536836894748) (lf 130852890460196) (lf 117657878806662)) (node (lf 31339772813353) (lf 17046683688) (lf 31339772813353) (lf 31339772813353)) (node (lf 1098999269653250196) (lf 9371846814931498893376) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104933028021) (lf 1107963581577674760) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 88859811120685952352403462) (lf 112155286634531) (lf 134153572876356) (lf 88859811120685952352403462)) (node (lf 12953559197) (lf 131954818023496) (lf 12953559197) (lf 12953559197)) (node (lf 6241755165) (lf 85221680726024) (lf 6241755165) (lf 6241755165)) (node (lf 1024123) (lf 13959299080) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4630814725) (lf 3522863) (lf 7305649321597894688782) (lf 4630814725)) (node (lf 131403519221927) (lf 1080973869248479299) (lf 131403519221927) (lf 131403519221927)) (node (lf 4899528773) (lf 1008916274136809512) (lf 4899528773) (lf 4899528773)) (node (lf 16577781959) (lf 16845553686) (lf 16577781959) (lf 16577781959))) (node (node (lf 11678113930) (lf 3195245) (lf 7305649325995941199894) (lf 11678113930)) (node (lf 101716973740197) (lf 105563585773596) (lf 101716973740197) (lf 101716973740197)) (node (lf 100949364644900102929432590) (lf 8855392014166615818286) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856946257) (lf 1044949473161969744) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 221203) (lf 12080930868) (lf 114360350015526) (lf 221203)) (node (lf 8120639529) (lf 100067235512366) (lf 8120639529) (lf 8120639529)) (node (lf 1108007568553853078) (lf 1144024264971239496) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 69827109511223) (lf 936831191234035720) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 31338833174537) (lf 810742495423397932) (lf 15570141288) (lf 31338833174537)) (node (lf 12953575599) (lf 16643981390) (lf 12953575599) (lf 12953575599)) (node (lf 6376054863) (lf 138001997414408) (lf 6376054863) (lf 6376054863)) (node (lf 139104999932092) (lf 7305550241306580729868) (lf 139104999932092) (lf 139104999932092)))) (node (node (node (lf 11208351879) (lf 3408193) (lf 8560117990604973473806) (lf 11208351879)) (node (lf 3288719405) (lf 1080976073842098252) (lf 3288719405) (lf 3288719405)) (node (lf 5436416009) (lf 139646433083432) (lf 5436416009) (lf 5436416009)) (node (lf 132506789404873) (lf 1130517866820010022) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1543675923) (lf 3342711) (lf 9076626829067826954262) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 1134992876326158364) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709085556937) (lf 7822320306140008218676) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507124957392) (lf 1269868) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 8117414155484147122316) (lf 1597518) (lf 9076734929752535203888) (lf 8117414155484147122316)) (node (lf 516123) (lf 116560312827956) (lf 516123) (lf 516123)) (node (lf 991329) (lf 1008918473160114252) (lf 991329) (lf 991329)) (node (lf 135805995245751) (lf 936839987327189000) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 3154468875) (lf 954870335063883822) (lf 3154468875) (lf 3154468875)) (node (lf 12953526449) (lf 138553498501216) (lf 12953526449) (lf 12953526449)) (node (lf 1925349) (lf 792718755963994124) (lf 1925349) (lf 1925349)) (node (lf 3195139) (lf 6125057699778824273932) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13624270987) (lf 3457353) (lf 127552879132686) (lf 13624270987)) (node (lf 7583703081) (lf 139646433083459) (lf 7583703081) (lf 7583703081)) (node (lf 5167996939) (lf 9371729710346070769708) (lf 5167996939) (lf 5167996939)) (node (lf 68727060930667) (lf 1130534360165761072) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 117110136283283) (lf 3506559) (lf 8560036937906308562980) (lf 117110136283283)) (node (lf 135802102669479) (lf 8855446047466539712540) (lf 135802102669479) (lf 135802102669479)) (node (lf 1744981) (lf 9150449851752004452406) (lf 1744981) (lf 1744981)) (node (lf 68727329415221) (lf 891789696731021320) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 88255274378863047984037892) (lf 16912769148) (lf 8781587028970692018232) (lf 88255274378863047984037892)) (node (lf 2056363) (lf 138550679928886) (lf 2056363) (lf 2056363)) (node (lf 2056415) (lf 9150548947436481200212) (lf 2056415) (lf 2056415)) (node (lf 8121147449) (lf 936849882931986440) (lf 8121147449) (lf 8121147449))) (node (node (lf 59926403915789) (lf 864791194952532022) (lf 59926403915789) (lf 59926403915789)) (node (lf 97926090784102505085681668) (lf 1135001672419213352) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852597349) (lf 792718756098211854) (lf 7852597349) (lf 7852597349)) (node (lf 3490065) (lf 7674674273965792755724) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1335435) (lf 3408169) (lf 8781316789903305113614) (lf 1335435)) (node (lf 61026184060943) (lf 1116998268757762112) (lf 61026184060943) (lf 61026184060943)) (node (lf 98531217821732469624815622) (lf 1116992771199516712) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986864231) (lf 1130517865612050452) (lf 7986864231) (lf 7986864231))) (node (node (lf 918828891447050372) (lf 3539297) (lf 7674737328758622568468) (lf 918828891447050372)) (node (lf 8929043885775664726162) (lf 1117024662070427760) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 990906280989769868) (lf 9371765740242601426990) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 132507192058031) (lf 1130534361507938372) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 963870385950048390) (lf 1080971123422527516) (lf 8560081975002093977638) (lf 963870385950048390)) (node (lf 3825655849) (lf 105564659515436) (lf 3825655849) (lf 3825655849)) (node (lf 5839052823) (lf 8855392024062220468288) (lf 5839052823) (lf 5839052823)) (node (lf 139104664461525) (lf 747678904554258440) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 819750800901554310) (lf 116561319460904) (lf 114362497499206) (lf 819750800901554310)) (node (lf 16980091061) (lf 13690847308) (lf 16980091061) (lf 16980091061)) (node (lf 16980386013) (lf 85222217662472) (lf 16980386013) (lf 16980386013)) (node (lf 2072827) (lf 15570108424) (lf 2072827) (lf 2072827)))) (node (node (node (lf 11074183301) (lf 3424565) (lf 6789149494732342476814) (lf 11074183301)) (node (lf 131403384971431) (lf 1135017065582231619) (lf 131403384971431) (lf 131403384971431)) (node (lf 57729796874311) (lf 1144024264971190312) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642343) (lf 828752501791981604) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5435940877) (lf 3342701) (lf 6494001593950499291158) (lf 5435940877)) (node (lf 103916265447589) (lf 116558702215196) (lf 103916265447589) (lf 103916265447589)) (node (lf 5436465229) (lf 9150593962542034059310) (lf 5436465229) (lf 5436465229)) (node (lf 62129856716849) (lf 1130537660848177232) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1286173) (lf 13087719478) (lf 11140956198) (lf 1286173)) (node (lf 136902151184565) (lf 11677581358) (lf 136902151184565) (lf 136902151184565)) (node (lf 712789) (lf 9150539933640156676168) (lf 712789) (lf 712789)) (node (lf 113038991888536552793096246) (lf 10066509832) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 26940786647049) (lf 900827139401121836) (lf 16375513196) (lf 26940786647049)) (node (lf 17114325167) (lf 123159530176596) (lf 17114325167) (lf 17114325167)) (node (lf 17114603743) (lf 138004279394312) (lf 17114603743) (lf 17114603743)) (node (lf 14093884496544902529086) (lf 78074720927756) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 13356032135) (lf 3522881) (lf 101164599672846) (lf 13356032135)) (node (lf 62125695688745) (lf 1135019269370642508) (lf 62125695688745) (lf 62125695688745)) (node (lf 114912455614661) (lf 1135023662652096552) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835899593) (lf 1130534359494672422) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 12013723795) (lf 3375485) (lf 108861718052886) (lf 12013723795)) (node (lf 65424767508503) (lf 783712102304301084) (lf 65424767508503) (lf 65424767508503)) (node (lf 123159329734856) (lf 9371846808334429126708) (lf 123159329734856) (lf 123159329734856)) (node (lf 1085498367650955440) (lf 16846274670) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 15033958556) (lf 14362001475) (lf 127555160834096) (lf 15033958556)) (node (lf 1548467) (lf 136351522422836) (lf 1548467) (lf 1548467)) (node (lf 761883) (lf 9371900864724097204300) (lf 761883) (lf 761883)) (node (lf 135805189939383) (lf 1107976775717404680) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 15772000427) (lf 864790088998453300) (lf 15772000427) (lf 15772000427)) (node (lf 581699) (lf 139654083887216) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 1130512367516958732) (lf 1925351) (lf 1925351)) (node (lf 3326211) (lf 6494001588452941152268) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1946263563) (lf 3490125) (lf 6124994653782087483412) (lf 1946263563)) (node (lf 132503030849709) (lf 1008922877850550356) (lf 132503030849709) (lf 132503030849709)) (node (lf 1053954476615417994) (lf 7379562415175108132908) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 62129722466349) (lf 11812429872) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117110136283269) (lf 10469531676) (lf 8560081973902582349860) (lf 117110136283269)) (node (lf 135801968418967) (lf 12080021544) (lf 135801968418967) (lf 135801968418967)) (node (lf 64327135043605) (lf 9371846809433940754486) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329169461) (lf 1071933684510195720) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 125906229502117) (lf 17046683715) (lf 127555697705016) (lf 125906229502117)) (node (lf 4362575925) (lf 12885540928) (lf 4362575925) (lf 4362575925)) (node (lf 1728667) (lf 9298239993616737894484) (lf 1728667) (lf 1728667)) (node (lf 8121032761) (lf 12348489736) (lf 8121032761) (lf 8121032761))) (node (node (lf 90673421238059478307651596) (lf 1135014320695902262) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 125907840344261) (lf 918829986595848232) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693637) (lf 1130531059349127182) (lf 7315693637) (lf 7315693637)) (node (lf 3375389) (lf 101164465455116) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522845) (lf 891789699281633292) (lf 77978150488493595035746308)) (node (lf 103915728511141) (lf 918839888039215168) (lf 103915728511141) (lf 103915728511141)) (node (lf 125908377247941) (lf 864790088797028392) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 16845488142) (lf 15638241477) (lf 15638241477))) (node (node (lf 42334217805837) (lf 3539279) (lf 82473304375316) (lf 42334217805837)) (node (lf 1080969475564880044) (lf 1135023667417153620) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 59928551661581) (lf 7822320301741961707564) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826572574823) (lf 1044936279022436408) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7822230220957683957892) (lf 810737553593761820) (lf 8781541981979301953572) (lf 7822230220957683957892)) (node (lf 9076653869361651925158) (lf 639016) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510330671253) (lf 9298239977124063477814) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104933028083) (lf 792711602964119560) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1026919682161262724) (lf 107214061027368) (lf 8560181070686570725444) (lf 1026919682161262724)) (node (lf 4094074909) (lf 138551351017536) (lf 4094074909) (lf 4094074909)) (node (lf 6510321741) (lf 9298239994716249522262) (lf 6510321741) (lf 6510321741)) (node (lf 136905708437736) (lf 13153894408) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 872488965) (lf 3457325) (lf 7674521152677973508110) (lf 872488965)) (node (lf 91277957943850287122169870) (lf 918844288233209928) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1035945575462789314) (lf 1008911876090232872) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040927463) (lf 16845537300) (lf 16040927463) (lf 16040927463))) (node (node (lf 5301723147) (lf 3309923) (lf 1044916484659019796) (lf 5301723147)) (node (lf 64325255864357) (lf 1144052852273938499) (lf 64325255864357) (lf 64325255864357)) (node (lf 52232238784527) (lf 918829986730311726) (lf 52232238784527) (lf 52232238784527)) (node (lf 9372026984762366017710) (lf 1130517868967493702) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 188425) (lf 1335336) (lf 8560118003799113007142) (lf 188425)) (node (lf 66524816023605) (lf 117659287601196) (lf 66524816023605) (lf 66524816023605)) (node (lf 135804653068487) (lf 918844280381472840) (lf 135804653068487) (lf 135804653068487)) (node (lf 9298276040563618382004) (lf 1098959680723648520) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 26940786663461) (lf 136350381572136) (lf 9076843033735778336848) (lf 26940786663461)) (node (lf 4362592311) (lf 136353133035596) (lf 4362592311) (lf 4362592311)) (node (lf 16980353229) (lf 96767425511432) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050675347516) (lf 16509747208) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 2617319431) (lf 3359035) (lf 91268994875406) (lf 2617319431)) (node (lf 8781505959783715651750) (lf 112163272900684) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436416069) (lf 1080976068271767592) (lf 5436416069) (lf 5436416069)) (node (lf 108807751488355205487820872) (lf 16845668388) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 5435924489) (lf 3482023) (lf 6789194535126662774806) (lf 5435924489)) (node (lf 103915996881045) (lf 139648446742556) (lf 103915996881045) (lf 103915996881045)) (node (lf 5436448841) (lf 7084369478396991160372) (lf 5436448841) (lf 5436448841)) (node (lf 13577312605488510795824) (lf 1130534363923857512) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 85837127663780156267462668) (lf 13422362691) (lf 8560118009296671146032) (lf 85837127663780156267462668)) (node (lf 136352328261814) (lf 136351119769646) (lf 136352328261814) (lf 136352328261814)) (node (lf 991319) (lf 9298122893429356281928) (lf 991319) (lf 991319)) (node (lf 140204444672215) (lf 90167201529864) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 31339370061833) (lf 954870334929666092) (lf 31339370061833) (lf 31339370061833)) (node (lf 1441187619047702576) (lf 123159664394326) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101305041) (lf 221192) (lf 15101305041) (lf 15101305041)) (node (lf 140204310388927) (lf 7674512144379207122956) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 335881) (lf 3260741) (lf 9076689875064563744782) (lf 335881)) (node (lf 3288703017) (lf 117653516173379) (lf 3288703017) (lf 3288703017)) (node (lf 114362699792580) (lf 1117015860944044072) (lf 114362699792580) (lf 114362699792580)) (node (lf 1117024664621465800) (lf 1130504673351368752) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 3557007381) (lf 3506557) (lf 127553416003606) (lf 3557007381)) (node (lf 101717107957927) (lf 7527091322972686172188) (lf 101717107957927) (lf 101717107957927)) (node (lf 5839167571) (lf 9150593965840568942644) (lf 5839167571) (lf 5839167571)) (node (lf 16577896691) (lf 639588113840177160) (lf 16577896691) (lf 16577896691))) (node (node (lf 352291) (lf 16107044899) (lf 107764488110136) (lf 352291)) (node (lf 1564843) (lf 112162400469046) (lf 1564843) (lf 1564843)) (node (lf 1827037) (lf 1117009263874179150) (lf 1827037) (lf 1827037)) (node (lf 9372063017957162926262) (lf 1044931877552914440) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1417261) (lf 954862087988478004) (lf 1417261) (lf 1417261)) (node (lf 1663171) (lf 819749693805658152) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 137998105411596) (lf 1925315) (lf 1925315)) (node (lf 3547567) (lf 7231916387398939181068) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 9076734909961325903884) (lf 1335429)) (node (lf 792728653582860428) (lf 954868685058244672) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8412634141899923931268) (lf 1116991671687872552) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 1130494775867523092) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552835723) (lf 3539291) (lf 9002758786880050085908) (lf 112711552835723)) (node (lf 3691421747) (lf 1080981565829988419) (lf 3691421747) (lf 3691421747)) (node (lf 114912724082885) (lf 1008900880974069804) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574767) (lf 1130537659237564472) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118209782145171) (lf 878307490923020316) (lf 9076843009546522525732) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 16107044904) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269653364884) (lf 7822320312737077985344) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 134706483601589) (lf 936826793187459080) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 88858040197222780681601030) (lf 107215269134376) (lf 114362363281476) (lf 88858040197222780681601030)) (node (lf 8389107741) (lf 116561655005256) (lf 8389107741) (lf 8389107741)) (node (lf 8389369941) (lf 2056219) (lf 8389369941) (lf 8389369941)) (node (lf 136905708339384) (lf 1044949469739221000) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 4630618117) (lf 3408175) (lf 6125057700878335901710) (lf 4630618117)) (node (lf 131403519221931) (lf 954873085252239432) (lf 131403519221931) (lf 131403519221931)) (node (lf 1035945575395639430) (lf 109956397858856) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577847527) (lf 1130511268676403222) (lf 16577847527) (lf 16577847527))) (node (node (lf 95667109314694) (lf 3309929) (lf 135249863294996) (lf 95667109314694)) (node (lf 93091568025198314593337380) (lf 95667980976156) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 100948774286038799349235726) (lf 1008901980485697582) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1144045712696983726) (lf 1130538759688732742) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 466953) (lf 11678277678) (lf 108862791794726) (lf 466953)) (node (lf 4362543145) (lf 138550008840236) (lf 4362543145) (lf 4362543145)) (node (lf 999917328870719638) (lf 1008916274136858696) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2023543) (lf 792716001010696200) (lf 2023543) (lf 2023543))) (node (node (lf 31339370061863) (lf 139646432993320) (lf 135253889826896) (lf 31339370061863)) (node (lf 8523341879) (lf 14362001486) (lf 8523341879) (lf 8523341879)) (node (lf 6510338135) (lf 107762541953032) (lf 6510338135) (lf 6510338135)) (node (lf 139105000128732) (lf 6493893502061884063756) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 4764917767) (lf 3522875) (lf 96766553096206) (lf 4764917767)) (node (lf 8781505959233624260750) (lf 1008918477656555596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 4899512329) (lf 116553870327848) (lf 4899512329) (lf 4899512329)) (node (lf 108807751488355205487591464) (lf 1130504672680280102) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1225023082331226124) (lf 3309941) (lf 7305739397988488773654) (lf 1225023082331226124)) (node (lf 9002857885867424759956) (lf 900805692213231644) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510223433) (lf 8265006135112823734324) (lf 6510223433) (lf 6510223433)) (node (lf 132507192074417) (lf 16846225512) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12684861581) (lf 13691805772) (lf 8560226095687728234544) (lf 12684861581)) (node (lf 499739) (lf 109963242962996) (lf 499739) (lf 499739)) (node (lf 696393) (lf 9298239987019668127816) (lf 696393) (lf 696393)) (node (lf 136905775308983) (lf 792724797103849480) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 89464347826477860678565896) (lf 819750800632234030) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12953575601) (lf 139652339056726) (lf 12953575601) (lf 12953575601)) (node (lf 942147) (lf 1130484879725854732) (lf 942147) (lf 942147)) (node (lf 1148555359906676926) (lf 6789077436038792790028) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 9597722763) (lf 3211591) (lf 114358739402766) (lf 9597722763)) (node (lf 7583703085) (lf 136347495546947) (lf 7583703085) (lf 7583703085)) (node (lf 127557309112516) (lf 7084333445201925619756) (lf 127557309112516) (lf 127557309112516)) (node (lf 16040943787) (lf 1044931880975925296) (lf 16040943787) (lf 16040943787))) (node (node (lf 46732801187861) (lf 3408255) (lf 135249997512726) (lf 46732801187861)) (node (lf 105015777091735) (lf 1080949679992717340) (lf 105015777091735) (lf 105015777091735)) (node (lf 16309215443) (lf 7896071254737473241142) (lf 16309215443) (lf 16309215443)) (node (lf 9224480056519836713138) (lf 792710503452475400) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1466531) (lf 16644333688) (lf 108863999754296) (lf 1466531)) (node (lf 1466523) (lf 123157516910646) (lf 1466523) (lf 1466523)) (node (lf 1810587) (lf 1117024657037197390) (lf 1810587) (lf 1810587)) (node (lf 8121147509) (lf 11811553288) (lf 8121147509) (lf 8121147509))) (node (node (lf 26941055082509) (lf 1080962874132160564) (lf 26941055082509) (lf 26941055082509)) (node (lf 55531042086981) (lf 954857684640038952) (lf 55531042086981) (lf 55531042086981)) (node (lf 8929278100447367282850) (lf 16845471756) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375377) (lf 9002803818478277361676) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1335431) (lf 3260711) (lf 127552744914956) (lf 1335431)) (node (lf 1433647) (lf 963875879145463872) (lf 1433647) (lf 1433647)) (node (lf 47834058006599) (lf 954863182198259752) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986815079) (lf 1130511268542185492) (lf 7986815079) (lf 7986815079))) (node (node (lf 112711552966797) (lf 3473761) (lf 96766955749396) (lf 112711552966797)) (node (lf 16308936883) (lf 1144031961552699459) (lf 16308936883) (lf 16308936883)) (node (lf 990906280989769924) (lf 7084369475098456277038) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 140203907735787) (lf 1130512371275055172) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117659959222418) (lf 107212853329948) (lf 134151425392676) (lf 117659959222418)) (node (lf 3825655861) (lf 95669054717996) (lf 3825655861) (lf 3825655861)) (node (lf 1761367) (lf 918839882334961728) (lf 1761367) (lf 1761367)) (node (lf 136905641205973) (lf 9529573384) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 100617059360903) (lf 112163272884264) (lf 8560226107782356140102) (lf 100617059360903)) (node (lf 16980123837) (lf 136352864600136) (lf 16980123837) (lf 16980123837)) (node (lf 8389369885) (lf 137998238859272) (lf 8389369885) (lf 8389369885)) (node (lf 1040507) (lf 127550597431304) (lf 1040507) (lf 1040507)))) (node (node (node (lf 10000375941) (lf 3244337) (lf 8560027918612425900046) (lf 10000375941)) (node (lf 105015240155279) (lf 1080973874818842696) (lf 105015240155279) (lf 105015240155279)) (node (lf 57729259987013) (lf 1080973869248479272) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 747687708499165220) (lf 16577781927) (lf 16577781927))) (node (node (lf 11678113926) (lf 3244397) (lf 8560027923010472411158) (lf 11678113926)) (node (lf 101716973740181) (lf 109961632350236) (lf 101716973740181) (lf 101716973740181)) (node (lf 1712209) (lf 8855401021365870575662) (lf 1712209) (lf 1712209)) (node (lf 62129856946225) (lf 1130531063778312272) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1286299) (lf 12080144436) (lf 1044926380263669798) (lf 1286299)) (node (lf 106115288719541) (lf 105564793733166) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798001593970114710) (lf 7896161336625625464904) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440148023) (lf 1044917583901540360) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 57728185999399) (lf 819749701120606252) (lf 130857453863016) (lf 57728185999399)) (node (lf 17114341567) (lf 16912449614) (lf 17114341567) (lf 17114341567)) (node (lf 8523604055) (lf 114359611817992) (lf 8523604055) (lf 8523604055)) (node (lf 1139548161054572732) (lf 7674485122781442850828) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 13355835527) (lf 3440961) (lf 8781478919489890746382) (lf 13355835527)) (node (lf 62125695688749) (lf 1117004868713644108) (lf 62125695688749) (lf 62125695688749)) (node (lf 57729796874249) (lf 1008922871206674472) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835915977) (lf 1044926383417786406) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10134659219) (lf 3449251) (lf 101165136543766) (lf 10134659219)) (node (lf 1499191) (lf 6715389547731715719196) (lf 1499191) (lf 1499191)) (node (lf 132505178579145) (lf 7896107282434980642868) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507124957360) (lf 2056300) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 15101075613) (lf 14228414548) (lf 114361021104176) (lf 15101075613)) (node (lf 417835) (lf 117659824472116) (lf 417835) (lf 417835)) (node (lf 991305) (lf 1080976068271784012) (lf 991305) (lf 991305)) (node (lf 140204310323415) (lf 1044926379994693640) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 90068884478223274941366282) (lf 963865988708352046) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 869299194305118384) (lf 139653010145376) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990885) (lf 1130500272888872972) (lf 1990885) (lf 1990885)) (node (lf 3219847) (lf 6493992581253686394892) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13624500363) (lf 3375437) (lf 9530343438) (lf 13624500363)) (node (lf 7583834161) (lf 139651063988302) (lf 7583834161) (lf 7583834161)) (node (lf 15772262603) (lf 7379508371979579588652) (lf 15772262603) (lf 15772262603)) (node (lf 68726792478797) (lf 1130537658700693552) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 99516339626117) (lf 3539327) (lf 747687705345048612) (lf 99516339626117)) (node (lf 135802102669463) (lf 9372026939125384740892) (lf 135802102669463) (lf 135802102669463)) (node (lf 7852433477) (lf 9371810780636921724982) (lf 7852433477) (lf 7852433477)) (node (lf 68727597867093) (lf 936825693675814920) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 88255274414891845003001860) (lf 16912449603) (lf 9076734934150581715000) (lf 88255274414891845003001860)) (node (lf 2056347) (lf 139650191573046) (lf 2056347) (lf 2056347)) (node (lf 1826971) (lf 8855446078252865290324) (lf 1826971) (lf 1826971)) (node (lf 8121131113) (lf 1044936275599491080) (lf 8121131113) (lf 8121131113))) (node (node (lf 90671650296583557193433100) (lf 918834384642531382) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 97926681079912863791333380) (lf 819750793317302312) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 1130500273023090702) (lf 7047258181) (lf 7047258181)) (node (lf 3522833) (lf 8560117989505461846028) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1597579) (lf 3162411) (lf 9002677718788222386190) (lf 1597579)) (node (lf 61026049777679) (lf 1135012670153392192) (lf 61026049777679) (lf 61026049777679)) (node (lf 127008023060679) (lf 1144014369366392872) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927751) (lf 1044920335634071572) (lf 7449927751) (lf 7449927751))) (node (node (lf 918828892453707914) (lf 3162467) (lf 108861583835156) (lf 918828892453707914)) (node (lf 1482805) (lf 1135039058432458864) (lf 1482805) (lf 1482805)) (node (lf 990904631520952460) (lf 7379562416274619760686) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 140203907735727) (lf 1130537660042870852) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1543675913) (lf 1116999920441557020) (lf 8781442903887011250214) (lf 1543675913)) (node (lf 66524279136297) (lf 109962706092076) (lf 66524279136297) (lf 66524279136297)) (node (lf 7986667543) (lf 8855446067257749012544) (lf 7986667543) (lf 7986667543)) (node (lf 139104664330421) (lf 792714901499052040) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1035927981531652258) (lf 117660831105064) (lf 127556637229126) (lf 1035927981531652258)) (node (lf 12684992669) (lf 116561923440716) (lf 12684992669) (lf 12684992669)) (node (lf 15101304989) (lf 137998775795720) (lf 15101304989) (lf 15101304989)) (node (lf 2089211) (lf 134148204101640) (lf 2089211) (lf 2089211)))) (node (node (node (lf 13221666949) (lf 3473717) (lf 7674593210272011567118) (lf 13221666949)) (node (lf 131403384971407) (lf 1135017070347386952) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535120453641) (lf 112155421147176) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528037642313) (lf 1130504672546062372) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 3288457225) (lf 3285391) (lf 6789149499130388987926) (lf 3288457225)) (node (lf 103916265447573) (lf 117658213859356) (lf 103916265447573) (lf 103916265447573)) (node (lf 5436465225) (lf 9150666020136072118318) (lf 5436465225) (lf 5436465225)) (node (lf 62129722695761) (lf 1130538760359821392) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10478020865789331144716) (lf 12886237248) (lf 130853024677926) (lf 10478020865789331144716)) (node (lf 105565532897460) (lf 116559910174766) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510272585) (lf 9298113886230101524552) (lf 6510272585) (lf 6510272585)) (node (lf 140204444672243) (lf 747687700647411720) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 57727649128485) (lf 918828892922937388) (lf 16509747308) (lf 57727649128485)) (node (lf 1581121) (lf 131955623329876) (lf 1581121) (lf 1581121)) (node (lf 17114587351) (lf 16845209608) (lf 17114587351) (lf 17114587351)) (node (lf 14093884496544902398014) (lf 5534689831825006821388) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 891803995751956615) (lf 3547567) (lf 7305793436785970806798) (lf 891803995751956615)) (node (lf 4362477615) (lf 1144026463994478659) (lf 4362477615) (lf 4362477615)) (node (lf 128106595147973) (lf 1144030862041055272) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803273) (lf 1130537658029604902) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14161207443) (lf 3391869) (lf 8781587010278994346006) (lf 14161207443)) (node (lf 65424633258023) (lf 8855220867485170778140) (lf 65424633258023) (lf 65424633258023)) (node (lf 131955422757064) (lf 8855355988668131672116) (lf 131955422757064) (lf 131955422757064)) (node (lf 132506722107568) (lf 1130538762775740532) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 1835200) (lf 14362894422) (lf 11812044848) (lf 1835200)) (node (lf 1548459) (lf 138550545711156) (lf 1548459) (lf 1548459)) (node (lf 778315) (lf 8855446073854818779212) (lf 778315) (lf 778315)) (node (lf 9372063017957968363734) (lf 11140382728) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 11745452171) (lf 900818886352986164) (lf 11745452171) (lf 11745452171)) (node (lf 614467) (lf 138555109113976) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 936833944040112140) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 7231871351402665394188) (lf 3350935) (lf 3350935)))) (node (node (node (lf 5167489029) (lf 3539277) (lf 6493929535256949604372) (lf 5167489029)) (node (lf 132504104607919) (lf 1080980466318344259) (lf 132504104607919) (lf 132504104607919)) (node (lf 1679437) (lf 7527136367765052981292) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 16845766704) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 810733704834072708) (lf 13087506460) (lf 96768029491236) (lf 810733704834072708)) (node (lf 135802505322663) (lf 12214255656) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704470319301) (lf 8855392018564662329398) (lf 134704470319301) (lf 134704470319301)) (node (lf 112434676557187077582389332) (lf 1107962482066030600) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 125906229436549) (lf 17047249022) (lf 12348915768) (lf 125906229436549)) (node (lf 4362575917) (lf 116561118134336) (lf 4362575917) (lf 4362575917)) (node (lf 2056395) (lf 9298276022413756923988) (lf 2056395) (lf 2056395)) (node (lf 136905775554793) (lf 891820483057057800) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 90673421238059478307602444) (lf 1144014371850010678) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 112713432342661) (lf 954858784151683112) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564549) (lf 137998239629326) (lf 7852564549) (lf 7852564549)) (node (lf 3391773) (lf 7674728317161321299980) (lf 3391773) (lf 3391773)))))))
set_option maxRecDepth 524288 in
private def p32940 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c4e373860b0bdd4c4627c83f88d5b0f8c356530f806e052496c530385c24c0a186c3d502b10c2e185836506194c3630287850cc94c2e39182970e4d4c0e0b29302a613059416d81b703264b143275307801a0024089530580120452981c61b009a064a980c6e70f021d92213c3e5084d10ae02b842a85ab1d1c3a4811685a30b541ae82d0a47f017491f411b8ada159c1dd87cc822f046c00a8116a5ff1d2428252fd82d200e40c04cd1866a0cbc668472d81ae03fa393c72d0bae1c9a97dc36306b61f3a97cc4d50b36128297bc7950b260214956867f03fa4bd64728827918e209a415c85f10554bce30c864c8313183c0c445018a02160a3f0c4c504de1f82978c06f01314bbe3738724a5db1b9c3058724a5d70bc41758378a0e70214806505587720c1280ad07320a93fee06b81149fef40547fb87771ff541662ea86a6a0ab41543bb9058a0e71df43bd9072a5d321e44708882a5cf131426984cd1aa947b6113879723d940563be877b20294b9606b8104a5c701bc057476780de02723b1c7630bbe1d9a0d2c63703494a9e1da92a6a5c30f8c2cc859b08254b7e33c91aa909f0d6442f884ea5bb0b94478884591ae211296dc7610ebe0c0c29752d980de026a96bc4eb0ddd4b5643788cb91b6232a94ac06f0161456e94a915aa5a705b40ed8024a5a30b6c0c952cf802e17ba966c62508370f7420d52cb87ba014420e480b9016233645f88cca5930a4c1bc48d182d618cc2f7483791a220da963c64b03224b1635588aaa587076412252c1898634c295fce8f054a38928f1c79523c51bae2f787a10dd6160a95ec6270cc105e60b1880d02f14aee1d483c291b30e0c3d343f787b60fda436c8d910d905d60b181748f4f1e543d346e98f421ba295cc3db0bee11241fb52b783b20de2374c6e90b054ad62fb844d0c9901ce0ec8073015d1ece38f87b28147035c080409f813e002c05152b38b420fec24c52b18f3e16fc3ad87cca55f197c26b86dea34f0ea48d3470d8e3a1c342f752ad871a19fc3d552ab8b860f1c44c889b10b51ed63cf83970b3a1ed2954c5bd25414a9e0ec827b04954a963ce85a30e261eda951c5930cf2478a950c79f076e1f3a084c5a70f69040e081800d02114a7e01f840c8faf006c00a80b08fab001c3eb87d4a53b19b423e442f80b610ba94dc79f0e7e1f342b886eea533170c3e09297a3ba224a3fcc8d70ff110be1f2852b0c6a10ba8add1470eea456a94ac77d0ee24522949c60708154a463048662a51f1aec30a864ea51b17e40ba528b82d60bcc0d1450587761f2a27fc4ff0a0a160a944c16b0c5a0682943c39502b54a160af859f02b14a0e14d8378a503168424e527f85260c1a93dd27b015d49f601f8104a34f0e0c1e35171a34e45c43b89176a34f1df43ba91a6a4f7006c08a527981ae04623e8c79f0fa1233e27485828fb71f6c467527788ba499293ac60f0082103a939c89110d149c600d80aea4df1b4c144480991b62022936c46124d718ac932480f81b20de23efc7df101d01e609d8078846308c41158378a4d301d4058442987ca10a2933d25308d549961f2842aa4c70f9493151f18162006c0894885a3e22212931c6390855498631b81a2a4bf05ac0d2525d81ba044a92dc0d70225496609e815aa4af168428652558c6a494e1f2842ea4a348ec2e1524f87ca18e4217524d82d618e40d2524b8b36135424c524989d2144a440c8ed110122de46888b6a48f1674922c39d24871e743da524191b6218a91fc639034548f63ff8894904b2384412523ba3be2252406c8691122203291cc5a7093d48de1c99214a46b20f446b88008f971e7c3e5523390c6236c4565231827602c2917c6f907121ea2462c8c50d8d48b641e88d711c548ae31786a491d723ac4768838a453076412346698ba61d82333c6670ba619a2913c5df0bca1a92912c5d30baa1a92911d1d311cd488603d9214a43f18bc3b048c591d623b446047e38fc623128fcc38b23f148768ee88dca4371e5c2dc868d0f7548361c3920ca4330db4127521782da05bc1bc521583b208428ebc7970d1a475a644c27704d63222909c4790b05484632086c890231e54408520f80a602c2906c7950b2e1be43d451f5874e47d2905c7e90789482642a87ff91c21ffa40fc7e907851fd642d80cf0fcb1f943fa47d38fa6207c0eb520787060dfc645483b91c220ea902c3e707d2160a901c28f0561480604a817b042547fe15a91daa3c3478436551fd87ca18c402d842aa3f719ec0fe51f98b2e19ec3d551f78526476e0ec839906f1237e099859702851fa68ef88548fc31e541c6867b0d8e230446187e90fc2220446f87ab0ab2476a8fac28f05c920462cb87a88d5b182c20846ab91b2204205bc6ab0bba1ab205ac0b5002602da42ec8f707861f9e3f3885c906b1f9c41a51f38f2e16e43e0489f8fa6227c2e851eda3da1f028f8c8c711e547be11391ed91e620c64638830a3d719ec36351e9844e2304416c8ed1059479e06b8024a3cb13a428751e38d8e1eac8f0c8c323bf238446f51dd91da23aa8edc55b096547661cc820ca3af0eac2dc87c1078e475647588ed10a5474e3f28804a3a31ffc47087f0a39f13041e5c5b10b850f261e5834b07914736099858b0702050a8e5c2610d221b228e4c477092d471e18d83a70791471633983730b05) (ReplayFast.packedGroup 6 0x4f5638d850aa7a7120495c53d18d9e4af29e7c6050c521dfc33053cd842e079c14253cb87760de29e4c5c102b54f1e2ce87aea78b17040af53c38be61afc32353c18c62494a9dfc5990a194ef62cc8582a777166c24b53b981ea03829dbc5f50ef21932988c02f26214ed65c888b1821a2d923f6c7ed11614ece1ad830ea763181c20753ab85260b329d0c6290f0619929c8c0330a6942e628d90b8a64718a43bf9366a2030a6407050f5a1ea440487981b321f54426991841c8ca314342bc84988c9f147428f91088b9719442e5864ea70f1424356527b8ee649ea9bdc47900f14db69199312a6534c4c2fb8033115a49041fc53278c32106a989c5f70c95206640c932ca623120c95c52f78f221b9c3c75107a5ee4b3281cc5f50ef2194281ad039206a12a48835309a44e1d7a81cc4a5094640e297bc8731036064287ad2f721fa06bc87a52f7836e072487852db846a4b1e31981a0a55b18e421652a38c6e4b6a946c62f272149ee30d9308a45f1e5495151fb806e4e828fcc61b258d47d62f9937aa3e3187c99351c5871a4bda476c05324f5238602991f091b71e8c8e248d7871a47ea469c3e32755231e2209386917f1adc9b648a9808e4ca2453c3e3262522960b1928c91471e5495647b38f3a1eca0a1c13302851eb63ca87ac82ef058c0bb4145826605120a3c133028d04fe099813e828304cc0a043f387b60fca1fac3db07e9226e18991f4832b05940ca418f82ca063a20ec3dd083906460b281908f7b1e5c3de47c38f2e1f0a3dfc7970f7d1eee3cb87ba91331e548fc48918f2a48ba3d4c7950f511eae3ca87aa8f831e5c3e0485f889a4c42403c85f100d1fde42f87f69093226c424487d91362262428c89b10f91fee44d87fa83af21440eb47dd90a21f723f6c8510fd9001e448800690e32244438487b918e21ea43ac8c710e91fce46387f2907b235c41e482191c220823ecc8e10fb121e64708878909723b4425484391da210a447c8bf11a51fae46d87ea8ba322a42e8488d914e1742445c8a50ba1222645185d08acb223c2b2484b91121592424c88d0ac92086445856486b3212c1ac47d990920d620ebc82103ad001e3ec80068fbb1f7400353af8c4a0144252841aa75b18c4213536580964d92996c05126594d16221934488570f94215418982d2062296bc7a125ad4b3602892cca5f716f497d529d87ce4a72084c79d02114a7e1f1929ea5270f8c949528b80b24a2a070c13901c11bbe3d086ee83cb05b40f247c98f3e1f223e6c79f0f991f3e3cf87ce834305ac0d0419f82d6067a23ec3e708f9055609b8154830f05a40c3418382d2060a0c2c169030906760b5819c881b0f8c206441387c6104a339c7a30ce51ec63ce87b08f5f1e743d7442d87ca10b214ec16f053913ce1f484f2830305a40c047b78f3a1eda408c38f1021103e1f1840e88170f8c205430380b20c0a9bcc63526f14cae02c932aa69f01549a752b187764ac2926c05d249949d61f19274a757125420753a986da0d9c18353a7804a17840d0538f89d214b2930c44d271d085637387688327186c0b292610325083e107835f04294e963598646a74718d4932531180664c429d0c149273f03fc9cec01b01314b1e0d992c6a73718c493253998602044a8fbc28923b60a2a426c3b923ed20164028359113621329cbc29f0209206e428881aa6f707249bd539585ce0de2963c16504361aec9635393a58a192a9c8c3e30dce4c4c3508768a71f00cc95a923326214986962864c860705ac1819260a71b05ac17a8637033d068e0b581a303420b9c118533982d64ce2988c3db0bee4c429c1d2090781141e1ee93828a03141c28043f987b60fe29c5c16503254c9e0b29365043e4c9a0d2c05902d60c0c0d25389829203fa9c3c5f50eee4bca9c0c16b27014e162cc85c8a707147420e523f82d60bd491f538185e648fa9bfc05724a54df62fb86150d76192a99cc6372671493e02e924ea6f71b04325534b8a4e4d2a9bcc3e500b614ac21653778b42143a94cc5b325314dd69ae8662a6e704f49b8c3bf02b122d646d88b4a6df17fc27e8702a6db07cc2fe848726a5211e476884706b14dae1ea828aa6d30e64169532982ca06c499453678dce1d7a9b2c61f0956106a9b1c5e50d514d860b5923e91ab1cf446a881a8a2b1d3c18545118a2215a428a52d180a24b429afc74f0a6510461f18410a6bb1754354535b8c5219829acc5790ae614b29abc35f04894d5615f82b706f14b46310881902ca4b429a9c66b0d054d460a48158a69f08cc944534d8bc2178c0124819903221c29a5c5230b054d260a480370135218e46d88630a694d1e39f85eea68b012431042ff85f60bfc1bc534388be198a9a0c2e905de0de246ac85111a94cfe1ea82889143236c45085d090d305ac0d147db8fb621a299ec62b08be181c33240a18036028299dc165008e4b4631192d0a6730bd40d1533787b600ac1fc533583c20de2999c153020d4cc60158534a65f059431182e103254cb60b2862503254cae316928aa65308640c8532790e220640c85325829200dc051462187ba188428d841ca647490443753218ec61d9431792a89033224440c531f8ae6125a98ec5f30c994c6e317876926331794357531790da22aa29ac3db0bfe13dc1fc45338a6615c429a526380ba498a98ac4e90a61)) (q (ReplayFast.packedGroup 6 0x37366e68ddf017202f46db4ddf9b2203046ef4dcd9b2a37340638dfa9bab04dc0ac4dd19ba239240e58e569ba306c40dc8e6e9b67201c47487aa9b5f06bc16c8bf69b3b1d1c29640439baa010c05d80bf1b21010e73e80431b22373402981271ba1010e6ea8e7d008603240628db71b2a015c02a80531b66368c6ce86250a3a36bc439881b1bea55426d7cda30c4a0dcc1b4841d0862110421a80b51b7636bc12386072aa71b34a305551832238ae10b80b49beb368c6ea8e7d00120dcc1b09533036636ec10894049bab39f46ea8e2b1bea02e46d3554f968202ac5d74e2b80a6369c0938e2aaa9b14c4929415d826e0572aa5c13702b555263c28660805b06f4016554789ee2672aa2d5451b6610dc6d7554588a23a8aaa1c03f0e595506024841caa7f04bc6e4553d87c60f9423555358c2e1dc4326534d827204ec9a64e7daa6a39f2a9dc17907ed54e656d8083190954de36684deaa6b54d46f6923101763652a9ac0c51bd949ce243845107ed22ee45d927307ed54cea9981a7037a368aa99ce37036236823d9c5a3073a1ecaa21c63900ba510aa98c2c3030554be0438144aa5b0fa41f2852eaa571e8ca94c66d0b05549e0b6816b048954962c59480aa4703f438d8510aa4316cc3cb81330b162082a8fc4e90a1954760ef824aaa370f8c1f38496aa33099ca8bc06701a554560e980ab04aa0ec434a91ecaa27162ca835467875e519aa88c4c30b62162ca83923d0b85543e3fb889caa1b195420f8464aa17182c9c384112a13024c0aa41ff8af215cc29841fb83fe0d340fd5507871602040a2518ba3163e3c21c9196aa0b112c2248f9caa07463c7c38457232154062d2871329ff0e8c3db54fda872160aa65c59328aa5332886c5ab299543de7a3910d037243daa7dc3bd29f31d1c126c5bf0f9909261268367049153de34f94f2a9eb16f4a79c3bd0f9d535634a822691c71be41c6867b0f4e238c472883d104e5352a78c3c329df47543df51ef8d2a47bc3e154ed8c6e067aa75c589112153a60e982552389539e27880e0a9cb0e5c92154e38ad214c2a70c0550339537e320826922b953762df92a0906b089c41a84b2a927038ca4954db8b261eaaa6cc6ed24e1535e3a487cca45b1be4448922d055d5356134817303f20d5c15754d38d1e1ef2a68c1731605519e2d99466a99f074c12b81fca99b19fc2c987aca9970e8c92148a38b26228aa64c6fd28fd531e239848ca98b1c543db48c58b722312a61c6850f8153065a786f9056152fe0cb9054a97b0eaca4bc5b7292d52ee1d587bea9731a5483d54b78cf21eaaa4cc5b9293151c64749470a96b02ac83d54b387121bf43d454b18742528aa57c68f0f8152b62b9849c903f207c3d454ab8fd21eaaa54c5790939529e2ce87b6a94b516c244547f871251fc3d454a38b3a490aa50c60b081d527e319819ea93b2284437549b83564472a4cc68d0f81525e39987bea92b13a429754938de20b3a171c18d05c5524639a8cf8a91f11cc259548d80aa0092a45c4cd245d522602d925a918b23143e054878c6a109aa42c6950f81520e39a873b1b0952060738142a8ff48b4158547d8f822214259547b86da0832a3cc4e90a1551de1b3820ca8eb163c37b87a8a8e716e4a3454718dee20429b1d3210c5e4d8aa37c84911e951b61da824aa8d71cec3df5469875e519e39a87bea8cb51742455463a44a51863138662a8bf18b40cf4835906a221aa2ec87b1005516e42888e6a8b318340c1545788fa160aa2ac8e510f61232860c03d03013d4e30481829e67016c2144045808a3ccc028804f1e593cce0228f53009a3cca022c045008e0124860402d8c0600b2a29c1bb00594d0e3039342a3cf014c8f3545181b60092a27c625032149c606c829c823b014c938811ca89b014c08a4359844e20c41ac544b8b7a1f32a24c05727354fae02a93eaa88f177c9b1544580720612a19c60f2865509601e9424a72f180c9cb5333806e4ccaa21c60f00824ff2a20c1a1109a21a2a1fc03d0c1a0b240c3543d80761032294c52924a550ee3078041082550e6038929ca86f036c27954358586061aa19c041082150c611992e2a85f0f540b0542d843e1282a15c45d11a550a6303846311a54e1e01f938691a700ec469542782924bc2a12c60928470b040c3542180b649aaa0fc60307ed50463159410a83b1b4c2318662a83711dc33954198c56198aa0bc293061150562189400a827015c935541188c210aa0d1d4110346174c0c38185056a0804118837905da0672a08c207057a06020f7c639034100b601681ef02e9503e3068186a7e34fc4456540d85260ee4184540b8ace14c2a04c5d324c9501e1cc9214a80b18240c2540389f20fe2a00c60302ea20341fc53ff8c5a18249fec8690342061c4268184a7f7183c0c353f986ce08429fbc6d30cc54fd63078184a7e708240c253f1901205da9f7c1e705154e5e01a83f902ee13d49cb44a18c3606e40c8449b893615ac25053ed8c4a014410d84a3220d4fae12092c6a173147485c536da6da4c4295cc619115a22ac920886d257212f420d4507809e141a9f4c3d502bd4f9e1d983d6a7cb0a4c16553e38c6e06829f0c29b25ad4f7e0f085eea7bb0e4416653dba466172a39ec51f0e794f6638d8719082542d628484128c9f193c85a53d7a466191a984c62f2611) (ReplayFast.packedGroup 6 0xa4c42683b90f46569ab2dc0b91ef9596633e8d62acaf01ec04281550b52358ab11cb432c462f42b2ac4bd1ad9594eb139332aca30d9c109564f87024ccaa42c5b929095936ae288f6ac9715a42bc849eac771ffc135963aac9309f40ec83bd0d3e4424b0186372451591e2b394acac8b1e8c0ee8378ac870e640be871905995906a408bb085bf0b7c111563fac0a034246bcbd111ae2ca2b1ec67b03a607e2ae7c0972b9d58ee42a83c69053033c3f288288443210c416818d06320882b1cc139052a476ab1bc597071e58cc0a1545b9146516cae5550981ee5422b1ad04929c24462b19d223102158c64138802ac5f135c36a422185c60d5c11048878732081444354fd82a2025ca7e562d80b20682b15c0f101ee0092b14c08310f65722b13d209078d58961fd849aab97164c33f95caac471a445d8535d8ba64d72b10c18b24fd587e1fe846eac3b0db41af837327bd586e1b6835f0599586614b86eea6df4dbc9c85617859a0b3c01e8184abb30e9c1e34c8d8cf632328e2d5d91abe4714649561588de582420953fd83b20e64914824b280e08340b5806f00aa556c0bd93fd23b61784b09c29500491e2638c8788ac230e648ed9217052e17bab07c5a107f656d4285560d831a40ea6d9c38d0b2e36ccad755cf8b5205523acc7592b9d582e1bc81d103f95826004925308d9581e138826b17e158163f2885aac07091caf9824aac0311dc23c81e4abff077c12755fd807611ba9efd21727be0de2afdc039280957e603395ccabef02d4af0904eabeb015c23555f380aa21a2af8d209079157be13591c4abdb1bc43d355eb8cbe1b72af4c29706f1579e1f183e508c957961bc92172bc707742f755d78732575aaf0cb4301562ec2aefc09702c157761ab8222abb70fec24b55d984ee09ac64955d7841a575615a8378aba703ec0aa55d18d4617ba8d3c25f234d573e3a985eeab9b02ac25e80d0ab970214ae4c4bd298d567633f959cab8f0774a0d55c58fce0f12ae1c81101c61bc428855c18ffe4ccaadfc4c50d8d56f61cf95bb812e0842adcc6a1283547161c188a3238a23a41a987e7078d56de0ee8672a7e700e49f951e18cf213348f094daab6b15e424b55b3873203ec04b8154a9b719e4a6d55b184e256a2ad7c5972a0d56b61fe8610ab5722642cb92232a0d56a619783c8ab4f17bcacf8199060d569615c8212ab4719ec8af55a1841e084c0ec8288ab3f1d0c3a685eeab3b02140fe488782920b2a3fbc7f7110d566e1cc827d02fa07641065599810a5462ac1c6990d3a17ba95cc43325714a663cb92988f3710dc3cd53d788b24f5a6fdc61b1bf54db6224936caafb182cac154af876252baab3c5a52af94e9630a93a4aab31804ab355498c5a5522a8ac0492ab152062dc951491c70cac471542d870e5202a0ec6072839500e023942ca80300d4a0041d78066500a0b3c16703ad1f4e0b387d2aa5f0e2ca97546b875e51aaabbc39d2aed55ce1c79572a8630154a18541f806a507aa27c051289d54c63069530a967163ca5953438c564d0aacbc44f266114a63188528a99b0e34a6650b58c1642d2aabc3e52aad4fd602093f4ab2b0e5ca5154ff8b5653fa956c05d255906260208188ab27161c26485c2aa5f1654a9755918b2a4e0ca97558f81f20552a49c38f0b2e1ffc8ef814329262042ac6c58f01d20e3c0a1546b8b6e51aaac5c5b707561ccca779578ab1316f41dd87ccab0f166c26c85c8ab0b0dfc13583c0ab07102ca85c5a92a1556062c89506a6671654999557f824e4322abec0fb2af71c6c287557986660f2216fd1dd0f821ef42b082df108d4a5e94b87be8b1b11cc2c68564aaef1c543d8548d848e092c037948ca8f70e64a3d82ccaaeb0e0ca3a55738b2e05129a3c69120f54cce0418144a2130ef434f87ca8e8b1d149a3479b8c3200ac2fb879b25e615442a3910907f11e6e01588ad1156490443683f90f3314f4aa041538f321e6c44f40a1806e054c05093328943011c25053d78bee4cc43bb93d6a72f49044049396a16b00fc85a53a58be64e92ab8d5712ae6072c0dc903aaae741340d89040aae33c1478381b31e2155be78281a71e0555b6818903b03563c1aab5c10d16e53a1e09c813b1d0d55a631886a4aacf0aac0bb556589464b32ab1c00924c94e4e1fd846e8c074e4c0c841758c0605d2883c051220d05d601a8174a3e301448f8553380ae48c2967c0552529494600c92ce901b18b4331417587ee20340ba51078c4a441a743c1690072009272bc5f707ed393692887aa9c930ce408b4e39aa66392471c81ab1b4d36066c08e571d0d36066d595651b75359e6c08d670d1a35ea71ece4d1b76368c0db8daa9b4338f46d08da3035236aa720ce412ad236ea9b7c7db26dd3936ab3956a9c7b38f40e081b51c6d38f672681ab1c793a1e74381c51c79395e0e695629c8355b472b81ab1c8155b60dc81c51c6d55ae74381b91c9955a66d181ad1b41559e0e681b51cad55960e181cd1b41558e6dd81c11c814d6e3c1935aaac304e409d85e70bd20092aafc62f0d5155760299230a86b1834a1a53f78c124fdaaadc37306c204dc09d809b013e00e410655598872106aaabc139027605ac02e8024aaab08ec05a5551a86a061c160850e9cdf015c0584dfb8be606e43254df58b2e0e3c3d541ef80ba07ba6efc8550781))) (q (q (ReplayFast.packedGroup 6 0xe345a181d317a2588c33d95e10fca20bc1138225075a062c5b792b12d7223b483b47e5873620948ef88d70f5a11c603d858f2ba62ef20f2c14d00e62ca45a18bd517a22f5c12a81d32daa0e3433d868f2bda2374472882d104e1f8c11396e311ad05360ad80730fca30d4238879f076e02d4af08bd5161a05345868b4305265a2c5b7818d063a5a420a6c06707360b3c0a681492d5905361cd8137059a0b3cb0b837927ea05240a685d50c12079403b849f10663112238cc350fca01cc6388b4317aa2f5cb6a8470a3df16e48f7447182b60e6c5a181d300e62c34033964105260b3416793f502920534b568ba30936127caf08bb1096e11c434a85b910695ab6042867f1df55906586806716de0c7405a95e11e1158061c69474aa17019c63447e580e6056c1cd81370fca01ecae996410f3e0edc61a8085174616a40aa82bb06f2580424e849f09ae542ab4ad60106f159065a18c352c822f5aa66c65f0f1d30d60398b288fcb1f945e9969516191f9661a825116861f94385815b16860e6c09b879f076e53e490b8965161a5b4434b92ff2d16045c5b7818d2d591f960398b2903a62f5c58680672bc22ec406687e529a930d60ad8b4307360f5c1b283b3186a01cc594825517a62dbc190914a986b1bc40ad80730e325bdc59494cd255e0e6c61a8eef0292024cb6f54cd83a62e8ca668bd4adef01cc63856f5ac6207f216fc3b1105a0b7ab79c3ab078d5bc60298112addf074c0fb4c8fa932323ab76c06702615bae32f8790add31fa41e354d5876202aca6a56e78b42125ab72c66f06f151c60749470adc702f436354cd871a533497a959cadc318d43b056df830a0b2a47ad1d311e958ceb1995aeadbb0edc1eb56dbac6207dab6cc1c322395b5e04096aeadab0ec45eb56d39ea23cfc0e18f56ada31c642f787450d361f2ab67c57b0ada1432b66c0c71e1131c6638825504b62fc2638cc0104ce31c2b65c4bd0156033ab63d20907895b068e880d2a9371644b6350fdad8243f4a4d8f66ad835b040dc81c521e151f62dc947cad9316441c096c781d2050ab62c869048951dea3b83d6a9a70eb4a6956c39ede448c0d590fead833d040d68f4ead7b104ca1d803b04155a6e1da827b07ad5a262f085e70d495a1631986a680e701ccb3cd10d02b5538631686608283020c0a0504d84b609d465d407380e641341da815ea7fb0e3c99951ff838e072c0d89126a07b0e3c46f5021a07a0b74810504d82be01cc1e6807307664ff40c591ff033e538431683b3161a2d0caf0825b2099586627787410e1658629fec07307665a6a8ffc3cf00e7057c03981d904f647fcb44815b026e59e4b4285d30c6618b458696bd27f95a1619b827b03b20e64434960300325b04b42817d04195b063d195d6ad7f3e740df8f4cad7b372c73f81cb1d9d5a16b4288d0a3ff01cc13d968923fe01cab5bc4371f1147fe0ad8137161a019cb5b8dcb23fd5aee0338f5f1ede06cc7ce56b985260c12b44c07304f65a22039c0732d272d0cb498b0cad6f3d7c7a681a71edd5a5e03d9696ad6b3dbc84b811f21995ace12d818d1e9d5ac60918f28ad27096cb3d5663acc63dbab44c39907ad59ce7838faf018e412ab34d6351b5a07246de56359b52399c0e68e70ab673c1c77780bd1ec94fa6131825b18c941367839635039a41326c0ce671c9606d46d44887ace63d7a039d3e900e505ee2d295b280e7057c140807302d6221c1498b0d02f60c2431b81a10032015414983991b0259a4330817d0c0a0b32b34cd8105260e64b34877f2c8a0b34104961bac3638126c0c29307323604b229669197a0de45e88bd3040219047ce917d03824442b34c2932d2536066c082091066586e6e480b91bd905ee0398887161a0a4c1cc8059251206842f0815b026e05ec65e8379040259a49694cbd9d2a3b3c0e68dca910f01cc0cf94e10c5a2c34af088339e2e41d40e6905c80e75a6c586883300e65a5465e407387325a6c149815f161a20cc140815b026e591418283072d121e7c3a98379110e0804b0d95d30e461814b5480732cb7596c7fe5689ad122f42b4ac0672d295a265e98bd70d1e5a22419c293060e0c143a1874f0e9a0a4cb21839902b604dcb229251022a20cc011959ea8e30e3c46f880728e15ab65e3831d021a42fab4dcb0d16de2d0cb56969aad5f55cc8e880ccad5b06345b756aba2fa5aa6b4c81b7036a3e72b53c3b1292d20ce90b80671b951f963f28832ad4b1a546b656a385720de2b50c1d1044d5a7e05b907aad3b0634b4dc31d22555a668958f5f038243e2b4bd1d32ae55a5619a8f7cad27590cacf417b873205ec07b82caad2302d481e40739d2641741bc805300e55a3e1da83d6ad1b05f4a3d568ba93e53b43e556898c820cd48be91810c4e1a9ab43c31d1ef95a163d09610ad0710c43265681877e057ab3fc4f722cd59f62db94aeacf7019c7b756798732573c04b82c1041535e62ab854f1af1574e2d295d2acef164c24287aaaceb53b4926819d00b214ca61ac06700d230d2b39cf4d035a3e72b38c0ab097e0342b37c0671ef959761499643109a1e84b2e566d874e0c6c1e2566181c65982b35c32f06363062405c80b0e0559a614a80d70595599e1c187a8accb1d6c3e84887826e221c1bc56639fe602e4827566180f604faa69c73529a5597e2dc87beacbb) (ReplayFast.packedGroup 6 0x339c646565798ca319c634867b065a45fa691d5ed02b6595c1458d1f1902457c33d910d1a45595e8868b0d2eea2ca4af6807302e6595cb84807b010a5ddc1ea96f91ac55dde1ca85a902aa0f5486090feae130f54b8f565782e60e540398ccb191b5c24881917f00f64304b2b81550b523232bbacb2906762c341ca807302e65dd4194970922064304b2b5775961a0cec5e8867b065245fabb9d4590f61582e03d960aaee31d3c08a576fa5fa3bc2bb6c397246b0ecc91a52a5872e4a923d3c67b0f4d596610f9122992b3234b2c8c94aed70e0c3d557698e8213bc29657678de21e1a375c6350dd55d9626380d28f4f1be43d357638d2a12ca98cc5df26310ac607182b0aec30c5c158575f81220552150d1df29b507e68ef87a7104a1f6415081f8aebb1d3c3c5575b8dd21caab81cc8d1ac6325433e8d8a991b5c0c33c8c8cae075c0c64955f187420422a93c3252be250b265dc01d002e549a417c5a1093e20bc24e4591870e32ec2c85759803a005c057468b8d1618f436448358e8e4c52417c3fb09c50b9618b82e48ac3089c41a882f0ac21f62babc5d50e495d562d085830926144aba9c37902e20a34b7ec38701ce5bf4a165711871e5c42ba8c03701fd5d3eb868854ae9b0a6c18342af851e0abab48c3b924514b761d596908f870ebc3e1873b021a4b72ba5d7471ede3fcc0639156842b1e3c10a8790ae8f5d1c06480cb1e015d268379157017e3e52ba3d011018a3e52ba2c27723ad5d0e7ca90a52e83047c871573f8bc617a4352573d8036003404d573b8036026aa3fc6fd0b1e03aca3f47c38b6e1f0ab29c25f2b8b0e04b2952238712536a47bc591244652ca46fc38f11de23dc46f95c4ad4b1d3c3c7523586760f5a259c473097a12ca65dc0ef246932beb528cbb0d1a32bab52c68f2d495ce6281810281db04340765737898a12b23fac7f507915cbe1f183e71a9648e2672c4eb0ed133862d3972e999f333c6708ce4ae6b1b9c3b057338b2a5722b98c3970f6d5cbe38887aeaccb0eecb32572d8c5617ba389c7130f5d02ce00480b2a73f00dc9cf48df871e237aac2c3a72b095caeb8c9716900b0e343ca8133100a56bab94c67b04de2312076c3af0e764b74a3540e581ca03b43ee5727832e091217cc2f9048958a6b1488e4ae4b076490a9723841a5c8601c93a98c12061a96bc29b0e124b5a115c22b27515c7e7f992fd21fd5b5e3c586050f1d08a613396d6844b08a41a98224ae3b181433085df0e49589626b9624ae375a4c2bc92b2ae33201c474920c99cf0ca419a8ce6ae2f165ca1657158e2e1e422c8c3870b2203bc0a154c98b2e03bca645713874e0f12b86c7ff2e195c469fe922329b55c3e2e98724ae1b4884ab94c19981a0c5c60c570b875e5262670d1d719c15c267fe92fd22055c1e06e829cae0b01049fd56fd900220f415648df8ffe477c46f82a910215a3e13f968e99970c741948ccaa46b48d415856d18e2e17ba9f4c211041a413601c940e98034fa48268c00acd70074007809a991f0fa41f1850a8e0b00e401b82ca8e03323c64945cd8e0a173438056559fea3dd405c9052ac830eaca4c55d18d425742039c07302b5088e94a805708d101ce1118072abff002408052e7859e00f41664d79875e2312419c149106535b697396551abd353600980090139352e00f8011013134e620480fd24ad34be2d0849f0af2144a678ccf11ada13446974cf1898a352a61acd791a7215446a641e5acd633c418e8c2680e701cc5ea41d18bc218bcaff8024829b06dc7af407382be5bf419b815b029a01cc149964103c905360a696fd05260ee41c8815b026e4cd403983372da2590413f8251186a0e345e8867b12ca25845de96230b1e1eac76b81d0ae0719fc6af56fdadfa057ab80c41f08d902360ef808d26f55bfe04e815483d707ac3d356fd97aa5b445b7814d04fe0f5461a8bd10cf62c3418e917eadf712948a656f9ab46357ab7bc3a7238e1cd4b71c5b929dd5b7e0338b0cadab04345e356d1961a019c7b78073161a099c59456ad89d25a4e1fd92569a9712fc6a5417f84ce309a07bc0f702fe0b42b48d64d0f8159ce0b6816b048d59c62df87d0ac830e6cae980fb10654b3e12592cf048d549e0589526ac7b0b2c38a81848f871cec3e1562385261c6438595a6a66b1e8c99a48c58d1a131446252f589d216841fd850a83a34bd40e85621876a0e441eb55e98f4257a2af6d5ed17e209bc63255ed84ce09d464955b384960914a84c63310d1535e1ce94c4919f16844674febab6659cc05c80c11fd50a46379889e826b04d41488846a0ef16a41cd9508829b05340af83d52d2531c6278858294a30dfc1e34a4f80d259c2476ca4f14a2009246bc71b0fcb16943f248338e2a5114165482391ba1eaa3dec3bb29ad1c56165860d059d11c6378879085bf0ec405586950b7212f42398834829b057c0ad814d044753fc38a87b303cb2ef42a88bd2829b05340ad839b00e607941db828507ad0746166837902e207440fc41e597aa01cc0ad839b029a2ca40f2838d168609540e98bd117ae19ec34788330446208c46e88d708e21eaa111d6d50f2a477441682df0f7a088c5b7872f2c4120ce34781d3071a1e541b283b3059a2dbc0b882df104658f23f2c0fb23c907965ea815b073605340f283b707ae094461a86f100e6)) (q (ReplayFast.packedGroup 6 0xeac1d483a719395dee2aa8b2caef30b349c382caaeef0e343d4577580360402bb9c5890b16248abb1c38b02895d662d98b148a930d6c184453f8a7e28c429c8a2e8a7f14fc2a48a7aa74f05ac9d3571fad8e0512b84cf650356446ab81c91b12461bdc48f56ff8ffe5632b7cc60b08255bce02c8ffa9def3fac05f80bb01863bdab74c0cb01923b9ab6fc01300120262b6ac6390bdd5b4e181852ca26307140d5913083c7078c33956d1a52e170ab5cc36506b60b32389c0850e2549ee023927aa55716cc1d592aaad57006c006809cad53036c0805669834e06f47aa563f82d258fab2dd0fd22e639c46d496578372392ab1ac3ab253147fe8ff9634a5e31c1497855d38736574a14ac4ed052947feb3481c703963a227a7d1ff1e9d58fe0b6820cac27228c5a44c19983233c61388cf0abef16242c28a86abdb0e0cb7955e59eca06d488d55e18c0a182416655dd8c0e1042aeac38306fe2cbaae7c3ab19cd568e7788f6101923dd2ac8c38b04ca5642ac7c98104d626328ffd1ff2b1e06cc0e48f50ab1f47fc7ab81af1eed55fe080963caa1716a424b54cb81062ab29dcc26b04be26c214ac29527710b2693a82c89adb0b046b64d458aaa150c2a98d44a7d34fd4164c50d0592142a64fd3e904e2096c64f53e997f6097c61053cb8732579293ec4871909482e0428081157148263ac87d0a2e70af4aea511d8f3e0a4c9e55069ad565aa483481ad038a5b4a834cf43037243ca82cc5550aa630e27b3c60b0e453d3e7b39119223a07347a74f67a0b23d9c0db8f60a0b306e40da9146a04f18249d0501b80a60154b5c4cf184d62be261acc3519e135b693a82c30a21356e1cd81371a43485cb0983788fd31fa41e44cf199e2096c12a8be899e331bc1338bf8999f15546674ce787065ba4b334ccf8a9a2f0264acc951997097c1388afa992b2cdc12d8b0098cf55d41c1920a986b09ac12f8b1698332c041338b1c9803253c49688a312f12fc62c485870b0a356a5e8d57f1ec9238e7b0812b21212176b1f83c88e2719fc1c694ca8b231c24b684505aa5e482452842fb87562174a4b42b18b461c4a134d3f525fa126a11fc56f29c9088e0b9826921fd07b695e862720b1060637d859082371bc415840dd82be01cc0f683b701ba046c0c0834529f2045cac78bd1161a09d4b6f8f2e83030f5408dc0dd1832332a06ec1ed076e056c1ca81370f3e037408d82fb0302088c0ec822b86f20b9c122422381ba0cec5e88bd302b644344718bf08303056c1ca81ed076e0bec06e833b023604dc3cf818103b25c9490a837927d20834ade80910292054417581870c1e13843e682230ae2144c61a418182b644341ca81ed076e0bec06e8bd1023604dc3cf95ed192a08ac120823f06f20bac0c087cc8457056c17d95ed221a07b406e8bd1192a0e5428292a105ea0606115800903025b0c5f8d5ed2df22fc217dc3d501b9046e06e8c0107aa57da06ec1ed02b60e541db811b17a20f5c06e827b02b6443417d8bd311c72d6459488e317a90bee606965717e108ae3eb85730ace02c494a800b24fa0552090c2fb0461046e0ad839503da0edc1eb80dd04f64ac43cf81370e924bfc11586a10d4608d41bc830b2e9a0a6408a925102362d641948b0c823707b43de85730e92046c0ad910d0242197469084e319e25c0c8b941218e921e3a06ec0b52bc20374633905c81bb056c1ca81ed25620edc1eb828517a2578405a87490f7a4bfc2b98ccf02420c2c18380dd022a00240ad910d19ce35b42708f0f207e41a40da950b0cf23112673c09724fa573a090c28525b618cc00480590d52175433781870426025c0a48d6d09c2406c0909026999f07b43de85730e92046c97f815b072a0edc1eb8285016a4ac466780972b9e339c18583071ff60374004927d905e0412673d2db002a20bc93e849e99975b7c7be4c1999963062633cce7181a0cb4633558fadaa2dbaa2cc60d0e4947861c191e0815f5d6405785eea38b1834395516380360034b7f51518b4a143264acc9509c235b48a84f5385ee0d0a657c2fd195d39ee77b812b1f8d35deb2d905c9ac71bf40778f268167002c0594d6180160024058429d830e00542eb829c9abf16fc3e740afa4a2007c0574d2382de008400b8115061d348632e860709c6125a68fc7d705391c4638887b0999f57842708d6d20a532be06e86ed0539324e2dc80ab2ec50c7e0c6831f2bba0b8a613c85d28d507b60f68bd695eb0e7cae741ed83da057a380c5a5073e0244ac741ed97a207b4380827b161a1f6613a967a8e0302dc65795e1016a41ea151c1ad1f1d07b603995ed184e0efc0f68c7906fe333a0f6cc27077e0a2c1d595ed00e60df41e3885323ba07b415191d702b60e8cbb990ff18a205cc38042a3abda324c15190ff2e3e516404094ff15e907b61be95ed07560f1c42a91df10a647741df828b0f2e01cc0f642a398ca05cc64941ed9a3e1c0473d95a318d205cc87f915f2e3e516486081ed22c6425c15187d89a3f0efc14595ed00e631946498d8b02e64714a5990ff1aee3236a2c92fd031243046974c27984e01cc5ac4c27abda01cc691815b191a309c1458d1f190234840b994df1ea643fa646cb29221a57b40398c8d2df205ccb84807b010a5ddc6af8d6111c6358ab7ccc6518d219ec9b5915e991b0e54039965702e6) (q (ReplayFast.packedGroup 6 0x4bc0968f28917b5a640da81a91e991f7e34180090c5210c43ef926502eb05d48ce844723111f7e31484310d06002445487df24ca22ee22791888fbf036c31486630d9a1b4c08e8f8d28223e8c7b78f17043a4de479e948724c61d3c7af82491b5d1a0e21880db0ed618a43bf811d0d0604bcbc9811c8dc304a479e46838862198c35888a907c6104420784f508fe10ec2218fa51f2a50a4a0e86cd1e023e847b78fa303e617ec3358683117222f446687df28a63d340b493a9030a0a7c1cc870304221b84af148a9886a110c7c34175882a10ec0ba47c788ee12722e6c1a9224504763c1811d1efa10c4221916f26f2173208ec7831efa1e0c2e6811d0f061f1c8b7845f26f1219e3a781128f8f1e0c181912b023a1e0c31487c710e6219c8bc94291ffa0314a0e914a90cf098428b93af20ba014c0958ffb21351f1e312881b0f8e4174454914b283a03048bc47db84124fd23e3c05310361f1c0d881ab2296440ca0e93f522f208240638ffc8f8f04ac996909b0f630b5c92d411d8f063df408e914b018a02fc7fe905d00de049c90790d6823b1e0c7be811d0b9b049c86b4179841257ea08ec783023a45e48b3877f23063df4acb886110da05e406d85cd085e119a2e6c62926f245bc33183030d9e44acab29180823b036c31486d30cc61e0c8b3877f23063df4acb886110da05e46c380db0ed611848b7811d04c244ac093830321ad04767be80490da6565c43388cd10c221b435585ff1d263a5431485170a3a435c181912b0c4a17348818711007a061c0c2829f058e0ae4100870306f21b841808769077a1f1c8c0811d26ca4172388cf7d0256426a2e6c1ab28024f340c842618c4a4b2a111c487005e22ec45f41798f06322a0bad18f086a467206dd7970142181c304865d0f0618a406d9105089e10d4bd08f4d0e9e06a4b4c8f8d00ba21a206dcd0701435e7c0bc86090cba1dfc06d81751a263084886957705621c443d88ce115d233346878c7d1a1603bc0b980870cfa422c0508fda82eb036cbcf86070cba1dfc0ba8c3b05621c446708c3117d6088c61641758efe1e0c32e86090c0e5e7c06d817506461e0cb3741758be21dac13095770b9a4f7461d8319140205d22e6d18322ce440c6c380350b9a1f6c1fc4a01aaee1cbc3a787490526351c6a896430b6e0cbc1d5920729e1098666d82b10e22338466a8c7719a6088e33e979082eb33ecabb8cc881b75e7c0bc86070cb2182432e85f10f061dfc314822301b609840ba8c0928f60c64664417584c218a43bf87830cba182432c860702f25e7c11180db1402304c189916722fe440c33c867b02e92806130979f0c521dfc3c1865d0c12196430381790446036c13983232296459c8bf91030cf2507c430886d1402237c8954a01abe64d84a76905d22de08d49b2918091bf06ac7be42618e921d3cbcf86290efe1e0c32e86090cb2181c0bc822301b61cbc1308cdd1812335c1398d8a84c319743a4874f0c521dfc3c186090cb2181c0bc979f0446036c3978b9b1722362c46f825104c209b41398bfb17d60e7cb9248df875616dc6c594bb04e6237c56740db999a036c3a485d50be2280468a8d0d244a1a3488a82a72381280668a8a051402459c8c1917f22061bd433c8675283e218444f86870d4a460206dcc21199a33ac18a918322fe440c6c386790cf60aac6878d0b18fa426cbce85a10a16127c06d80972ea1088e2f894ef044633ac610829f063a51ea111cc210e9e0a4c6889643059a31f4111867b2342444c28e830321d153be14f85f127ba51ec18d832f0e5e304c3a787491866362c61e547ba2ce45fc88186790cf600d4a9d53dd84a209b4139947b17d5362e1d585b729de57b26c3d67f2305341e3c18607191533a6b2694ba9917459c2278f7c84470d6c1ae9379255a0c120bcc6070cb2182432e87830efe5e34bcb81790446353c0358ce91916154c2a2854f1b16361cb5c8d7c99d30ca418e8ce927ba341ab5cc5232757166428542238f06197430486072f2e1dfc0bc97950445322e7b884351ee5088ebc693ab28ee5ae4645822319b54eae1e9978d00ce3df4194831d19b64eac67d417982f25e7e30386590cba1e0cbcf5105a20a3e1abd0d7a11e9a06a47be57a1ad323e1c95684351f195e7ebca8b94a7bb0a4c9ee579d8af215ac285579b8b765252bccc5710b915e46bc891bcad730e44b5c83d6ada316ccb68513d8b42142a882d1050382459a0bcd7970c0e182432e85f10f061dfc89e97950cf619e40338f871e9a3df47d2803509ee0fcc1948178a27b5e5c30487832f31444e8bf9113035244f2bcccfa1222607048bf57978c0e19743c19796abff0054aff5477872651dabcbcb032f2b5e54097844f22cd5e567c38f7d086a5e4e0948f8d26f23cf2bc8c4f7232551e62cc947897eb19f45fa578f8b364c7c2e4578d872e1ec2bc5c59f02a95e262cc91e481db0a3c076578784da2942bc2c4c10d1a473c36387e3112d5e0e1cb8108af030ef43e5577f8c56109abbec65708c914fe296853e828316540a0479b80921e6a388c3a10e2156e60f095b8a90b0ec4a42555980625562aa4c6052a9154961c395248a53016c294567386e60d84108548dace65232726c5891c99325e1d78c96ae3f0e04b8f568d8c0a5a32a91c74f0a59514638d8c8f2a464f54a288510993b) (ReplayFast.packedGroup 6 0x397c73b877b83623ed2148c4f7150a26744ea877b04b6452a0ebcdcb0c120f742b6879d0af61b4c54592bd0cc25384309862903ae35d42858d5d0cd622cc7108a8d1d423b7c73084f72b2e05946bd8d7d05222182710c5fd0bf63a7a546c66b0aea10542bd86290a5a184c3cf83dd0a364d146c28d89151a21c4398888c9abb15ec2b6850b0aea10542968ed31d3622e48df48b38af615b43048d750a16372c36992bd0cc218a40eb861329c222cc1ee866b1aba3a7c7288ea10bf605949a286e32939357630486d30cc2184c6ae8ee29b0706d499d4d5d8f3a1e7c27b959710c221b4a8a868d1aba19e46c14d758f421e74a1f96cf0e45075e0028e9d1da23b6c01585fd268a21bc920853503ae3b64a1f8e22951722cc3698d111b9618243d187a10ada05a432b85ef24a2007c00893a928a23ee45458d751c423fc403389969fe31e7433c8067135538863d1879f1fe12a2e3ce879f14c22aa454586791d3613e427b8e21287e3b4a7dcc067134935d63468d749d533a949988ee29aeb019c4cc4d119b9634446ba86d31166137a6bac6092aa600143d183750f420dac0b48067132617bc73f862d048e26bc7324d519cca06c473f4d118c12554c76e49af84362fea45cc4f70ede146c6ba40058862001493a89ae916715fc2b68179093d00160028431116650cc68848b58afe15b424b48b3800a344445c88b3284a50fc002843119f618a46a88495116a1e2c3334d519aa236d422a8ea6917322cc30484311172199c3328627116a57ec10489af28521b6a6a8c443087636e24d7c0051a2122d62bf856d116a4fd424f48b9800a22e4b828d10917315b42bd957a916b0dd42bf83630ada12743698210916722cc0028dbd08863aa2459c00508b211046da45cf8c8a49d2002c5cf000919268028fb927e919162bf856d0fb612722e7c459200d00168028dbd000a17cc6df4005a072173c8058db119f618c46e0857507ca05a42b687a30afe0ddc30786eb1b8a22846d28431286613d43099705053e40146de879f203222cc45c88b51aa21aac46688ad000a19140db87031b5a0b0c6e14005800a4e2c3248735135d40e60b4900b1b62183c4508da502ca33ec3188dc10aea0f942b687a30afe0ddc3758dc50c2610c402090191b7e22dc33588890dc6370ca1f94351c5636b280cccfb0c62370493a847f27ea079c8028dbd1b7e35449a9500b889a401e767900582d2182471650018da21a92733cde9252a3802431ce671cee1de42e5886311593ff63d1879f0d621acc3528e749fe31a947684fef80564f4a450c7a30f420f94b6a467787ca3aca001c677000622827f6c7a10f3e18dc3af4fe987ca11443d1857f06ee15d42b681691fd23984375860d1cb6397c36095970eee4f6a7f4c4510bee00ac3d0879d0c2e1dc4a9a9261115a383c92082c11fb614d427a91c51cbd3f9e3d0879f2dc13f8e21b93909f9b1e843ce8fcc9fc31ddc95a4fdf8eee3a7a7edc5f708a24cda757cead0eda3aba7e6c2c328b13ee63078e711f723794a1580cb1d6d3ee61ba836300f608427dac7a10f3e1d7c3b0851705ae39327d9c7d728993eb63998ee49c9b20641304e2d8f461e841f2972c8ecf00e410487669c5704b46cd4de38f3e5a226d7c0270be649ca6c3c48707ed35463598dbe9a8f1a3476e4d159d4a10e46e54d13824e38b2688cd0f1b62110c74b4d0f886a113c6da4d0d8ee21df47484d078f461e7c6834d0b9caa01447534d078c621aba67dc7a30f4205a41f1860f0bdd33ae2fd84f709020fca3b9c7a30f3e1dcc7278e810c364df49898e8d0d6255a23b9c3e50f4615fc3d083770aea15b40b48ceb0dd617bc309863119f63a747508773251d33ee2fb937d0c9a1dcc76d4ceb8c1a33ac30d8e5b1cbe1b0481c4ceba3ea4edc7694beb8bee17d474f4adba8661354a1d415382a61364273c09f1e01054e26c809f0da23fcc0a984d909b61ac4273844315b6027c0e580490f362fac12a8ceb1fc63f7c0f892751fa933ae30185f320312b6e26c86cd013e405a273c4d9013e1b3426d84e715b618c49cd8427002600242dd929d08b237946f1844f200210342078501190b182cbc44adb88b24012273c15309b2027c36684db0d62139a4ddc87f100e54ba273c0bf09ce401ca248fb889cf02fc27394491f79139e05f8fe1200a3ed40d980470be638ac301415389b2027c26d92632016136c26c86d10d9a027c358926319d6405c30c844502a63fb42f9864b115621b427395410a2e0124310850702563fc47e68fc305ea016493c44e7825e3f920a9c4db09b21b44366809f0d62498c6759017088a186402483dd096e1a1405f84e70be6192c455886d264e55040a981f127d63eb43cd92751f65139e9f58fb882a716d432588ab1376321456d815308e61654259813311061ffc43c88210282122c273932899d7405c0e281cb039a3f947eb8fe92a6249d430c8fef27ae3f9a66ec33d2d1d336e26486791c99335e2fb843725e50ae615c927099a7186c3264ccd8efe4bba664c2c125f9180e30d860285f30db417c4c8b8d1e4a6263ec38d0cf6393263bc3932e1930861dc92088143199c05086290cc5304e1ce859d29892ba61db87cc940300ac2fe83f891770b0c82648a98732476cb2286a88fbf22a445d8f8c8a4f149ca434683823a1a0c3ef803f117f))))) (q (q (q (ReplayFast.packedGroup 6 0x72c6d243f587ea00bc01981d7116a00143d1879f0dbe0fdc76784650dfe1d9c6e981b91b251bfe6f981b91b2d119620a84a508d2349a1fac6b103ae1b7c767879f0f4600bc1fb8ea52622490445683f487ef08d431986ae87eb3a942fb8619000a1bfa1f9cdfd1bee06cc6f9402f9dba075c45a8ea5082a00bc25183f3000a1cc476286b908d234c21f9c1d7116a3a9436a802f89461e8c3d081690c1200bc2f78a4709023b5a017c609094600143d0879d0c5a0fcc3988e5b259a21bc232924127e6379c017848307ea349c1fb865709ea17fc3918ed288cb0dd41b5824708c91cc624086b51aad119672d8e730d7a086c65843f38c5a182400287a306ea1e841b581690d6219541f984810906396c6f393f31ce6091c10d8ca487e7355c6938a470caa17ba025c04b094a4c9a019cea503ae22d41ee80050f461e843ce879f02d20fcc01984650bfa1de430488b9090230b46258997132a31341fb85ef10c2184c32b86270c5219546248c470d6a19d476d8731113d1de623283f30066038c0eb88b5000a15b43ce857b0ef21834289878d0c321e6475e84fd18ba310433c93288f334f4c91989868f1b3adc764848109fa31023bcc4650bfa0fcc01981d7116a0f7400287a30f421e743cf81690ef21e3475b84811896265c4ca8c4d07ee311c33a85ef10c21ad430986ab1d8e227c468862f1cb23b2c39c932c8f1b1de423281d7116a22e424086bf188d1de623283f30066075c00286b11d9e1de49f986de8ef317f430c864b115a49049e9879b1bc111960eb8ec307e6038c0eb8415000a1e8c3d081692d9e1194306878d09f230c44ce879888cb0fcc07196cf03ae22d420a800515163b4c27e8c310ef21192545c0e306c615b403d848302aa31040748ad087e715b42bd8e27287e142c1f949878c321afc98943f387e622e60eb8ec28f3700bc6c343f39c4e50fc3cd848109060fcc3bcc609000a1e8c3d081691da6379c9f98e732a8e17bc31686271cb64fb476843f389061204a1f800507e622e461883f1130e37646f48de51b261de402492b919ad261e7458dbf024a4c9471848b983ae105423443f3a87e075c20a80050f3a0b04769846907e51e6e0eb88b51882075c45a8997000a30b420a87a30f4215d42bd816908ca18242f786570c523124296853b18851e66bbe85ee8523197caf341d7852222e430c81d7287e1e343b587990f3649846cd479983ae50fc70b812b1b61075e45c86190522075c20a800517d62a2c7ef864d115621b44c387991b61261e2bd856d0a16261a545c8b905221e6c54584f71b852a2e2bd856d0a160a440eb8415130f00142358c308523075c76784150f4215d43cf857b05221dac3bb87710f1a370c76f81b92546397a3c6c60d1ae90a4630c8005052236c40dc81cb1ca239a45458e9d1d364e94455886d268a141c75083031c5d0a463c6861903ae105423587a10f3a261c1488c098c1a50fc16196cf0e550a461488dcb039639fa548cdbf039639ca148c57b0ada142c30c81d7082a11ac002879f05223b4c6df84f703724f5cacb8d411cb62184545886d1da21a34a8a42918af615b428581d7082a11ac30c8c0915220a446e14a91800a15fc2b6879d09ee34fc688867b0cf2321c5488d289a234f5c6e54c099516372c0028c091db24e9445688ab248221b46d793651bd250c47004c098c324f5c35886b3151a3b724c3d1ff1b5a06e44c38e4f18123a3c9eb86b10d662a347464c09800a15fc2b6860d287e4fccb678e15093e30246ec478d83ae105423580050afe15b418881cd036e1df48ff8db11b4a36fc3c6860d287e4fccb678d9b093e364c604c4f9090e34a23c6cdb106221054235856d0af6142c6e184f7025234f46cf83030f192a2e3688a8c933f1e843cf863705ea1d82465c86f2482267a37fca8b0c950fce61d8c310dfa3022001c5f70dc61db432388ad2482232c7ed83f907e61bfc0018dbe98c73964397836b06e23a2418381b505b6306a548c209093d2a363d1879f046a5a12545cdcb037239924cfcee31d4a3f8c713498f807a508a4c3ce8b039a36fa45cc1d71d9d22ce4348e648ef71db477142918372397a0ebcd1103ae0a446e5877b0c1235d44598575082a15ec397852d0a364d144379241130e22e4acb812b1d02509470b48b99b960a442ba84151a2215ec397852d03ae1dec3048d751166146c4c3934510de49040028e9f1d1e22e4a1284f91c49261e3ba81c718c522e65008d5c916715ec2b6850b0aea1054397852d1cd222e473b477b8aea10542bd872f0a5a18243d187a10ada05a432f86570bde494400f8011275251443bd8e690a3629ec27c84f71c2650fc73b477b8aea10542bd872f0a5a146c5488275133d0a460eb8d111b9618243d187a106c60dac2b681690522197c32b85ef24a2007c00893a928a21dec7348ea10f060f5c4c38e808ef70d8c1b5877b0efe1e0c1eb898f06062a2c45989870362393a545ce771b02551a4c7c12f1a25261e0e388b3934a09dc4c7477b8ef621a419c812f1d211dee73c837506d639840d889a51bc6098c12389868523075c6e58005052210543d085750f3e15ec7348ea10c524a8c3bd8e50852315ec2b686091aea142c0eb8dcb082a00143d183750f4215d41b5879f02d23b9431487610ebe4a8c2f786612a5a1b3417b82470522) (ReplayFast.packedGroup 6 0x1a5473a422380024fd41ba8363042201ec25b8cfb2e0a00143ce879f08da1b6493a86330d3a56f411183f5159e30bc5fd8c3b187a165c1c7814511ea5212019c4b7000233ec1fb80330c920fcc241846d0901120e2ba857b0c4e18a4316852d0906032c7358e790946146c6b444838aea15ec2968e751d563b6c72e81b10a3631821f9c6c30d6a39c43138e74806712dc0008cfb0b9e1914a1d846500661ad4241846d0c620fca241c6270c8d00ce00084b70c8a50ec23287db0b9e0fdc67d860f07c605a424190050c4e00ca241c7a30afe0ddc2ba856d08da22843758c631d950fde25b85750ada18ec35f84810b920fda240c0010c1e00142bf856d0af649d4a1985cf186e12748ff88bb131e4dda1fbc6bf0c7612dc00097050c1e05a423688a107ee1f6c1fa8c650986314a1fbc0010ada15fc25b863b0d7e1274a1d8465197a0fda232c0010c1e01042b6857b2aa10fde62384851bdd0fd61ba837706d647fc0e5965a87e71afc35a8ec6806737bc01784851aad00be76e84a31d65000e04b815a80030fd40019005000212dc2379262800700bc1fa900500060004002803304461afc2f983f31cd23944023860323f2085c6838e9c87e70004017800500060fd4802803304461afc7f79241115a37ec72581cb1fd21dca111c0cb1ce100ce1fa90051d9e00bc0018001096e22d400287a30f3e1afc2f980331ca206e46fd86031156085c3558223090a376c9f987670ba637e4a0186af1d39088e1fa9005000212dc45a800508de30b2019c005000600bc00086bf1fde49044568dfb1cc900be0018001096e22d40178e9b0906379c0658e730ece03046ff402f87ea401400084b708de0fd48028003000212dc45a8005185a3b140dc92631cb5000e0178003200a3aca001c3f51b7e000c1f28001096e22d400287a30f4205a46de8dc11b621afc31884810bde18346e1877700664f0c456924119d500ce6de861b0c2e36946e2805d25b64ce48ff86df188d000e00080050cd61ad46de8db10be6185424080031b5200cc6c9936d262221844329241116e22b434093c3017a365c1118da5046607ba111cdb107b605940db889f1b5a1bcc3c68dc2806700046d8800527e618340198dc2800700046d8848107b636f430a85f30d6a1a141f284b7116a00141ba836b0f3a0dc42bd825108ca088c36c8ca91b26311c6b283f3048e00e48ff805727024ce4a46878d01c237146e182c100061bf466f43f3988e0944342837506d6092c0f78ca9043a0fca019c3f719d500061fa90071d4a372c1fa80011d863b5c2f984a100663b72301c1b90c0500ce3d1879f0c621abc35285cb042e1ac401986ff0396595a37fc0050c063fa47254603808e180a250c0011d8612842e58647825e3a322e5c7a30f3e18c480044a187ca3b5c00287a30f4205a432386130bde183437f86c10b96490425045cb8c7647fc00288ad0b961ddc3be8e8e8dff18ec8ff802b1ffa218a323c63b23fe3b5c2f9800509424904456864b263a1b047fe863522b51286acb87788003000425086ff1dae372c32392410e621de60978e811d1e217ca1f8e148e633b5c00086ff0942372c32380050ef1191e30a86b30be600140b488ad0c96191c6fd81cd1c9e228430687771d1d128637f86151dae1acc2f980050e6222b445592410d5639fc3c68033094236c46e1879b2722364c3bd8d9a89431e349208ed70be6001425094031ca2397c3cd93911ba6383c3bdc2091991128676b92410f1a00143bc85f31cbe1dec10b84a08f1b1e843ce8c088ef73a7c700879b00ae4b8c6f44779a4821bc475447319dae17cc00286470ed63f3476b80050e621ddc6e18edf1bf6267c72f47318ed63f343bd46ff8c2a3b5c35985f3005e001474b8e6b1b6a1bfc3989241115a37ec3238e530ed6267c7e68eae8e6300143cd8ddd041222ec97e8ead05824e4470d46ff8056185435985f3000a0d8c1b88e83039a4c4c45692410f36395c6ee847f0412027c41992fc87ef49043bb88ad274900061fa86151dae1acc2f98005000236c40e5864b11561aac1fb8e51006604bc74043f784361282019c5750af618e49b0805d27020bd4aa6400187ea185476b86b30be6001411183f70dfe364c45d8dc300024904456937d0c8e00cc3b5876d133e3712000c3db0c2a001427b8535000600046e291f9247e369237fc0050be6088c12886150d66072c9be88ad24821bfc45d80bf27ae380402b8e668dff00141ba8363042254c46f493911b9e0b0486043f787ee0014128863b23fe4df445692410c2a3b5c35986850ada15ec50093291b3650fc28582510dae31621fbc00504a218ec8ff937d115a49041fb885f09ee366ca1f8dc288cb085c10d81ef1b490fde0978e9487eb00bc759404b8a6a48cc7f0403383661192017c8b900661e8c3cf802f0096189c35286cf1cfe030c70393eb03af35446e5404b9d4a0fd42408ec500963a941fa8481152200ca025c02f1d4a0fd424084830066075c45a80050f461e7c1fb8ec51bce396c10493f30ece06dc97e860d1bfe3a2c16088cb00950fd60178ea503ae22d420a800507ea1bfc76287791ce21b0c39847799d8a1e7c3bc823b016d1de65468e590bfa00143cf8dfd244a4ebc9f9886f1bca49043cd46ff87ea075c45a8415000a1bfc398c4691a551bfe35f8ed688cb)) (q (ReplayFast.packedGroup 6 0x52cc484417587ca0fa4a91407d80fa49642f583e50c7a05d421a8eb08c7b17ac1f28d0e82eb0f941f383e307d205d42ffc5c70b8a160a2f5c3e507c61a0425b81748b9f1144b5b45af831a3d7a28cc277079113f650093fc89430e4466e42258b2e52946fa407d80fa10641128a7d11ee20ca20cc5eb0d86004409e801f0c96217c04d822510ca292c20c808309b6404220cd71115010f661f283e309b6119a112c767044a01f4419829f027a008c00c801107c6007c2d088ed27fa201c47488110de203fc288422587c60fa43bd40e58a32212a03ec8650b2e232c46885af0bd6219432583d907ce0f8c4498895112e227441688810ffe477c27e87f30fc640f4ab988111bea038c03d84a10de217fc430886b1a5e126c24f88f909ae15b42b78a8114ca56ac33a807d0b6218f407286f50dca27a44ce8275083202ac348822501a206e43644419938e0e3c099879513aa1f4c2e7884d109e284c1d389f881cb17fc9b7889f01ca1a240548419096918f654095ab14ca23e41ec86f30dfe227c50986890c7a09dc36448d18bd6234444a87ff23be55cc2438df491a321942cb88cb8b8616c43b9855514e11dce2d688f48b5f21942cb87731196170c2d685ae8ee717ac1f1889509fa1dcc52545af87ca0fa42e185af0b6629346ce8a608eeb157c2e145eb8bd62194340838f0b2e008c00c801107c6007c3ba88d1130e1dcc44a899514d623b423993331403020ca32498791a2261c3ba85eb10ca1a041c7859714fa292c47a85c313d7570444a48d1930e1dd42f588650d02192c2cb83e911a2204447391d310fa40f4071969314fa265647a85c291a3234432584d7130e17ac43286810b2e1bc44ca8a7d14ca2a048e788950ffe40f42cb813d07c604b4a16816122ce0cf44f449958b42323a4c3c7750bd62194340859711ee20cc47a85c32dfe22523bac8650b2e159c2d687750b8622543ff958d07ce0f8c2d688650b2e159c3ba85c3112a1ffcab9807b093e1dcc0418a4a8eeb219434083e307d220cc47b8a7d0eea323a468c86511a123d61f283e90b5e16c42d98a691b3a29da2f5c8650bd62342465c55514b51bfe2cb86ff0b86152c391c5b114c91bfe1c78895112e477c3f19475138e2a0453285cf13aa26743488263242117ae432868111960e3c2cb83e707c63a8c75285eb240a16b42e188950ffe477c37f957300f6127c4c394752666292a2f5c8650d02232c32585970f4a17642f583e311ea261c2d084d70e462a1454e8a71232a13ec8e7923d2079261e09e801107c6007c04d8a5b0106400a47ac8650d021554465468191a2171c34048d187c6463a465ca990b2e1e942ec85eb07c620cc03988f711221c9453e88e70a22474c071903c90bf135442f486590ca192a45cc4c3148d22d62d88a7091430eac1e24865896e218e1f183e508cd217e2cd951a906701cc4f5479b8aaa150c549479994f61504542477d8aaa1df23c6c78d148e1324536478d8972130452a477d94b612e453847738ffe477cae1903c8dd7130c4aa464b8ee628cc2cb83e507d2192c37585c30b5a16bc2d98a31148614b43a3855514751bae1c783e3112a1ffc8ef903d1022038c37885110dd5192e3b98a33096e28ac25c8a270c961534517477b8eea142a27ec7ff23be40f427e88108ecf0f8c1f485990ece1dd63bc850c8ee70f8c1f48773144e166c3ba8a2f0a16495c3bcc6f101c658da3bac59b2a361b0c3404773871e04f400883e3003e11fc04193330136201c47488110de21d9c51786c320051d9e1f183e927551cc63cf85bd24091bfe1f183e90ffe477c81e881101c61bc428946eba93628ba361c4f709f258da340c3e31d463a942e292048c970f9c1f196e68c93135caf346478f0a1c92176c2ed2729191607580e715a5188660580e9159517f62fc864a8be70e3433d85890f55173e13d8c76894317f43cd44818a1a52842874465806a0fe21fac59d2e6100ce31a88a6800b0104000955728850006232803300023a140978db880031204019846500025c1414f8cfb0c1e4fd4002856d0af60b0c4c78ebd0a1e3874a1d84fb0c8a2bd473684a11d6e17d41fa8ebb0d761b64736831106c61e742e7833d067231646be8af31a3a33fc12c838f2e265d3c65a43f58c6218cc3178ea71a160fd475f45cf9af6316c35d81b31d7618cc72a44a180661194000970505863af4307898f1c3a13ec2b6857b0a1e50cc2408cfb0f3e189c32a86571ace3aea240c03308ca000467d970509423a141618ebd0eee1dbc24044a18eea1df4240cebf0c523ada232c48108ca50fc0978e2a8907147471a448180025c1423282c3287e38540958dac88cb00049fa83f70c1e263c2b6857b0a1e2b6ca1d8af5092a0dd41b1942f04210fde74a812f1b950fd6371862125aa1c0a019c03300020fd43ed8dbf018e379a1fac3f5019639fa1facdbf006700cc6e543f3915621b431042238a5e1d8a019c4b7000233ec30783e3000a1e8c2bf83770aea15b40b480330d62088c2e787db0c8a1954a1d846d08ca228437580c71bca374c6f5927b1bb1088e25b800119f6088c80286310db1088e0008cfb000a15d43cf857b0446189c314862d0caa194c29683f31a6634b469a8733019639e21f9c37506d6091c1f983f5094639ac0d88e5287eb39d40d88e5c87e71e7c5fd8c3d0196) (q (ReplayFast.packedGroup 6 0x15d42b68174920b18f447fc00100fa0f947038dcb1c8e3acc76e8e65035647c2432c5b318fa28da430c4ab1db91b0e008801f013a00043ce83e30fbe130c8858e990d8637823efca73148e19fc4e244978f3a15b424b87df1d711eee1ba8a76887b10f422b8f7e8f3702ac499477da21659a4b84417582ea219237fc3d520d11bae0de81a7037e3d5a03ec07d0bcf0f644b24499a1e643ec0d88f42886f44640d691468563265c4d5867f130501f6342807d0bce1bac21b89152c6a1a1403e85e70dd60ac421b89151416243c2d992990b860d2c4f5443780fa10dc88689f8886f0ac434285e70dd610da158c4990f3609fc1da82b10dd63b0c2e0954b0bce16cc03e86850032007c47f80b1221a0e544fc968f0b8629f495b8a6485230a443be46eb80fa22e22f5c4cb099e289a2f3c79b034225fa158c79b034225fc158807d0bd612dc342843685630ac403e879b0bd61b4425b81a10d0a179c325c39112110ac63cd81a112fe0ac44b984b700fa17ac2d985c3112a477c325910d12f2224449c464b8d0a01f425b88fe8bd727e4886891485630ac43cd86cd0dfe25e403e89f90f361b3425b81a10d0a17aca9e8a428bd716cc94c85c30696224c44a91dd23be1eec3d4872f2ecd179e49e897f0a6b0ebc94c42b1a21a0ac429a854d123514d615885350a9a27a229ac07d0f36443448a84b703425494403889d14d6170a24cc79b0342179c2f086ae80fb0f9c1f1807d2a1601f43cd8a1309ae1bfc4a44437a5320eac4a1407d930e1bac3cd81a10d0a0f9c1f189250b6601f421b858b2532170c1a588950ffe05140a1807b09321684430443780fa1e6c0d089250b661bac34283e707c6248c2c492990b860d2c1d583b1075e225448789051216477c13f87a92dce246cb81833b0bd501f63cd81a10dd61a142f385e107ca0f8c36684d70d5e192c03e891106bf01a47c384371f1901f649285b30b82162c03e92990b8628fc1a583af112a54444fe87ff139a14d4aa5884d06be050a21bc4371f391f7e3ef8aa1139a19f452e4a859542273455294df135529f61ca81370bc200641b6822b2d8929eeaeb83d694ef00041064a71aa0a540a536c34b29b529ae1ec8a6912c922d62e1854b11692496554807d12491e6e2f385e10f361a92534c5b312fd299644a91df18012986000837506c609ec106476784f61d9a4a7c3e31a96126a47fc9150b664a642e1834b112a23fcae0894e8f370f644b2868907ca0fa43cd85bf0a5a0f644b2868907ca008c00c83e90f3614bc3ad811294b709dc0684a558706536a3c6c3911395125e1f383e3096e125c3c64a4d81ce0a3cb7e907f034e41f2344c5c102be17040ad802300320edca7c811503420e54526893d0d1224a40338f3c949b179c2f0874925fe0cec91a830b046a1aa2525c2932c7928c61f283e31462462c21b8a33888a3e02518c3e507c646142e7919694270f9c1f186cd2a1527ce1df93c4930f57c4b97491f8972170a48bc91f00fa2a92325c91700fa29ca1afc0e713e5068637585e10bb20064008801f01624f144aa8929130e0d7c0d0893304b602ac81d818d127a192c0c3956c930f24a42f085d900320044140827f030a068449980ab00ce3c3c1ea86d320d10d7e1db869f2212261c124933906be5b724fcc5890b0e29724eac1370b524812289c5a10a25272e19e83d69173132c45c464b866e192a48ac58b0b0e24524e3c65f2a79270619283c48bff0f9c1f185fe933b0f547a049958976531a4c3c69f04951eb67e28fc31f820a9c0f887ac92bf0f8c1f49150923b0e8c0aa4909866e4f9a47ac39111e9169e2d394d691f31bdc40fc383103d23d61498337059d23b61c1966c91a30a4c19b88b387660c12435c65f0dbd218603e80e9150d05d60ba920506c21edc1f18ea3026e0fa428584f7150e01f448d453587ca3acc1f18d1482eb0f8c75280011c8e00d41f28eb30bc200641f4863d07b2142c29a84f710c229f443685550a862a1453d826102ea22ca432c3e707d23b8477185828bff16a404b849e8833132c2e143d990ca0f6420c859d0bfe0d8492145ff90d610643ce85fe919717842ec866290d718f443189488fa71f4c25584a3207d1f4e89984a520851cc6aca815889f316f42e4441980221f4c398801f0c7a21ac46588d10b7a17242cd809b0b32008c1f1841914e6248c52e8a87098a020c7ff84f902023f1a20cc8ed11ea106448a48f5898a4b7a476c011003e026c48b8a470cf2020c266900c91a31cc43cf80190bfe48c42f085d90cc6004400f84d50136586a465c7d30e6218f4550841912391cc609b859f0e61227e13d92368fa718f44a4863d10c6227c2ff8ed511961f4c4b648cb89aa252244fc5e70bc21a9444f84d5146e28ac6a38a42913f232c5238a6d113e29ca465c5e70bc21a941f28019003e3acc76e84ab0162381a44fc6791dad21ae1f183e508d6219631e894890bf16ec296484fa43a55d2419c72b0f211c4e23987128fbf1f7c52a867f13951f7e33c867b13811f4e4a7867912f11dee2dd852e8ecf0ed496146ff87c61bfc21a844123211bfe1f283e3231211348cf46f58b3a1bce2dd85c88d8707d436146e58032007c05846c3890e2702344c10d12bd1a062df85828c970e44b6e463d87c60f943ef45ff87ce0fa42ff45eb87660f5cbb683911246) (ReplayFast.packedGroup 6 0x264461d930d0bde3b8c2f886071d4a0fcc43782611cca4cac29b80db133d0fce01a92411012119437e817683271a2475985750af611040c98ee50a5a146c3918c3283270004723870503263b743448eb308820fdc3cf83f3133e3994283876305ae0bdc2418e4c8a0f1a2475981931dba110430c85170bfa09821f9c4410c32000472385f90ed61e043268ee3115a22ac404886d2ab2141c9b28e271c6a381c06b82f700a6046428b95411b95064e3448eb3088218641fb80011c8e1e842ba879f0af6064c732863307e64a8c17a87810ed2372c7718517038a550498b88c687e71a2475984410aea15ec772852d0a361b0c61941938882000472385f9035a01440c98ee507e654d20c9c0510002391c0d684410c3217e43178fb50ed6334c0c988ab05ae21b434145fd8002391c43888af0bfa1acc76b47238002391c382c1c51b951a2636187231dca15d41b583710af61c1475286891c6a14c428f92ad1cca0c3c1708cf9089e372a344c7050e463b9434494211d9d1a260008e471d4a185c3b8844d24c24ad471388ad01ae4e5c01b86888e0b1e643158ecf0f361c8c3cc86390c561c1402d8e650f62372a382cee51d9e1dc4732857506d60dc42bd8e350a620c3c28f82e11a06048c38287868f331c8c77280011c8e15d42bd87991d9e17e43e2953511561aac3ef8e350a624c0c9568e648fbf1c8c3cc87c507ee016c6e587b1251639923d8c0011c8e3b9476785f92a6a22ac3558617008e04ac9c587b11c4d1f163cc8ecf0f3711646e547998f461e84303925124c91dce0938dca8e47372c9bc81271c691c169c38e268d0718bc3d0879f243e1da428b841d08821a0c76746e58ba61d7a361c0011c8e1b0c74a81c11b951b0e00880011c8e1e8c3d085750ada15ec3618e7f1b9607140d58ecf1cca4d3c0b5932b0c5a381c71a85ef261a181c7718ea50dca1b4c28585ff09ee113c77285310a3e34da372c0c11d851b0e0008e47037a372a344cea51dae000472383750afe0d8c2b68def0426127c0fa927c8797130c1e5467782aa1434287803b0c16124c207464980220ee40ec8293109a58e409d96730e0a009480d97268c8b0edcb38463d8f8a1d7a310c04127ea501c9fd45ff8cce18a42f5c0db0cc5179e2f3832d064a30aa2f3cc070666303a2f0c6450c4117660088e871cf9152e00693048a7f0cc429cc2710791125e1d5843984d62942008c0110bcd0eee13b86ca80231704008815e80fb0df44e040238b7a1f2200fc381114100661dd87ce80230044011807d0032007c05892a7087225b4499934712a910e63cd895485230ecc14843e7866e49fa1f2c4d307b30ec464541a1a09e59648b0401180321784011839307ca0a0491a83e724be00440d08f4f1251068601183e507b2056c4b281a114d244342ff89f90cbe17ac29c85c28023006400885e100460e4c1f28281246a0f9c92f85d9067a061c21c96c30c7a271c12d89d08873271c31e899287cf008c1c9923500fa17841da81d92c050f961ec896507ca0f9c1f2843907b225940d080230bfe29a424b853991264774011807d0032007c05892a712fe2554a428932892f22e42e1443980460f644b289f90bfe5dca20cc5b308310f9e2aa891687cb0f64b3c402387b2008c0ad43e381ce1eb2148c337282d008e01181758b565392011c0231802239c43e829107b2259421c95f702ea12dc3b985c2804716a41f383e3093e01ec0ba802313aa16b41ec8965087257dc25b85c3112e1fcc496951912510a461ec8965052210e4afb8175096e18f42a5889523be0f9426b8c0087cb26f451f8a3b2c0228ba148c4970046275421c829107b2259429c85bf07c914e61ec8965087257dc011849713aa16b40ba84b70b86225c3f983e707c616a424f807b0a7224b41ec896502ea12dc21c95f70522152c44a91df0bc2176429f86611509152e2e188b50e4514fe2f9838d150251d454e429187b205d421c89650d12125c01189d507ce0f8c2d4849f00f612dc2d695f70b86225c3f982912a3224b229cc175096e0f644b282512a2e0a4224bc3d909c205d221cc439221a04dc01185a5240a0f644b2817513f216b425b8a650b8510e62d283e707c6127c0a4895e886f221c0d581c522750fa687a83e9037606fc0d3912687d310dc0d496d887cb1e642a5853915250a464c189a52eb231f44d5417582ea0f9c1f1950b129d05d61ec896510c617ac43183e507c605d48cc918d1f2210e414842b18376442a148ca27137a004400f809d20e505d6431807d02ea1b54518829082eb01f40ba86db10c6232a0bac8630bc21764331886307b225942f085d907ca0fa433281752f1a5394952877f0ace14fa0bac0110bb20614885801902ea0ac2148c9bd144e19f451b417584fe4a247ca81ab2269008e1ec89650c7a008c0ba84970c920a443618eb88c931e742f589bd147e289c33f8eb8892f008c2b6951a82eb15b4a8d8496804718f43ce879f07b2259425b81750c92008ca9e4649937a28fc4328a4282eb1b940ba424b87621a54055947c82eb0f9403e863d02ea28ac70388611d6505d603e80230f3a192433b8e071dba3b5c25587de804718f41ba836b00fa008c00c8011003e1b940ba86d304964e9c47f417580fa1b9400083e5120a05d4aa48e071b96391c7598edd1d2a12ac0e0899882eb)))) (q (q (ReplayFast.packedGroup 6 0x3c6c0d38f1c91f7003c00b801d026e026473e48b393da2a6c37c8a9e90cf0e84b1f42a586760a921f9d48523aa4aea186c26b04ee2722153c16b02da005c00e973f0162093c1dc893a854b05ac00b802102de0ecc4cc889a850f0c342ed800f02da00842f6816f050e055c07f88670e560fcc1ea83d3079e0a941bc82a712690fce4338021001e0a1c0ab80ff02d605a445989e7120e0fcc4c480671e423c6c0d48f1c87e70f341e883f3131122ce4338021001e0a1c0ab80ff061a22cc18883cd07a20cec47d80e707e626a44cd89e913150fce0b5816d02de05a471c837904c20fcc70548fb801e176c2f6872b004203fc48c89211202241c37e89ea9167176c2f6830d0e56008400780ff11f624644808907116523ee07388b31352266c07386fd1ac604bc84c48b382d605a419484992122069c84648678042003c143815701fe0c340b5801702de219c08a893511f625d44ad859712ae267c49d833b1165267e0b58317021a2934493495787aa0f4c44d899f1275244e26d95ea913705ac0b788b290cf16642dd84e910ce17244fe850c850f244c4ab889b0b764a1449f815910ce172427481370b7617a42f1816b02da005c0b4801d13fa282c2868149029602c493284d508fa084c2c1879f06d65cfc12793b9050e36a46eb80b91bed282e2f1801709b64992433c5bb002e0084a4a8867120927f62f1801724ed275eb4981492565226e49a889b127d251639d82e4913705640108017022a178c19289d70e92251413b83c910a6210c4ad893b021a226c929851b21b925164ad85bd0b3e25a42e484db0a8a25124ebc9f912f601f442991dd13fa0c940108017022a05ac0b4892700ce3cf47be8887067e1e0c6918fa70772147c4eb49fda90a25424fcc3ab12f527a614794c89227244c007802109ea04142ed85ed061a1cac49a89e9143e1bf44c689eb80ce3c9a4f4c9750dfa27a44bd83ab137927a60b5908f002e00843a481131276421408682e112b61d1c85649bd937a52ca489c0eb1269241e07480eb120d0c36886830d11f5240e481808512250c36010800f01fe24d41868329124d0c3618680e72135275626a85c8861b0c344ea8083129527564e880e71dd2019c493430d93a257c44e3892b12d2039c040826f061a3f0a4e8c00f003a0264af8966a939b09dc1e049c78b3a561c26c94ac8c9f42e4327499f9362267c49a49c59d2a485a4cfc8fb01ce008400789b101fe267c84d49c182d605a48348900937b23a43f3807c906b16fc41a499f862e26c449a42a5801e008409b89b101fe26f449a8021002e267c0898e9302d605a44e082a51c520b6471b49c19c1a0b6470449bd9276267e1b4816b002e00840b7899e9363003c010816f02d20b34165871b020126be09b879d0746485a4d5c9b301ce240a4d2c4d90935267e1828999aee20c1a4cbc35b0609264e133827104b626e44d883b5197526461dc824e930f2604040890085cb0a3c17247578eae248a4c1c3b903b204dc1cf8379053248540458091004925fe25d948e92f33fac77b96e91e1e03147db497389a6130c5d9496d8026002404d4965852652fa4afc59907f6492c2bc850c92ab16d425f84170969253e0f0941a9293543c0684943a6aa0d1249ec7570ea217ba49cc38329560f1a499c381010258ecbb1492d8b7a2ba2494c50f2a86142a492d60501a5248e2df87c892370e743db4917ad8e526a48ac6290dda17ba16ec2dd05b24482488d0cb05b642f2487c5dd06720a4c2ef85d30f891d263a495889217015c21440cd819a47440a249098cbe1e1a482c5bb271d1d963b2911d0ebd004600891e691ff004461048cb80224f2a45cc0111a4122d60088d5a915f0044b15459180221642450c0112c4521c600895d090db0044b08486580224f7a431c0112c392186008965c8eb300443ac47df802252323a2c0110e891f1600895a68f630044ac1479b8022567a3ccc01125a51c36008870c8bdf00442f7402580220092391c61b008e17e40e080290e464e2c190831727e2334a391c61b0bf2070401488130d5620244558177065a1932382d2650bba11f2361c5bf0e8e1f22344c33924fd1a0e01b942686134f8c184819c8bfb4774a42456d81ae4e22111c5750f3e15ec7f3822285531e842b6879d0af61c94393860b0a190a9e00082a71c7e390c1548e0a854f4afc15382ab1c29141e5cc8ab7169e23dc5c744838b2e5c7a232c927125e094c49543f3834e06f46d242618002392c71d81ab1b51064e0c98261196e1a3465c42618d2a1a446c441939ad632b43478d68809f1b0c02741918356372a027c04f0d123acc2218dca83171e843cf86290ebd013e0c98ecf0d123acc1fb879f009e145c0c8818b1cca3fb461e8fad187106463c1851b1dc9062e00881931d9e062c76e8627009e145c3448eb307ee000472387a30f421e743cf8991187630f498685ef1dc617c43038ea507e6204c99682d70e761da4772418b83263b3c3448eb30f3e1a1461e818b0906441c017868d1d861b4c61b418b8d0a062c1ba836b1cfe091c4d7404f83263b3c3448eb307ee30cc2328edd0c3e013c439881b04c23994028819109071e7c61e8695185d09862ba857b265614ba027c261083a3994027932b1c6911960088c3303263b3c3448eb307ee000472387a30f4215d43ce857b0c4e) (ReplayFast.packedGroup 6 0xb6471941f392ea4dc43c981f30b26252c04b89fc83e70e0c1e3885523be4dc467386f113fa052404b8919050e22cca6d81f282bb057c0b5816907aa0f4c48e8da1124d02be0ae80af02b50576497890d0bc6176c09b815d142a226c1ea82a50cc2261c4e287231379226e057815e82bb264c057c92f267e226c4ab8157127e17b42ed85e90bc602bc0ae896f066641724abc5e90bc617b42ed80af26e2283c49f489b925e24341438339130a0a241438339002e0f3c44d89571ff5285609b839f242d24be2f685db0bd2178c057892f124e019c0b58169110e3d7c78b86cf043e3e8a509c0671e2d26c64d88286921b17b42ed85e90bc602bc4868a0f879e0f4c0ae8e051c0e485a506c6d120dd2436486893e94171be46734a078b120f2a4e2c3cf07a62712391c04f08623b3c3918dca9407134c63e48f9866223e249dc399223908fe0b5893b124e08fc49749fd82da05a44f6c39f042527ae9b096d293d3527ca7687c893cf0a64a7349e18c1e263a4edc45d085527462b9857125665984b4949cf81b65c524e5c59308e615923f4c27d2429046626a96e6801b0034004811881c30bcc17380e08f570e3413687e90f55228619c88a084430eb411041f18b4207c2323c6050c8d173e22485ce85f30d9417c40ed862e03b24e4c00127fd24562cc86f282df05bc48a49c787265a6a1f3c3b307cd15b601b856c937f1814666486386ce218a3ddc3630f7526f60008e4684570ee4115431f875a0c7a0e8c63703a126e609b94fc8f8b0ee43e248a187722282110c25904411e9e1c287a6936f0e34ace4861867221824d9c3b123dd068e00081a2935f00048b9486386ea218a4d5c5bf127a1f324d3c29b0ddd268626184d318a5267e2c48b1293370edca7c499189da143247dc1d92b7907a60f4825111f60e4cb1f491d82da05bc3cf83b706f106860d0929891f723ec4c6816b00ce24740d38f5e923b05a47a648fb83d209449b8839f2c7d219e1de837883d309440f48990893321e44ca43a18932069c0de8f50847f1a3c0c6913e82bb2544055892e820f041c3ce88fb0742219c90b823f02b9219e47d891d079e219a47dc00f003a23ec04c89af123a0f3c0f448fb91f624724c9c3cf02bd2646ac7827104ce26e248ec10702bd24361df8282820f4434083490384ee23120fac2c50685041e9b88903121a26444e8810703ea24747f949918102020c4dc95f1140d24769b889911206286c4868107143227442f185db0cc2263414586412be2281c04190169207274447dc79d02da05bc1cb8993079e08fc1bc4107ab2a52c44e89247138e240c9b889910bb6003c01085ed121a286c4ed88fb0e52041c50780ef0df63f2247dd4a306c24dc44e89247138e281ca5889b913b6264450d89030b3a1e742f485e30bda0074506847d123a282c26d85c502a6280c2c192fb09d2288c3af8a150e6623ea48ec4bd02d2442c0b9898c92072474481499987720c3a4c8cc13050d082e0b5816d132107d60b6816904a2264c0fa83a10415264e0b68169072e082c0f44989a6e2276a4c3c16b07260f3c7328e63242d1bfe0b581690dfd26160b7816907320b2a4abc16b02de1d3c18344658de2119249ad4e30b9124760408083137d24660b7816926d1245e1e2885323ba51ac49d4911ac9a525a483c5bd2b0d24062de94f691f7105c8044823937a0d44a3f47ad8702245a3c9c3a712751196071978887d3087c10e911a87c7136436f430d87365e2a16ec5ab123907d61868a1904de26e20f4c1e903ea0ed44c9898504aa26020fac1e9076607d4232835b02de05a419e82cd05961e4c1f1816b05ba1dfc1f489268f27005c92d446583d20edc4bd85ed03d20edc1d985e30ec20f8c1da8465124e1e4c39a896e8f2705ac890818d125d0b763c982dd1222431a16ec2e105ba44623c9d14905ba432a1f1c1e9076626dc1f1898a8b9b43fc2e6914a87c70ecc1da89cf04a60dee0b581692d8507d60f483b5125e24ac49a83b31276249c0b5816904a606340b990f083431a140d0821d0436411a0f9c1f513c107c626b95da83d307c40f4837b03e6098649a86f912dd07ce1bd85db0bda07cc3ce81e90e4a3b8a0f8c1f30f3a25d20f4c1f303d209844c041e983e60dec14383e3067609843c9879d0f3e05a44c489a9135a26844c583890b120a3c1d78d8f1c8e39fc0f481f1108e208a1f1c1f306c60f5a1bdc1f306c6272c0f9836307ae07cc1bd81f304c305ac0b482611cca069c723426182d609821bdc337134e262c2f6879f0bc61d844d687351dc907ce0b6816f03e60e5c47d41f58df2295a0f9c7ad12ae0f441c881f31302241c4d941f3872a003c00e837b03e602641f141f382d605a40fa81f312310f8e0b5816907c607c424c81af1fa90f8e0b581691fba3bbc0d58fd686f70e541c8837b001e007448089a90b2e0264a838987100e23a448085971312003c010816901fe0f8a4abc16d02de23ee47d8378924306cc7a249199e8212640da90f0920f0f441ca839102d605a4483832909323d840d59118920f05ac0b48907093206bc0e38f3e920f008400780ff02d605cc0d381bd13563c723d6ced5242e0e541c8837b001e00840b4801d0132457c07f8907130e24044c489a9130255cc2cb80e7100e23a41e887ac920f008400780ff02d605a413389ab00ce)) (q (ReplayFast.packedGroup 6 0xf842dc89cb0fce01f449b4927881a102c004940892232564112854f128d232647e822510a3251c26389689043131c4a347ad90a22322244c79707c20f7c2dc892688e309dcae24225844a136c26a84b7091225344b5847112ee0e0c2c9898c88e312244b4853a844b089423889770a77443447e4471a6e61222112c795091214ec48881330b2e25ec11283ab1306197c4108985149203a43d69637062211c24c2d5c504a21b7a410c65f09120eac1f083df2b0e16b441088ef298658ba4c1c4890706260a112c911130a12241128a5f12d212f453a422593121ac41124989891225344b5964f12021ffc4988855234d26162cd84f912f925ee4c28910844b08944a649118a7612243ca83e107be24444c4859911fa25f41d58993129a164c4bd895d0b6e254c2e484bd0ae23b04ab38821126e215403e4993932625acac385710ae6275a4c9c48913170eac4a99499110a25ba4c4c9591312262a4c6c3db07be133433c94a529b525ee2dd897a931714f44ae498392d609dc8eb8952922316f44c1453b8a7624444c4c5bb1305244648889150a7524464b8947112b114ee488897112ba25f429d85bd2709260e47e897b8b3e1722328c3fb130e194229dc53b12b124464c1848907560e0c4bd891112e1260e4ae84890756245424489710666319c4ac497b866625c2244c48912f6260c4a049878de2583a4c1c9750b7a0f6c1ef89830b2e17242cd894d01064ff4401887b091612f44a949838f6a25da4bdc48912f625044bb897512fa260c4ac89858b3217241c7859702661e541f083df0b5a212c3fe89d127fa25324c1c59702661e541f083df2b1a1ff442589818b72254a112c22512d525be2dc83dd07be1a34b9b422587b60f7c2668224891312dc26a84db12de12244bdd595128112264a9894d07b60f741ef897712d625f42c986790d1a16e424492e9095925be4b7894109aa253426d84b707b60f7c4ba85950106122c43d88e512ee25ac1c794b692eb055c47e496f8f6a25021d1c3a3294525a61ed83df2c9e16545004961a3920dea487c333121d256e09e815892af1a34262947c92a304241d1815892970ccc00f493f81f65e2249ec277003924be28f8d8a9257166c4ea4927a8de5262112c679044924765a280ab1765246610289ae922f0a4ca2282d2921f09cc1e4490da2fa3e740da913a91ff07641ae8299041a1fa401c8024849722bc2ad824a8833164c20c48df87be0f8441046518b4258dc40880e311ce5a5c32848bd8cbe135c23748b5806e5cec08048b38b662f12457c3b109861a5494c48a78b0e1062414c08503a6095441489b691430dfc95542df83a6095416f489b8a3e146c867488780e63362438c12d1e3d218601e93a890b70764127480b86ca486200ec67900391f16867851b21a90aae15580e701d62bb2155cae501d233520bbc2ab02ed1cf6371876f0e7905de4058176801f003c4d547b1801e24f23cdc00f13051e4e007890e8c93003c3244033801e00ca008c00f00211d6600788fe8e8b003c7164729801e22ba2c8c00f0b21074600781d08e47003c450470d801e21c237fc00f10c11a9e00787588bdf003c3a245ed801e1f122f4c00f0f61178e007879a8bb7003c9464451801e229a21bc00f0e190dee00785ee804b003c012404d809a4cba191c041286907c60f885792d250a9e0de8f5e854b06c47a64287aade06c40de902e83d306bc0dd8f3e801f07a400742618a364532007c927001e0dea11fc5bb24a5082e1d891ec83e743dc0f9913703563e5a0f9c1c5035a3d620d4c39d0e51064633d84c10b12478a0b5c319078505a61919590820f540c53891a908a23e52057c8bd2256237c881401d8b2624e200bc437110e43e40dc9110801f05a40b58017003a02c44bd8951020e0e0c128816b13f20f1c42d887d10a64774057800f04fa16e450387c1124e24ac4b086852bde082c4a5832f122e256c0b6c5bb2b0d05ae057800f02da05ac34f83bd049e005c00e80b0820f041c4ba400f801e05a649f82a507aa05ac0b488bd124d05762d98a02801f27cc00740218cf6478a007c0af020e05ac0b480dd0042003c1ea83d3123a09ec6d08ed51352260433d89a2801f02bc1de879f020e24fc007816d002e00749b88a15116a0a1c495896912ea176c2f687250cf609848de402192f6041c06e815d015e07cc0c8823f035200840b48e450bd2178c2ed85ed142a21b49b882870e4a262450f8a1b0df2445a010c0af077205a400b802102263d3409390ba847f041c0ae8251135226344d1838323ae25420d4c0dd03e605ac0b481a92d3203742f185db02d6005c0b484371ebe19843c282870672246492d8127218906a605781f30bc6176c0b5801702d206a40d5823f07723df421b86610f0a4d6c14389191f4e496c79e82e1054d08fe0d580af03e606442f485e30bb605ac0b484371b9219844368286832305ac4de8e650322249a0f9c28b02bb02bc08385e30bb60f541e9827b02ae26c433086ff138226a44c095ab134502be48681f30bd2178c497815d0d4e02bc4c3823f13b226b40c689fe847f08fc4b442a587aa3a4c4e241f3925e0a220aec15d015e24bc486810704a207cc15280af02d605a44fa83d507a624746d0898a854b0944083890d125e02bc0ae81f3127e005c01083d507a624744c381131d26) (q (ReplayFast.packedGroup 6 0x1382260c72508322f342c48b4117922f3c2698263076e13041ea8b0b00ce1e5c2d684fc8f2f2c2c5a08b6d2d165a722d6c7bd0b5a2ebc2e180ab12911c765e484d30b121c7459385ad071a19ec950868523c513065a0826309811c960ad839508321c9413f8bcf2dba13f4884869f04fe1e0c36b4725979a2d045d780b5098602ac39282511616019c06887f3112e281a392cb41175e02ac827870984b62c2a2b2c25b2c1910665e3870902b610643928bcd03b209ec2d98bc90f2e224c44a91dd23be1e741a583890f7e2d5cb10833d066e15923ced4db2b7a2e82392cbcd0b121c923cbc5890b66281c2e184d31ad11c965a083e517911066384815b072a0a0439288fb179a16241da81d9050216cc5d084190996224c8ee879716da51a429a8bcb0d0a580c32986d68f2f0a0491a84fc8e4b2f342c48b41115e2eba384cbc70b661c245e6871d964e280c5e447098e1209fc5938b4129022eba384c4c10b472c9c1338b0a8acb2f2c39a8b6c89fb15545e544c1acf62c2a244c2912de60f9a1efc34906150f6e19e9620844b130463e414581e65a4a0a1c281246904ce11283df028613f411285650912051409985430aa62a5c52084e907b6297c97a87792d250f6e2b283db091104ce2b28489044a13f42c581330f2a168c2d888df112a281a2d1c4fd0aaa1c221edc22509fa162c26583da8acb05142d194e489130efc0a184fd154e15542a1891115450f862df84e90b461e743d792430e3a0d6c1b0800f2a521f3a1efc13d11910f16305840a828b050c27e87ab1041050e1e284fd0b6608942c583e107be548444a85c3096e15542a98143104228e4537891f14b21944bc18aa2828713f4112858b0aa615342b28807285a12244a38959044a13f42c58565100e0d2c0a2807b0286038c1e285b307c20f7ca9088950b8612dc3cb81331092239c952971b0e4a25344f8967713c51c9611284fd0b161594403834b028a0ebc2d983e107be548444a85c302661e5c42488e713f659dc4fb448989fa08942c583e107be1e5c09985b30aa615341e29521112a170c42488e711de1f043928489145a28d495286b51bea28f2244c72512ba0f841ef84fd044a548447785b30f82162c3cb81330a9a1594403942d112a150c1e285c31092239c42886b51bea122442592a51529122611284fd0b1604cc2a18565100e50b42a6895d0e4a214424485531262298c38d89e490a32a3c4f78a5314fe1c6c97a472592ba0f841ef84fd044a548447785b30f821a143df872f0b161e5c09985530aca201ca1683c5077e22542e184b71092239c42886f110221c94a66865f067a1b74a898281136925761f083df09fa0894a908895114d214627e82250b16154c2b28807285a0f143c58787067a197c4ef43c589fa16cc112858b07c20f7ca9088950b86159440383c510a2150c2aa942d0aa6285c50e89dd140a1c6c97a84cb14110f1627e822507c20f7ca908565100e21541c083ab078a04b48e649538cb61b7a21bc5a3086e1eba4a6c71b11e9159611284fd0b1604cc1f083df0f2e16cc2b249418e961d041bd4937866e5882411c3a92ca50d3e1928822844b08941a789628cef19dc2c148fd83ba076ca2b434f91fa0d3c2a6895890a31534508484b8a9a150c53c47b18f62003c49183bd0c621aa21a7c84b069e54044bb484b8aaa25c2410c54d0aaa2a0a3d5c54d0a862a244cd8a7886ab19ec3d5434f869e16243ca83e107be21442a685550a8625f44b8895912ba235c4cd89371282254c2d885c31126227442587e706aa01f2384ca6f0a86266c533434f8a8625742a9854d0aaa16cc2c4879507c20f7c38485c31126225442591df069e1ea43788959128e4bd44b885b30b12170c44983df07c21e5442582251042138476048218b6616242e1889323ba0f7c1f0879510960d543df872f069e22548ef87a90e2f1bc44844709929a130c27484b7104229bc51484cb148a24c41fd89d70e121c5ca868756929b130c531471f8b5613a438f80fb0a1d24c65228a6325ea28a2488ca951336288234dc69b0d852326112816090a3130c4a9482189a625aa392ca05144a5e0c51e44fd844a258a1eec27b0c950896428822507ba2502112c725044a25d42ca83db2b2a25da112c725044a20821edc3db07be13f23abc47706f51c964a6822512f616ecac387570aae1c923abc225128d1c960ab897113364a944be898111fa25dc4b5879707c20f7c09985972b56237c2b288ef1106201ca57896f2ae6274c4e1807b113d11968ef87ff207a119440843dd844a251c2ab83dc8a7716ec98a43dd87ba08944a3853b129a561c2dd854512b90f764b58971044a1c944a383dd07be01a42a2898b12fa254c4ae94f90d860ef434289310156296c3fb84b08e4b13442628a288a77089423f853b0e4a232426f859f09f110a621384290ba6002420747258a76214495885bd0f3e11fc11288c9026e167c48884e90b064434392869b253a004c00d89848e4b1e7c09b859f0b7a13a42c192b100461d5c3e786c30ea20d6c33b80fb01f203cc39285d508fa004c4c2c11324ca14ba392c7251307103ca3c497b928e153c4ac4969a53e50f4bc5485192ba08942a289468a7725a411288510a7525a61df822502b2251c488897d12ee155c2a2806912e2371c4b488d712b925a64a983ab0f2a) (ReplayFast.packedGroup 6 0x195c32e837a92f7435c0938f7c92ef13bc298497589a6130c6b84971ae0a503c285496fa1c6049c7ca496b8e0a160a4b1cf9520de02e4808495d89d216444a08959880e44f23ccc79926f5255e26784c30996349a39ac39f24290f2e1e587349293498ca2492289277006c2789456911b2cfc445c72517591836045860c8e6b229c2a68d52863f1cd418f4645a93e53b432246fd8dfa1bdc5ae48898842119a43fc05700490a9e15390f890571704343815a8fdb429409691788fbb047c84d43518bd21b6a193c19913310606193958103021ffc1a88dde8f7b13541fd84668e7f0564343d10d01b11936144904e8bdf17bcbc0460d81220092056c0ad0d0e1fb432644ed8e7e1c320a2c4ed028917f61bf84d30b0e021433e860d2b26157c246887f0fce20ac2fe460d86fe225444e88250fce17f60fe83532f0d07f6042867d03f916b66c494831a01168e3c585ff0f21158e4b69294890b0e3c2cb86792c52536a20cc7bd26a5001e003888a86b316242e1923b1145081e2b1835884035c1424f414d839a05320f8c201040e0de20c9d2e92b9103665e687dd01b212140c984190b5a222459385a3179617f45e4838304d6294442a91df28ea1ffcad78abf1776155c5c89625029207c22d1c26b1112294442985a30d0a17f45e484d9175e21445c88069097e3e522fec26b1112294442991dd0c1916b6593838304d616b442c87e3120216f4a798685179219ec44645ad878e17f43a485ac91f7163cbb548cd8d0a53d23eec0d90fba064a2fec3c906662f2a2d1d1dd179e1f042dc8bae81b310640c984850b4603642fe937090ef16e496e47038e06233443b47598f424a0a2fec8890fd60e0c2fe83c710a647745e4860d979e59045d740d9877e05641de85bd0f3e076409b839f012e2bd41bc80d9116e24ec14d860d0e1a1d62306c59b0426183401e860f020a592c2854759ab8e1d6245bc3bd0f3e076415c488d8d8e13145d742b995ea025c1cf81370572084c2eb95e9007a061a15cc137073e025c57a83790572084a328c4c52421168e0c98419090a168c1df865102b2168c44688b7026e09f44448ba10b262f3c5e58baf0f765bdc5058b6d109a2d5a446c39f111a22de1388b0a911b09f42d1888907060f1c429885923ba1fcc5d0888d24422322446cbcf175e2e442dc87c10d0a244a328c8890bfa1942444c3ab179d168e48085a28ca30e0c1e3885523be19445e445a38b7a168a2fec2771791168e2d18bc8890b064c20c8485168217f412f91a710b21fcc4578baf149e2e422fecbaf234e214c2fe8bce8f7b22dc44444858832064c24287bc8fbb2e84af78b26826704cc3ee488982662222445c1331119174609985d090ef04cc44540078266001a3eac1330fa912161df895b090a2d045d0825f234e21643f98abf0b2621dc5e589490666319c505807b1776574c5ab4485890a2e8245ec4db09f1121605a8b410b2621dc12f91a7127221643f984850e922f3c3d58bae890b045c4a48baf090a02acae6906f205a01a426d93b48f7b064c5e48877070609dc3de83c690ef0ea45a047bd90aa477c328d4db1741168e5d082770706164c33c948b12721a141d287ce85c702ac34888fa8327106443b88bd157e0b8c0c987bd0b46194413f92ae8b47064c20c87bd05c61364498827f17222ebc25f85a322ad251e9ce8114926309fc1c981d912221b6c36f820d0d3a182433247bd85c610640c98abf0f7a19443de89071262136414086db0dbe189c35785d50cc91ef63de88af126224de14092ae8f7b13642cd89070f7a24c65a08baf179e520459347bd816a0e4c14081430db61b7c08b86270d5e109c0cf866f2392017c4bc820d012a023cb909433052a00920c9cabf03262f24ad58b2704f61c263ec8b0a83270b8c0c984188ca319445e594711775064e38480b5032602dc5a094b5175d1c26954892d115e18bcaaf85d5016a2d045e48b91175e01a40558b0b0cc6190c78842e3974224c420c8abf05c61c24480827f27fa1ff440391dd11d22f2c5e78baf241a51cc5ab893716d91c265d093fd10061fcc0418b410e122522171cba11262106455f82e327fa200c43d87bd164e572c5d747bd89422d5c13f85970726271c0ec814306222db414796fd02e20832171cba127fa1ff442182e30f79050e1c981428f7b4ff43fe888116822f3c6498bae85c74aa449686970bde24b439785bd0f7a251c171494996825b2c5d742e396822db45858b57075a0c5c14782e2928f24b406d833d0e321e42498cabf17925c445d04911894209fc1c981d9113e5c8c36f488385025b72150c97f12ae220c1a582a091f719e42668263245e1b1c1a6834b23d1237e26d886a919301a4bb248bd90ee0562457c59b09aa13e2442c63b0f0d194626a865090ef10640ab8b8090df19e42c995c910ee21ec8ee88e514da5262428c65f0da9212e04b96468fc31a4405587e090930fec45e47eb84fa23ea3bac67f010a2394473887b10fa1dd424642e5875a0b92044c86f0fd60222410c097041d1eae649879d910a52120c8c38d03210f6e13d83da8ecb57a43b247978712336a392c4c304951c76140878c883310640af45ad874e2db227ec9870f511306149949288332f1c20c872509822f340ad8bcf09fa094413d871c89fb2f2458582751792134c8ab871d11f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a5c0074151833e527c31686d6800702d410081510b82000c4a0424b8d223632100c151278a0a042e08079016a1f741ea82b9096e056c04b8d772be2080419a824a85730a043cf85bf076e4ac43e687cf2abe056c0ee82b88fbb02d414085c107aa056c04b8d7712c6130c26989a1066a35ba357c7dd21ad09366b78cbf0d2a36320a8c079278a0934357864b016a17040ad8a2f128205240a88a27142a59d44e24a159282277ca14951f199d27160a68a33002d1abe2e093c5049a1abc05a80790726250450b83b3138a28541eb842100be4e342994a17944e0d14b3a8a1a8d5f09342e084dd0c8b02d44ef44efa5da547a1e7c4ef0a650b9e5088b46849b02d412693c5079e357c1ea8281131a1704270896320de3e548d691790412247450b910b03822bea126c0b50c8a4f141c982e70c4e093432592b10d5e0774471424d85ce191403c93c5049a1b344ef46338f760e4c53d424d945e0932173ca35256202dc9e285c1072619140ad83b307ae1b7c26e87bb1282271450a842100be18cc17389ae946b01e4322949f2d76289a126c393016e1e7c1db83d7049a0d140ee95d6801f0edc0074a33879a24624efd74913be032c0618f168c8b4f1414080790b8202dc27083b72562191412685d527a2263489a91a907aa45e40db8a26849b02dcaaf824c91ff065c47f85d906f128c613d83930ece48540cb89c48f3709ec3b381970f351d760cc875c945f556c02146fb8df62f0a516c0ab160d1a063cf86809457107c31485329453159c98f4a278aaa2c42512c5bf2cc9288e23684670c0e4af2334c5d70cd128860e481cd1ec9287e8299145017e3dd23aec75d06151d864d1815a89df13bc3b047b7a70e1eda4e5c9cb0d5128763928be2942b04444e249e78aaa092a4aec4ef12b906960d2852e938b056c4cfc60d0292043c4f3495d8eaa269a3a5d30712da1d2a4abcbb901562d2a486c80f0a61238eb9182108f332714af281c70f311d2eb9d811280f301e49e445eb8e9617aa0a6c90d029a3df40dc912a90e322fc388480fa84214b238eca1516891c06471812f10e108064d0820087b3175c2ef8662879750642994201933e0f62078c139101d01e688693c501e20a040a1820100f212840d081d90726227c1068091252a0ec602b899883430ed40ec8281072656cc00484211332083203cd3c501e2080449b899b00f2235c19e871d17e253341d2872f0796277203cd3c501e202d410089370cbe0a040a1899b2cea0ec4380886b00f2266425b86eb133e0682375c0670dd501e638085a509d2108420f845d0a1614342c880f300f1068657d81a116290ec6b3a80b50cbe2fc436f84b7105e27740d0c3b1034120860558bac84034f1407882810b820804250871d016a0d9cade84dd12ae5d22100d3c501e20a041c9820107ae0d9cade89570b821374b4780b52e9108069e280f10502050c2e0895d0e02080426e8a1d016a0ed447089490a661e0c36f42018b4a025c57a8821040250fc4f0979c943b169427484dd12f2052428694a123c924860338f9490674bdc41946eba1fa1bac4908f3e93df2c240758afc9283598c4a08f17018a3ef24aec54d0aa62e3a4a0d663017e02ec7804799835e3d5203cc1dd004a11ec03c47979eca3d540d98f8e87b32c5457d83d9161d03c69e28797067a58641ed899b0b82257404b8af520ee03c405b80b52b8e1e6450e84e313de250250ec963099e10844be846c928325044be878e92bb4f143cb88d707b6266c2e0898d09c202dc8d680b520de247450b882f8a9a2cfa3cbd3c507261e5c04b882f03b2223613d8210905f4f143cb80b515ea025c2e0888d0e0203cc3cc899b016e571c4ae89f30ae620ba446d3c5133622323cbc137278a266c1c985c10f2e076413d83b5246a26342708ec306f2455c7ca9747017e4b3c83792271a3d1e5e9e2899b0b82263427080b7016a46b43cb906e943702bcb908f4e911b27742a6888c8a2b065c08885149433076496787348f2f24743cb8a178156285a03cc0250c1a01e23cbcb4b16922ccc5a287971675285e3478bb8942b2ecc3928bdc942302ac5da4a0f851e039cbb048358b2220d2504c4e927a928165be80ab166d28062df94f693ff0e6490049fd8ad256d24fdc111021e1e624fcc7190cb21e424fbd307014527d631a862908d92566390895893e713a4296805b262920d63a387870cbe20d24f8c3ab074e2dda4f7c17d0e321974ad649e58dee339a4f1d1d5234d248e3ad830a89671a142594779a5ea1de4b56424b976a2f841258b46906b13a42df8747106a248c8fe852c92bb1d2c4ae49dfa2ae413c0608f6e93bb15345e249d9880611aa4ebd1a90d6646aa4eac13918e1274e2a68bbe8f331e64047802493a311b423386070825272e0ee821090cf1e7c0ec8866938b3dd489281b12289270e029925a9383403c7c980b920d9133e26984cf25811bf637e8bc0937b09dc4dbc25f168926d6aaf87ce936304440878024864330ac1908c10935f0e7c09b83792c8a076435749ad8ad2502a3cbc5b30f2d26ae1b695a493530a4c18747998f3200924d1c7eb016926669d4970508d505360a6890c93270b4c3c082ca931b134c26184cb1aad262e3c382c50f1d262600096a2879716cc94b83ca930f02ac8374985a316173c519918493030eac1d88c9692fb) (ReplayFast.packedGroup 6 0x23c627489288e0f0054004957e8d47078491545ef82e62c322eec3bd19c21774084835d0bde1c344a7837a8bdf1c1c94d45dd8bba1a8c2f7484f863621161d58c26863f1a3c18f48318756213ca4b431f91e620c44788845063d08ae14089c503b20e4c90a856314c208aa110c5990a1d05ae110885302d5096632c86de82d70ea412c816a923f247c2134a35a59e227a043c0872db654ba513c5950cfa021ca97945d132927bea1d8212931b0d2452e8346923f242c31888c9a4c60922453c60905a5228e09b839f10cd22863a380228c030c64b8f41778c0205da44ec10d16cd225e0408c7a910709fc3254775a54a0362260c33909811b761c988828bfb1ca40aa45a5821a2d8a129c2532ddd161e183829902290b9608682e48a2b0cdc9f24505821a438a265c1df14b90ab61ab82ac81e303c40824497a7920184246c5430d0d0dde086956b0e662dda163cb470d2a2ed2087c6ff06ee289a07bc74f077204dc1cd83390f260a4cb0c8a4f0a2a4cd41bd810f0e461c5407b8025059a077c16340618b82057c24b848d133601845d54497891a000c24b80610b662e945908a0317524a942a68b9e897305cc259c26721fd125e259827f00c2000c5908b0500ce099c7b7448d80c228d223ac67d04da0dfc282835313190d66943923480c31704030815e84af2cac33f8bda80c3132c03085c11336095c1ac8085114e224a1acc00300c2266cbbd425782ea056a0fdc99b02bd01861ac825709720d64001806116622f74042826f114e17f45f18b89015b4a944ee40618006161c2d985c3112a227443c87e700c202b40fd80850cfa09bcae488a116f907ee2d985c3113a1f9c58e83ef15f102b65c184971655018625980030b0e16cc2e188970fc61fcc44a8879104a1dac10b891f0b4a0214acc867d04de07ec06988c92b92123406786c70d9617e403084750159169600185870b66170c44b87f3123e161c2d985c3112e1fcc0018af904ea019c06985b10b4a5e1459145a582ea290225cc3590972132c44b87f3112a21e42c385a50eea0214acc867d14cd16960018359112e1fcc265891e86b3161c1ac84cb14b10d6636e93c9000612cc2e08895112e20ec8ef87f302be132c13f84a1072a48d4b47831106b25404a7f86f10b4a566457f8afd13de0e1490145a58a9a2c921acc4cb0b0e297c2d9835914ca56641d78b2f16325b442a683890e5e2c943d484e90b4a1bc43c391e50a16197c32c80f9081d1b762c386dd0b82057c9e4889523be05d44514a67ab922c1a451c00311450d66589835915f129761dc92c8941b021456b46dd89962972264c69d0db912e62c38a0d14ba16cc2648bdc84af12e412b4a6596360d645ba4a6386362dca52ec5c30b662932528c3ab17c123fe00088fe949f0ce4a064a2786721922506d59314a1228e44988a32ef5179e2f3832919a1279e58881731659095e2648bb283231a4412b819093ab2754012498daa5e021cb7a491f961e566459544b38966247c59d498787aa417248fc4b3123e26342e084e1016a261c5ce491f89664f1448f8003016a2e745908bab0156095426185bf25422834827491f89661c945ce44b3899612ca453c587144d224e2aa8bde8eeb000cbbd44b3800628542c393c50966224c4cd88a7198a293c3ba8c74914f285400184b3114e22548ef9613162d224e50a800309662c5c2aa8cc128b632ca259c893142a12cc9e2899b000629745f1945b1661224e50a8725000629722d8c085299512ce9e28a490b62247c449888113ce16fc95080ab0965297e5f188a31661297659194e9176d29662e18a578b6216cc5dc4a5397b6228c5954a518aaa2f62527ccc5114631d2526c55517c129262aa8bb4948f154c59c4a458aa62e6a521c54d17591abe2aa8553172d0fa63578f7c84370164089421984320fa4825821b207d19c6338847c948319e433e8b2e8a5b0f5405741a5834a14b236ec6550db928fe12a8b308ce319c41bc4a3d95de2b7c34a8af694372cf43468b4a8433454c899821920d528569e285aba9ca16ac9e441fd84de07f248fc587123d0a1e143956c941f285450d45eb8bd6199a4c4c387141d0b1e163898893570e644d542258b62089208cc3fb023125161d789448c7b18bc31e4a3b800620aa51cc27b2c411e4e1dc8792928b04344a2464987321922025c44d009528de1d483a7193128d62aa8ba694670ea45a34a3187520eac5a5483587522d121f8c6c30d361a5c41a43ef84e656a2003c3f107de001a513c359114619fc2af9454803f0c6c00f4a1b943632841378c6e9437098c12a8c82942f0e9c1d48c9a88f7586438c837a83c711ec0f14a1584ee097c1358c72928709ec1c981d9128523fe0ec88fe853b0a74ad949c5aab659ca3eed17907aa455a222d19d1f2a11148d44761838a43fa15cc7552e9901e693a820c80074f142e0807900060ae44e287610fb9271603c93c50006271c1c9827b145e07642e08633068a27141088a61252a4bac02b80530a6518ce1da827b03b218ca4e2c9c7076a09ec0ec8a31068a2984aeb49a1839606f488842b9a78a000c13d81d90726170415c8943ab76056a3eec9c7076a09ec1c987bb03b2552c0ad822b12862bd215cd3c5000609ec2e084e1131a0ae4ba58f95261e4a5485280532e810ae600193c50b82138413d89de8403)) (q (ReplayFast.packedGroup 6 0x2f8c00180ad09f916160b98f4289fb000c52643e5873e076404b888c84cb07641dc87590bd209f40ec83b904ca23fc106439d800625d20c8d4851759003e0078555168e153459f849703222124523400f8322003c3928497148615545da88490aa62e32007c1910006003c5b08497142a2f8c2c4854d07122f145dc8a070aa622545cd91df09f90646001871d0a8628ec0c885b3073a0f9458b8a0316910f9600183e50b1228721cec5850b564f14952839c8b5716140c88725278a4a9452441918a8628ec00185ab03222f8a2d5c0030b0a4f149528a4c8b0b16ac2c2882e8b57000c4ee458587ca1c942c28bac891b26c4298422594aa2dd2103c48d155d08061358277165505d62d2873e80074f141128201279205d40018061040e250c58c40038b56000a2a0c1d904f628d2112c4972f060892246c0ab157508962a08003001e0d12001c22500061232112c2250a83266c246c54301b108961038893091a15545968225176912365ec94eb11ce21f45038bb2840f4f24103899b0919130e08690ba840f16ac53793c9040e2804246420780c2081c1a2c55516b9081e9e485412562537434283450f2a0e242aa8b47176a2dcc59684c3040d0d169e4854117be0d14410c99d16910d169588061016a0cb41a2905c8a8302d43438497104228446a284d720de130c2a08cb2942315041734821892e20842a08a1120de130c5da499d81562eda410c4d71a89184626b849c8b43147c79590b7037242c22b2c26702e626720aad2fd21820552103c28f075a081a2b0c821167d076e131826f04ea2f9204dc20d041e18440ed803b092a026a271c0ab0ac90ace27185a0840f02ac0e98255040e1582132c27d245105a61c2817306520aca043c26502d205cc1a980868a930d742a44a53955a05cc5554401880211ba506cad915c605cc566458b8b1628345a249ef968a2d2452a8b3a9303260465183ad19ed2796a1e89ee8c530e4431440878716021a0f8c00103e1003e14f800e853b0db414e41818702060249dc58f13c905de09c893a806300c40bb4a1b99c605cc62f4a0d8b16286a0aecb99173605745ca45a1941a2b9a0dfc0550b4106f60df81bd1f1d0ab615681f694432d7c0b98b1292872d6c5a9822516bd06460c88b4a8be72f742f98be29167147c8644897ac96495a431c63526fd2116870851d23350df61be8844908f1a34363484586262112339c8630ce51e4e01d96468ecb519cb858bb480430e3401047618b02211a2f6ca531749169e2d8920b164116869b088690c5a11b2265c13b099507460e881df0ec914d6510914f038e3e3a271c083112d01862e0815f00c20a7c0078201892e17044a1406180c2125a0e1c5e905260ce43c985ed10c6506a07bc3b9032e26a2030d3c501ee0a7c00784a12792150c34386af09ae018207bc5c102be4f240e180f70402150c5e4420191ae274a07bd3c909c6070c100848d0b120a7c007899b11ae03dc2d08b311636134c29a868d16451686501854d11650806100854317990806269829f001e266c07b820117c62dd429a868d176d138e24b85a70387070c24b44cf8a9658f20e1c5c102b612342e0815f0ec20f54667815b01f6168427496ad27d2138c267866720b2442c8bc81c323511d862e08ccf02b603ec24685a109d25ab49f486670ec2416253ec733183d29ee3c987190e161c8c43185e9283529d6a1d8a7494f315a4a544a77a66a1c8a4d0c26b17e51d863b089a12d7d1d868ae87611edd29d601f82d294e3455cb7d904e92a7135c4a9835084c309848b24a6dad5a222c07a8024879f0f3c297488b89d234e2415c5d70ba61da2007c543001d1de632582cb000207c4b1e469ba19a0f5486b400f801e20aa0c8cbdd166206445dc458b8b161a543488bdc8b171a6c5dc400fa78a1de400785c102b6266c46b854d1115080653888d70b15003e9e287790402003a030c061199e29b435742018ef208042aa8be10e4a2ed2100c0610b820edc6af8201199e16843908407249203ec0ad400fa792003c2e08061016e02d466780fb2d5a133c271906f235a255c34a869b8d1e2eca007c5bf0f3e04dc0308ccf09d2574c07d88cf2eaa11dc390800e834b49340d2469786725a9223dd6190e8e1a6c361869708f60dec32c87868b1716242c58ac4943b28745db488b91162f12539c081165d29c62c485851785073e32081ce8ef32ccc1ce84970b4e2d245388aaf0a9a2cfc2a18b410ef2291a538ca7111ae20ba538c543168129be2a18a3a86130c24468439d8aaa2d1a084c39d021129b62d083fb09d24bd4a8689590e1e258245fc5df2e1d13f626b84fc87d322fc1f44a6ba19a4534290916494d3196cb0f495389ae254a533c42f0f1d29964fa8768908f15fcb4a4295852a03d406f93768497092c6b9466b8e864b5a20cc66b08310abe869949f217d07ae147838510aa07ac41d82ae83d71e544298855108e477c0f54a61837240ba0fcc3890f2a07e23abc49b2502101c3ab41b786ba4eca0daca61036a06dc0e68f58836b44dc0da8f9694c345ec7bc81b92251297e01f840e8bdf17bc5944a5dac125be252cc05b0229293ea23935d0e55265e59485ef16b10036006872c863f002407f425da9a6097418f494f83a61ccc4d948f386ba265a314c3370526578433094e10c520f9a340c4e90d01) (q (ReplayFast.packedGroup 6 0x29dc16642ad90062004413883d05590d8606991d1027d0d161a2812f025a3c621a2cf3102564202159c553068909e689790c50a42450212bca41164219ec5d440b184ae2e9202ac10d16e1010e1598361076a0f5c1598ed506e604e41b083b5042e0efc02181e7138a59cc1068095117617643ef805300aa015c05883db02fa0b0424f8e0d1c2238646cc81b1289e205441b82790d621b0495e8e1e893f372408f8e32816359cc04a837306c2083409c81370afa085cb929705030e03fc43e85130be2178476a8e0d1c22387c6cc86c12a8a180a021c13b01620acc09b96df00850ace13d827f26d648c4119827b04fe221c1da823b0a5e0acc24f8361026e0dbc029870712ca17cc954882b0ec61c6cb0b449f86c20dbc42092e7279e38f2159c8930b0204dc2b7927f111a36849fa849f00ce36ac6c8831d05652236446889386c204dc1b792f0911b37b457c8081026e2aaa297d55d0aee15f4a99852e910f09fc13d823306de04ec1da888726d6483c1824889aa7e3a4a443c27f04f64dac09c81371ac2238407f83e890fb38e443e80090bb121f671c93a9036737446dd8da30366369a420cda1280a38f241fc37100020b2a41cd03307aa40c21abc73b0d2a26cc1ab87c2905f0e4c140820c8bdf181c36f4003800617ba3fdc003110d079600181e48f53000c5a147a3800635523b2c00317791c960018b928e3b000c5d146fd80062dba37dc00316b11bde0018bd28d8b000c63c46af80062ca233ec003181917ce0018b0c8b87000c63445c18006315a2d9c003188916ae0018c508b13000c5d8449980062f52246c00317ad120e02d846888e3245408143818756120a16ac52f274614c2157c75b0919067e1fd96ad1112496a0c9c7a10f460dea0c6c38127065b220c1c7490cae1974276819f115e197c238818d182652c43da910d051630d404f8183140a02d48188faf050e1624506418d88e2197427688af0cbe18ec0c68afb168a2d2459d8b3704ea133433c85932552055c3428aaf0d8a020c59e8499118506362d587490cae1974276819f0cbe064c2768b0f031a02d448e9046832716ac23887490cae1974276819f115e197c13185b30b824aa4496899b0d0a1e0c06c82af15562c1c5828b130b2e020c05585b512fe19e40c942af933603649548685125a1d240c682d5021a0c7415745c1816a0a245808a052c1916ce13184710cba13b432f8157051202d45028f0700ce2c022d5c65d0cbe16cc27687490b562cd22d9c74916e116ae23888af0c761d245b487490b560edc5b145ab8e9253e406c85b516ce02ac34884c504c625fc44088c10d8a19e45ba45898102020c5f644718cba13b432f8471136e11c432e84ed0cbe0efc1448589123a413a2c4c65d09da02d2238c65d09da197c1df828904ee11c42c480b5128111c632e84ed0cbe0efc144827708e23fcc3ec85b288e31974276865f077e0a243ec8277115e18ec2388ad1010a16ac56445b38cbe22bc32e84ed08e22c3c13b83bf051218ec2c48ad1013e16aea5891e115a916260a4909702563dba238c65d09da197c1df82890e9222bc2c48471188e208c6014471827a09dc7f9809f296216ac2389711142d16ae1c08c4b146e589cab945898cba13b42c48749115e0e0431d808304ee28dc5fe83c710b21f8c61f84c5239513b627685648b1322bc32f8083188d15961de944a89db13b4a7a45558c1219821d7c35b27f10c4e5b18b7d17122e0c1d7972882d305a45c3415d82ba2f12039c3a7062601ca2a9c55316aa1bdc5af45538df21bea2a6c67d16f5150e24a943c89fb000cb0344b99ec245140638fe48967030482444978006265a1f2c42b119105fe001817f19010f0e50f80c301963c221ced5b706f50d1637e8bde81bb000c06e41eb8e86269a0b4cb7b16fa516c58e40ad81823d0a039c3890786207c2ae81ea80c3000c039400f83a626ca001d3c9000601840078169092e15542a98b5d10922d3a007c5c12d020d140018061092e003c05685b316b62d3450183e516310d160b4800300c22d7c0018061278a4a941a2416980c2000c2a68b5482bb2efcb208bac8007125c2d48061001e4f141ca80030fd605a40ae88492d1e05542a98b1f1606019c2b2415d801e125c00193c50aaa09fc3f585a900c205720b4c54d278a003c001827f092e1fac1ca85a900c22c940aa84b916110576596839502aa2c444f384b2800702b42d98003092e05a43d285890a9a0e242a185530d0e28ec1ce89730b8622548ef87a90de24bd40ae8b1e873b274c5018b2482d34f141ce855502d213f45ec4169873a125c9e285430d0e28ec2a980ad02d217cc9528b2f16ea2edc5cc8385062e0a3c2d5970a8be7155424b86af16e62cb418b828f0eca0e142d5c8eb023505a61ce8497278a150c51d806102d24a9419d8c8d165e2c4c51084d38652019c7a1416989a6125c2a186871476155405686af17be2cb45da83fb2d5a4bd407186f116220ca40338169107220fc42091dd0fe61fec90d951902621cbc03d810b03fe48e227ed2a517b50e769e284970a9a16a4a728bc282375ab408d92f4815b000c24b85a900c2003c2a680ad0fd64f141ca827f09fa05541ce884914890e760018c9118be286c25940ad815a16243d280030a8628ec1ce8a570b8622548ef85f300062cc2056d3c50006) (ReplayFast.packedGroup 6 0x2e642cb9527169d119600f8b9a84e75a0426783c916ca0ccc4e6401f84e6007c1d58b1f171a5b8c21c4273878e007c13983ab2d020efc5ca8b1f2bde10e45c5885323ba11945b2946b02da1cfa232d68109ee2adc1e38b8d0bc22ce41d585b9003e2c7c21c885323ba1f0429f87fb04e62e54af78b8b09b209ac5818067065e2174251858508ca3dbc7c68269046610ac31580168b0b2c0c197968104e62e5426c801f163e0f1c1df8b970e6619dc5a7834904d216123fdca13160514fe1d58b8d0b720f1c00f8b1f0872214c8ee87c12d0209cc5ca95ef171613642548921160513de1e3801f0756165c4998b1e878f19445cc401f8ca22e64139801f156e0f1c5ca8b8d0fd6178459c43c7941a2d3cb4083bf003e2adc1cf83c710a6477429f8b6528d61cfc5818b8b0cee09c42c98b972b9e235c4b486f12d020efc39f893f16062e3c03384f71f0d14fe00f8ab716060cbc0338465172e1fec33b446586723df21e3c3bf003e2adc09b8383009e0eac1e388ed13a6327a00fc53f16ca007c42a87ff13c62154b4083bf0a7e2d9442991dd28d61cfc23285bb0ffe09ccac3958d1a7514fe1d59681077e14fc4208399052628045cb894b10a621548ee87ff23be525cab9903d10221cfc03d80e30de2119416989e328662692500c84107320e0c02783ab077e0ce42608855078e09443248c9e908328345a7453f84e628445cb8c370706194413983ab2d0209c4198853f10820bec5008854942328341398b5b07320e0c1d584c110aa30dc13883c6941b19445cc8a0d167217845c64a0da6e62adc1a78b8f04e62e541d5807d10aa477c1cf87eb03b209f45c580790b26599c37887e901164d2428849d3909a2d92139c27317320e0c4e9427384e657c43588b03077e0a2c3ec4273960609cc1d5865103a91fee1c1855c8cef0a7c3fd83ab0666319c2cf839b026e013c1df873f0b762e3c07d84e90ced26d63b589b5022e1d8c9da90ee940f14fc5fd4a039baa2132500cd431a7611946a749e3ac9e2e2a4eed59516f10aae0ab82aa93af1c6c2d1499796ca045c18e8f308f27102c20887932b0d15a62b49798926b16ec49a497f9eba147c79647e18f4a56544cb473186520c7466346c38b3a59e2328c6512cf11a2e52e846e8ca3443439845f192fe54e20b0d10d2f1a4f1c0b040e58e920efc2cf910d09f216d45cc8749022e03922dac7470d8611ec366833f0f1d039648385bd29ee1d245b2831b074e1a1c2f88b8b07061e5405a859316722e3412f84730b6a02ac1e090251be203944294227920e089a326c74916ca0e9c5cc8b95127a2e2a113c59f09f2137c88682270b3e13e425b874916ca0e9c59c94f50d0a22dc9038c89078e21645cc8b95163e1f8c8f5422784be085c1df80b5171a02ac32641d5973200745c54089a8665de2031c0ab234e21643f187f310a62204416825f075224f43f08691098a296c113868b09621fd403181d5011255022f0c9e3290915762db85e087df2d940278383172209dc1f788550ffe20948ef8651163e56bc33d8ab72ed6163c5c781f916720ee42ae8b4f0f4e2e5c3a48b9b13a75d145c6455d826e0a4c1cd960b2ba507e68ef867b2ed6163c5c7855d104a0e0c1d481d3299e07e403d95d3169d19461f7885523be29545c588570ff221643f187ff10a6477413b89d3167259f45cd8749172e2e343288b0293a7013c1df8b03065e37544268b4f2e2e2adc57a80e32dda151c49789d287df0fbc58149d3973627363a48b96936f103c642840c936b26d4a488d48936b1ccc39b8cfc93671ab4305845109fe11dc20749a784f60e4cb9246518d221942184c29307660c2228ac3910a29267602b93c08b131ea4055858889fb0b84811435184b20d4203bc07706f105fe27e817e932f59e424c4085810a1c724c2d1430a3a431a245c473097a122a4c1cd8d29063412432c10d16d11b962eb86e48d4709143518248854f064c43242a58df60ca42f941a7854e5b0c0d382a4855b0ab44c18bf51895260e33d867917d90ab65d28bf30cfe31aa0a3c385055a051a4bfc1e70b62020457549759f9e049c778497392e604ac0918eea92e73efc0938ee88e0f260c35cd479007e5e2235ac70713ae1ad435c91b48c33186485981271e851866094812f1e55185630a86190c3644b24b2c27710b9250e4828caf2929246e1cf975e854f0a9c89148fda1ce3e7408f90a891f30cbc19a8d24868b045c9da834491d743440938f749137226c05b48e791ce3c4482081ab206d239e4738f05035a3c0a473c1c514c123267ca84a51e2d22ee1fe92f88547442c89882a31ea91116222845508a610ec7c547df8fbe2e9244dd35d27a222560c194608f6354ac3d8432190fa0c821efc9a907bd173e44d916c88970d6cb28443d889626142e7843c91271cdc53e488d865e0cd418e8cf4910f22745d0487d8666298a420c58f11f120de30594a6902b32cc3468cc28fbf1f7c65586911ab11f7e347868d194d112e4c287df089610cc7c547df9f0610fc8c34707a37646dc35f91ac86e70dcc47e46038b7a0d9c0ec81dd136a512a2f8c427290e18c401145e186661ccc1d58ce88bb313a427881048aa7167448d452f8e365e22290d2a926c624b2289c33305f5133e1d3831b1399127e1d9833b07220a4c24484cf282d0f6e1da83910526)))) (q (q (ReplayFast.packedGroup 6 0x1a3462f406980d2007a21ec73b001d10de4aa801e8163095c058441792ba1d5437481ff08f226c211fc63900ba08fa1e1c3c3143e12cc7b042b989720ae4ad1412d825a032c0628e7a825b04b479180c91dd109ceb2a82732d9a3ec2204c3771e610fbe13883ee87eb0fd45f6826b18450fd6133827118fd0fbe13a825b19410fb63478af087cf15f42bc934b0a4a0c3a125c8150d1e092a1dec12f0779041e083846f003d0f1e7b581ab223d0ef60948f34876f20dc2074387800249d4a19848f119d0d1620b801e864311849fb42fb8f765d4c10642e58bde104a0e1ca7b067215a44fc81eb03850b3e26492528573032c0628ff4855722341904273818202f4778422788da111400f41f98bde10420eac05b2781073e13582fa831311a421e801e82ef0d7c00f413f87da007a088d439144903b603a887e81cb0e6c2fe40a1803e1514677401f803e0392031c4d92f1d007e392801f00c62adc0508b992e2e2d3c81e80e32b1a2e3c0888b9701da2e6c49692a90c5e0edc3cf83912ae601ec1c7933301022e2c58f813f05260cdc3a9871511962c0c19a80671b5504fe49692a90c5e16f43cf813f02224c84bc4888b113e225c4d980b52c3504fe49692a90c5e0edc3cf83910e1e0a5c16982cf204e0f541f19673115104462cc871b067a25348f2834481db1ee400f8063156e02845cc958d171e5c5c5a79573071e1c940768b95266602045c58b1f09b20a0448a864b136903b60508b99003e018c55b957300f603b459c95ab113e2c7a076c26301da2d9412e8b0281db02845cc8063156e007cb8b8b4f072240f40718293066e1454a498b0302e2207419a8067039d028600f8063156e02845a787b3171e03a4ac08b1f2be205045c540a1803e018c55b8387285a039c2ca813f171657c40408b1e803f007c5a7872501421674a6b87b3031102865cc8725014224b4954862f0b7a03b400f880711d2018c55b88110de22d3c5c68111122a4ac427494790ea22d940bb89010da22ce405a81a509c62c0a0bbc4e907221e7c0318ab7172a137c44c8959092a123c58f870d1396233c1ea88888143201c4748063156e2e6440880a1003e2d3c5cb8b03066a019c3b787771efa3e9c7ce83370cd24e82088c0a104e503b60508b9700c62adc5cc9471171d028600f8b4f01da044419e878b0f22028419e839113f22c0c03381770526050cb0b41778a2e22c44cb41118e3607e2076c0d902ee0e4419e80ed16ca1d3c149878f07ce0a44af0862d02224a24250866282ef007c5a740ed93361c943fe8881173607540b684a117162ce46498b8c803f089c0bb801f01da201c47487fd108647740318ab717322e545c882ab17362514b3e889916ca2ce458f833b138d0aae0bb87251002007c5c88063156e039c3fc874916ca22c418b813100ce2c0a113c177003e4a941134273877a2e5a00fc063156e200441e801f16ca09cc5cb89890e4a1bc437c83f5173109ce4cd801f16ca03b40eac7fd23ba2e545cd970b1719007e39285bb01da0a7c0bb833b0e9e1e2c3c78605003e166c13985790afa13a4aca975a803f0cec3a7878f0f1618141d9829f101a1d3c3c7878b0c0a0ae400f84df1229007e00f89dd0e5506265cb8551171d05de5cb8725100e23a40318ab7241a56545cc40ed80c62adc40388e90e4a03b41e381d5031216ec274817704e70cec3a7890d0f1d06260ea83c701da1c9414f880310f6018c1398b9702860cec58f8b8d2b962e2c26c95871452591c0c4840901325b7c00d811529a21862139c063156e5c641e341d583aa089e1e387a501b207e629e8b8e83ab0a7c03181030e4a0aac07681d502860cec0b685f1013e3f140978ee883ab018c55b83c7100e23a40bbd20d172d03b61e380ed0f4a2d9439287fd1716210c0b6890701b225145cd40ed80c62adc3d28b650e4a0a7c400883d0ffa210c23f89890de21be45cb8507009e0a7c031859903aa03b42dd97890d721c1c07f85d502ed03b65cd80ed01b10756496890113361cbc06c82e516710606041973282fb5cf4ba840e5803e2de2031c01f16f2055c392401f803e2e6c9b8827301ca1ac4b4080630c9a5a041138063972e04f4139817d0752039413b8333079221548ef81d503022e640fc817b169e151c448855b00c62e321d1c9150e7d07e60728b9903f22c7a139d68107464dc2136c5470e7d05f60be8b3881cb5a0423280e5120e2e520c0cb9912762e3a072c0e5172e060455b833302fa2ce45c583a904be44345cc859318ce55e45058b8f10b22d3cae987f300f65b2c5c6418181ca2e5c0be8b8b2c9e1ffc42a8823140d03969b88465172a5a042cf87490b7a0efc2e480e50b6a4ed20bec01f173605f4b408901172a09b41bf8181173219ecaf795ab17162adc139822710aa2e5c8ef87a72aea23645a78b8f0de224fc1dec547172106060be968112022e5413683bd0b7a0e8c92387cf0f9a2adc5a7862f0d4211d45c585dd172e060421b8b8e82fb2c7cb408465120252c40be8ab711460a34b408b95173209dc1c1827310aa20ec8ef8a551716089c57a8097172e038c1999575171e574ca60417d960605f45cb968108ca24045ca8277121e21643f18b8d098a2334908417d88ca5a04a588901172a09dc5cc84cf0732165c1df94fb09da0fbc0be83a72b422c0c03d8600899f) (ReplayFast.packedGroup 6 0x9760c88158810f06440438951173d021e584819116fe1d94a588b250b3a443455e8087248a2d520aec25d03222dfc58495b110a647740ae425d84ba2c943b294b10eca16f40c88b7f16122efc5e183832b6221548ef94db173e0bec5e0892b0a890bee3b281fb115e14fc5dd425d8322079c1458bbf0fb22c220c8c191178656543b2419196120974592806703221d9417d8bbf062a2eec1988bc502ae240455e856104510cc63b287a51782055c55e96332b5e0acc3fe91dd2d4e51ac59f888316d50c563b282fb177e097459285bb062a19fcac38b9e862b2c943b281571b662af217dc25d164a155c3b2425d8eca0974aca8bc284bb0bec5df819117821d940ab8abd2e562d54b888b9f06622f14584864104ea0cd4033831516d6097459f827b1edd0cc6584819117820bec5df8641066a1d942de831516d624ac2714315866e18a48be42fb9612019c3b2828105f6240405a8561167e096c78342fb8eca055c55e94b117860a041c98b0900ce06445e08bc52e562d543258b6b1ede096c59f970d175a23bca3941918eca2c24198959517860bec5b5833b02ae2af40c88b250cf619fc5df8b9f09b2019cb1986f12dd62eb425f8f9483231d940ab8abd0e922f1419d959517860e4c4e38b3f032223bc3ff84c12e2e2d5217dcb0905f60cf4033968685f70b5c3b283312b2a2f0c5848b5505f62c940b9867b0cfe2efc5cf84d902da09a45dd811709850bee5848b55062a0cc43b28bad05f60d145df8275098a138c26a87dc89c72c2403382d70a9e1f647ce827b28be16bc59f434585ae2c243b284d902da24dc5dd811700d612fc0868f3485f72eb4584831505ae1d94aca8bc3173e164c33c8bbf0502271417d8b3f016a054427142fb85020e4c3b28157076a076417d8abc86630cc43288bc286631d941988b6b0e920cec0ab8bc5157a37d446e91dd1b662c944e38191167d0cc63b28b0906622f140ab92a903f62af45dd8df511ca21ec5d68181173e22bc03593ad068a3e322abc1572b562af2198cb090eca155c5df8bad06621d946fa88dd11ca477443d946b03022eec0b68b9e8aaf09d46bc8bac8663055c55e43198eca0c641988b6b0e922f022aac4bb108d0e3e0bc849a871b0e3c1c68aac8aa7135495944818c5e114222dc53904e22492218c3992b410fbe2cc848086d316ec1b4949484c710c41f7826317f110c61f78c2887f310c41fc441d8862107220dc4310835007e22d801e889f113c00f454f8c86007a226c44d003d01ae035801e80cb019400f44c7898e007a25fc4bf003d15162ab801e89a3134400f44498892007a22ac455003d14fe2a2801e8887110c00f44418882007a21fc43f003d10ee21d801e886b10d400f44338866007a22cc459003d115e22b801e88a7114c00f452d8c7e007a25cc27d0971073e1bf81ce86eb0cbcb764309866e0c221a8c27d06a10dce1ba83728a2b1b3c44d42af8b7e0aba286c4d714d1141e2dd8942864318ac19044fd8c5a155227bcc9d130113b61b1883e899f154c03044b9877223fa14ec365053912d629681a68967064c46544b1832621b2248c32f064b0c9418d8c0488f75dfc08344718c0e297a18fc015063d11a62a5872c87e31dd439f43698b3216ec29d84e92f1218d42869265001226ca156c73f0f6a03620fdc74713360ab40fd8749114253ec1f88469120e0da4a23935d221a1cac19f878a88d30fc4238910d08d111c60fd85bf07e2167c2e48749133616d2234c1fb29f62284156874708d2007c0c1878706d2293a234c1fb0b7e0fc42cf85c90862137a1f8c99b02b10da60fd94f906d253ec45085bf0e8e0fc42cc890509d24d743d84447888e007a232c4b50abe12c2156c2ad00c10ef6a10835f877a23aa16dd31509d2203a169d5e10f110ab63a382ad1316060c450862708f653ec9ba42cb85960b4c81582d920b50b4e16d84fc8597408482242ad855a16fc2cd85c9115e007c3a3899b29f611eca7c836506b60a24297836911421e7c165878702b20c3457a957d0922283c1af85830a4a5ad2156c747133653ec23d94f906ca0d6c144836711420ab4165878f08ca476450742cb8306189c3318719114d0ab6a7c836706b60d9423d94fb18261d242df846905a60b2c3c289e923b243f4156909302563da2234d4f906b60d9423d88a10e8e119438a88950f1d119616187870306189c94843db8a9e007a0d4d24303521eba1b7c73f29ca03620f8c74112ed044e0ec8393076a0de207fc6710b0502be53381130f21003600680af01fe044e235822709aa42d207fc0d7085e016c3c7833b022502be3c8833b067a0dba006c0af0cba197c9ad877f0306055c006874f05fa178c2a583b301ae03fc1c8864b059a585c4e381f1016e1604adb400d82ae003408b89f70b3224542318a08815f02bc19d833d0f0a0dbe0ab800d820600342cc88f0815f055c2328469014602bc1da815708ca11a4081878d0f1616eca1f80091ac24c1c1b7872307b64b6c2be856f0b02236a234c91508c224121b7c6570cba064cba6927f060e25f4081973906de202c33693bc88cb152c23240af8cae58b43c5943f0306197c06b8157015e118402d925b022a0ecc3448470815f10c405a80af016e11fc2c5846888ff28b457d4469a0f2410c83292d120ad119606b811702ae122407f4445989e)) (q (ReplayFast.packedGroup 6 0x9646ea8c95048605aa050c1f704d6079414a80a107b63092050c275063a33cc0b680a0852b0aac192871b03ee07941888295227a15c4ac389d6852b0c940fb82ab0e360a540f28311080e0ea41f4852f05a2513417d88d306610ea607d815883ef0aac19281e5062207dc38d83a924ea0b442388790875351e41c741f784d60f6c0fb831d18490e3e29f873e84d709c412f826b04ee0aac19281e504a20c6c6ea8be717ee306c0ec8399071e13642e380790a7e0f6c39f8a0903ed0e3e15583250732076412882fb06a257a412186da864b0c5c1388324862f1cc46088317180d0e362c8978885b306bc16c8c1104ee306a1c0c4db04d10d5e7c384351f190d167ce844d1f0d0cc612893f524ea5c1426c940704a90cb677984351de90cae5808277161d0c6618c905f089a418a18cc4350882418218acf9d08823e32134c26904ee09c4587426984d22e0a17dc25113bd0b2e15289011869098e376875e81db1664274949501da160a12ac9bd04c5076e0ed825518e6099c601425584aa096c5f942c99f1a146c7d341479306051c3998d08854b0a94138827504ce320a152c2a504de09dc5f442a5934230a2140c893183a1cec636427f80760622134c275160108a6328825104d6097c13885c117de2ffc62e8ad32c92317c1c0807b01065d2c26c8c4083ef305c1388cec833b067413b827118b1067668e82751849064640c841c82fb16ec4674173829205f20aac04d05c223520a3c7371305050e3e2851d0b9d03362f79224815b136c37a408587d242d408340398a965b7c4a3400f8006055c042800307aa13642cd80cd000609fc1408085001e11fc01c84d90daa02b4b6f9289096902b69fa838e8073136428a80ad27ea00e424d40ad8b3602b4066d6470b9102b6b6f92c720d1003e0018157010a000c4838085000613642cd9783001e1bcc06c400f810a09fc05a80ad2f060a041288517028e03345af8be3176e2d24597800f0e5e1cec24f8b74819b02b4066815515fa050c5584155819a09fc14080852f0602d40a3851704a20e4419e81552dbe074c1848173033a0644165931b021a050c8148afb160e1a5458a41d3822e152c7fd8a4a82ab09fc05a80cd0a2e09440aa811702e602047d5810d0323050c57f4173955e2aec563843d15650336140838d04fe02b41288b1915f22c5c5918aad1662019c2cb80cd00f6055458d831d06ad05561c88085000613642cd828104fe0ecc14987610939051e1288155028e05cc57c8335130d05ce0c8814302e506465578abb29022b1a0a3cb2d15862c440a1c067045103be9fa93ba815b051c1c48143010a0a04001978304fe055c1ea80ef015a2d1c5968ac303222c42056c27f05020214bc180030286051c0ab83d501de136414f8269065a02d488580ad206503be05a84d913ce1be4529829f0a8e036448a8727010e040c0779099203e0cac23f417395f62c54a408b0682ab2d245978bdf17c6253c5db4147810a0a0400184d9053e09a4bc1827f04a22c4c5978329144202d441088388287000c0ab8281010a5e0c00184d90286051c14f8269053e2b145898b2f14e62dd4073817306520cec844939f1fb1051e042800302da13640a1978305020a7c13482d7022e03640868b1303ee2cba0a1c14302aa074c042800302da051c08b978301b20a941d6828f100a043404282810006136414f826903ee055c55542a587122bfc0b9815703222aca0fbc17306520f548594155810a000c0b684d9028e045c0a1978301b20a0414f826904fe2bec59a817300ce043479541478286000c13f825102ae055457d8aaf02e60ca407385970102051a0aac00302ae0cec3a48143010a0a0426c829f04d209440aa8aab14a6134a0aac1d30712165c04097630ffa200c416882703ee05cc58a94d5160d050e0429783000605b406c82810a7a14fc4248b248007050c14080030502050c0ad80850b520e541ea829f02aa134c2f9425387aa0fa20c8c08104a658c4ad7414380c21bea042c1910502050c04285b1013e09fc05a847f0be63b9c23f80b50b62027c1528fb709b601a2152c4bd160d06460338281028602142d884e6810b0a040ab8061092e055c140806107aa1abc04285f3054a019cbb78f428287050c0ab871c82872c1414085a7173a019c0a180ab04a22ae4b5786511751050e13f8b3a80731f6c01c93bb08f20262044c0610942050c19e82810f1a0d94b2186dd0726055c46f9477075e02242cc871b0f221e2c32981910e0e3394164419189b205b498d86da81130224031819084bb14fc06c41918e9622d41f4416b8d3212c20aec4d10a5a0eea043c25d173e05740b58bc5175a06445bf876512022cfc1d48b090632021c5e1838304e20f0442c87f32bf105ae0b58685010e2f0c0c88b7f07062c2419782fa82d706445bf8b09010e2f0c12e8b9f02d62f1413895ef164a019c0ae8f6f04fa2cfc2f08bac82d71d940ae85bd00322dac3e4872f12022cfc0c88b7f010e2f0c1c18b090ac205aa17dc877175909760c88b7f16121d940ae8087178609c417d8bc5075657b442991dd04ba2f04a4b816d177509760438bc303222dfc3b2825d161209c417d8bc52bda214c8ee83ab00ce057426c838302da2eec42785b716d61f04ac38bad10961a545928b3f03862d5413481731e990bee3b2890702b9) (q (ReplayFast.packedGroup 6 0x7641dc839f0eb2055c317863d0ebe568416588612e0a0e040bb417180061fac2cf81370b761764a9589fb0eba248c352401180060d241dc81d9049e05c406b92e50022513423c817d0aa6013a0b8c3b906160c141b8829901e203b4431815b0cce0a320adc7bd000503b600185bb01d905360ab8349026e07641dc839f0eb24d443f4815b060a0dc4078800302ae0d241cf95a110c25c14a2c94790e7e151c0a68b1082b70ee40ad8667009e000c97280d702ae4d440ec813702be3fec52c944d0026089c0bb824f253a1714280415ba5ca035c0ab935103b2056c0afc003073e167c2ec89710425056e1cf81d914b22664109415782ae000a0a8c5cd0742071c0f44113869e021a06ec10727ea43f2030c0092761000e0af815b03ee018406e800303423dba030c06101ba057c001811302b605442c487a90be6096c82741518f761e6a030c15f0226056c1d9954b0726018406e8003134602d40b8817f03b2227c3ac92950bd2015cb92820d0c1e0622089c15b02be552c03080dd0006044c0af85f30dfa07dc06e800302a25acc3d444a582d621aa0fbc15703ed05c60b884e0888b003c0ac4139827604e4012424d888a3162125c24b04990d161a28459089e4642223c4550876111c7bf449189223ad422c8db6892311542298dba85f7154404342cd8cd60cec1d983910e360a4c325894d05f603f42448791059a1d344e794050922178c4e385810a2a56da250c00f11bd127e29e8086871b437428f91a28067127453c849b03fe11dc019877a83c3136404f800f02d6054c1968ef928da0924303840b14be18b40f08665071a0fc2115c22b138d12660ec89490489125e25b816b00d22172248d6430965123653a84128893140ca1b40ff80ee03fa21ec0d10fee324a18bc491062d10ce247803f0a025772200c6270cce198ca3180db080110762a282e686af0d5c221844f23110556311815487eb0fd47c0844323090fd622783f4880b4d2ca434401804615949ae43f5886a3e221f9ca5f0a020f5e2e983cf8662004c93243558b1e0d521ddc5ff05b50ec6588851316290eb61c183f287532f8ca5e8bde874712ec4ca87ad0d950c1e217924f060d0e5632e8400871342dc79b81ab21850e069d694870fa10d662dd936113d61dea1a0cb1d0a9a2e0a03bc0770b0506a62ef85d30351051e0a385ac86631754203847c81d703a40758ab086570cac8c784551f0d0cae223844f1f290c963a7868885f70ce438d975c85b307ec1a0428d862a110c14642cbab72025c45b88bb0d4d0a7613795be81e307641dc884d01e10a562478500851b3e3422c919e84e30e4c91a426786b64d5a12cc4a3094a415a114d0cd0a3a45320b8c4dd02d7136c0b5800f02e259ec2f941f780ce17ca0bfc3b9143105c60b584db02e205fc0d081bf876a15020d0c5f304ce1aba0b8c4db02e21a7c0bf417189b605c40bfc7a904b617ca089c89f072a1eec0ec8091022608340c3829d0bae347a0b8c4db02d612dc26b868502e209441ac815b00c20ed41ca83d70622443437d848d0dfa17cc14787c304ce036435781a1113e076494a8d61076208320b8c15b00c20ed4128839507ae0c448868a2f0dee05fc3dd81d90226083414681710df61c7424c8593071248b20bfc6f700c205fc35782670b8616cc2d586f90e2505fe33e82670d8905ae26d815e827f16eca91412d8b3213bcbc4409bab360992029c05301360e040af405380a6057a050c8450a3e146c86d40938142147c28d902480a7026c12882fb0126014c1a388df054a09542dd938511c2076419f8399068e16ec49a87831256172408396bd0b3e101496c821081270bec04d82510e7e014c1a3812d027e14f4049819c827f094404d82fb00a60d1c09681bf067e0cac470877d05825d0a096c65f12262674113405385f6014c470835e8143419c28e902a812712dc04d8053064a094419f834710d60a9412a81d901260b048ec40938b3215a4abd406f82920fa2029c05304a212dc15c82fb0192032c04d82ab10d606fc77682d91dd6270c0964053814205ac05080530556079409f4053814212dc04982fb00de014c3eb802480a7032c25b82fb0136014c02b8f31044e3dcc0ac851d012e1cfc165813f0b7628ac1e7416babbe05fa049c09302b104fe04d825111be0a92050c13f0192032c25b82fb014204b409489c31dd504fe25b825105f60ae4050d30f04b1026e12880a102d601a404d82fb03ee04fc15c8f75287a3dc422484331eee504c7b9413f827e131c114413f83ee05ac13883db027d09c61ed8d188453026c0348f94827f04fc0fb80a10452067209fc33f052a07dc04d816b00d20e6c4b4833104e20e8c7c0813f16090e8e198827102d6131c25f8c3e866305ac04d8295067e07dc1cd896900d20e8c1988f80874705ac0fb8b7b027f04fc0434331898e12fc68b41f783ee0a5614a832580c20cfa14ac09b02d601a40508f75098e12fc3d1425991c20fa20fbc09b0a7e0e8a04dc16b04b20d1c0fb826b067e0e3c6b6871b0b32094429788d714121c1c23882bf01360a941fa86d70b62054a135c3db010d096603480a11ef9090ea0886cd049107de26e816b82be09a460c8251014213640b5833f0572079604b815882d7136412883e30db6189c0b58665068e5a320b5c25109b21b6c1f1862705f6) (ReplayFast.packedGroup 6 0xf5c030926a87af1034214804f09d2083410484910b060f5c2078a5f00120fba206d293081610342e99563044d0ede29f83b707ea089c0709292876f0364361839707ea0edc3db854b2e850fd622383f48a9b315439d8c148a8344dc838821f236114ee1bd85e90ce50f2e33385eb0a220f2a0cac7d51026065229bc56b033114be5be84c51705078ea9581e287df08241f78491001625aa296c1050276484a242cac3174e12145da452187562f6c4818bb68a2b10541a844f389d213ca06ecc3501b9144e10684fe8a23181406d878a859b121c5d24003859a000a250c4a1000500ce019800283c3078400144018802000a1acc3590005141e92380028a035e6c00140ef81de000a031c063000502b6056800289f31dec00143ef87de000a279d3bf000505f60be8002827f04fc001412d825a000a0e1c1c3000508fe11f8002801b0034001436986d2000a1dbc3b7000505b60b68002815f02bc00142218442000a277c92b00050ab6156800289cf15a400144e38f26000a270c6b9000513764db800289b7141c00144d98e0e000a26bc935000513569c2800289a7180c00143e387c6000a261c5210005060e0c18002898322f400144bb915e000a011c023000512cea518002896313e4001446b8a76000a08cc119000510b6a258002861b0c3400143e59202000a1d0c90700050e064af800286fb1d240014371925a000a1a8c90500050c5ea3c800282a7054c001430baf12000a17fd78f00050bd656d800285db5e2c00142cbab0e000a153d32100050a66970800284f34be4001425b8f6a000a11dd2a9000508362dd80028413166400141f78b7a000a0d0c4d90005066e26a80028333172400141878b8e000a0bfc5c5000505362cf8002820b166c00140f1a6fe493c12440e1922a000a06bc62b07c9033e42f800280df2cc4ad58be28023000c09b81d9073e055c00880cf01e2035cbc5860d00de0ee43ac819905320a9c1bc857b220203841818e952dae179a037c33f022e01ba06bc0f1019e00440ab839f026e3fec0a6834901ae4d8418b810481af0e7c0ec80d701e204dc00882ff02ae05341a480cf1ff61cfc927815f8bce050a06bc157029a0e7c09b837106d6035a0a6c01102ae068419f839f03b204dc0a682ec820b1cfc022817f028503c607881570022065c18b833f0336016402e80cf0e7e0e7c09b8187014a050c39a876929b21e8411840f1802201640ab8197067e0fa2067c0030022055c1cf80cf2f1603c40cb8059067e0292078c0030c1a267c2788358819f000c00880cf0012017402c85d90ef5033e06781d90c1a03c40af810481e30e7c067860d03b203c206bc34903b20de42f38e94819f004400a84f101ae033c43481f705ea07a20fbc0030b7614c2067c0030b7618dc31c8536814b4d441f44011814a21c400881f7260e4b94067815703b24d440af41f7814a07a64bd812f0dc1071e5bd86791705063e00e8b9c819f029401a801102ae0e7c09b818f0fd62bd40c381170e7e071c067810d0b4a01545ba8b7704ee24ba0c7c011022e055c39f80a5073e04dc1f48187031e033c0e3c1c700ce2c0457e805306fa2c520e3c06715fd063e008811702ae1cfc01a839f110e04342d28b7513e224f403787e916e1061e001856502ff536443340cf862e3cc2052c01102ae0cfa045c05f2d623cf202fc12b024e421a022c73f022e1d8c0a14035a962000a008c00300220e7c2cf9242802300440ab80350692179c38840358006004457a839f2f16022c2cf891b077207643a480350b76267c4d8874f0a6627cc210849900ae279413e824f09be518c083403580060e7c0088af52f1601ec0ec83b902ae00d4b92825104fa01140bb806701a61fc43f991df10b256c45c38b4d16f6488c5c140458c76011402f80cf014a093c3428b01161e1b2446191df160a2954589405f960a133458740458fe2477c5828b01162629545874035873e004457a81570772076409b80352e0a083413e8045071e117402f817782ee12f42668bb282ef2e942628b9c80bf5d0c52c829906f236e40958e1c808b00d4b828017000604dc0ec839f02ae0ee40088af50b3e00d4b82978b0116083413e82270e7e0a342e2876b12360b5c10b817706f20a640bf860d00de011447e805f25d608ec32782790c2a063a0bfc0030e920ee47d9824f253a489420984ff05d21e420bbce270256372a01ac1570e7e0e7c09b81d907721d6401a835102d614fa01ac0030e9200442cf891b073e5e2c1dc8157030e00d40b8c46b02ed00d6001839f03b25e2c045820d020e04dc1dc8759006a39bc127403580060e7c2e2873f15ea5e2c0f386310b9605c426f89b9002a016c27983e909ea14443c08017006a147c09190ae806b00d485d4091848e2674122401183b20e7c0488010806b00d486c4011802205fc0d0c1a102ae4d440ec89ec83432184a1f8790806b00d4a0a418f831e17e49629682830f07641048187244a091a0bfc1d9073e04dc0bf801125d6055c9a889ed286a21843c3417f82ae05361cf81d9000205320b8d267085a05da0a6d351042500460ec839f0022024604880f1807a084a008c15706920ee41cf8137002203c49728371060900460ab8349029a04dc1cf87eb012e004490a823b02e21cfc079817f061629640ad853e82ff000c04b87eb026e))))) (q (q (q (ReplayFast.packedGroup 6 0xe4c108818706e60c64291948685bf05ac0d080691dce060411d815883032eac0418ac682a706842d3809f02a60564007823b147e3eba055c2df01562cec58b89bb030102ae34a80ab1f750b7e5568aaf05be2ae2030c10700c2089a180c20d01b10b86bbf8356849f0b841a284010b460d5c9b583d524de498ca08832103b2093c0f2844a85c30d143c283cb053350841ab422f820621c2101c2e7066628120eec4a920a1070e25184ab20a50636ab58bca817b021c0748206810b021421984c0810b128405e816b09ce063426a83950aea15dc0ac80852dd6242411082f105d6178c0e1814b2dc902160b584d502b2212405e866b072a197c0e185e9045e0e7c083820309021e040ee80850aee15d418082fd06f1080e0ac839f0cbe05ac08390b505da15dc2ba80bd0f1e12941019341011508be14184a4838705ac428418d817a19440c689090e9e127c06c418d8386174c0c6865f02d64a140ca868a8387063405e865f0ca205ac94281990386177c3a689090f1e0ce439541c3841a58520c6c0bd0cbe19440b5816d059614342b981591096070c11789090e56177c14d818d0772089c11f925300b60c3a117c7430e9a14ec0c641c3829a066442581c3031b0a0c36f40bd82d602f42198194824705ac1f740bd817a197c0b58123105611bc0c682cb07f61294007827d27ea08bcb23815907364d444c986d50dda17a2117c651086a20ca10ac863044d063632f816b017a048c237882b09ce0b84250818d09925824209956702b10636170865f02d602f4091846f1056139c0c682152602064cb04829908261b540cc850f047208bc2bb935485c3197c0b580bd024611bc25284352dd6176c36a41238cbe05ac484878f08e2182c1709609053206642b9812327b210d436f412385c22424305865f0f1e14ec3858122886b003c19f41238cbe048c19f42e18cbe05ac0c6c69d0da902f60b584a5001e02f41f78116817b05ac21a80b509ae194406c865f02d6111421a8471044e129400784f704a24934484860b062211e41ff95fd2c1200fc201804105c2177cba180bd0e560c342a684bd15a231040c68c2288f305ac21a890908e2111400781590506003c30582990332212c9ec833e88e3197c0b58106886b197c0b58434888b197c0b5878f086b10cc0ca931b0da910ce32f816b029a111436f40bd91ce0a8c28f80c1017a3baa213cbb5097a2e9a212cbab10622ea2207cf0b086a3c321e2cb9d01562cea032c6590ca601942b983c4881711542bd84530a3e3cda16ac20d05a90f1632986d30a6e01921d6ca3118ce2ed45a38be104be0eb2182c1930a590b8617089c1017a031c78a42e19dfe04ac7e541cf8ec618bc3af86ed060902b60d085a702a501f617084bf02ee073c03e83c5173a2ed42639471176e02b429e8bae878b01f425b8bb5010e03842a38bae80fb05dc03e800f173a1294263407d80fa05620e7cabb00fb01f40a684b7032901f60ab8b7d00fa1a1c1e28bb7006a2c8c5da8333039d0f161c1855d176901f634385b702ee19445ce8bb7098e164caf78b2300fa214c42a91dd23be52ecb33872f0e2d01f61c183ab2bda01f48d3966d04a22d4c59e810f16d10eee27586e7044106f60de8f65038a453a075c0eb010d0e7602a8bc885c312fc2638d5883ff11dc23c837b084a00920f9c20d077507c6346869115c107b6173824b20f506d61c9804304f618ccb9241b183360bfa0c5c667033657c4b8e960f0315065610681988317269c0f695f12e3a0acc2c591c082cb0a2c42d82888247003c1f1411f86d6062c2bc404d809a157a06ac17f00db10cc23840658d9e14ec1ce8282809b00c42278fa08063102c01883c50246498c8c981f1226e0594023804d036201940f981b522b250cc19189e10fb60c2c8539013084e3ccc48593ad290e184c87290710a8246fc17080d500da0652026d263226e041476a8455234a123c0aa91bf009a3ccc1b7851f21c901363118ed5041a160c29290e505c2013440b888f023e1cf48539387236507c68c9840b00620f1476a977f24d60024aee817d091e038206dc20d03e211dc0ff80db06f5102e01883c51daa464c1f9c429041a0fcc26e800b0012499438285d3081613fc26c43c59d8a3a6c3038744824700c47c28f970c0e18ac0919563081d048e08286071b7e3b54bbf926b041a0024208817d091e0662018ced508b23e146df84531f2200c47cf93871e4a0f14082848f02aa46fc2c0820d0b0614940918f38878b182c1e2840f0016002421487050a2500c62298f911b7e3b5401891bf080b149c0aa8635290e0fcc932800909b90556082848f080900c62298f911b7e18ec76a86e30062041424792631eb2160428b820d070e160c0f9852502aa3ce22c0c36f1e66147c79c40318eee36fc31d8ed524ea3d1c49384f524c607cc0188f25085208341f941558eda05521f9c3f3253d15ee22984551f3515e61a489a9068d15be27496a88ad701849d88226887710ec22a8443233910ee7c6843b1f29055637181548ad34cac3c184d68acb57fcba145618a96022a2afcfa1088646822abc55f0aa6155a2afc5532369155e8dd86bb22bd154e2a986b30d8245822a9d1b70d6e45722a7d2930519126693184988923152c1f4444793de2cda1dbc4bf076e14fc39f83ef841a0f5e942819880c3) (ReplayFast.packedGroup 6 0x7bc0029295011a0562061c28b183243f204ac001002a13bc11f84b480d7005422f81b0808300540cd82ff0002005422f81050336025404783fd092600149278016800b0834b80842103262752000c015020a00040c083ff27ea0614249808f000a083421089d4800b06049fa8185040a1f6c00a815501860c8cb8282bd13c20ffc1fe8005000206dc035937f00820f8c47a833d0ece130c05b41b7811e2bd4211934d11720f340ac41ad820a1f1c1bd4185802a02ce0cd80b2830300540cd810702ab066c082862b08be18244b0413d88123dea061c0150336041c00283fd1e9e4fcc059d64709dd01ae1bd95c70309010657a8158802b00541a2801524c65dfc315820d00d6182402080190cce069c00c824e80d70b2c331404185fe005600a977f041a060200ac015008218c4059806b0c1e50cc9f9875681674e6c00493ad041a498c05982f5070e38f4a1a89e1061502ce24a85cb091e00649cd805b00124eb49318e4120d205540be936b07aa1044ad09225073206dc16c4041802a498c08280c3008202cca438f3306de04f422c897f035a16847a540b3a4c639048348495091e0064082820d26d6112c1ea81652b420d744ed85d306c605f42c1841107ce41a419f906913fe0e640ec95a101660cf420e88e68083030c247800105ea183c02081852b8e0dec31a81b3041a05f44f9934c8367041429f836e81870054082806b0c1e4fccb23819880d7498c00b4031832a521a00ad263002a00c403587970dd6498c7a78105008250cca1a89e10616521c799840b06dd00c606183eb0062498c7a78019285606cc17a8041286a2784310830b121655c42a9891c8367030ca15848f0032498c0eb8e41041e06cc48f8249041a233c6b084108367076c87e40c3a4c6075c2e9860f0c1610ac72082870492030c0aa87870839030e06190fc802b498c0eb94492ae200542ea84070c1e390487e81b30187030c15141b38c6200642a181550d4a083c1b882a4802b4e6c0048015275a083493181d7082207fc0d988ce834322cc8aa418185964d0a0a0c39d028105ae23383f482a711fc83740c9ad6a5d0c064897282031f5c6b08100828f0e4419e83b305261d3c34b832505a620320a0c763028e3cea09fc431051504f61c4851f1f3644e40d5910e8263133404196c1028103ce2f2975681af117406740d1947a07c41f68adc815b21945d740ab8a8e036203cc0790aa2151c0558209010d02ae00c8195175d01e65da808500f204f403e865104b902260428019015501f6042801901c207ec0b6840d00fa0224030801924d650842b24089810a00641fa40798ca2006403c814d0332022418040ab88f60fd2044cbb5010a14fa03cc15902ae2aea00fc4df003306840b58019003e003c0ab808900d228bc1da80ab03b20e4c24c807902e102ae04f85a71df2364c220844d1dea0fcc7794089803e00640ab81a102d654dc055889f0b4e003c03480d70c7602249d88d610a7e0782055c563254e027a044c89f0b4e0cb200fc01f003205ac044834502d6498c3698242811305ac1ab401f803e00fc044401f834205ac00f842927620a32044c561003f06840b5801f09ba00ec0d0816b003e13740ac813705da0c3416e836307e6153c274830b06d20d44983813f25d9007e0bf8159029a04dc0b581a10032052c9c3929f14be1f9427480f3003e160c0b5804e803f174c2bf8331079e4d6400981df292a136c9cc837880330064044815719290066044815702d6068403484b7015a00645028b7b166e007c5c280ab087a2e2200fc16b0a890066056816b003210740d083c502d601a425b86511042164c0558a3112ae16e4af681312b9e214c42c80d312721bc48ee8875090e1f043df84ab0e5e221400f4019834202b40b58069096e03443f787f3110221640a98181042200645b9831b2b0a57645968383043b00d45ef401983ee05ac9588019055a1a1421b42118666125a0c0d57917c22e9c6498b4682a71fcc42c86510262054c1c180ab14620f041978b1482a702ac5f141318fe621643f788812bda2ea46498b48815b05ac03484b716fa02b45dc813101a21fcc42c95ed0ca22eda098c0ad17722df40d08b9d02d601a40448137096e19445db95ef0b2657b459195cf009e216442b839f0de205fc3f987f901a601ec17680e302a604c429f83db0216553c043949507e60c5a0a9c32f08fd02b625b81a1011205ac0348b7d167a2e74056853f2a9e07ec20e40ad81a21fcc42c80ad164600d45db83832af257645da837d16d102b6414910d176d02ae0fd853f055902260b581a100d2054c05a8159001e081c1e280830112027c0568eef1dfa08ec10e89570fc22c5c59e88210cfe02aa044c18702fe05640078153034205ac1c9853f07b61074aa78087011209c4274837300f213cc18f925b05a9054e0b58069016a060477381810422105405a81a102a62cec0418aae82a7068425b815305be020c5ce86950f3a119216fcab90f562aea108c18102d601a405a8f0d081e02d40b581a100d23b9c93a82111e221b4c10785a6842305ac220418182d6068403480b512da0604786821128521104788421182d6068403480b512da103c0c0cd951b2e06840b583f324da3c2c2268f1082a705ac0348ee702d606840a982df0da2083c93a83af0d9a06040fb842d02b2)) (q (ReplayFast.packedGroup 6 0x643338027005200ae0938f8c80534ec4aee848f009e5dfc10682db02fa04740928dc8804f38d4719802b21c6006400a819b004e439c01490dd0c5649b4333977f00123cf410680db119e113caee90d8805300ac87180150336110c79e40278056438c00a819b0079005679e808b002a439c01590e3004e43740b88019216a43b402390bb0052071409788c7115a202445281e7005a433434d828a808f0054873802b21c6009c0b8860f025e263c86b403d88b23cf200acf3d0056438c00c8e331c6a137c230803d04a207a4097869b05160a2402381d90f060052023d0dd21de14cc28d873e807b433479e808b005b02fc062802c805700f4015804721ba10fc79e4047809200ac02390d9096e012e935977f00120384aee40498056439c22b8f3c80573cf4277804921ce15cc08284b7044e1274015812b210d012602390d908be3cf486e8049009643ac251861f01960304063841b219a40b47e9887302f250c405a881b2176431410b81ab289d012e79e80cb01824334aaa902c808f00f41f584b705fd00de01b9775013100f679e80c71fa60304816930f011500b67e9930f2059009e79e812b210e3cf422c803d21de117486c819b00563f4c0138e331c6a07a40bf8187005a011c03590c50c36012c87686e700be4d2c224858280bf024c03a805e80d700f491f90ee805701b401590c5249e3cf422c819b08ba00f4877852300d6061c0a4850b116901b60a4863b020e3cf4871845700da030c1fd95ff0206495487493c1131643bc35f86d50ee206146c2406d9e7a4c3c060902c80573cf422c8f3d0372186c0cd845d21b200ac02590ed00d707a41628172807b1184873845d21b217dc79e802b0336185c3b8808b007a3f4c01b80472d0622b492083f909ea01aa023ce33038a07340dc81cb2176435c86290cd00ba068a01ec45d08c2439c0458f3d1c6601b402381c5039a06e40e590bb21ae4314866803d0345011e23090e702fe117486c808b0c2e1cbc79e802b009643b402390c5249e26b429881e9005a0b142ec40479e7a00ac2fb86170ee25a0c45586ab009643b404580472716360c06282d703d21a6c162833e80db57d402fc0b9205900b6036846121ce117486c85f71e7a00ac0cd81e900be00647198e350016002401b803d1fa642ec0e28093015a160c87786170ee2012cb4190ed115a0b142818809020600b4452815727de4332056d34b24a9024e00c929d21d643a435982cc80db38cc71a8f3d089e116486c90e700da022a046d1bf23721acc8e1406b829222d202cc73f2f1a0362020c57d0ddd00560ac839f13190016082820d082d00060008015000a06cc0cd815b02d6089c303809300b2288c33094e1035e06dc4fa8347015a01ac9fa90ff078e010417d824a80d70d1cb4880b503ca25e202cc0010366066c113801502d6181c32b800500b202cc0b5828b27ea069a02cc1b3033600540828059032a1cfa02cc001002a00140d9819b044e05ac303815112fa0ffc046830300b255844e4810f0516306403590ff03820ae494a83c2821f06cc0cd8001044e195c00a816b0c0e02ce0a08158811b000400a80050366066c113816b0c0e05444be809302b604140c595c7016e08d4046853d033902360b5808d0166043cb82418b851630649fa808c82a3195c0cd935b0ad24cac39f81590212050604b81ac82130a2c60c8a6a815b0954b4882a4812712ec0d9400580020014022c0190875001600c8105032a000404283a1002a001401cc2ab068e0112002c08500020064113865502d6181c002815b002a00e40848f67059600640ac93510736212c48b40398596000400c816b07fe266400a80850bce0d241d082270caa1d7c3038005092614ec082836f02b2050c425962d0506054200ac001020a00540d9819b02d6181c056808507421954bc1800f000a0dec0ca895301b21b6c3af8157016a19bc04981170072192c1c988e2815b06f40d98001033605ac1ff80150c0e056c27781570aee02b44be97830282045c0c581c98206022a0c5c33d03d105061d9818b0f1a0e44149814083170cec1d981571332040c39583e90f160c0c17e815107a6050699a9645050902b60d98001002a066c0b583ff037a13bc0fb8157015a045c314818b0072591a056c16b0c0e53840a0862900ce02b20a0c999096902b60a08f3d015a13147ca41bd8366030e0cd80c2836706cc1068015059607cc1354015800200520ddc1bd221506de0d783470692066c0828dd505120ee414991f70aea06620d7c067036e00040cd8f7d03ae288c47c85e7035e0a2414581bb140636d42518dc0837736e46db884c835f06bc0dd87990a6a3d9427e82b08377128c35e8f62835f3dac0dd81c9035e3d247cc84fd1eb5075e19783351a3506de155966e83630cbc19a8b848127024c2a382e6830b151c29e8d7a83030b442f34155893e1cfa06ec4f106b1030e08281948167065439f8a6514d50256299873e811b43fc4c281c11ec61474797406b9ec6146c7b6404184920ee4123836d03be483c1934015844e066c1464001802a00040594005820a0dec23b861080030054000809500d601040cd80050506041c1fe85e90da90016000809500d6010400a819b020e0ff436c85e903de0372000c015033601ac0008041012a041c24983fd2bfa0414061924f00ba) (q (ReplayFast.packedGroup 6 0x53407295d30016132c0328049032500ee042802f06920e6c00d8005024600e40238013003200c494a804b013a00ec0b5404b803213241f2951d0996064c06680498cb60622017c0050032006c26480850246011c01c80130062012401780ef0022037c2a48fb30096045206fc0050072011c01780ef00221cfc018814d01be057a077c1370736505c7fd81d309da5102024c0050032006c26480850246011c1f286e526ce098c0c9804907361924b0b4049810a00141f281230032006c26482630ebe011c01c8013006204dc00886db00924154120823d0eb2053c4bc404b80325aac4bc4049829a00147d981151ff60c0c133916280370214091803900260064025801b0692179c02486cf044d00be2c383de8037001413e8047007200c40a683e500320e6c00d802f01bf045406dcffb22c500be149839b026e01e4002801907be08d4017823080370e6c09b86e500361ca40a98917013a4c8c13f401b8016006c0e8404b810a048c0238039002600c409b800507ca006411682331f664a541ef80db0dca012c1a482b726aa0afcae982c5091a047c0c4404b810a00141f2801920aa27d413140478e7e00c403c800507ca00641a382ab0ec605441408b05097a45da01cc137000a00641ad836706d60ee44c682ab00a608dc11c80488027048c0428031000a0f9400c801304fa3534023804b2ba600e41a485e7032e0f7ca5f81cf0092098c32a8214809700c4004801913a101160188079000a0f9400c8045010e019c06f84bd1f29011e0188005002609f46a6800902463ecc04280310032089c4e886cf2ba60d24025401382460214018800507ca0064264804700a60f5c2ba80ef1f660be400989af1a9a043a077c01907ae15d40028053032e1cfc1f283df04c626bc60c8228802700c40048065000a02140918053032e004c09b80191f66120c133865b04ca35344bc406580320b92029c73f000a0f941a382ab022e1d8c029914906ee431a023c0190db500e600283e5007100c60b68030808b00141f28c19027e2c42018c03107c61cfc00287eb006201e400c83d7008a011c60c82291f6629c2023c45f14510116002891f008900c60a6801902f215c42b9820d008e0214015808901de01943c78031044d03be04280190bae177c2f2849d09c64d440b14047800a1fac00c81790ae603bc0238143047e005c0bc820d221a00143f5817c8287011c00c8226808f05e4106873f000a1fac00c857301de15d40a18251221a053409b80790d9e00b424e8a290a1a19540a7933d0a76011c0c38181053608c40c281ab02dd061e00c8347055601220c2c7d3225d060681a910a82fb1cfc128816f800a0f9458095d50761050e00c83d70032591c94a8057041a3ecc39f80050fd615cc0778a290aea5554116941b046608dc8868137044e181c341814f06f205bc0a1804482c716449bb4143810a0fec2bc930b0302050a017c02f1d8505865ef95ef174d054e0a680e4800b0584056808502c605f40028b8902c202b4042817d000a05840ac8153221a02b4042816300322f8c58a83ad00022f1427583fb2d264d4424d417d83622c041998b10800b05f40b0815902a64434056808502c6375405a8079000a2c04000931929722cda002c5b9000a06141a68b490d2a097c105418590ee1a545a440058706178443b8c9515f60b1c1d696f72b1600040438b35000a1cfa0bec17d02c2056488680ad010a058c03c8957094e12a44108a0504060e0c96e4005ad5a03e40024153830a061c05a801902a5061e03c8185097a2c120c2c079030a05f4056808502c206c425e8b7b0a72214c8ee9485167506160be816300f212f45d5417d815a02140b18161016a006483783ef12ae0b9c39f8c952b1628120bcc01907ad058e0b09285003212c20b0c019001e1912031c3fb00c505461a382ab0ec6045c033813c827f2c04ac58b14821f0064ae983490bce0ae206fcba7084a2dea06dc2ed061a0d2447940c581be4daa02ac0d902ea221c02a810d13e224f45ba40c1805602140bb80db020e089cba1823f216a278402c82a301820ce42828afe8183041c04281772e86089c062815901822f4414580df80220a22062c1570189036e015808512de030c0bb40c582060c7c28492550f0d030660c801104a902ce09f833e805700ac059828c805700ac7998028805702cc05680bf041a04140cc804f00520d14292848f0056160a05fc4df00c102ce3c28783015a02cc0f980592efe01a416440b38f0602b4200802307b200b426f80010f0a1004014942106ae577401f80691f4a3e8c79484fb049902b600c802c81330a640144093813e5b7c106803723f613a40ad8a6d12b2107c182407596e20df45ee406d822e5bc406f80ce80d715bc27c405f8c4a0642026d721123257ea025c5e7009301e40249169038645d2024c25903ba45aa023c8c91f1900f63f080d8805300a4016c43b0656012c01691a908aa3e72016c45908a63e52015cdc908b23b32014c029068a0064027802701164e1c01f853f07b6151409380591f3a0c546e48fa5041a0e1c20285f51e9a3e9c3c38531262a01340b081630c2e1b8c6bd8d7f0bb219d414f8702805300a420a835701164e1c01f95dd0a0214fc02c4029804e00ac014800924d900a600c80290cce0b8410681e907b61e0c98a80868053) (ReplayFast.packedGroup 6 0xc5c201845d0e5a01aa001c00f001a000c01584ef010a0cec0ab811700324a941f88015802a0e74443810d15665c445ba401982ae000c19d833d001a040c018400d82ae000c19e800d02060cec00c80dd0436022a00cc00f00060f441ea8019076a00340fd802b09de021419e833b00ae5da40308533019e01b498397070afa092499a922512fa0172030c00307aa00641da8157067a003408181fb0056021419d86a311c2022a02bc00f00060f441ea8019076a055c19e800d020607ec01584ef010a0cec210841f011623843a5925d049239f499a86a48033003c0068003005613bc04281570032247405e847f00a70f1403382750262081a00cc00f016a000c015808503f602dc0ab833d001a040c277833b00321d2c02980d10fbe020c773812b1f51014e789812b203900660018157067a0724006c00f000600ac26a800d262a14043c0845d062d003600784e909aa0824001833d0056055c006892909e61e0406b400382ae000c02981e9022e4c1c00c800f09de1354104804f111221c414a8a090e590066007805309aa00640f4805709bd0176209817080a721c4029800d03d1014e0ab88712bfe000c92d80288007000c3a7878f0a22055c0028053028e198c3158351045d014e001874f0f1e014c02bc00d10e1014e002853309ae11841e5400383d221c42a5815708d2000c051404d89de00a2007c20d0ace003c1b7404b800a2f22007c00502fe012c026853f12de08340078117001a0cec3f6404d8a7e05dc24f85730231012e02585471769012e025854717b1012e007815700a61314346820d03ee01348d7820d0e661cec5b98ac300962d74073851f00ae152c39690a10a3614a484e4057841a437c0509083063e4f02029c00500a607dc5ee405383ee2ee40fb805700a62f8202bc6b1098a015c00781f7162a019c13a817f00ba2cc413d8f6480bb07dc00784c500ba2c5413a8157158e019c513808107162eac1b0800101c603a41dd808680af07dc05a80b70b16255c02b405d898a07dc02e8ac7001e2c54033827500c20e4c1cb806e80c307dc58a800f00c2018c19d804b16c205fc1948f7480c707dc58a820d179e003c08b8b77021a0c740bf83d521a1018610681f7179e003c91a811702fe068202ec157001d015e0bf906a80a708340fb8547179d012e00783b3041a15dc148848905260e4419b854b0ef1003e007820d0e7e07dc025854717c1013698491ac8097012c106826c8097003c5da8b8502b200145ec9745070601268868bde808f0b142674045803211843334041800a4d6a009c00502ed003e10685670ae2003c11f8013008201140158085008e045c7d9805b14b207547248ffb05de2644b4981652e0a11740bb81bb0492086435a8c02808f004c020804502fe00ac9c980c0808b0104009800f14ce1e441f4850902fe041a020c013001e08342b985670ae218acbbf845f24a60214230850b00b61e14052835f256605da009c20d02a9003e0bf8227001e083439f8013005b009c28e838c8027003c01381290239003e0ac802d002602141068fb3022e152c020800f13a2089c1fe8657008a1e140238af502821c2c9724047810a08347d9828b183225e49a88700808b15c40f581410516277a007c19b001e5be43c382f70f210106016801302fe119a009c20d0a96004c0bf816a802757743568012805b05fc016820d022e19aca8085712ace159c020850f02fe11b43238870808302140ad81770ae2559c1068fb302fe15b44b1403d827601da01cc159011603ec1a181e8805f2e9c1cf839b16421e9c5a8401b800a2e92009c02b0f21003e2319292801300f400485470319002608b8026800b006400283e50012003c1da801b020a004c1c983e3113e07644e38911126206d40478245105e238c4a9819509720b0c15a804d0ec60102009c01b02da0024007801302ae00640178037020225e2017c02f0063045c045402f8012004c0ab800f0032192c081802f010a00ac03e8089092207e2017c009001e192c009815701d60024007864b0026006cbc1872702ae040c1598009001e006484a90a301963c9a00dc01b000a00241da8157001e027c4b681d9045606fca8492950489006e004800f00325d2a009c01901c200bc00d80d9015a018c2a38013084e3e52017c01901c2021429f83f080371f8400440138032038406c854700ce2c42004c1590062004c0a6801b001200642b5816b032a11ea00dc013006201e400c806124d60eda009c039002602140178349000a0d1c00d827d00620f9402d84230842353407b873f2ba64d9ca7f804480730214017834706920a4c1cd8005003609f40098031029a048c9299255064e036c52c402f8026021400c802f07de00e201dd2690b0500e600283b9249e00e47d981d510160c1a01cd24f000a0ee41f283df20aa18d4131402f80260214155800507ca006401787d700ae4a54b78835f12ea0fbc39f8763018e04f2017c085055600640918117014a09ca00dc013029a001400d802f0026021400283e500b6108c02e842101e2014c1dc81cf07bd00be0098085006200141a38349077200bc02e842101221cfc0ec8d4d0a0e574c022402f802600140a6801b803206541674013810a00c409b8005024600e40098047003600bc1a4839b00924a5401d804b013501261cd80190992)))) (q (q (ReplayFast.packedGroup 6 0x2d1c1bc86912d4100a60008015176a131400b800302f62d74008828f02360b9c03489648043000400a8bb517be000c1df801f0e7e04dc00b82770cf600845b9887d11da0d5442a808723be01e446c86f1062e123c02d40218cf613143ad8a250d0a0a7401088c10ab615642c78881095a1454043401f8a2e000c1df80170082066c1c74017802e00540018001174e2dcc00f83a7158624f40244017802a000c0008277077e005c1498ba7003e2b0c0148bdf00c200745968a3311462942014c015174e007c5618017073612ca00fc0150002000c23a9711043a2cb200bc017002a2e9c00f821c8047475c5da401f802a000c0008277003a5c4451980111585005e00a800100062e9c59684752bde012456140158002000c07280150046010401484b7003e118c00b80af10e1005e13b83110792214c8ee804f02160efc00b88e1013209dc18883c910ae1fe442991dd077e00ec062806706ea116c1cd80e30055005e17983392e0a005a014c277077e00a4013846308ba07a40458311029242d41e494ff10aa477c01681fb06fa1cfc44e810d044900b601f802d26be1404a1d8413016602142ab4041809a000a015c07b05d9008e001804d0006000407280150082013c015802304ee0efc0b8842f0f0e1e3c18883c910a6477402882f306720314b5d803a80a309dc18883c910a6477408b9307083e50d49458017802e00ee01d8b06809f07ec1be81168083039425b8003000207a40138277077e049c6e58f6f013e0efc035806300220c441e488590fe6034c03d830d0582021201ac0d117c500b6013873f045201ac0318089002255dc02a402380560efc32e804f009a12dc01181e9008200b404a4023830609dc1df8051022e238405c897d013201ac01a805d0c7609dc18d91c7023a21649ac87e300461b2204ccf6f128204ac9a8909680a3197432b819305ae027c7b7914d0fb204bc8a5811d05e609840289122809f00ac1df846101bd00ae268801f068a0d5c01583bc809b0efc06f401581ca000c02683bf01be023c015804f026e005404c80d510e1027e031809f00d503969b88002807b04ec907961a802b00ac14693790f1d00160028014801f003c01e40c5800a031202ac00500a9037e00783d681bb003c29640db801e078a06cc00f0529035e002844681a3001429040cf800a071a066c0050681032e00780fe818f003c1b940b1800a02c2060c00f034902fe0028834817b003c4f940bb800a247205cc00f2ed102de007952a8167001491240ad801e1f3a054c0050d49029e00286a8814b00145ed40a1800a2e0a041c00516b501fe007858280ef00145954075800a2b02039c00f033101be7ce90750172405a01dd6411629008e34295b6800f003c918803a8003000c0118005000e08045958075087221548ef8001174a17b4ae2910d158100060028007165601d421c885523be214c8ee820100de0efc9b98ac1221a01dc5ed8bdd0b725204a5d87c1168a1cbc3428073010e0d3c2c78b5b2eee0e6c378806b00da00042eb85df2c320a5c39f80f12c2e39240414073800a01dc5ee837f077e01fc5b8884f0e7e235c1a884e908d62d6ca4482210de201ca03fc66b000201b203ac00507560e9c03a4007877e05640028007123a02d403b858b2d3d01de00281fb06fa01da003c00503ce085c0448011000e2f740fd8077822e0e740134007800a2dc4abb8bdb11da21548ef887910a622048ee87e707061e541d3806f12ce0efcb2f91f30b7251ac397861d0e721a4c39f88d7010e163c47d96670bf610642e88473097a001c2578415019e14cc27288e11c061632003c0a702ce04d405380a9000e04cc03f848a804700145ec4003800a008c03b800317b101de03b8158811304dc0504077800a008c0ab8b828047008c0ab8b8500ee02b405980a5011102ce8868168814b055c03b80112aee0292056c02302ae2e1405680b3002205ec5808087000214f4b0c873e816700140118157170a01dc5c48b7d0d1a14bc8868b1d170e09bc01083130b1e021c3358001160102b60ab8077011300145c48b370d1e02d4502969e80ef0df40fd811702ea009a011c15900062b0c0118b2d2b561f845ef40238fc2000c5da84c517be12140448077016a0b9c011906e81130014001808900062f845ef848507262ed4561827b2e1a23bcb85921b16e61cbc1ee8b5d11ee039c04396370de24f840008b10811302d405b81ec804700140cd8667004501de0078371254218bc4e380770ece4a2c0264077800a271c269839306e21e7c3eb804310ce4bac37696f1011201da02ec00516e22da45bb8b6700ba2dd2052c00516fa2e1c5c48b8300ba2dea04fc137013d017634685b908e6017415040a396ba044c5ef40a18dfe004204fc84d0021026e002841f0c5602fa049c1490125016e08284b080470a34026842f00b64e6c011409180c60eba026c00f0099023e00784ee8103066c0404089818600a200ac5170029021600280b2810700140844081833e045a019c1050065017e36181a88013000c004405180a2017a03ec00504d101e6104868080ef000c153406f80f22eca036c005161d01ae002828a80cb00149e74063800a0a22030c1611709017634684cd0cf221bc05d88c5069648ba02bc94107aa07a2018c50106a21cb44df89d88033114406b400d8616) (ReplayFast.packedGroup 5 0x824009846b05de0ba4065401385e20bac0654003802e000400183330036146442a91df10a6477413b802b011e004c39f83a92b1629545d54013802e000401f801b0056000c06f833309d2004c00c80fb0292007c18b845d08c60d4427c8f5322fa1ddc8c1401f8002005c01f84e9003600ac06f808f0666146442a91df04121bc445f80f30152007c3739459005a095c46c8034803f0004274820906a202f4230808d0ee23b3c003806e8033005c00082770056004c04783330a3221643f982ed061613cc03d845d01a61fd4045887106a20bdcb9a89f10c5e008409590ab0956427a009c01709d20e6c0a5830b09e622fc079801880070004199801b0a3221643f1885523be00fc13b802b003e000c009801d0046052cb564023802e0e6c1cf835b04ae1b1c34287cb029604b2009c017099a052c0a78381005e2ea2001c03f000603ec015808b00260514b568a5902b5004e01f80032ba6004c09b801d022201e200ec26d0001004e0008017007e000cae9807b0666006c13b802b003e04dc10480130fea151c01c8687260e020403c84e900e250e404e801d06ca02b200ec79f026e09dc45180cb10420f141d2801c8027000401f83330036007c28c88590fc61314009817b004a2eda001c001000609b2010c277031e2eda001c0010666006c13b803f0056007c09b851910b21f8c10484e900061d6c51283510d0a18c405b80a70022008436386c904ae18ec0cd802322e1000e0008333003609dc001801700220d0c035914a8007000400b8343007e13a4199801b0056007c28c885523be0304026800301025a4c97a81490065000e06b80b50026414c0019124809b000400b83430666006c28c885523be00ac0cd80d7016a44ac82e80039042087c001401f800200fc2a383e10d0d006e00d895b221a01d200dc001009a006c01f801f0a89013600080a512b601d419995ef0b2601dc026808300221be466580bf103d0136000803f12b601d4ae9807b066601b4033845b009312dc06f403b99e200ea020c7ab16f900fe17d8000807709bc58e402d818e084a015c545000100a641281fc804b000400f815d0cf62c8a00fc3fb003e0fec0cd89fd2d25000e50280030789008e00b879f09d24bd4b5680dd01f20abc0fa402180260fecb56801fa6a209e200bc76b000100562748209013610841bd80db0049000e13b83832915000600183bf02b2443400a8003002e000413b8bdf17c20e0c011401780060efc00f873f256200540108b2d073e005c57a809700062f7c1c18bb5077e007c39f879f026e000413b8b7310fa0e9c476885310aa20b441d8029014622dc04889ab05ce)) (q (ReplayFast.packedGroup 4 0x5c0028009020613a40708209063e000c92d850108d618d47f3800f04764e6c00380c302e6015a007c017063e040cb9a866909c20c5c00684d902720362004c1570005001600181570006003c0158009066e0b140238059011e045c0024009801e000c00f95ff1ff6002400e80368013005c007802b002a066c0018391003e57fc7fd800911a2122432583091fda04841198dcc802b000c007801f2bfe3fec00e8017001e007c45a80032bfe3fec00a825b00365e3200fc0010f6602aa00eca390612002200dc05f00124d9c24440158b4e02c47e88efb024a3fe2007c02b018600fc07080f501fa003c280842108ba04e418b870f0e420052007c0030186003c19b83d513861d2c4a0400f8002000c01f80e10186038c00784630a12007451c801b016a405200ec0010126169c7fb401b800628e423f80530175003e27480fd000608241c883170576003c92d9489017a01940b8400f80060ecc4d883f7001d004600086510155000e00f800316f6006c4ad8ab5007e007438f8b4d07c22e24010801100822cda010cb7b01422c7401d80cd070a2df4462855506a600a4461401b8036007e047802a803701f401f800312b62ad40b48b7d00022e1c5bd8593019e02841718b370022574c03d83a30c822c02001c15900924434001401989d2) (q (ReplayFast.packedGroup 3 0x10c11180ec800f000c00383d512810026002887100160024001800107aa23844bc400b80120014001825301910026001800502ae00244b6929500021d2c12989de801304140394001800600041ea80068003000400b8009000600fc1048005000e0f44039802b033628bc2a3836f06160aa400c400980060cdc003c871000b0014004800708d2000400181e907aa151c384804a800f00042a280170002000c00380050012040c27480e104120c7c061800d02e6003c396800b1ac200f43f080f30062250423e852b008a0f5403f8d0d00dd003e00792312c35003e23580c3000613a410481e9004e0f443b98012800f) (ReplayFast.packedGroup 1 0x1800502ae0004004803f002213cc185860b0016001c24a942b0e961402005c017002200fc001800111c202d43eb8d6108d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32940 : (runProg 6 (evenMask 217) (s32940,get4 s32940 0) p32940).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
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
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [12] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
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
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h44 h64 h68 h72 h76 h79 h80 h84 h103 h108 h118 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32940 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3454,Z6995,(R u1 Z3 1)⟩,⟨Z1122,Z4513,Z1122,Z1122⟩,⟨Z1752,(R Z5335 u84 84),Z1752,Z1752⟩,⟨(R u49 Z2531 49),Z6160,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3680,Z7177,(R u8 Z261 8)⟩,⟨Z1242,Z4660,Z1242,Z1242⟩,⟨Z1936,Z5459,Z1936,Z1936⟩,⟨Z2755,Z6496,Z2755,Z2755⟩⟩,⟨⟨(R Z507 u76 76),(R Z4126 u84 84),Z7516,(R Z507 u76 76)⟩,⟨Z1405,(R (R (R Z5197 u15 15) u79 79) u84 84),Z1405,Z1405⟩,⟨Z2171,Z5694,Z2171,Z2171⟩,⟨Z2969,(R (R (R Z6730 u64 64) u68 68) u128 128),Z2969,Z2969⟩⟩,⟨⟨(R Z930 u84 84),(R Z4254 u84 84),(R (R Z7729 u64 64) u128 128),(R Z930 u84 84)⟩,⟨(R u29 Z1503 29),(R (R Z5262 u15 15) u79 79),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2326 109),Z5851,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3082,(R Z6840 u68 68),Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3525,Z7055,(R u65 Z31 65)⟩,⟨Z1169,Z4547,Z1169,Z1169⟩,⟨Z1800,(R Z5363 u84 84),Z1800,Z1800⟩,⟨(R u49 Z2589 49),(R Z6216 u118 118),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z298,Z3767,Z7268,Z298⟩,⟨Z1316,Z4716,Z1316,Z1316⟩,⟨(R Z1976 u118 118),Z5538,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2828,Z6564,Z2828,Z2828⟩⟩,⟨⟨(R u12 Z568 12),Z4182,Z7576,(R u12 Z568 12)⟩,⟨(R u12 Z1423 12),(R (R Z5213 u15 15) u79 79),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨Z2209,Z5744,Z2209,Z2209⟩,⟨Z2992,(R Z6753 u68 68),Z2992,Z2992⟩⟩,⟨⟨(R Z985 u84 84),(R Z4294 u84 84),(R (R (R Z7790 u64 64) u118 118) u128 128),(R Z985 u84 84)⟩,⟨(R u93 Z1535 93),(R (R Z5279 u15 15) u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2360 109),(R Z5974 u68 68),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R (R Z6877 u64 64) u68 68) u118 118) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3569,Z7101,(R u65 Z71 65)⟩,⟨Z1193,Z4587,Z1193,Z1193⟩,⟨(R u44 Z1826 44),(R Z5383 u84 84),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2646,Z6378,Z2646,Z2646⟩⟩,⟨⟨(R u8 Z360 8),Z3826,Z7323,(R u8 Z360 8)⟩,⟨Z1347,(R (R Z5069 u15 15) u79 79),Z1347,Z1347⟩,⟨Z2038,Z5584,Z2038,Z2038⟩,⟨Z2853,(R (R Z6625 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4211 u15 15) u79 79),(R (R Z7632 u64 64) u128 128),(R Z693 u16 16)⟩,⟨(R Z1461 u84 84),(R (R Z5229 u15 15) u79 79),(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u44 Z2248 44),Z5773,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3028,(R Z6794 u68 68),Z3028,Z3028⟩⟩,⟨⟨Z1003,Z4336,(R (R Z7850 u64 64) u128 128),Z1003⟩,⟨(R Z1627 u16 16),(R (R Z5295 u15 15) u79 79),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2435,(R Z6016 u68 68),Z2435,Z2435⟩,⟨(R Z3235 u64 64),Z6903,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3632,Z7131,(R u12 (R u8 Z146 8) 12)⟩,⟨Z1210,Z4620,Z1210,Z1210⟩,⟨Z1850,(R Z5404 u84 84),Z1850,Z1850⟩,⟨(R Z2676 u84 84),Z6444,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨Z455,Z3875,Z7375,Z455⟩,⟨Z1380,Z5114,Z1380,Z1380⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5627 u103 103),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2893,(R (R Z6706 u64 64) u128 128),Z2893,Z2893⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4234 u15 15) u79 79),(R (R Z7684 u64 64) u128 128),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1487 93),(R (R Z5246 u15 15) u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2305 45),Z5808,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3047,(R Z6818 u68 68),Z3047,Z3047⟩⟩,⟨⟨(R u93 Z1083 93),Z4434,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5311 u15 15) u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2513 113),Z6072,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3331,Z6962,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,Z7007,(R u65 Z19 65)⟩,⟨Z1133,Z4519,Z1133,Z1133⟩,⟨Z1756,(R Z5342 u84 84),Z1756,Z1756⟩,⟨(R u113 Z2552 113),Z6170,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z272,Z3733,Z7204,Z272⟩,⟨(R (R Z1252 u72 72) u84 84),Z4671,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z1945,Z5469,Z1945,Z1945⟩,⟨Z2793,Z6512,Z2793,Z2793⟩⟩,⟨⟨(R Z511 u76 76),Z4140,Z7537,(R Z511 u76 76)⟩,⟨Z1409,(R (R (R Z5201 u15 15) u79 79) u84 84),Z1409,Z1409⟩,⟨Z2182,Z5704,Z2182,Z2182⟩,⟨Z2975,(R Z6737 u68 68),Z2975,Z2975⟩⟩,⟨⟨Z934,(R Z4262 u84 84),(R (R Z7740 u64 64) u128 128),Z934⟩,⟨(R u29 Z1507 29),(R (R Z5267 u15 15) u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2332 45),Z5859,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3100 u128 128),(R Z6848 u68 68),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3533,Z7064,(R u1 Z38 1)⟩,⟨Z1173,(R Z4559 u103 103),Z1173,Z1173⟩,⟨(R Z1813 u103 103),(R Z5369 u84 84),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2603 113),Z6238,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z307 8),Z3774,(R (R Z7282 u64 64) u128 128),(R u8 Z307 8)⟩,⟨Z1323,Z4732,Z1323,Z1323⟩,⟨Z1987,Z5555,Z1987,Z1987⟩,⟨(R Z2836 u103 103),Z6580,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),(R (R (R Z4192 u15 15) u79 79) u84 84),(R Z7583 u118 118),(R u44 (R u12 Z575 12) 44)⟩,⟨(R u12 Z1427 12),(R (R Z5217 u15 15) u79 79),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2233,Z5754,Z2233,Z2233⟩,⟨Z2996,(R (R (R Z6763 u64 64) u68 68) u128 128),Z2996,Z2996⟩⟩,⟨⟨Z991,(R Z4306 u84 84),(R (R Z7807 u64 64) u128 128),Z991⟩,⟨(R u29 Z1555 29),(R (R Z5283 u15 15) u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2364 109),(R Z5984 u68 68),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3181 u64 64),Z6884,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3591,Z7107,(R u1 Z92 1)⟩,⟨Z1197,Z4595,Z1197,Z1197⟩,⟨Z1830,(R Z5387 u84 84),Z1830,Z1830⟩,⟨Z2650,Z6402,Z2650,Z2650⟩⟩,⟨⟨(R u8 Z369 8),Z3831,Z7335,(R u8 Z369 8)⟩,⟨Z1353,(R Z5073 u84 84),Z1353,Z1353⟩,⟨Z2044,Z5588,Z2044,Z2044⟩,⟨(R Z2865 u64 64),Z6664,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4216 u15 15) u79 79),Z7641,(R u80 Z708 80)⟩,⟨(R (R Z1465 u76 76) u84 84),(R (R Z5233 u15 15) u79 79),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u44 Z2253 44),Z5778,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3032,(R Z6802 u68 68),Z3032,Z3032⟩⟩,⟨⟨Z1007,Z4354,Z1007,Z1007⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z5299 u15 15) u79 79),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R (R Z6026 u64 64) u68 68) u128 128),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R Z3258 u128 128),Z6914,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3639,(R Z7147 u118 118),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1214,(R Z4628 u103 103),Z1214,Z1214⟩,⟨(R Z1867 u68 68),(R Z5410 u84 84),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R Z2680 u84 84),Z6456,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R u12 Z472 12),Z3879,(R (R (R Z7391 u64 64) u118 118) u128 128),(R u12 Z472 12)⟩,⟨Z1389,Z5138,Z1389,Z1389⟩,⟨(R u109 Z2110 109),Z5648,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2927 113),(R Z6714 u68 68),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4238 u15 15) u79 79),Z7697,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1491 93),(R (R (R Z5250 u15 15) u79 79) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2314 109),(R Z5824 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3051,(R (R Z6824 u68 68) u118 118),Z3051,Z3051⟩⟩,⟨⟨Z1096,Z4444,Z1096,Z1096⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5316 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2517 113),Z6092,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3341,Z6973,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,(R (R Z7015 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R Z1145 u118 118),Z4527,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1762,(R Z5352 u84 84),Z1762,Z1762⟩,⟨(R Z2574 u118 118),Z6186,(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨Z290,Z3756,Z7227,Z290⟩,⟨(R u29 Z1266 29),Z4680,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1954,Z5493,Z1954,Z1954⟩,⟨Z2797,Z6528,Z2797,Z2797⟩⟩,⟨⟨Z558,Z4152,(R (R Z7556 u64 64) u128 128),Z558⟩,⟨Z1413,(R (R (R Z5205 u15 15) u79 79) u84 84),Z1413,Z1413⟩,⟨(R Z2186 u108 108),Z5711,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2983,(R Z6742 u68 68),Z2983,Z2983⟩⟩,⟨⟨Z959,(R Z4274 u84 84),(R (R Z7758 u64 64) u128 128),Z959⟩,⟨(R u93 Z1527 93),(R (R Z5271 u15 15) u79 79),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2336 45),(R Z5954 u68 68),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R (R Z3104 u108 108) u128 128),(R (R Z6858 u68 68) u118 118),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3540,Z7083,(R u1 Z43 1)⟩,⟨Z1179,Z4568,Z1179,Z1179⟩,⟨Z1818,(R Z5375 u84 84),Z1818,Z1818⟩,⟨(R u113 Z2613 113),(R Z6276 u118 118),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3800,Z7307,(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1330,(R (R Z5060 u15 15) u79 79),Z1330,Z1330⟩,⟨Z2000,(R Z5562 u103 103),Z2000,Z2000⟩,⟨Z2840,(R (R Z6598 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4199 u15 15) u79 79),Z7606,(R (R u12 Z586 12) u16 16)⟩,⟨Z1431,(R (R Z5221 u15 15) u79 79),Z1431,Z1431⟩,⟨(R Z2238 u108 108),(R Z5764 u103 103),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3000,(R Z6768 u68 68),Z3000,Z3000⟩⟩,⟨⟨Z995,Z4314,(R Z7833 u118 118),Z995⟩,⟨(R u29 Z1568 29),(R (R (R Z5287 u15 15) u79 79) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2384 45),(R Z5992 u68 68),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R (R Z3206 u118 118) u128 128),Z6890,(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3613,Z7119,(R u1 Z104 1)⟩,⟨Z1201,Z4604,Z1201,Z1201⟩,⟨Z1834,(R (R Z5392 u84 84) u103 103),Z1834,Z1834⟩,⟨Z2654,Z6412,Z2654,Z2654⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3854,Z7345,(R (R u8 Z378 8) u16 16)⟩,⟨Z1357,(R Z5079 u84 84),Z1357,Z1357⟩,⟨(R u8 Z2049 8),Z5605,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2876,(R Z6676 u118 118),Z2876,Z2876⟩⟩,⟨⟨(R u80 Z712 80),(R (R (R Z4222 u15 15) u79 79) u103 103),(R Z7662 u118 118),(R u80 Z712 80)⟩,⟨(R u29 Z1473 29),(R (R Z5238 u15 15) u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u44 (R u12 Z2258 12) 44),Z5788,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z3037,(R Z6807 u68 68),Z3037,Z3037⟩⟩,⟨⟨Z1042,Z4384,Z1042,Z1042⟩,⟨(R u80 Z1644 80),(R (R Z5303 u15 15) u79 79),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2505 49),Z6038,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3263,(R Z6927 u118 118),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3649,(R Z7158 u118 118),(R u65 Z227 65)⟩,⟨(R u8 Z1218 8),(R Z4640 u103 103),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1871,Z5426,Z1871,Z1871⟩,⟨(R u113 Z2726 113),Z6472,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z491,Z3883,Z7489,Z491⟩,⟨Z1393,(R Z5171 u103 103),Z1393,Z1393⟩,⟨(R u109 Z2122 109),Z5658,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2946,(R Z6720 u68 68),Z2946,Z2946⟩⟩,⟨⟨Z883,(R (R Z4243 u15 15) u79 79),Z7706,Z883⟩,⟨(R u93 Z1495 93),(R (R Z5254 u15 15) u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2318 109),(R Z5834 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u44 Z3060 44),(R Z6829 u68 68),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨Z1108,Z4463,Z1108,Z1108⟩,⟨Z1730,(R Z5322 u84 84),Z1730,Z1730⟩,⟨Z2522,Z6105,Z2522,Z2522⟩,⟨Z3393,Z6980,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3505,(R (R (R Z7030 u64 64) u118 118) u128 128),(R u65 Z27 65)⟩,⟨Z1154,Z4538,Z1154,Z1154⟩,⟨Z1784,(R Z5358 u84 84),Z1784,Z1784⟩,⟨(R u49 Z2578 49),Z6198,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3762,Z7245,(R Z294 u72 72)⟩,⟨(R u93 Z1292 93),Z4700,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1972,Z5523,Z1972,Z1972⟩,⟨Z2817,Z6540,Z2817,Z2817⟩⟩,⟨⟨(R Z562 u76 76),Z4162,Z7567,(R Z562 u76 76)⟩,⟨Z1418,(R (R Z5209 u15 15) u79 79),Z1418,Z1418⟩,⟨(R u44 Z2191 44),Z5718,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z2987,(R Z6748 u68 68),Z2987,Z2987⟩⟩,⟨⟨Z980,(R (R Z4284 u84 84) u103 103),(R Z7771 u118 118),Z980⟩,⟨(R u93 Z1531 93),(R (R Z5275 u15 15) u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2356 109),(R Z5962 u68 68),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6870 u68 68),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3563,Z7091,(R u65 Z67 65)⟩,⟨Z1183,Z4579,Z1183,Z1183⟩,⟨Z1822,(R Z5379 u84 84),Z1822,Z1822⟩,⟨(R u113 Z2617 113),Z6354,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3814,Z7318,(R u8 Z354 8)⟩,⟨Z1341,(R (R Z5064 u15 15) u79 79),Z1341,Z1341⟩,⟨Z2032,Z5576,Z2032,Z2032⟩,⟨Z2846,(R Z6612 u118 118),Z2846,Z2846⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4204 u15 15) u79 79),Z7621,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1443,(R (R Z5225 u15 15) u79 79),Z1443,Z1443⟩,⟨(R u44 Z2243 44),Z5769,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3012,(R (R Z6774 u68 68) u118 118),Z3012,Z3012⟩⟩,⟨⟨Z999,Z4326,(R (R Z7842 u64 64) u128 128),Z999⟩,⟨(R u93 Z1590 93),(R (R (R Z5291 u15 15) u79 79) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2396 45),(R Z6000 u68 68),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3211,(R Z6896 u118 118),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3617,Z7125,(R u65 Z128 65)⟩,⟨Z1206,Z4611,Z1206,Z1206⟩,⟨(R u44 Z1838 44),(R Z5399 u84 84),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2665,Z6428,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z440 65),Z3866,(R (R Z7361 u64 64) u128 128),(R u65 Z440 65)⟩,⟨Z1368,Z5091,Z1368,Z1368⟩,⟨Z2070,Z5612,Z2070,Z2070⟩,⟨(R Z2889 u118 118),Z6692,(R Z2889 u118 118),(R Z2889 u118 118)⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R (R Z4227 u15 15) u79 79),(R Z7673 u118 118),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1483 29),(R (R Z5242 u15 15) u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2297 45),(R Z5795 u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3043,(R (R Z6813 u68 68) u118 118),Z3043,Z3043⟩⟩,⟨⟨(R u93 Z1070 93),Z4418,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1659,(R (R Z5307 u15 15) u79 79),Z1659,Z1659⟩,⟨(R u113 Z2509 113),Z6060,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3325,Z6948,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z244,Z3672,Z7168,Z244⟩,⟨Z1223,Z4651,Z1223,Z1223⟩,⟨(R u109 Z1906 109),Z5438,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2748,Z6488,Z2748,Z2748⟩⟩,⟨⟨Z503,Z3946,(R (R Z7500 u64 64) u128 128),Z503⟩,⟨Z1400,(R (R (R Z5193 u15 15) u79 79) u84 84),Z1400,Z1400⟩,⟨(R u44 Z2151 44),Z5666,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2959,(R Z6725 u68 68),Z2959,Z2959⟩⟩,⟨⟨Z908,(R (R Z4248 u15 15) u79 79),(R (R Z7711 u64 64) u128 128),Z908⟩,⟨(R u93 Z1499 93),(R (R Z5258 u15 15) u79 79),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2322 109),Z5844,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3067,(R (R Z6834 u68 68) u118 118),Z3067,Z3067⟩⟩,⟨⟨Z1117,Z4488,Z1117,Z1117⟩,⟨Z1736,(R Z5329 u84 84),Z1736,Z1736⟩,⟨(R u49 Z2526 49),Z6132,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3434,(R Z6987 u118 118),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3455,(R (R Z7000 u64 64) u128 128),(R u1 Z6 1)⟩,⟨Z1124,Z4514,Z1124,Z1124⟩,⟨Z1753,(R Z5336 u84 84),Z1753,Z1753⟩,⟨(R u49 Z2532 49),(R (R Z6165 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3682,Z7180,(R u8 Z262 8)⟩,⟨(R (R Z1248 u72 72) u84 84),Z4663,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1937,Z5460,Z1937,Z1937⟩,⟨Z2757,Z6500,Z2757,Z2757⟩⟩,⟨⟨(R Z508 u76 76),Z4130,(R (R Z7521 u64 64) u128 128),(R Z508 u76 76)⟩,⟨Z1406,(R (R (R Z5198 u15 15) u79 79) u84 84),Z1406,Z1406⟩,⟨Z2172,Z5695,Z2172,Z2172⟩,⟨Z2970,(R Z6734 u68 68),Z2970,Z2970⟩⟩,⟨⟨(R Z931 u84 84),(R Z4256 u84 84),(R (R Z7731 u64 64) u128 128),(R Z931 u84 84)⟩,⟨(R u29 Z1504 29),(R (R Z5264 u15 15) u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2328 109),Z5852,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3087,(R Z6842 u68 68),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3527,Z7057,(R u65 Z32 65)⟩,⟨Z1170,Z4550,Z1170,Z1170⟩,⟨Z1801,(R Z5364 u84 84),Z1801,Z1801⟩,⟨(R u49 Z2590 49),Z6220,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3769,Z7269,(R Z299 u72 72)⟩,⟨Z1317,Z4723,Z1317,Z1317⟩,⟨Z1983,Z5541,Z1983,Z1983⟩,⟨Z2831,(R (R Z6566 u64 64) u128 128),Z2831,Z2831⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4184,(R (R Z7577 u64 64) u128 128),(R u44 (R u12 Z569 12) 44)⟩,⟨Z1424,(R (R (R Z5214 u15 15) u79 79) u103 103),Z1424,Z1424⟩,⟨Z2229,Z5745,Z2229,Z2229⟩,⟨Z2993,(R Z6756 u68 68),Z2993,Z2993⟩⟩,⟨⟨(R Z986 u84 84),(R Z4298 u84 84),(R (R Z7796 u64 64) u128 128),(R Z986 u84 84)⟩,⟨(R u93 Z1536 93),(R (R Z5280 u15 15) u79 79),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2361 109),(R Z5978 u68 68),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z6880 u64 64) u68 68) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨Z88,Z3572,Z7103,Z88⟩,⟨Z1194,Z4588,Z1194,Z1194⟩,⟨(R u44 Z1827 44),(R Z5384 u84 84),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2647,Z6392,Z2647,Z2647⟩⟩,⟨⟨(R u8 Z363 8),Z3827,Z7326,(R u8 Z363 8)⟩,⟨Z1348,(R (R Z5070 u15 15) u79 79),Z1348,Z1348⟩,⟨(R u8 Z2039 8),Z5585,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2856,(R (R Z6628 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4212 u15 15) u79 79),Z7634,(R Z694 u16 16)⟩,⟨(R Z1462 u76 76),(R (R Z5230 u15 15) u79 79),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u44 (R u12 Z2249 12) 44),Z5775,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3029,(R Z6795 u68 68),Z3029,Z3029⟩⟩,⟨⟨Z1004,(R Z4339 u103 103),(R (R Z7851 u64 64) u128 128),Z1004⟩,⟨(R Z1628 u64 64),(R (R Z5296 u15 15) u79 79),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6020 u68 68),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3237,Z6905,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3633,Z7139,(R u12 (R u8 Z152 8) 12)⟩,⟨(R u8 Z1211 8),(R Z4623 u103 103),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1856,(R Z5405 u84 84),Z1856,Z1856⟩,⟨(R Z2677 u84 84),(R (R Z6446 u64 64) u128 128),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z459,Z3876,(R (R Z7376 u64 64) u128 128),Z459⟩,⟨Z1382,Z5116,Z1382,Z1382⟩,⟨(R (R Z2081 u72 72) u103 103),Z5637,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u49 Z2895 49),(R (R Z6708 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4235 u15 15) u79 79),(R (R Z7686 u64 64) u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1488 93),(R (R Z5247 u15 15) u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2310 45),Z5809,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3048,(R Z6820 u68 68),Z3048,Z3048⟩⟩,⟨⟨(R u93 Z1088 93),Z4435,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5312 u15 15) u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2514 113),Z6078,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3335,(R Z6966 u118 118),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,(R (R Z7008 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1142,Z4520,Z1142,Z1142⟩,⟨Z1759,(R Z5345 u84 84),Z1759,Z1759⟩,⟨(R u113 Z2556 113),Z6180,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z281,Z3735,(R Z7210 u118 118),Z281⟩,⟨(R (R Z1253 u72 72) u84 84),Z4672,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z1946,Z5471,Z1946,Z1946⟩,⟨Z2794,(R Z6516 u118 118),Z2794,Z2794⟩⟩,⟨⟨Z512,Z4144,(R (R Z7545 u64 64) u128 128),Z512⟩,⟨Z1410,(R (R (R Z5202 u15 15) u79 79) u84 84),Z1410,Z1410⟩,⟨(R Z2183 u108 108),Z5708,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2976,(R Z6738 u68 68),Z2976,Z2976⟩⟩,⟨⟨Z936,(R Z4266 u84 84),Z7742,Z936⟩,⟨(R u29 Z1508 29),(R (R Z5268 u15 15) u79 79),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2333 45),Z5864,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z6850 u68 68),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3534,Z7066,(R u1 Z39 1)⟩,⟨Z1175,(R Z4560 u103 103),Z1175,Z1175⟩,⟨(R Z1814 u103 103),(R Z5370 u84 84),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2604 113),Z6246,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3793,(R (R Z7289 u64 64) u128 128),(R u8 Z310 8)⟩,⟨Z1327,(R (R (R Z5057 u15 15) u79 79) u84 84),Z1327,Z1327⟩,⟨Z1996,Z5558,Z1996,Z1996⟩,⟨(R Z2837 u103 103),Z6588,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R (R Z4194 u15 15) u79 79),(R (R Z7587 u64 64) u128 128),(R u44 (R u12 Z580 12) 44)⟩,⟨Z1428,(R (R Z5218 u15 15) u79 79),Z1428,Z1428⟩,⟨Z2235,Z5757,Z2235,Z2235⟩,⟨Z2997,(R Z6765 u68 68),Z2997,Z2997⟩⟩,⟨⟨Z992,(R Z4308 u84 84),(R (R (R Z7811 u64 64) u118 118) u128 128),Z992⟩,⟨(R u29 Z1557 29),(R (R Z5284 u15 15) u79 79),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2365 109),(R Z5986 u68 68),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3182 u64 64),Z6885,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3594,Z7110,(R u1 Z101 1)⟩,⟨Z1198,Z4596,Z1198,Z1198⟩,⟨Z1831,(R Z5388 u84 84),Z1831,Z1831⟩,⟨Z2651,Z6404,Z2651,Z2651⟩⟩,⟨⟨(R u8 Z372 8),Z3843,Z7341,(R u8 Z372 8)⟩,⟨Z1354,(R Z5075 u84 84),Z1354,Z1354⟩,⟨(R u8 Z2045 8),Z5593,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R Z2866 u64 64),Z6668,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z4218 u15 15) u79 79),(R (R Z7642 u64 64) u128 128),(R u80 Z709 80)⟩,⟨(R u29 Z1468 29),(R (R Z5234 u15 15) u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u44 Z2254 44),Z5779,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3033,(R Z6804 u68 68),Z3033,Z3033⟩⟩,⟨⟨Z1008,Z4356,Z1008,Z1008⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z5300 u15 15) u79 79),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2490 49),(R (R (R Z6028 u64 64) u68 68) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3259 u128 128),Z6915,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3641,Z7148,(R u8 Z160 8)⟩,⟨(R u8 Z1215 8),(R Z4632 u103 103),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z5413 u84 84),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u49 Z2682 49),Z6460,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u12 Z475 12),Z3880,(R (R Z7394 u64 64) u128 128),(R u12 Z475 12)⟩,⟨Z1390,Z5148,Z1390,Z1390⟩,⟨(R u109 Z2115 109),Z5653,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2933 113),(R Z6715 u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4239 u15 15) u79 79),Z7701,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1492 93),(R (R Z5251 u15 15) u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2315 109),(R Z5827 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3052,(R Z6825 u68 68),Z3052,Z3052⟩⟩,⟨⟨Z1102,Z4452,Z1102,Z1102⟩,⟨Z1712,(R Z5317 u84 84),Z1712,Z1712⟩,⟨(R u113 Z2518 113),Z6096,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3373,Z6974,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,(R Z7022 u118 118),(R u65 Z24 65)⟩,⟨(R Z1146 u118 118),Z4528,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1763,(R Z5353 u84 84),Z1763,Z1763⟩,⟨Z2575,Z6188,Z2575,Z2575⟩⟩,⟨⟨Z291,Z3758,(R Z7233 u118 118),Z291⟩,⟨(R u93 Z1281 93),Z4684,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1957,Z5499,Z1957,Z1957⟩,⟨Z2801,(R (R Z6530 u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4154,(R (R (R Z7560 u64 64) u118 118) u128 128),(R (R Z559 u76 76) u79 79)⟩,⟨Z1414,(R (R (R Z5206 u15 15) u79 79) u84 84),Z1414,Z1414⟩,⟨Z2187,Z5715,Z2187,Z2187⟩,⟨Z2984,(R Z6744 u68 68),Z2984,Z2984⟩⟩,⟨⟨Z960,(R Z4276 u84 84),(R (R (R Z7762 u64 64) u118 118) u128 128),Z960⟩,⟨(R u93 Z1528 93),(R (R Z5272 u15 15) u79 79),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2337 45),(R Z5956 u68 68),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3105,(R Z6861 u68 68),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3542,Z7084,(R u1 Z44 1)⟩,⟨Z1180,Z4572,Z1180,Z1180⟩,⟨Z1819,(R Z5376 u84 84),Z1819,Z1819⟩,⟨(R u113 Z2614 113),(R (R Z6290 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3810,Z7309,(R (R Z349 u72 72) u103 103)⟩,⟨Z1333,(R (R Z5061 u15 15) u79 79),Z1333,Z1333⟩,⟨Z2001,(R Z5563 u103 103),Z2001,Z2001⟩,⟨Z2841,(R (R Z6600 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4200 u15 15) u79 79),Z7608,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u12 Z1432 12),(R (R Z5222 u15 15) u79 79),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R Z2239 u108 108),(R Z5765 u103 103),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3005,(R Z6770 u68 68),Z3005,Z3005⟩⟩,⟨⟨Z996,Z4318,(R Z7834 u118 118),Z996⟩,⟨(R u93 Z1580 93),(R (R (R Z5288 u15 15) u79 79) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2385 45),(R Z5994 u68 68),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3207 u128 128),Z6891,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3614,Z7120,(R u65 Z125 65)⟩,⟨Z1202,Z4607,Z1202,Z1202⟩,⟨(R u44 Z1835 44),(R (R Z5393 u84 84) u103 103),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2659,Z6416,Z2659,Z2659⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3855,Z7349,(R (R u8 Z379 8) u16 16)⟩,⟨Z1358,(R Z5081 u84 84),Z1358,Z1358⟩,⟨(R u8 Z2050 8),Z5608,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2885,(R Z6680 u118 118),Z2885,Z2885⟩⟩,⟨⟨Z714,(R (R (R Z4223 u15 15) u79 79) u103 103),Z7663,Z714⟩,⟨(R u29 Z1474 29),(R (R (R Z5239 u15 15) u79 79) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u44 (R u12 Z2260 12) 44),(R Z5789 u103 103),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z3038,(R Z6809 u68 68),Z3038,Z3038⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4391 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u80 Z1646 80),(R (R Z5304 u15 15) u79 79),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2506 113),Z6052,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3318,(R (R Z6931 u64 64) u128 128),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3651,Z7160,(R u65 Z232 65)⟩,⟨Z1219,(R Z4644 u103 103),Z1219,Z1219⟩,⟨(R u45 Z1873 45),Z5427,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2731 u118 118),(R Z6476 u118 118),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z492,Z3884,Z7490,Z492⟩,⟨Z1394,Z5174,Z1394,Z1394⟩,⟨Z2133,Z5659,Z2133,Z2133⟩,⟨Z2947,(R Z6721 u68 68),Z2947,Z2947⟩⟩,⟨⟨Z894,(R (R Z4244 u15 15) u79 79),(R Z7707 u118 118),Z894⟩,⟨(R u93 Z1496 93),(R (R Z5255 u15 15) u79 79),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2319 109),(R Z5836 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3061,(R Z6830 u68 68),Z3061,Z3061⟩⟩,⟨⟨Z1111,Z4464,Z1111,Z1111⟩,⟨Z1733,(R Z5323 u84 84),Z1733,Z1733⟩,⟨(R u49 Z2523 49),Z6120,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3395,(R (R Z6981 u64 64) u128 128),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3506,Z7045,(R u65 Z28 65)⟩,⟨Z1155,Z4542,Z1155,Z1155⟩,⟨Z1788,(R Z5359 u84 84),Z1788,Z1788⟩,⟨(R u49 Z2579 49),Z6200,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3763,(R (R Z7247 u64 64) u128 128),(R Z295 u72 72)⟩,⟨(R u93 Z1293 93),Z4710,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z1973 u118 118),Z5530,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2818,(R Z6552 u118 118),Z2818,Z2818⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4164,Z7570,(R (R Z563 u76 76) u79 79)⟩,⟨(R u12 Z1419 12),(R (R Z5210 u15 15) u79 79),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u44 Z2197 44),(R Z5729 u103 103),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2988,(R Z6750 u68 68),Z2988,Z2988⟩⟩,⟨⟨Z981,(R Z4286 u84 84),Z7774,Z981⟩,⟨(R u93 Z1532 93),(R (R Z5276 u15 15) u79 79),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2357 109),(R Z5964 u68 68),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6872 u68 68),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3564,Z7095,(R u65 Z68 65)⟩,⟨Z1184,Z4580,Z1184,Z1184⟩,⟨(R u44 Z1823 44),(R Z5380 u84 84),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2628,Z6356,Z2628,Z2628⟩⟩,⟨⟨(R u8 Z356 8),Z3816,(R (R Z7319 u64 64) u128 128),(R u8 Z356 8)⟩,⟨Z1343,(R (R (R Z5065 u15 15) u79 79) u103 103),Z1343,Z1343⟩,⟨Z2033,Z5577,Z2033,Z2033⟩,⟨Z2847,Z6616,Z2847,Z2847⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4206 u15 15) u79 79),(R (R Z7622 u64 64) u128 128),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1446,(R (R Z5226 u15 15) u79 79),Z1446,Z1446⟩,⟨(R u44 Z2245 44),Z5770,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3018,(R Z6777 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z1000,Z4329,(R (R (R Z7845 u64 64) u118 118) u128 128),Z1000⟩,⟨(R u93 Z1592 93),(R (R Z5292 u15 15) u79 79),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2409 109),(R Z6006 u68 68),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3232 u64 64),Z6897,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3618,Z7126,(R u65 Z129 65)⟩,⟨(R u8 Z1207 8),Z4612,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1841,(R Z5400 u84 84),Z1841,Z1841⟩,⟨Z2666,(R Z6432 u118 118),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z441 65),Z3868,Z7362,(R u65 Z441 65)⟩,⟨Z1369,Z5092,Z1369,Z1369⟩,⟨Z2073,Z5615,Z2073,Z2073⟩,⟨(R (R Z2890 u118 118) u128 128),Z6696,(R (R Z2890 u118 118) u128 128),(R (R Z2890 u118 118) u128 128)⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R (R Z4230 u15 15) u79 79),Z7676,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1484 93),(R (R Z5243 u15 15) u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2299 45),Z5800,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3044,(R Z6814 u68 68),Z3044,Z3044⟩⟩,⟨⟨(R u93 Z1076 93),Z4426,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5308 u15 15) u79 79),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2510 113),Z6064,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3326,(R Z6954 u118 118),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z247,Z3675,(R (R Z7169 u64 64) u128 128),Z247⟩,⟨Z1229,Z4652,Z1229,Z1229⟩,⟨(R u109 Z1917 109),Z5445,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2749,(R (R Z6489 u64 64) u128 128),Z2749,Z2749⟩⟩,⟨⟨Z504,(R (R Z4122 u15 15) u79 79),Z7501,Z504⟩,⟨Z1401,(R (R (R Z5194 u15 15) u79 79) u84 84),Z1401,Z1401⟩,⟨(R u44 Z2152 44),Z5670,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2962,(R (R Z6726 u68 68) u118 118),Z2962,Z2962⟩⟩,⟨⟨Z926,(R (R Z4250 u15 15) u79 79),(R Z7718 u118 118),Z926⟩,⟨Z1500,(R (R Z5259 u15 15) u79 79),Z1500,Z1500⟩,⟨(R u109 Z2323 109),Z5847,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u44 Z3068 44),(R Z6837 u68 68),(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨Z1118,Z4507,Z1118,Z1118⟩,⟨Z1749,(R Z5330 u84 84),Z1749,Z1749⟩,⟨(R u49 Z2527 49),Z6138,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3437,Z6989,Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3456,Z7003,(R u1 Z11 1)⟩,⟨Z1127,Z4515,Z1127,Z1127⟩,⟨Z1754,(R Z5340 u84 84),Z1754,Z1754⟩,⟨(R u113 Z2550 113),(R (R Z6166 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3684,Z7185,(R u8 Z263 8)⟩,⟨(R (R Z1250 u72 72) u84 84),Z4664,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z1940,Z5464,Z1940,Z1940⟩,⟨Z2787,Z6504,Z2787,Z2787⟩⟩,⟨⟨(R Z509 u76 76),Z4136,(R (R Z7530 u64 64) u128 128),(R Z509 u76 76)⟩,⟨Z1407,(R (R (R Z5199 u15 15) u79 79) u84 84),Z1407,Z1407⟩,⟨Z2179,Z5702,Z2179,Z2179⟩,⟨Z2972,(R Z6735 u68 68),Z2972,Z2972⟩⟩,⟨⟨(R Z932 u84 84),(R Z4258 u84 84),Z7733,(R Z932 u84 84)⟩,⟨(R u29 Z1505 29),(R (R Z5265 u15 15) u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2330 45),Z5857,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3093,(R (R Z6843 u68 68) u118 118),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3528,Z7059,(R u65 Z34 65)⟩,⟨Z1171,Z4555,Z1171,Z1171⟩,⟨Z1811,(R Z5366 u84 84),Z1811,Z1811⟩,⟨(R u49 Z2591 49),Z6224,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z300,Z3771,(R (R Z7271 u64 64) u128 128),Z300⟩,⟨Z1321,Z4724,Z1321,Z1321⟩,⟨Z1984,(R Z5543 u103 103),Z1984,Z1984⟩,⟨(R Z2834 u103 103),(R (R Z6568 u64 64) u128 128),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u12 Z573 12),Z4188,Z7580,(R u12 Z573 12)⟩,⟨(R u12 Z1425 12),(R (R Z5215 u15 15) u79 79),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2230,Z5747,Z2230,Z2230⟩,⟨Z2994,(R (R Z6759 u68 68) u118 118),Z2994,Z2994⟩⟩,⟨⟨Z988,(R Z4300 u84 84),(R Z7803 u118 118),Z988⟩,⟨Z1553,(R (R Z5281 u15 15) u79 79),Z1553,Z1553⟩,⟨(R u109 Z2362 109),(R Z5980 u68 68),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3158,(R (R (R Z6882 u64 64) u68 68) u128 128),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3575,Z7105,(R u1 Z90 1)⟩,⟨Z1195,(R Z4591 u103 103),Z1195,Z1195⟩,⟨Z1828,(R Z5385 u84 84),Z1828,Z1828⟩,⟨Z2648,(R (R Z6398 u64 64) u128 128),Z2648,Z2648⟩⟩,⟨⟨(R u8 Z365 8),Z3829,(R (R Z7331 u64 64) u128 128),(R u8 Z365 8)⟩,⟨Z1349,(R (R Z5071 u15 15) u79 79),Z1349,Z1349⟩,⟨(R u8 Z2040 8),Z5586,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2863,(R Z6656 u118 118),Z2863,Z2863⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4214 u15 15) u79 79),Z7635,(R Z695 u16 16)⟩,⟨(R (R Z1463 u76 76) u84 84),(R (R Z5231 u15 15) u79 79),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u44 (R u12 Z2251 12) 44),Z5776,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z3030,(R Z6800 u68 68),Z3030,Z3030⟩⟩,⟨⟨Z1005,(R Z4340 u103 103),Z1005,Z1005⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5297 u15 15) u79 79),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u80 Z2470 80),(R Z6024 u68 68),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3254,Z6906,Z3254,Z3254⟩⟩⟩,⟨⟨⟨Z157,Z3635,Z7141,Z157⟩,⟨Z1212,(R Z4624 u103 103),Z1212,Z1212⟩,⟨(R Z1865 u108 108),(R Z5408 u84 84),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2678 u84 84),(R (R Z6448 u64 64) u128 128),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z465,Z3877,(R Z7383 u118 118),Z465⟩,⟨Z1383,Z5117,Z1383,Z1383⟩,⟨Z2083,Z5643,Z2083,Z2083⟩,⟨(R u49 Z2902 49),(R (R Z6712 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4236 u15 15) u79 79),(R (R Z7687 u64 64) u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1489 93),(R (R Z5248 u15 15) u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2312 45),Z5812,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3049,(R Z6821 u68 68),Z3049,Z3049⟩⟩,⟨⟨Z1091,(R Z4439 u103 103),Z1091,Z1091⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5313 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2515 113),Z6080,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3337,Z6971,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,(R Z7011 u118 118),(R u65 Z21 65)⟩,⟨(R Z1143 u118 118),(R Z4522 u103 103),(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1760,(R Z5347 u84 84),Z1760,Z1760⟩,⟨(R u113 Z2557 113),Z6182,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z282,Z3739,Z7216,Z282⟩,⟨Z1254,Z4677,Z1254,Z1254⟩,⟨Z1948,Z5476,Z1948,Z1948⟩,⟨Z2795,Z6520,Z2795,Z2795⟩⟩,⟨⟨(R u12 Z522 12),Z4146,(R Z7552 u118 118),(R u12 Z522 12)⟩,⟨Z1411,(R (R (R Z5203 u15 15) u79 79) u84 84),Z1411,Z1411⟩,⟨(R Z2184 u108 108),(R Z5709 u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2978,(R Z6739 u68 68),Z2978,Z2978⟩⟩,⟨⟨Z941,(R Z4270 u84 84),(R Z7743 u118 118),Z941⟩,⟨(R u29 Z1509 29),(R (R (R Z5269 u15 15) u79 79) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2334 45),Z5870,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3102 u108 108),(R (R (R Z6855 u64 64) u68 68) u128 128),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3536,(R (R Z7067 u64 64) u128 128),(R u1 Z41 1)⟩,⟨Z1177,Z4563,Z1177,Z1177⟩,⟨Z1815,(R Z5373 u84 84),Z1815,Z1815⟩,⟨(R u113 Z2605 113),Z6252,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z326 u15 15),Z3794,Z7290,(R Z326 u15 15)⟩,⟨Z1328,(R (R Z5058 u15 15) u79 79),Z1328,Z1328⟩,⟨Z1998,(R Z5560 u103 103),Z1998,Z1998⟩,⟨(R Z2838 u103 103),Z6592,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R (R Z4196 u15 15) u79 79),Z7601,(R u44 (R u12 Z581 12) 44)⟩,⟨(R u12 Z1429 12),(R (R Z5219 u15 15) u79 79),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R Z2236 u108 108),(R Z5762 u103 103),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2998,(R Z6766 u68 68),Z2998,Z2998⟩⟩,⟨⟨Z993,(R Z4310 u84 84),(R (R Z7814 u64 64) u128 128),Z993⟩,⟨(R u29 Z1564 29),(R (R (R Z5285 u15 15) u79 79) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2382,(R Z5988 u68 68),Z2382,Z2382⟩,⟨Z3183,Z6887,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3595,Z7112,(R u1 Z102 1)⟩,⟨Z1199,Z4600,Z1199,Z1199⟩,⟨(R u44 Z1832 44),(R Z5389 u84 84),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2652,Z6406,Z2652,Z2652⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3847,(R (R Z7342 u64 64) u128 128),(R (R u8 Z374 8) u16 16)⟩,⟨Z1355,(R Z5077 u84 84),Z1355,Z1355⟩,⟨(R u8 Z2046 8),Z5598,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2872,(R (R Z6670 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u80 Z710 80),(R (R Z4219 u15 15) u79 79),(R (R Z7659 u64 64) u128 128),(R u80 Z710 80)⟩,⟨(R u29 Z1470 29),(R (R Z5236 u15 15) u79 79),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u44 (R u12 Z2255 12) 44),Z5780,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z3034,(R (R (R Z6805 u64 64) u68 68) u128 128),Z3034,Z3034⟩⟩,⟨⟨Z1009,Z4364,Z1009,Z1009⟩,⟨(R u80 Z1638 80),(R (R Z5301 u15 15) u79 79),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2492 49),Z6030,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3260 u128 128),Z6920,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3642,Z7150,(R u1 Z195 1)⟩,⟨Z1216,(R Z4636 u103 103),Z1216,Z1216⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z5416 u84 84),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u113 Z2719 113),Z6464,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z476,Z3881,(R (R Z7396 u64 64) u128 128),Z476⟩,⟨Z1391,Z5150,Z1391,Z1391⟩,⟨(R u109 Z2116 109),Z5656,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2934 113),(R Z6718 u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4240 u15 15) u79 79),Z7703,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1493 93),(R (R Z5252 u15 15) u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2316 109),(R Z5828 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3054,(R Z6827 u68 68),Z3054,Z3054⟩⟩,⟨⟨Z1105,Z4454,Z1105,Z1105⟩,⟨Z1723,(R Z5318 u84 84),Z1723,Z1723⟩,⟨(R u113 Z2519 113),(R (R Z6098 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3390,(R Z6977 u118 118),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3501,Z7024,(R u65 Z25 65)⟩,⟨(R Z1147 u118 118),Z4530,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1765,(R (R Z5355 u84 84) u103 103),Z1765,Z1765⟩,⟨(R u49 Z2576 49),Z6192,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z292,Z3759,Z7235,Z292⟩,⟨(R u93 Z1286 93),Z4687,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1963,Z5501,Z1963,Z1963⟩,⟨Z2807,(R (R Z6532 u64 64) u128 128),Z2807,Z2807⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4156,(R (R Z7563 u64 64) u128 128),(R (R Z560 u76 76) u79 79)⟩,⟨Z1415,(R (R (R Z5207 u15 15) u79 79) u84 84),Z1415,Z1415⟩,⟨(R Z2188 u108 108),Z5716,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2985,(R Z6746 u68 68),Z2985,Z2985⟩⟩,⟨⟨Z962,(R Z4277 u84 84),(R (R Z7767 u64 64) u128 128),Z962⟩,⟨(R u93 Z1529 93),(R (R Z5273 u15 15) u79 79),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2338 45),(R Z5958 u68 68),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R (R Z6862 u64 64) u68 68) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3543,Z7086,(R u1 Z45 1)⟩,⟨Z1181,Z4575,Z1181,Z1181⟩,⟨(R u44 Z1820 44),(R Z5377 u84 84),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2615 113),(R (R Z6292 u64 64) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3811,Z7311,(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1335,(R (R Z5062 u15 15) u79 79),Z1335,Z1335⟩,⟨Z2002,Z5568,Z2002,Z2002⟩,⟨Z2843,Z6606,Z2843,Z2843⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4202 u15 15) u79 79),(R (R Z7611 u64 64) u128 128),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u12 Z1433 12),(R (R Z5223 u15 15) u79 79),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R Z2240 u108 108),(R Z5767 u103 103),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3006,(R Z6771 u68 68),Z3006,Z3006⟩⟩,⟨⟨Z997,Z4319,(R (R (R Z7836 u64 64) u118 118) u128 128),Z997⟩,⟨(R u93 Z1581 93),(R (R (R Z5289 u15 15) u79 79) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2393 45),(R Z5996 u68 68),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R (R Z3208 u118 118) u128 128),Z6892,(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3615,Z7122,(R u65 Z126 65)⟩,⟨(R u8 Z1204 8),Z4608,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u44 Z1836 44),(R (R Z5396 u84 84) u103 103),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2660,Z6420,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z408 1),Z3857,Z7351,(R u1 Z408 1)⟩,⟨Z1359,(R Z5086 u84 84),Z1359,Z1359⟩,⟨Z2067,Z5610,Z2067,Z2067⟩,⟨(R (R Z2887 u118 118) u128 128),(R (R (R Z6686 u64 64) u118 118) u128 128),(R (R Z2887 u118 118) u128 128),(R (R Z2887 u118 118) u128 128)⟩⟩,⟨⟨Z722,(R (R (R Z4224 u15 15) u79 79) u103 103),Z7665,Z722⟩,⟨(R u29 Z1475 29),(R (R Z5240 u15 15) u79 79),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u44 (R u12 Z2261 12) 44),(R Z5791 u103 103),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3041,(R Z6810 u68 68),Z3041,Z3041⟩⟩,⟨⟨(R u29 Z1056 29),Z4396,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u80 Z1649 80),(R (R Z5305 u15 15) u79 79),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2507 113),Z6054,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3319,Z6946,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3656,(R (R Z7162 u64 64) u128 128),(R u65 Z233 65)⟩,⟨(R u8 Z1220 8),(R Z4647 u103 103),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u45 Z1880 45),Z5430,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2736,Z6480,Z2736,Z2736⟩⟩,⟨⟨Z495,Z3885,Z7495,Z495⟩,⟨Z1395,Z5183,Z1395,Z1395⟩,⟨Z2136,Z5660,Z2136,Z2136⟩,⟨Z2953,(R Z6722 u68 68),Z2953,Z2953⟩⟩,⟨⟨Z906,(R (R Z4246 u15 15) u79 79),Z7708,Z906⟩,⟨(R u93 Z1497 93),(R (R Z5256 u15 15) u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2320 109),Z5840,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u44 Z3062 44),(R Z6831 u68 68),(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨Z1114,Z4470,Z1114,Z1114⟩,⟨Z1734,(R Z5325 u84 84),Z1734,Z1734⟩,⟨(R u49 Z2524 49),Z6122,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3397,Z6984,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3509,Z7049,(R u65 Z29 65)⟩,⟨Z1158,Z4543,Z1158,Z1158⟩,⟨Z1789,(R Z5360 u84 84),Z1789,Z1789⟩,⟨(R u49 Z2586 49),Z6204,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3764,Z7257,(R Z296 u72 72)⟩,⟨Z1304,Z4712,Z1304,Z1304⟩,⟨(R Z1974 u118 118),Z5531,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2820,Z6556,Z2820,Z2820⟩⟩,⟨⟨(R Z564 u79 79),Z4176,Z7572,(R Z564 u79 79)⟩,⟨(R u12 Z1421 12),(R (R Z5211 u15 15) u79 79),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u44 Z2198 44),Z5734,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2989,(R Z6751 u68 68),Z2989,Z2989⟩⟩,⟨⟨(R Z983 u84 84),(R Z4288 u84 84),(R (R Z7775 u64 64) u128 128),(R Z983 u84 84)⟩,⟨(R u93 Z1533 93),(R (R (R Z5277 u15 15) u79 79) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2358 109),(R Z5966 u68 68),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z6873 u64 64) u68 68) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3566,Z7096,(R u65 Z69 65)⟩,⟨Z1187,Z4583,Z1187,Z1187⟩,⟨Z1824,(R Z5381 u84 84),Z1824,Z1824⟩,⟨Z2633,Z6358,Z2633,Z2633⟩⟩,⟨⟨(R u8 Z357 8),Z3817,Z7320,(R u8 Z357 8)⟩,⟨Z1344,(R (R Z5066 u15 15) u79 79),Z1344,Z1344⟩,⟨(R u8 Z2034 8),Z5578,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2850,Z6620,Z2850,Z2850⟩⟩,⟨⟨Z671,(R (R Z4208 u15 15) u79 79),(R (R (R Z7626 u64 64) u118 118) u128 128),Z671⟩,⟨Z1452,(R (R (R Z5227 u15 15) u79 79) u103 103),Z1452,Z1452⟩,⟨(R u44 (R u12 Z2246 12) 44),Z5771,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z3023,(R (R (R Z6778 u64 64) u68 68) u128 128),Z3023,Z3023⟩⟩,⟨⟨Z1001,Z4332,(R (R (R Z7847 u64 64) u118 118) u128 128),Z1001⟩,⟨(R u93 Z1594 93),(R (R Z5293 u15 15) u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2411 109),(R Z6008 u68 68),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3233 u64 64),(R (R Z6900 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3619,(R (R Z7127 u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1208,Z4616,Z1208,Z1208⟩,⟨Z1845,(R Z5401 u84 84),Z1845,Z1845⟩,⟨Z2668,Z6436,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z446 65),Z3873,(R (R Z7369 u64 64) u128 128),(R u65 Z446 65)⟩,⟨Z1370,(R Z5107 u103 103),Z1370,Z1370⟩,⟨(R (R Z2078 u72 72) u103 103),Z5616,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R Z2891 u128 128),(R (R Z6700 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R (R Z4231 u15 15) u79 79),(R (R Z7677 u64 64) u128 128),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u93 Z1485 93),(R (R Z5244 u15 15) u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2301 45),Z5801,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3045,(R Z6816 u68 68),Z3045,Z3045⟩⟩,⟨⟨(R u93 Z1077 93),Z4427,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5309 u15 15) u79 79),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2511 113),Z6068,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3327,Z6959,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u8 Z249 8),Z3677,Z7175,(R u8 Z249 8)⟩,⟨Z1231,Z4656,Z1231,Z1231⟩,⟨(R Z1920 u103 103),Z5454,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2750,(R (R Z6490 u64 64) u128 128),Z2750,Z2750⟩⟩,⟨⟨Z505,(R (R Z4123 u15 15) u79 79),Z7506,Z505⟩,⟨Z1402,(R (R (R Z5195 u15 15) u79 79) u84 84),Z1402,Z1402⟩,⟨Z2156,Z5671,Z2156,Z2156⟩,⟨Z2965,(R Z6727 u68 68),Z2965,Z2965⟩⟩,⟨⟨Z927,(R (R Z4251 u15 15) u79 79),(R (R Z7722 u64 64) u128 128),Z927⟩,⟨(R u29 Z1501 29),(R (R (R Z5260 u15 15) u79 79) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2324 109),Z5848,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u44 Z3072 44),(R (R (R Z6838 u64 64) u68 68) u128 128),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z1119,Z4508,Z1119,Z1119⟩,⟨Z1750,(R Z5331 u84 84),Z1750,Z1750⟩,⟨(R u49 Z2528 49),Z6148,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3451,(R (R Z6991 u64 64) u128 128),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3458,(R Z7004 u118 118),(R u1 Z18 1)⟩,⟨Z1132,Z4518,Z1132,Z1132⟩,⟨Z1755,(R Z5341 u84 84),Z1755,Z1755⟩,⟨(R u113 Z2551 113),(R (R Z6168 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z267,Z3688,(R (R Z7187 u64 64) u128 128),Z267⟩,⟨(R Z1251 u72 72),Z4668,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1943,Z5466,Z1943,Z1943⟩,⟨Z2792,Z6510,Z2792,Z2792⟩⟩,⟨⟨Z510,Z4138,Z7535,Z510⟩,⟨Z1408,(R (R (R (R Z5200 u15 15) u79 79) u84 84) u103 103),Z1408,Z1408⟩,⟨Z2180,Z5703,Z2180,Z2180⟩,⟨Z2973,(R Z6736 u68 68),Z2973,Z2973⟩⟩,⟨⟨(R Z933 u84 84),(R Z4260 u84 84),Z7735,(R Z933 u84 84)⟩,⟨(R u29 Z1506 29),(R (R Z5266 u15 15) u79 79),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2331 45),Z5858,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3099 u108 108) u128 128),(R (R (R Z6847 u64 64) u68 68) u128 128),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3531,Z7060,(R u1 Z36 1)⟩,⟨Z1172,Z4556,Z1172,Z1172⟩,⟨(R Z1812 u103 103),(R Z5368 u84 84),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2602 113),(R (R Z6232 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z304 8),Z3773,(R Z7278 u118 118),(R u8 Z304 8)⟩,⟨Z1322,Z4731,Z1322,Z1322⟩,⟨Z1986,(R Z5551 u103 103),Z1986,Z1986⟩,⟨Z2835,Z6572,Z2835,Z2835⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R (R (R Z4190 u15 15) u79 79) u84 84),Z7582,(R u44 (R u12 Z574 12) 44)⟩,⟨Z1426,(R (R Z5216 u15 15) u79 79),Z1426,Z1426⟩,⟨Z2232,(R Z5753 u103 103),Z2232,Z2232⟩,⟨Z2995,(R Z6761 u68 68),Z2995,Z2995⟩⟩,⟨⟨Z990,(R Z4302 u84 84),Z7806,Z990⟩,⟨(R u29 Z1554 29),(R (R Z5282 u15 15) u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2363 109),(R Z5982 u68 68),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3180 u64 64),(R (R (R Z6883 u64 64) u68 68) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3589,(R (R Z7106 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1196,(R Z4592 u103 103),Z1196,Z1196⟩,⟨(R u44 Z1829 44),(R Z5386 u84 84),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2649,(R (R Z6400 u64 64) u128 128),Z2649,Z2649⟩⟩,⟨⟨(R u8 Z366 8),Z3830,Z7332,(R u8 Z366 8)⟩,⟨Z1350,(R (R Z5072 u15 15) u79 79),Z1350,Z1350⟩,⟨(R u8 Z2043 8),Z5587,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R Z2864 u64 64),Z6660,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z696,(R (R Z4215 u15 15) u79 79),Z7637,Z696⟩,⟨(R (R Z1464 u76 76) u84 84),(R (R Z5232 u15 15) u79 79),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u44 (R u12 Z2252 12) 44),Z5777,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z3031,(R (R Z6801 u68 68) u118 118),Z3031,Z3031⟩⟩,⟨⟨Z1006,Z4344,Z1006,Z1006⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5298 u15 15) u79 79),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u80 Z2476 80),(R (R (R Z6025 u64 64) u68 68) u128 128),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3255,Z6909,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3637,Z7143,(R u12 (R u8 Z158 8) 12)⟩,⟨(R u8 Z1213 8),(R Z4627 u103 103),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z5409 u84 84),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R Z2679 u84 84),Z6452,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R u12 Z471 12),Z3878,(R (R Z7387 u64 64) u128 128),(R u12 Z471 12)⟩,⟨Z1388,Z5129,Z1388,Z1388⟩,⟨(R u45 Z2084 45),Z5644,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2921 113),(R Z6713 u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4237 u15 15) u79 79),(R (R Z7696 u64 64) u128 128),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1490 93),(R (R Z5249 u15 15) u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2313 109),(R Z5820 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3050,(R Z6823 u68 68),Z3050,Z3050⟩⟩,⟨⟨Z1095,Z4442,Z1095,Z1095⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5315 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2516 113),(R Z6084 u118 118),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3339,Z6972,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,Z7014,(R u65 Z22 65)⟩,⟨(R Z1144 u118 118),Z4526,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z1761,(R Z5349 u84 84),Z1761,Z1761⟩,⟨(R u113 Z2558 113),Z6184,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z283,Z3741,Z7224,Z283⟩,⟨(R u29 Z1255 29),Z4679,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1951,(R Z5483 u103 103),Z1951,Z1951⟩,⟨Z2796,Z6524,Z2796,Z2796⟩⟩,⟨⟨Z554,Z4148,Z7555,Z554⟩,⟨Z1412,(R (R (R Z5204 u15 15) u79 79) u84 84),Z1412,Z1412⟩,⟨(R Z2185 u108 108),Z5710,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2982,(R Z6740 u68 68),Z2982,Z2982⟩⟩,⟨⟨Z957,(R Z4272 u84 84),(R (R Z7747 u64 64) u128 128),Z957⟩,⟨(R u29 Z1510 29),(R (R Z5270 u15 15) u79 79),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2335 45),(R (R Z5950 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3103 u108 108) u128 128),(R Z6857 u68 68),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3538,Z7082,(R u1 Z42 1)⟩,⟨Z1178,Z4564,Z1178,Z1178⟩,⟨(R Z1817 u103 103),(R (R Z5374 u84 84) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2612 113),Z6256,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3799,(R (R Z7292 u64 64) u128 128),(R (R Z347 u72 72) u79 79)⟩,⟨Z1329,(R (R Z5059 u15 15) u79 79),Z1329,Z1329⟩,⟨Z1999,(R Z5561 u103 103),Z1999,Z1999⟩,⟨(R Z2839 u103 103),Z6596,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R (R Z4198 u15 15) u79 79),(R (R Z7604 u64 64) u128 128),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u12 Z1430 12),(R (R Z5220 u15 15) u79 79),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R Z2237 u108 108),(R Z5763 u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2999,(R Z6767 u68 68),Z2999,Z2999⟩⟩,⟨⟨Z994,(R Z4311 u84 84),(R (R Z7817 u64 64) u128 128),Z994⟩,⟨(R u29 Z1566 29),(R (R (R Z5286 u15 15) u79 79) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2383 45),(R Z5990 u68 68),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R Z3205 u118 118) u128 128),Z6889,(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3596,(R (R Z7117 u64 64) u128 128),(R u1 Z103 1)⟩,⟨Z1200,Z4602,Z1200,Z1200⟩,⟨(R u44 Z1833 44),(R (R Z5390 u84 84) u103 103),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2653,Z6408,Z2653,Z2653⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3848,Z7344,(R (R u8 Z377 8) u16 16)⟩,⟨Z1356,(R Z5078 u84 84),Z1356,Z1356⟩,⟨(R u8 Z2048 8),Z5603,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2873,(R (R Z6672 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4220 u15 15) u79 79),Z7661,(R u80 Z711 80)⟩,⟨(R u29 Z1471 29),(R (R Z5237 u15 15) u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u44 (R u12 Z2257 12) 44),Z5784,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z3035,(R Z6806 u68 68),Z3035,Z3035⟩⟩,⟨⟨Z1015,Z4374,Z1015,Z1015⟩,⟨(R u80 Z1640 80),(R (R Z5302 u15 15) u79 79),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2502 49),Z6036,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3261 u128 128),Z6921,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3644,(R (R Z7151 u64 64) u128 128),(R u65 Z221 65)⟩,⟨(R u8 Z1217 8),(R Z4639 u103 103),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R (R Z1870 u68 68) u108 108),Z5420,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u113 Z2720 113),Z6470,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z478,Z3882,(R (R Z7397 u64 64) u128 128),Z478⟩,⟨Z1392,(R Z5168 u103 103),Z1392,Z1392⟩,⟨(R u109 Z2121 109),Z5657,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2942,(R Z6719 u68 68),Z2942,Z2942⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4242 u15 15) u79 79),(R (R Z7704 u64 64) u128 128),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1494 93),(R (R Z5253 u15 15) u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2317 109),(R Z5832 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u44 Z3055 44),(R (R (R Z6828 u64 64) u68 68) u128 128),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨Z1107,Z4455,Z1107,Z1107⟩,⟨Z1729,(R Z5320 u84 84),Z1729,Z1729⟩,⟨(R u113 Z2521 113),(R (R Z6100 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3392,Z6979,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3503,(R (R Z7026 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1148,Z4531,Z1148,Z1148⟩,⟨Z1770,(R Z5356 u84 84),Z1770,Z1770⟩,⟨(R u49 Z2577 49),Z6196,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z293,Z3761,(R (R Z7237 u64 64) u128 128),Z293⟩,⟨(R u93 Z1287 93),Z4691,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z1971 u118 118),Z5521,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2815,Z6536,Z2815,Z2815⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z4160 u103 103),(R (R Z7565 u64 64) u128 128),(R (R Z561 u76 76) u79 79)⟩,⟨(R u12 Z1416 12),(R (R Z5208 u15 15) u79 79),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2189,(R Z5717 u103 103),Z2189,Z2189⟩,⟨Z2986,(R (R (R Z6747 u64 64) u68 68) u128 128),Z2986,Z2986⟩⟩,⟨⟨Z979,(R Z4280 u84 84),Z7770,Z979⟩,⟨(R u93 Z1530 93),(R (R Z5274 u15 15) u79 79),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2339 45),(R Z5960 u68 68),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6869 u68 68) u118 118),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3547,Z7089,(R u65 Z66 65)⟩,⟨Z1182,Z4576,Z1182,Z1182⟩,⟨Z1821,(R Z5378 u84 84),Z1821,Z1821⟩,⟨(R u113 Z2616 113),Z6350,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3813,Z7314,(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1336,(R (R Z5063 u15 15) u79 79),Z1336,Z1336⟩,⟨Z2030,Z5573,Z2030,Z2030⟩,⟨Z2844,Z6608,Z2844,Z2844⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4203 u15 15) u79 79),(R Z7618 u118 118),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1440,(R (R Z5224 u15 15) u79 79),Z1440,Z1440⟩,⟨Z2241,Z5768,Z2241,Z2241⟩,⟨Z3009,(R Z6773 u68 68),Z3009,Z3009⟩⟩,⟨⟨Z998,Z4322,(R (R Z7839 u64 64) u128 128),Z998⟩,⟨(R u93 Z1583 93),(R (R (R Z5290 u15 15) u79 79) u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2394 45),(R Z5998 u68 68),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3209 u118 118),Z6893,(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3616,Z7124,(R u65 Z127 65)⟩,⟨Z1205,Z4610,Z1205,Z1205⟩,⟨Z1837,(R Z5398 u84 84),Z1837,Z1837⟩,⟨Z2662,Z6426,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z434 65),Z3861,(R (R Z7352 u64 64) u128 128),(R u65 Z434 65)⟩,⟨Z1360,Z5090,Z1360,Z1360⟩,⟨Z2068,Z5611,Z2068,Z2068⟩,⟨(R (R Z2888 u118 118) u128 128),(R (R (R Z6688 u64 64) u118 118) u128 128),(R (R Z2888 u118 118) u128 128),(R (R Z2888 u118 118) u128 128)⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4226 u15 15) u79 79),(R (R Z7666 u64 64) u128 128),(R u80 Z819 80)⟩,⟨(R u29 Z1477 29),(R (R Z5241 u15 15) u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u44 (R u12 Z2262 12) 44),(R Z5792 u103 103),(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z3042,(R Z6812 u68 68),Z3042,Z3042⟩⟩,⟨⟨Z1065,Z4398,Z1065,Z1065⟩,⟨(R Z1654 u128 128),(R (R Z5306 u15 15) u79 79),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2508 113),Z6056,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3320,Z6947,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3671,(R (R (R Z7166 u64 64) u118 118) u128 128),(R u65 Z239 65)⟩,⟨(R u8 Z1221 8),(R Z4648 u103 103),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u109 Z1905 109),Z5433,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2742,Z6484,Z2742,Z2742⟩⟩,⟨⟨Z502,Z3886,(R Z7496 u118 118),Z502⟩,⟨Z1396,Z5189,Z1396,Z1396⟩,⟨(R u44 Z2150 44),Z5662,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2958,(R Z6723 u68 68),Z2958,Z2958⟩⟩,⟨⟨Z907,(R (R Z4247 u15 15) u79 79),Z7710,Z907⟩,⟨(R u93 Z1498 93),(R (R Z5257 u15 15) u79 79),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2321 109),Z5843,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u44 Z3066 44),(R Z6833 u68 68),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z1116,Z4479,Z1116,Z1116⟩,⟨Z1735,(R Z5328 u84 84),Z1735,Z1735⟩,⟨(R u49 Z2525 49),Z6124,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3399,Z6986,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3517,Z7050,(R u65 Z30 65)⟩,⟨Z1167,Z4546,Z1167,Z1167⟩,⟨Z1799,(R Z5362 u84 84),Z1799,Z1799⟩,⟨(R u49 Z2587 49),Z6210,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3765,(R (R Z7264 u64 64) u128 128),(R Z297 u72 72)⟩,⟨Z1307,Z4714,Z1307,Z1307⟩,⟨(R Z1975 u118 118),Z5532,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2822,Z6560,Z2822,Z2822⟩⟩,⟨⟨(R u12 Z567 12),Z4180,Z7574,(R u12 Z567 12)⟩,⟨Z1422,(R (R Z5212 u15 15) u79 79),Z1422,Z1422⟩,⟨(R u44 Z2199 44),Z5743,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2991,(R Z6752 u68 68),Z2991,Z2991⟩⟩,⟨⟨(R Z984 u84 84),(R Z4292 u84 84),(R (R Z7786 u64 64) u128 128),(R Z984 u84 84)⟩,⟨(R u93 Z1534 93),(R (R Z5278 u15 15) u79 79),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2359 109),(R Z5968 u68 68),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6875 u68 68) u118 118),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3568,Z7099,(R u65 Z70 65)⟩,⟨Z1190,Z4584,Z1190,Z1190⟩,⟨Z1825,(R (R Z5382 u84 84) u103 103),Z1825,Z1825⟩,⟨Z2645,Z6360,Z2645,Z2645⟩⟩,⟨⟨(R u8 Z359 8),Z3823,Z7321,(R u8 Z359 8)⟩,⟨Z1345,(R (R Z5067 u15 15) u79 79),Z1345,Z1345⟩,⟨(R u8 Z2037 8),Z5581,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2852,Z6624,Z2852,Z2852⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4210 u15 15) u79 79),(R (R Z7629 u64 64) u128 128),(R Z692 u16 16)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z5228 u15 15) u79 79),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u44 Z2247 44),Z5772,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3026,(R Z6793 u68 68),Z3026,Z3026⟩⟩,⟨⟨Z1002,Z4334,(R (R (R Z7848 u64 64) u118 118) u128 128),Z1002⟩,⟨Z1606,(R (R Z5294 u15 15) u79 79),Z1606,Z1606⟩,⟨(R u109 Z2420 109),(R (R Z6012 u68 68) u118 118),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3234 u64 64),Z6901,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3620,Z7128,(R Z139 u68 68)⟩,⟨(R u8 Z1209 8),Z4619,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1847,(R Z5402 u84 84),Z1847,Z1847⟩,⟨Z2671,Z6440,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z447 65),Z3874,Z7373,(R u65 Z447 65)⟩,⟨Z1375,Z5111,Z1375,Z1375⟩,⟨(R (R Z2079 u72 72) u103 103),Z5621,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R (R Z2892 u118 118) u128 128),Z6704,(R (R Z2892 u118 118) u128 128),(R (R Z2892 u118 118) u128 128)⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R (R Z4232 u15 15) u79 79),(R (R (R Z7681 u64 64) u118 118) u128 128),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1486 93),(R (R Z5245 u15 15) u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2303 45),Z5807,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3046,(R (R (R Z6817 u64 64) u68 68) u128 128),Z3046,Z3046⟩⟩,⟨⟨(R u93 Z1082 93),Z4431,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5310 u15 15) u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2512 113),Z6070,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3328,Z6961,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u8 Z260 8),Z3679,Z7176,(R u8 Z260 8)⟩,⟨Z1236,Z4659,Z1236,Z1236⟩,⟨Z1924,Z5455,Z1924,Z1924⟩,⟨Z2754,(R (R Z6492 u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4124 u15 15) u79 79),(R (R Z7511 u64 64) u128 128),(R Z506 u76 76)⟩,⟨Z1404,(R (R (R Z5196 u15 15) u79 79) u84 84),Z1404,Z1404⟩,⟨Z2170,Z5689,Z2170,Z2170⟩,⟨Z2967,(R Z6729 u68 68),Z2967,Z2967⟩⟩,⟨⟨Z929,(R (R Z4252 u15 15) u79 79),(R (R (R Z7726 u64 64) u118 118) u128 128),Z929⟩,⟨(R u29 Z1502 29),(R (R Z5261 u15 15) u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2325 109),Z5850,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3080,(R Z6839 u68 68),Z3080,Z3080⟩⟩,⟨⟨Z1121,Z4510,Z1121,Z1121⟩,⟨Z1751,(R Z5333 u84 84),Z1751,Z1751⟩,⟨(R u49 Z2530 49),(R Z6152 u118 118),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3452,Z6993,Z3452,Z3452⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32940 ok32940)
