import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s37946 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195157) (lf 135251742343216) (lf 57349)) (node (lf 10773132750418740527108) (lf 918829986595848208) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4362592311) (lf 1130533257969762312) (lf 4362592311) (lf 4362592311)) (node (lf 1663131) (lf 1044949473161969744) (lf 1663131) (lf 1663131))) (node (node (lf 13355901063) (lf 3342663) (lf 8781541983078813581350) (lf 13355901063)) (node (lf 59926403964965) (lf 117657945423896) (lf 59926403964965) (lf 59926403964965)) (node (lf 118210990497927) (lf 1130534357884059662) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443580645) (lf 17180983304) (lf 16443580645) (lf 16443580645))) (node (node (lf 11678113926) (lf 105564055535632) (lf 1153049061244076102) (lf 11678113926)) (node (lf 105564995961004) (lf 9371900847131911159852) (lf 105564995961004) (lf 105564995961004)) (node (lf 130305886871749) (lf 12349300792) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449960495) (lf 82472901722126) (lf 7449960495) (lf 7449960495))) (node (node (lf 5838921751) (lf 13087703092) (lf 5838921751) (lf 5838921751)) (node (lf 1515577) (lf 9371909859828724056118) (lf 1515577) (lf 1515577)) (node (lf 64327135043605) (lf 140754334040102) (lf 64327135043605) (lf 64327135043605)) (node (lf 17249001705) (lf 127553416003606) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 1597575) (lf 3195173) (lf 134153572876356) (lf 1597575)) (node (lf 10847144912193109418018) (lf 1144014369366392848) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1144019871287656622) (lf 738675560435449868) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15101321431) (lf 1108013062084804712) (lf 15101321431) (lf 15101321431))) (node (node (lf 10268778629) (lf 3539291) (lf 1153030368069730352) (lf 10268778629)) (node (lf 103915460010125) (lf 8264952078723155656732) (lf 103915460010125) (lf 103915460010125)) (node (lf 4899528713) (lf 1130504671472320532) (lf 4899528713) (lf 4899528713)) (node (lf 7449927719) (lf 1153029265873731592) (lf 7449927719) (lf 7449927719))) (node (node (lf 10035389090457605750792) (lf 900809545872900120) (lf 1153052362060709992) (lf 10035389090457605750792)) (node (lf 64325255864357) (lf 9371810776238875213870) (lf 64325255864357) (lf 64325255864357)) (node (lf 7449747527) (lf 16846323828) (lf 7449747527) (lf 7449747527)) (node (lf 7315726417) (lf 17181032462) (lf 7315726417) (lf 7315726417))) (node (node (lf 13745439023113) (lf 1008916280780783688) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515703) (lf 139650862661696) (lf 1515703) (lf 1515703)) (node (lf 7986667591) (lf 1107982275759226928) (lf 7986667591) (lf 7986667591)) (node (lf 2089211) (lf 7231952421693516349462) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4630683653) (lf 3408175) (lf 129757942218856) (lf 4630683653)) (node (lf 12416589991) (lf 14227767312) (lf 12416589991) (lf 12416589991)) (node (lf 1153027620231151792) (lf 1071941932861472780) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 827427) (lf 140753864188020) (lf 827427) (lf 827427))) (node (node (lf 24740957888523) (lf 3285391) (lf 1153029269094957112) (lf 24740957888523)) (node (lf 91276186993368266130636814) (lf 116558702215196) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912455614601) (lf 16845553686) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274569) (lf 78074720927756) (lf 7047274569) (lf 7047274569))) (node (node (lf 46732801155093) (lf 783720904101576748) (lf 46732801155093) (lf 46732801155093)) (node (lf 6936804533563976614036) (lf 100067638165556) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5436416017) (lf 1130512369127571492) (lf 5436416017) (lf 5436416017)) (node (lf 2007157) (lf 8781587005880947834894) (lf 2007157) (lf 2007157))) (node (node (lf 101165338640532) (lf 783709901133381648) (lf 101165338640532) (lf 101165338640532)) (node (lf 11585104751533025017898) (lf 139652204838996) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1108007568553853078) (lf 1130538758749208632) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9445881521099733975230) (lf 9076843001849941131286) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2617319431) (lf 3350935) (lf 1153029267752779812) (lf 2617319431)) (node (lf 828759099600830600) (lf 98966247473176) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 97926681115943859833552900) (lf 747682759824424974) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925283) (lf 7305586267904576503816) (lf 1925283) (lf 1925283))) (node (node (lf 918820095354028164) (lf 3359103) (lf 9076734940747651481668) (lf 918820095354028164)) (node (lf 8781505959233624260750) (lf 7527091331768779194412) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15772262603) (lf 1130531059885998102) (lf 15772262603) (lf 15772262603)) (node (lf 59930564993069) (lf 134149814779916) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 99516339626117) (lf 819750800632234030) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730988573316399126) (lf 123157382692916) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15034097864) (lf 1130511269750145062) (lf 15034097864) (lf 15034097864)) (node (lf 17114783987) (lf 135249863294996) (lf 17114783987) (lf 17114783987))) (node (node (lf 990895282651873428) (lf 954848888546885648) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 9224227824150015983770) (lf 738675560167014408) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1549291054011318296) (lf 140750642962500) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 3482023) (lf 108862791794726) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 286727) (lf 3424537) (lf 114361557975096) (lf 286727)) (node (lf 88255274414894044026257412) (lf 1144009971319816208) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228309039) (lf 1130537656016338952) (lf 4228309039) (lf 4228309039)) (node (lf 6510321741) (lf 1130534362313244752) (lf 6510321741) (lf 6510321741))) (node (node (lf 13745036271623) (lf 3359055) (lf 8707908129171172032550) (lf 13745036271623)) (node (lf 59926672416805) (lf 7084324429206577840156) (lf 59926672416805) (lf 59926672416805)) (node (lf 1035937878814244998) (lf 140754333843470) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676933) (lf 1153011673687425032) (lf 15906676933) (lf 15906676933))) (node (node (lf 44531361898509) (lf 112155286593552) (lf 1153056757825585222) (lf 44531361898509)) (node (lf 12148170899) (lf 9371954890327439704108) (lf 12148170899) (lf 12148170899)) (node (lf 130306155323589) (lf 16845930564) (lf 130306155323589) (lf 130306155323589)) (node (lf 139654017663206) (lf 90169483231246) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 100615582834823) (lf 900827140072210486) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953542169) (lf 109964048269376) (lf 35737953542169) (lf 35737953542169)) (node (lf 134705007206597) (lf 1130511270421233712) (lf 134705007206597) (lf 134705007206597)) (node (lf 17248985273) (lf 135249997512726) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 1335443) (lf 3326245) (lf 127556637229126) (lf 1335443)) (node (lf 11745419399) (lf 12885426192) (lf 11745419399) (lf 11745419399)) (node (lf 11806208975238779568176) (lf 792718755963994124) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1843297) (lf 1130534364192292972) (lf 1843297) (lf 1843297))) (node (node (lf 900803497552822404) (lf 3473761) (lf 1153035865627951152) (lf 900803497552822404)) (node (lf 8707709976289488486564) (lf 100066027552796) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535120437257) (lf 936833944576983060) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 1153030365385375752) (lf 16040927463) (lf 16040927463))) (node (node (lf 10134659219) (lf 1144021517937393688) (lf 10134659219) (lf 10134659219)) (node (lf 93089501971846011145191444) (lf 9371846805035894243374) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7449698319) (lf 2097307) (lf 7449698319) (lf 7449698319)) (node (lf 1657385143260282928) (lf 8707655914397899292686) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1677910025) (lf 13691543628) (lf 1677910025) (lf 1677910025)) (node (lf 12953526453) (lf 117661166649416) (lf 12953526453) (lf 12953526453)) (node (lf 65426781003799) (lf 1130511270958104632) (lf 65426781003799) (lf 65426781003799)) (node (lf 1720444884832141422) (lf 8560172038198548529174) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 11074084997) (lf 3391797) (lf 130857722298476) (lf 11074084997)) (node (lf 15637880999) (lf 17046683664) (lf 15637880999) (lf 15637880999)) (node (lf 581699) (lf 1107970729880502284) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 1152998479547695112) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42333143965709) (lf 3424627) (lf 8781541992974418231352) (lf 42333143965709)) (node (lf 97318524510351) (lf 6641611587432091074604) (lf 97318524510351) (lf 97318524510351)) (node (lf 128106595131529) (lf 1130494776001740822) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908967) (lf 81373255860236) (lf 1908967) (lf 1908967))) (node (node (lf 86321931657363) (lf 864785697394393132) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857884217955877012) (lf 7896071253637961613364) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5436448841) (lf 1071946881670430756) (lf 5436448841) (lf 5436448841)) (node (lf 16443662549) (lf 6789077440436839301140) (lf 16443662549) (lf 16443662549))) (node (node (lf 1286299) (lf 900803493189845008) (lf 1286299) (lf 1286299)) (node (lf 1548443) (lf 96767426125872) (lf 1548443) (lf 1548443)) (node (lf 5839167513) (lf 936856485035114564) (lf 5839167513) (lf 5839167513)) (node (lf 17249067201) (lf 107763145932836) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 4764852231) (lf 3473729) (lf 6789194543922755797030) (lf 4764852231)) (node (lf 1044936280432230536) (lf 100065759117336) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 125908377215173) (lf 1130504671069667342) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 1153003977105915912) (lf 1876069) (lf 1876069))) (node (node (lf 918828892453707908) (lf 3473791) (lf 1153049061109858372) (lf 918828892453707908)) (node (lf 3288719405) (lf 7527136367765052981292) (lf 3288719405) (lf 3288719405)) (node (lf 1679437) (lf 1098963531296833558) (lf 1679437) (lf 1679437)) (node (lf 130307497500845) (lf 1153012773467504652) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 6641530511650192507012) (lf 900815587818102830) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107859607) (lf 7896071254737473241142) (lf 101717107859607) (lf 101717107859607)) (node (lf 7718232147) (lf 1130517866820010022) (lf 7718232147) (lf 7718232147)) (node (lf 17114783959) (lf 1153035863748902932) (lf 17114783959) (lf 17114783959))) (node (node (lf 19193315342) (lf 810742494416699408) (lf 19193315342) (lf 19193315342)) (node (lf 4362575901) (lf 1130500272620437512) (lf 4362575901) (lf 4362575901)) (node (lf 1810643) (lf 1044943975603830854) (lf 1810643) (lf 1810643)) (node (lf 3260681) (lf 130853024677926) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1106053) (lf 3473693) (lf 134152767569976) (lf 1106053)) (node (lf 12148056197) (lf 12080021520) (lf 12148056197) (lf 12148056197)) (node (lf 8523341871) (lf 140746616168456) (lf 8523341871) (lf 8523341871)) (node (lf 6241755165) (lf 140751448268880) (lf 6241755165) (lf 6241755165))) (node (node (lf 9739988966106397196292) (lf 3539279) (lf 9076626843361478115376) (lf 9739988966106397196292)) (node (lf 90673421238059478307651596) (lf 7895981168451274506268) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535120453701) (lf 16845537300) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369543845) (lf 1153018270757289992) (lf 15369543845) (lf 15369543845))) (node (node (lf 26939175837705) (lf 1597456) (lf 8781713142954398154832) (lf 26939175837705)) (node (lf 16308920467) (lf 7084369475098456277038) (lf 16308920467) (lf 16308920467)) (node (lf 121509793800333) (lf 16846028880) (lf 121509793800333) (lf 121509793800333)) (node (lf 139654017630382) (lf 107761669537806) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 118209782145159) (lf 900827140743299136) (lf 118209782145159) (lf 118209782145159)) (node (lf 106115288719541) (lf 112163071557696) (lf 106115288719541) (lf 106115288719541)) (node (lf 990909030104334484) (lf 1130517867491098672) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1153056760913526968) (lf 9076536757075279380502) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 872488965) (lf 3260711) (lf 135253218738246) (lf 872488965)) (node (lf 15503515783) (lf 963880277192015888) (lf 15503515783) (lf 15503515783)) (node (lf 1441187618913452080) (lf 1130511268005314572) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1153045214564942032) (lf 1099009161364930670) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 9597722763) (lf 3162467) (lf 1153052358302613552) (lf 9597722763)) (node (lf 8707709976289488437388) (lf 9371810766343270563868) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7047094345) (lf 1130533258775068692) (lf 7047094345) (lf 7047094345)) (node (lf 16577847527) (lf 8707908112678497615880) (lf 16577847527) (lf 16577847527))) (node (node (lf 14161207443) (lf 878297595318222876) (lf 14161207443) (lf 14161207443)) (node (lf 134702322573461) (lf 117659421818926) (lf 134702322573461) (lf 134702322573461)) (node (lf 1504262754050588686) (lf 1130494776941264932) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 111830139851395719213236274) (lf 8781478919489890746382) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 3825410069) (lf 14362632278) (lf 3825410069) (lf 3825410069)) (node (lf 12953526425) (lf 139651399532616) (lf 12953526425) (lf 12953526425)) (node (lf 135804116164759) (lf 1130517868027969592) (lf 135804116164759) (lf 135804116164759)) (node (lf 141304358953199) (lf 7674737329858134196246) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 13221601413) (lf 3178809) (lf 135255903092846) (lf 13221601413)) (node (lf 15637815461) (lf 85772107743256) (lf 15637815461) (lf 15637815461)) (node (lf 1728707) (lf 698139315632504846) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 81372987424776) (lf 1876163) (lf 1876163))) (node (node (lf 95118293049483) (lf 3162487) (lf 8707755023276515573828) (lf 95118293049483)) (node (lf 131403519221903) (lf 7084360466799689891884) (lf 131403519221903) (lf 131403519221903)) (node (lf 8560226109437932765320) (lf 1130504671606538262) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908937) (lf 91268860657676) (lf 1908937) (lf 1908937))) (node (node (lf 117108525670547) (lf 918841537910636588) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638441930791) (lf 7896107282434980642868) (lf 34638441930791) (lf 34638441930791)) (node (lf 5436448785) (lf 1130538757407031332) (lf 5436448785) (lf 5436448785)) (node (lf 16443416757) (lf 96766955749396) (lf 16443416757) (lf 16443416757))) (node (node (lf 1279055281468375052) (lf 10200743952) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1564827) (lf 1130480481410842632) (lf 1564827) (lf 1564827)) (node (lf 6510256201) (lf 1062957274601717828) (lf 6510256201) (lf 6510256201)) (node (lf 3162371) (lf 129753378816036) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597689991) (lf 3178821) (lf 7305793449980110340134) (lf 9597689991)) (node (lf 11745468587) (lf 7896107267041817853976) (lf 11745468587) (lf 11745468587)) (node (lf 7822338331541218279556) (lf 1130512367651176462) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258149) (lf 107761266884616) (lf 7047258149) (lf 7047258149))) (node (node (lf 3154255887) (lf 107212584452112) (lf 1153055658179723332) (lf 3154255887)) (node (lf 35737416605713) (lf 105564659515436) (lf 35737416605713) (lf 35737416605713)) (node (lf 59928820162573) (lf 140747891458070) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307833036972) (lf 1153030365653811212) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 7822230220957683957892) (lf 954858789453594670) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135801968418967) (lf 7896107283534492270646) (lf 135801968418967) (lf 135801968418967)) (node (lf 16309215443) (lf 1130533259983028262) (lf 16309215443) (lf 16309215443)) (node (lf 16577650871) (lf 1153055654958497812) (lf 16577650871) (lf 16577650871))) (node (node (lf 303139) (lf 918828887084204048) (lf 303139) (lf 303139)) (node (lf 12953559221) (lf 1130511267736879112) (lf 12953559221) (lf 12953559221)) (node (lf 1827027) (lf 1071965573368102982) (lf 1827027) (lf 1827027)) (node (lf 3195149) (lf 101166881374256) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1597573) (lf 3473695) (lf 114362363281476) (lf 1597573)) (node (lf 125906229436549) (lf 918834384642424848) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114341567) (lf 1130484879725854732) (lf 17114341567) (lf 17114341567)) (node (lf 14832804045) (lf 1071984265065775208) (lf 14832804045) (lf 14832804045))) (node (node (lf 9740205143287027277828) (lf 3391835) (lf 8560181059691454447664) (lf 9740205143287027277828)) (node (lf 97318390243469) (lf 95667980976156) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436416071) (lf 1130494775867523092) (lf 5436416071) (lf 5436416071)) (node (lf 7986815079) (lf 7305793433487435923464) (lf 7986815079) (lf 7986815079))) (node (node (lf 10035244958226898321416) (lf 878297595049787416) (lf 1153055658985029712) (lf 10035244958226898321416)) (node (lf 31339638579221) (lf 100067235512366) (lf 31339638579221) (lf 31339638579221)) (node (lf 8707800064226900869260) (lf 16846258284) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449976881) (lf 129751902421006) (lf 7449976881) (lf 7449976881))) (node (node (lf 7896026202252887867526) (lf 918844280247222307) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953526455) (lf 8265105220901695832128) (lf 12953526455) (lf 12953526455)) (node (lf 1098999269653250196) (lf 1130533260654116912) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140753864818872) (lf 6789194535126662774806) (lf 140753864818872) (lf 140753864818872)))) (node (node (node (lf 1409392645) (lf 3375405) (lf 130855843250256) (lf 1409392645)) (node (lf 11879637157) (lf 954875276826345488) (lf 11879637157) (lf 11879637157)) (node (lf 141300197695665) (lf 1044920335097200652) (lf 141300197695665) (lf 141300197695665)) (node (lf 140752589668560) (lf 140753461534830) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 13624270987) (lf 3260777) (lf 7674728341350577111096) (lf 13624270987)) (node (lf 61026184060943) (lf 109961632350236) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912455614661) (lf 1130538756333289492) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781927) (lf 1153052355618258952) (lf 16577781927) (lf 16577781927))) (node (node (lf 15944596496403) (lf 10940022812) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702591025301) (lf 139649654702126) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510223437) (lf 1130504672546062372) (lf 6510223437) (lf 6510223437)) (node (lf 16577880275) (lf 8560181040999756775438) (lf 16577880275) (lf 16577880275))) (node (node (lf 101715094462613) (lf 17046986878) (lf 101715094462613) (lf 101715094462613)) (node (lf 516157) (lf 123158993305676) (lf 516157) (lf 516157)) (node (lf 1108007568553951430) (lf 1130534360702631992) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204310388927) (lf 1153030366324899862) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 7231862348606289805445) (lf 3391803) (lf 17181884534) (lf 7231862348606289805445)) (node (lf 12416589961) (lf 95667712540696) (lf 12416589961) (lf 12416589961)) (node (lf 97926681115943860034904130) (lf 10403037198) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892547) (lf 82472499068936) (lf 1892547) (lf 1892547))) (node (node (lf 112710479093893) (lf 3449251) (lf 8560226106682844512324) (lf 112710479093893)) (node (lf 8781505959783715651750) (lf 7896017206044386557996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1663051) (lf 1130512368188047382) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 108861046964236) (lf 16040943819) (lf 16040943819))) (node (node (lf 117108525703317) (lf 13087637548) (lf 117108525703317) (lf 117108525703317)) (node (lf 30239992635415) (lf 112162266251316) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709085556937) (lf 1130500274633703462) (lf 123709085556937) (lf 123709085556937)) (node (lf 13798732086116386390102) (lf 114359142055956) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 10478164998020038557708) (lf 810733698323546128) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 2056371) (lf 1130484879457419272) (lf 2056371) (lf 2056371)) (node (lf 1549291054145634376) (lf 1098986071620747332) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 3260675) (lf 17181212708) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10134610055) (lf 3162439) (lf 9076680881059448520742) (lf 10134610055)) (node (lf 15772016811) (lf 112160387203096) (lf 15772016811) (lf 15772016811)) (node (lf 1630279) (lf 1062934733740933134) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 129751499767816) (lf 7852564549) (lf 7852564549))) (node (node (lf 95667109314694) (lf 107213926793232) (lf 8707908146763358076998) (lf 95667109314694)) (node (lf 11879702701) (lf 9371846803936382615596) (lf 11879702701) (lf 11879702701)) (node (lf 100344827939109294114947084) (lf 11141341222) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1040495) (lf 1153051256375050252) (lf 1040495) (lf 1040495))) (node (node (lf 5838675991) (lf 819754099167117364) (lf 5838675991) (lf 5838675991)) (node (lf 9076653869361651925158) (lf 9371864823832450269238) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327135158341) (lf 1130537658029604902) (lf 64327135158341) (lf 64327135158341)) (node (lf 9372058511608756486326) (lf 101165136543766) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1368227) (lf 810743593928343568) (lf 1368227) (lf 1368227)) (node (lf 12685058205) (lf 1130517864806744072) (lf 12685058205) (lf 12685058205)) (node (lf 1728715) (lf 1107994370387132486) (lf 1728715) (lf 1728715)) (node (lf 3408145) (lf 127555160834096) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 155653) (lf 3277077) (lf 17181311024) (lf 155653)) (node (lf 10773348927599370608674) (lf 954858784151683088) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4362592303) (lf 1071941932593037320) (lf 4362592303) (lf 4362592303)) (node (lf 9224371956932425629850) (lf 1130531063778312272) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 13356032135) (lf 3375437) (lf 1153030367398641702) (lf 13356032135)) (node (lf 59926403964941) (lf 123155503644696) (lf 59926403964941) (lf 59926403964941)) (node (lf 127008023044231) (lf 1107970730014720014) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638241477) (lf 6789140484234552836104) (lf 15638241477) (lf 15638241477))) (node (node (lf 95667109314694) (lf 107215269134352) (lf 8781713137456840015942) (lf 95667109314694)) (node (lf 3691421747) (lf 117659287601196) (lf 3691421747) (lf 3691421747)) (node (lf 112713566560397) (lf 12349038648) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735087) (lf 7305586271203111387150) (lf 8523735087) (lf 8523735087))) (node (node (lf 84023517546404981246148614) (lf 1144013272338382900) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35737953558581) (lf 123157516910646) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704470319301) (lf 828759098861748272) (lf 134704470319301) (lf 134704470319301)) (node (lf 17249001657) (lf 129752439291926) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 1204363) (lf 3227941) (lf 135253084520516) (lf 1204363)) (node (lf 10847144907794593103878) (lf 900825483422728208) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1581121) (lf 1130493675819008012) (lf 1581121) (lf 1581121)) (node (lf 17114603743) (lf 1130538761970434152) (lf 17114603743) (lf 17114603743))) (node (node (lf 110511187370117) (lf 3318163) (lf 8560226095687728234544) (lf 110511187370117)) (node (lf 130304812884133) (lf 98966515908636) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729259986953) (lf 882790749048438804) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798663) (lf 7674737322161552801800) (lf 7986798663) (lf 7986798663))) (node (node (lf 10035389090457605734408) (lf 10939990040) (lf 1153055660595642472) (lf 10035389090457605734408)) (node (lf 64325255864341) (lf 7896107279136445759534) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436399631) (lf 16510050422) (lf 5436399631) (lf 5436399631)) (node (lf 7315726385) (lf 8560027918612425900046) (lf 7315726385) (lf 7315726385))) (node (node (lf 31337759301653) (lf 13423108168) (lf 31337759301653) (lf 31337759301653)) (node (lf 12416639129) (lf 112163608428616) (lf 12416639129) (lf 12416639129)) (node (lf 5839052823) (lf 1130538758212337712) (lf 5839052823) (lf 5839052823)) (node (lf 2056435) (lf 7674674279463350894614) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630814725) (lf 3457327) (lf 130857453863016) (lf 4630814725)) (node (lf 11879637129) (lf 1144030862041055248) (lf 11879637129) (lf 11879637129)) (node (lf 1153027620231119024) (lf 1130534357749841932) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 942183) (lf 140754334679156) (lf 942183) (lf 942183))) (node (node (lf 42333143932939) (lf 3375473) (lf 7674737348549831868472) (lf 42333143932939)) (node (lf 91277957943850287122169894) (lf 117658213859356) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128106595147913) (lf 738675561106538518) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047258185) (lf 7231763265011608305676) (lf 7047258185) (lf 7047258185))) (node (node (lf 46732801187861) (lf 878297596391964716) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424759972) (lf 7379562419573154644020) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 794705) (lf 1044925283906158628) (lf 794705) (lf 794705)) (node (lf 1675403390463148084) (lf 9076734911060837531662) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 828746454143238280) (lf 810731499300257808) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564861) (lf 123159664394326) (lf 1564861) (lf 1564861)) (node (lf 9076798001593970114710) (lf 140749837656120) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445881521099197104318) (lf 91270471270436) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4764803079) (lf 3375425) (lf 9076689887159191650340) (lf 4764803079)) (node (lf 1044936280432230564) (lf 7084369463003828371480) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 117111747322053) (lf 1130494775464869902) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990851) (lf 7674521149379438624776) (lf 1990851) (lf 1990851))) (node (node (lf 918828891447050372) (lf 3383707) (lf 1153035866970128452) (lf 918828891447050372)) (node (lf 1450033) (lf 100067101294636) (lf 1450033) (lf 1450033)) (node (lf 13758980235) (lf 1130533258909286422) (lf 13758980235) (lf 13758980235)) (node (lf 7315497005) (lf 135249326424076) (lf 7315497005) (lf 7315497005))) (node (node (lf 117108525670533) (lf 864786796906020910) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957911) (lf 139650057355316) (lf 101717107957911) (lf 101717107957911)) (node (lf 123159329734856) (lf 891803996086911014) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577880279) (lf 17181081620) (lf 16577880279) (lf 16577880279))) (node (node (lf 990895282651873420) (lf 10469212176) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548349) (lf 1130493675550572552) (lf 1548349) (lf 1548349)) (node (lf 761931) (lf 140754334285892) (lf 761931) (lf 761931)) (node (lf 3547567) (lf 114360350015526) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548871) (lf 3375389) (lf 127555697705016) (lf 548871)) (node (lf 12148121765) (lf 864790088797028368) (lf 12148121765) (lf 12148121765)) (node (lf 516151) (lf 1107970729612066824) (lf 516151) (lf 516151)) (node (lf 6510321693) (lf 1098992668690514000) (lf 6510321693) (lf 6510321693))) (node (node (lf 40133315338247) (lf 3408207) (lf 1153049059096592422) (lf 40133315338247)) (node (lf 59926672416781) (lf 7379472334386467536924) (lf 59926672416781) (lf 59926672416781)) (node (lf 8486466154191170060422) (lf 698140415546802196) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676901) (lf 7305658325498614562824) (lf 15906676901) (lf 15906676901))) (node (node (lf 26939175854089) (lf 112163272884240) (lf 8707908152260916215888) (lf 26939175854089)) (node (lf 16308936883) (lf 139649520484396) (lf 16308936883) (lf 16308936883)) (node (lf 114912724033677) (lf 13288824902) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144045712696983726) (lf 91268994875406) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 118207768879239) (lf 12215148598) (lf 118207768879239) (lf 118207768879239)) (node (lf 1405154423445291032) (lf 9371846814931498893376) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 121510330671253) (lf 891809493645049904) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443580601) (lf 17181098006) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 1597587) (lf 3162407) (lf 129755660517446) (lf 1597587)) (node (lf 15503581351) (lf 1144019866924613648) (lf 15503581351) (lf 15503581351)) (node (lf 1441187619047702584) (lf 1130500272888872972) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 193520556802128) (lf 1099008061853302892) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 1138699) (lf 3490145) (lf 8707908134668730171440) (lf 1138699)) (node (lf 8707655931444491223180) (lf 7527136358968959959068) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7047028805) (lf 1130517865612050452) (lf 7047028805) (lf 7047028805)) (node (lf 16577798375) (lf 8560226073697495678984) (lf 16577798375) (lf 16577798375))) (node (node (lf 12013707411) (lf 774708756574732316) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 112161863598126) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7449665551) (lf 2097275) (lf 7449665551) (lf 7449665551)) (node (lf 1657385142991847472) (lf 8781442890692871716878) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 3825410071) (lf 13691805772) (lf 3825410071) (lf 3825410071)) (node (lf 12416622745) (lf 9371909869724328706120) (lf 12416622745) (lf 12416622745)) (node (lf 65426780905495) (lf 891813891691561016) (lf 65426780905495) (lf 65426780905495)) (node (lf 1720444884832141374) (lf 8707745990788493377558) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 13221568645) (lf 3424565) (lf 134156257230956) (lf 13221568645)) (node (lf 15637733513) (lf 6715317487938654404632) (lf 15637733513) (lf 15637733513)) (node (lf 1614019) (lf 1130538755796418572) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 78074452492296) (lf 1892581) (lf 1892581))) (node (node (lf 42334217707533) (lf 3539315) (lf 1153035866164822072) (lf 42334217707533)) (node (lf 97318524477583) (lf 7084333445201925619756) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107132035209) (lf 792718756635082774) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257865) (lf 82472767504396) (lf 15638257865) (lf 15638257865))) (node (node (lf 99516071190675) (lf 900814494413422636) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424645268) (lf 105565196386356) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 44535388905489) (lf 1130534359360454692) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443662517) (lf 1153003977911222292) (lf 16443662517) (lf 16443662517))) (node (node (lf 1269907) (lf 918817891967762448) (lf 1269907) (lf 1269907)) (node (lf 2056381) (lf 129752774959212) (lf 2056381) (lf 2056381)) (node (lf 6510272585) (lf 1130517868833275972) (lf 6510272585) (lf 6510272585)) (node (lf 141304358772929) (lf 108862657576996) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 2617434119) (lf 3506497) (lf 9076590809066900946982) (lf 2617434119)) (node (lf 1044936280432214152) (lf 7527136356769936703512) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 125908377247941) (lf 882790748645785614) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315726437) (lf 90169080578056) (lf 7315726437) (lf 7315726437))) (node (node (lf 1171471) (lf 3506559) (lf 9003074065242245660740) (lf 1171471)) (node (lf 35737416622097) (lf 7822284272944942678060) (lf 35737416622097) (lf 35737416622097)) (node (lf 42336231399437) (lf 1130537656955863062) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307833233612) (lf 7674638245168773726220) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 7822122132367603810436) (lf 900827139535339566) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802102669479) (lf 8265006136212335362102) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430150867) (lf 1044926383417786406) (lf 14430150867) (lf 14430150867)) (node (lf 17114783927) (lf 8707908119275567382548) (lf 17114783927) (lf 17114783927))) (node (node (lf 19193643030) (lf 819749693805658128) (lf 19193643030) (lf 19193643030)) (node (lf 4094074925) (lf 828747552714588168) (lf 4094074925) (lf 4094074925)) (node (lf 1810635) (lf 1130531063107223622) (lf 1810635) (lf 1810635)) (node (lf 3293449) (lf 134151559610406) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138821) (lf 3359007) (lf 135252279214136) (lf 1138821)) (node (lf 15369412773) (lf 1144013269854748688) (lf 15369412773) (lf 15369412773)) (node (lf 1040447) (lf 140754333794312) (lf 1040447) (lf 1040447)) (node (lf 15101305045) (lf 140754334384208) (lf 15101305045) (lf 15101305045))) (node (node (lf 9740205138888510980100) (lf 3211609) (lf 1153022671488221232) (lf 9740205138888510980100)) (node (lf 90673421238059478307602444) (lf 94568469331996) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 4899528773) (lf 738675560972320788) (lf 4899528773) (lf 4899528773)) (node (lf 9003074085041038983332) (lf 7674674271766769500168) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 44531361882121) (lf 734172511369134104) (lf 9003074071839315427408) (lf 44531361882121)) (node (lf 8929043885775664726162) (lf 7379517380278345973806) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130305886822541) (lf 15570526312) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144045712696983726) (lf 108861181181966) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 819738705199775878) (lf 12886237248) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12416639157) (lf 9371864829330008408128) (lf 12416639157) (lf 12416639157)) (node (lf 1098999269653364884) (lf 1044931880975925296) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140753999134904) (lf 6494001593950499291158) (lf 140753999134904) (lf 140753999134904)))) (node (node (node (lf 1409359877) (lf 3309863) (lf 17181491270) (lf 1409359877)) (node (lf 100617059360903) (lf 1008916274136809488) (lf 100617059360903) (lf 100617059360903)) (node (lf 106115691389105) (lf 891797947766325260) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709958095056) (lf 1130537662861443182) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 11476770955) (lf 3195235) (lf 1153055656837546032) (lf 11476770955)) (node (lf 1433647) (lf 7527172387765978988572) (lf 1433647) (lf 1433647)) (node (lf 5436416009) (lf 1071941933398343700) (lf 5436416009) (lf 5436416009)) (node (lf 16040911047) (lf 1153049057083326472) (lf 16040911047) (lf 16040911047))) (node (node (lf 14161436819) (lf 810737553593761820) (lf 14161436819) (lf 14161436819)) (node (lf 103916265447573) (lf 9371909855430677545006) (lf 103916265447573) (lf 103916265447573)) (node (lf 1504262754050555918) (lf 792723704772952100) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 16577896691) (lf 7305793436785970806798) (lf 16577896691) (lf 16577896691))) (node (node (lf 3825410057) (lf 14362894422) (lf 3825410057) (lf 3825410057)) (node (lf 1581241) (lf 116561923440716) (lf 1581241) (lf 1581241)) (node (lf 135804653068487) (lf 1130531062167699512) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304358953151) (lf 8560181045397803286550) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 11074183301) (lf 3211577) (lf 17181818990) (lf 11074183301)) (node (lf 12416491657) (lf 6715389545532692463640) (lf 12416491657) (lf 12416491657)) (node (lf 1613893) (lf 1130484879860072462) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 8707529810309797806088) (lf 1876131) (lf 1876131))) (node (node (lf 112710479093899) (lf 3252619) (lf 8781541999571487998020) (lf 112710479093899)) (node (lf 131404458746023) (lf 7379508371979579588652) (lf 131404458746023) (lf 131404458746023)) (node (lf 1044945627757707400) (lf 882790749182656534) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449976939) (lf 96766418878476) (lf 7449976939) (lf 7449976939))) (node (node (lf 117110136283283) (lf 954857684640038947) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339772698647) (lf 109963242962996) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510223433) (lf 140748495478820) (lf 6510223433) (lf 6510223433)) (node (lf 1103514964915290292) (lf 101165002326036) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1279072873654419468) (lf 1143997876691730448) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 2056383) (lf 698136016694919176) (lf 2056383) (lf 2056383)) (node (lf 6510256153) (lf 1130533261996294212) (lf 6510256153) (lf 6510256153)) (node (lf 3187075) (lf 130852890460196) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134560903) (lf 3195205) (lf 7674728331454972461094) (lf 10134560903)) (node (lf 11611234443) (lf 109961363914776) (lf 11611234443) (lf 11611234443)) (node (lf 8412634141899923931268) (lf 936833944174329870) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852630117) (lf 108860778528776) (lf 7852630117) (lf 7852630117))) (node (node (lf 3154239499) (lf 107212852920336) (lf 8560226107782356140102) (lf 3154239499)) (node (lf 4362477613) (lf 9371810775139363586092) (lf 4362477613) (lf 4362477613)) (node (lf 51132458639373) (lf 140754333909014) (lf 51132458639373) (lf 51132458639373)) (node (lf 1067481769849749676) (lf 8560226075896518934540) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7822230220957885309060) (lf 11678277678) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105015642742935) (lf 109963377180726) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430134419) (lf 1071947981182058534) (lf 14430134419) (lf 14430134419)) (node (lf 140204310421719) (lf 90170020102166) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 319523) (lf 954857684640038928) (lf 319523) (lf 319523)) (node (lf 12953559213) (lf 891797947497889800) (lf 12953559213) (lf 12953559213)) (node (lf 1827019) (lf 1130534361642156102) (lf 1827019) (lf 1827019)) (node (lf 3244301) (lf 107763951239216) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138823) (lf 3490079) (lf 127556503011396) (lf 1138823)) (node (lf 8412526040113556504708) (lf 954863182198259728) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819292335) (lf 698140415009931276) (lf 12819292335) (lf 12819292335)) (node (lf 14832803997) (lf 1130534363923857512) (lf 14832803997) (lf 14832803997))) (node (node (lf 10268778631) (lf 3440987) (lf 8707755012281399296048) (lf 10268778631)) (node (lf 130304007577765) (lf 9371729701549977747484) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729796874311) (lf 792718756500865044) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274567) (lf 7674728314962298044424) (lf 7047274567) (lf 7047274567))) (node (node (lf 10035389073414974177288) (lf 810737553325326360) (lf 8781713156148537688168) (lf 10035389073414974177288)) (node (lf 64324987412517) (lf 7527136368864564609070) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707854109071898132620) (lf 15973179502) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449944145) (lf 130851414065166) (lf 7449944145) (lf 7449944145))) (node (node (lf 963870386017198214) (lf 918844288233209928) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 106115288719513) (lf 117660629778496) (lf 106115288719513) (lf 106115288719513)) (node (lf 1761367) (lf 1071953478740197424) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 7305703369191469744150) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2483134469) (lf 3391789) (lf 134154378182736) (lf 2483134469)) (node (lf 12416508069) (lf 1008918473160097808) (lf 12416508069) (lf 12416508069)) (node (lf 869299194305118384) (lf 1130531059214909452) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 140752589652176) (lf 140754334629998) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 13624500363) (lf 3309929) (lf 8560172056890246201400) (lf 13624500363)) (node (lf 25841409253391) (lf 9371846795140289593372) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595147973) (lf 140747891441684) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 1153055654153191432) (lf 15503777959) (lf 15503777959))) (node (node (lf 46731190509587) (lf 13087506460) (lf 46731190509587) (lf 46731190509587)) (node (lf 103915996881045) (lf 7379517383576880857140) (lf 103915996881045) (lf 103915996881045)) (node (lf 663629) (lf 882795697320525860) (lf 663629) (lf 663629)) (node (lf 16577880243) (lf 8781541969884674048014) (lf 16577880243) (lf 16577880243))) (node (node (lf 101715094462601) (lf 17047249022) (lf 101715094462601) (lf 101715094462601)) (node (lf 499755) (lf 139651667968076) (lf 499755) (lf 499755)) (node (lf 999917328870719638) (lf 1098979474550980664) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140203773386943) (lf 9076734915458884042774) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1105927) (lf 3473723) (lf 7231871364596804927524) (lf 1105927)) (node (lf 15637881009) (lf 9371729699350954491928) (lf 15637881009) (lf 15637881009)) (node (lf 97926090784102505085681668) (lf 16845488142) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892515) (lf 6124994647185017716744) (lf 1892515) (lf 1892515))) (node (node (lf 112711552835717) (lf 3187075) (lf 8707800059272789360708) (lf 112711552835717)) (node (lf 8781442908838841073806) (lf 98967589650476) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 630859) (lf 936833944711200790) (lf 630859) (lf 630859)) (node (lf 15772246187) (lf 114358605185036) (lf 15772246187) (lf 15772246187))) (node (node (lf 99516071190661) (lf 1144008874291871788) (lf 99516071190661) (lf 99516071190661)) (node (lf 34638307581975) (lf 9371900851529957670964) (lf 34638307581975) (lf 34638307581975)) (node (lf 123159329734856) (lf 828753601303609382) (lf 123159329734856) (lf 123159329734856)) (node (lf 13798732086116386258998) (lf 127553281785876) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 103914386137229) (lf 819740897712504848) (lf 103914386137229) (lf 103914386137229)) (node (lf 1400987) (lf 1130485978969063432) (lf 1400987) (lf 1400987)) (node (lf 1549291054145634328) (lf 1130537660042870852) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 3285391) (lf 96768163708966) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208351879) (lf 3211591) (lf 1153029267886997542) (lf 11208351879)) (node (lf 15771984011) (lf 116558433779736) (lf 15771984011) (lf 15771984011)) (node (lf 5839069255) (lf 1130533258372415502) (lf 5839069255) (lf 5839069255)) (node (lf 7852564517) (lf 130851011411976) (lf 7852564517) (lf 7852564517))) (node (node (lf 9597698182) (lf 95668450738192) (lf 8781695123058330501190) (lf 9597698182)) (node (lf 106114751783085) (lf 7822338316140471222316) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912724082885) (lf 16845684774) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735087) (lf 1153055654421626892) (lf 8523735087) (lf 8523735087))) (node (node (lf 47832447000599) (lf 864790095440904244) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925142) (lf 116560447045686) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7852433477) (lf 1107976778201088038) (lf 7852433477) (lf 7852433477)) (node (lf 17249001717) (lf 107762206408726) (lf 17249001717) (lf 17249001717))) (node (node (lf 1400995) (lf 819750793317302288) (lf 1400995) (lf 1400995)) (node (lf 12684992669) (lf 1044920334828765192) (lf 12684992669) (lf 12684992669)) (node (lf 2056403) (lf 1130538759688732742) (lf 2056403) (lf 2056403)) (node (lf 3457297) (lf 129754184122416) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 90119) (lf 3162391) (lf 107764488110136) (lf 90119)) (node (lf 10773348923200854310916) (lf 963865983540641808) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 532543) (lf 1130534357481406472) (lf 532543) (lf 532543)) (node (lf 1810525) (lf 1130533262801600592) (lf 1810525) (lf 1810525))) (node (node (lf 7305658333200028598407) (lf 3391821) (lf 8560226090190170095654) (lf 7305658333200028598407)) (node (lf 33538393350181) (lf 139648178307096) (lf 33538393350181) (lf 33538393350181)) (node (lf 1035945575462789314) (lf 1130538755930636302) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638241445) (lf 8707601867903835865096) (lf 15638241445) (lf 15638241445))) (node (node (lf 9346855575561) (lf 109962102112272) (lf 1153052359779008582) (lf 9346855575561)) (node (lf 3691405331) (lf 9371909854331165917228) (lf 3691405331) (lf 3691405331)) (node (lf 130305886871693) (lf 16845832248) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203773485231) (lf 9076473702282449567758) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 100615582834835) (lf 864791194952532022) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772813337) (lf 139650191573046) (lf 31339772813337) (lf 31339772813337)) (node (lf 117112149942421) (lf 1130504673351368752) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577798329) (lf 130851950936086) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1335435) (lf 3260709) (lf 17181474884) (lf 1335435)) (node (lf 10847144912192639614982) (lf 918839882200645648) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 35738222010417) (lf 747682759690207244) (lf 35738222010417) (lf 35738222010417)) (node (lf 17114587351) (lf 140753058881640) (lf 17114587351) (lf 17114587351))) (node (node (lf 13490004101) (lf 3375457) (lf 8707800048277673082928) (lf 13490004101)) (node (lf 130303739076749) (lf 7084369465202851627036) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436416069) (lf 891797948303196180) (lf 5436416069) (lf 5436416069)) (node (lf 7986798631) (lf 8560181037701221892104) (lf 7986798631) (lf 7986798631))) (node (node (lf 1543675923) (lf 13087473688) (lf 1153056760107286632) (lf 1543675923)) (node (lf 64325524299813) (lf 8265042160611307880494) (lf 64325524299813) (lf 64325524299813)) (node (lf 7449747471) (lf 16509788278) (lf 7449747471) (lf 7449747471)) (node (lf 7315529777) (lf 8781388847497343172622) (lf 7315529777) (lf 7315529777))) (node (node (lf 1677910037) (lf 13423370312) (lf 1677910037) (lf 1677910037)) (node (lf 12953526453) (lf 9371864833728054919240) (lf 12953526453) (lf 12953526453)) (node (lf 7986667543) (lf 140749300785200) (lf 7986667543) (lf 7986667543)) (node (lf 2056427) (lf 1153022669743390742) (lf 2056427) (lf 2056427)))) (node (node (node (lf 9463472261) (lf 3506479) (lf 135255500439656) (lf 9463472261)) (node (lf 15637815463) (lf 14362001424) (lf 15637815463) (lf 15637815463)) (node (lf 1153027620096901296) (lf 1098963530625744908) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 843843) (lf 76974940848136) (lf 843843) (lf 843843))) (node (node (lf 24740152582149) (lf 3457393) (lf 8560181064089500958776) (lf 24740152582149)) (node (lf 91277957943850287122169870) (lf 123155772080156) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128107132035269) (lf 1130493676490096662) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621353597059760200) (lf 7305550241306580729868) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 83418980732527781374738436) (lf 810742501865848876) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857885867424759956) (lf 7527136372163099492404) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510223377) (lf 1062939682415673380) (lf 6510223377) (lf 6510223377)) (node (lf 13724904574675183108148) (lf 1153035863346249742) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 101165338640520) (lf 819738698689216528) (lf 101165338640520) (lf 101165338640520)) (node (lf 1548467) (lf 139652339056726) (lf 1548467) (lf 1548467)) (node (lf 6510272597) (lf 891820488761327684) (lf 6510272597) (lf 6510272597)) (node (lf 9408965512754617893054) (lf 96768029491236) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1543626759) (lf 3408193) (lf 1153030367264423972) (lf 1543626759)) (node (lf 1044931881714614408) (lf 7379517368183718068248) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 125907840344261) (lf 792718756098211854) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990819) (lf 8559964864919107715080) (lf 1990819) (lf 1990819))) (node (node (lf 918828892453707914) (lf 3408255) (lf 8707908145663846449220) (lf 918828892453707914)) (node (lf 35737416622125) (lf 9371765739143089799212) (lf 35737416622125) (lf 35737416622125)) (node (lf 15772246155) (lf 1071941933532561430) (lf 15772246155) (lf 15772246155)) (node (lf 13429720636300764741676) (lf 17181016076) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 117110136348821) (lf 900815587817930787) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015777091735) (lf 7527136373262611120182) (lf 105015777091735) (lf 105015777091735)) (node (lf 5839167571) (lf 1130512369261789222) (lf 5839167571) (lf 5839167571)) (node (lf 16577880247) (lf 8781478922788425629716) (lf 16577880247) (lf 16577880247))) (node (node (lf 8117414155484147122316) (lf 1144000075715018768) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362575925) (lf 747682759421771784) (lf 4362575925) (lf 4362575925)) (node (lf 1558312547454173258) (lf 936857584546742342) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 3178761) (lf 127554489745446) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 155659) (lf 3391773) (lf 129754720993336) (lf 155659)) (node (lf 11611185285) (lf 900818886352863248) (lf 11611185285) (lf 11611185285)) (node (lf 8523341879) (lf 1130538755527983112) (lf 8523341879) (lf 8523341879)) (node (lf 6241820749) (lf 1130537660848177232) (lf 6241820749) (lf 6241820749))) (node (node (lf 13745036271621) (lf 3457359) (lf 7231952435987167510576) (lf 13745036271621)) (node (lf 59926403915789) (lf 7527046286976412385308) (lf 59926403915789) (lf 59926403915789)) (node (lf 1035945575395639430) (lf 1130485979774369812) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547845) (lf 8707610875103090622472) (lf 16443547845) (lf 16443547845))) (node (node (lf 44531361898505) (lf 117660831105040) (lf 8781695128555888640080) (lf 44531361898505)) (node (lf 12282388627) (lf 7822230230848925761582) (lf 12282388627) (lf 12282388627)) (node (lf 130306155323533) (lf 16845946950) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407344877742) (lf 96766553096206) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118209782161559) (lf 1144014371850010678) (lf 118209782161559) (lf 118209782161559)) (node (lf 1405158271937331224) (lf 7822338327135587500096) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 134704470204565) (lf 1130512369932877872) (lf 134704470204565) (lf 134704470204565)) (node (lf 17248886969) (lf 7231862349700968775702) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 7158066364012550996100) (lf 3211559) (lf 130855172161606) (lf 7158066364012550996100)) (node (lf 12282290311) (lf 918844280247222288) (lf 12282290311) (lf 12282290311)) (node (lf 1441187619047702576) (lf 828747552983023628) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 141302345490641) (lf 1130537662727225452) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1006739467) (lf 3514795) (lf 8781695110963702595632) (lf 1006739467)) (node (lf 8707709976289488486540) (lf 7822284264148849655836) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 4899512329) (lf 1044920335634071572) (lf 4899512329) (lf 4899512329)) (node (lf 15638257863) (lf 8707800026287440527368) (lf 15638257863) (lf 15638257863))) (node (node (lf 14161191059) (lf 878296495806578716) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740181) (lf 9371864819434403758126) (lf 101716973740181) (lf 101716973740181)) (node (lf 1504262754050588742) (lf 2097403) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 1657384043480219696) (lf 1153018271159943182) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 31337759285257) (lf 14228414548) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515701) (lf 123158724870216) (lf 1515701) (lf 1515701)) (node (lf 135804116164807) (lf 1130512370469748792) (lf 135804116164807) (lf 135804116164807)) (node (lf 1720444884832075838) (lf 9076680872263355498518) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 10000375941) (lf 3408183) (lf 135255768875116) (lf 10000375941)) (node (lf 12416589989) (lf 7379400274593406222360) (lf 12416589989) (lf 12416589989)) (node (lf 1630403) (lf 140747891376140) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 1152999579059339272) (lf 1925349) (lf 1925349))) (node (node (lf 42334217805837) (lf 3195253) (lf 7674737355146901635140) (lf 42334217805837)) (node (lf 131403519221927) (lf 8264925065921484406828) (lf 131403519221927) (lf 131403519221927)) (node (lf 1044949476249747652) (lf 1130500273559961622) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638241481) (lf 1153003977374351372) (lf 15638241481) (lf 15638241481))) (node (node (lf 117108257235091) (lf 900827139401121836) (lf 117108257235091) (lf 117108257235091)) (node (lf 1499191) (lf 9371810779537410097204) (lf 1499191) (lf 1499191)) (node (lf 6510223437) (lf 1098968479434702884) (lf 6510223437) (lf 6510223437)) (node (lf 16443547861) (lf 90169885884436) (lf 16443547861) (lf 16443547861))) (node (node (lf 1269899) (lf 954846689523597328) (lf 1269899) (lf 1269899)) (node (lf 1564851) (lf 130852286586990) (lf 1564851) (lf 1564851)) (node (lf 6510272537) (lf 1044942876092203076) (lf 6510272537) (lf 6510272537)) (node (lf 17248821441) (lf 114360215797796) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4764917767) (lf 3522881) (lf 1153018272770555942) (lf 4764917767)) (node (lf 3154485291) (lf 105563317338136) (lf 3154485291) (lf 3154485291)) (node (lf 117111747289221) (lf 1130511268139532302) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852597349) (lf 96766150443016) (lf 7852597349) (lf 7852597349))) (node (node (lf 3154255887) (lf 3539327) (lf 1153051260133146692) (lf 3154255887)) (node (lf 4362477615) (lf 7896071249239915102252) (lf 4362477615) (lf 4362477615)) (node (lf 59928820162629) (lf 1107970730551590934) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307833233580) (lf 1153018271025725452) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 7822230220957885309074) (lf 918829992434565166) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135802102669463) (lf 105565330604086) (lf 135802102669463) (lf 135802102669463)) (node (lf 16309199059) (lf 1130531060959739942) (lf 16309199059) (lf 16309199059)) (node (lf 16577781975) (lf 1153051256911921172) (lf 16577781975) (lf 16577781975))) (node (node (lf 19193643022) (lf 864785690750451728) (lf 19193643022) (lf 19193643022)) (node (lf 4094074909) (lf 1130504670667014152) (lf 4094074909) (lf 4094074909)) (node (lf 2056413) (lf 1062958374113345606) (lf 2056413) (lf 2056413)) (node (lf 3326217) (lf 135251071254566) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204357) (lf 3408159) (lf 17181376568) (lf 1204357)) (node (lf 99517413499013) (lf 864791188308672528) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575607) (lf 698136016963354636) (lf 12953575607) (lf 12953575607)) (node (lf 15101305037) (lf 1062977065811017832) (lf 15101305037) (lf 15101305037))) (node (node (lf 9740205143286557491204) (lf 3277145) (lf 7305793455477668479024) (lf 9740205143286557491204)) (node (lf 97318390292621) (lf 9371720694350722990108) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729259987013) (lf 1130493676355878932) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 8781478916191355863048) (lf 1892455) (lf 1892455))) (node (node (lf 44533509398541) (lf 774708756306296856) (lf 1153051260938453072) (lf 44533509398541)) (node (lf 1482805) (lf 7896026214343152943150) (lf 1482805) (lf 1482805)) (node (lf 8707854109071898132676) (lf 16846225512) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449976937) (lf 114358739402766) (lf 7449976937) (lf 7449976937))) (node (node (lf 963853893275631750) (lf 13087801408) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101717107974297) (lf 116561118134336) (lf 101717107974297) (lf 101717107974297)) (node (lf 1098995421161226388) (lf 1130531061630828592) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 135256306679992) (lf 7231871356900223533078) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 2483101701) (lf 3326247) (lf 127557308317776) (lf 2483101701)) (node (lf 127005875364007) (lf 13422362640) (lf 127005875364007) (lf 127005875364007)) (node (lf 141300197744817) (lf 1130512367516958732) (lf 141300197744817) (lf 141300197744817)) (node (lf 140752589668572) (lf 1108016360619688046) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 13624254603) (lf 3178857) (lf 1153056756349190192) (lf 13624254603)) (node (lf 26941189316623) (lf 7822320292945868685340) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729796874249) (lf 1130534358286712852) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 9003074032256896827400) (lf 16040911015) (lf 16040911015))) (node (node (lf 7748434236364146507923) (lf 819744752848519196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 123156980039726) (lf 101716973625493) (lf 101716973625493)) (node (lf 1712209) (lf 1130500274499485732) (lf 1712209) (lf 1712209)) (node (lf 16443662547) (lf 8560172033800502018062) (lf 16443662547) (lf 16443662547))) (node (node (lf 10330428896601853558792) (lf 15033720928) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953526425) (lf 9371900864724097204300) (lf 12953526425) (lf 12953526425)) (node (lf 122609976533143) (lf 1130533261190987832) (lf 122609976533143) (lf 122609976533143)) (node (lf 141304358887647) (lf 8707754997987748134934) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 13221666949) (lf 3277113) (lf 135256305746036) (lf 13221666949)) (node (lf 15637880997) (lf 7084324427007554584600) (lf 15637880997) (lf 15637880997)) (node (lf 46734412161093) (lf 698140415144149006) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 8781316786604770230280) (lf 1925351) (lf 1925351))) (node (node (lf 112711552835723) (lf 3277175) (lf 9002902928456405270596) (lf 112711552835723)) (node (lf 131403384938639) (lf 7527082324569524437036) (lf 131403384938639) (lf 131403384938639)) (node (lf 1044949476249747592) (lf 1130511268676403222) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040960235) (lf 101164465455116) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321931657349) (lf 963864889196724268) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424767508519) (lf 9371846808334429126708) (lf 65424767508519) (lf 65424767508519)) (node (lf 5436416017) (lf 140754334023716) (lf 5436416017) (lf 5436416017)) (node (lf 2023543) (lf 107762072190996) (lf 2023543) (lf 2023543))) (node (node (lf 1279072875734867988) (lf 774704900767711248) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 1466539) (lf 1130481580922486792) (lf 1466539) (lf 1466539)) (node (lf 5704851481) (lf 1071964473856475204) (lf 5704851481) (lf 5704851481)) (node (lf 3195139) (lf 134151425392676) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208302727) (lf 3293509) (lf 8560172046994641551398) (lf 11208302727)) (node (lf 15772000427) (lf 9371846792941266337816) (lf 15772000427) (lf 15772000427)) (node (lf 8412670170696942895236) (lf 1044920335231418382) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693637) (lf 114358336749576) (lf 7315693637) (lf 7315693637))) (node (node (lf 3154239499) (lf 94568939094032) (lf 9076734941847163109446) (lf 3154239499)) (node (lf 3288702993) (lf 7527172396562072010796) (lf 3288702993) (lf 3288702993)) (node (lf 59928551661581) (lf 11007123492) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307430383788) (lf 8707800028486463782924) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1237015) (lf 13087653934) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 9371846809433940754486) (lf 135801968320663) (lf 135801968320663)) (node (lf 8929188018558074372242) (lf 1130534359494672422) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140204310323415) (lf 91269531746326) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 352291) (lf 11543085072) (lf 352291) (lf 352291)) (node (lf 12953559197) (lf 1130512367248523272) (lf 12953559197) (lf 12953559197)) (node (lf 2056415) (lf 1098987171132375110) (lf 2056415) (lf 2056415)) (node (lf 3293453) (lf 108863462883376) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204359) (lf 3522847) (lf 129755526299716) (lf 1204359)) (node (lf 1368103) (lf 963870381587218448) (lf 1368103) (lf 1368103)) (node (lf 17114325175) (lf 10403020812) (lf 17114325175) (lf 17114325175)) (node (lf 14832738461) (lf 1099005862830047336) (lf 14832738461) (lf 14832738461))) (node (node (lf 110511187370119) (lf 3473755) (lf 8781541988576371720240) (lf 110511187370119)) (node (lf 103915728511117) (lf 7379508363183486566428) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535120453641) (lf 1130500273425743892) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274535) (lf 8560172030501967134728) (lf 7047274535) (lf 7047274535))) (node (node (lf 82209907429028706310520840) (lf 819744752580083736) (lf 9003074085033454960744) (lf 82209907429028706310520840)) (node (lf 33538930286629) (lf 8265006131814288850990) (lf 33538930286629) (lf 33538930286629)) (node (lf 8707854107422429315212) (lf 16846274670) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449944113) (lf 134149948997646) (lf 7449944113) (lf 7449944113))) (node (node (lf 963870385950048390) (lf 954873085252239432) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953526455) (lf 123158187999296) (lf 12953526455) (lf 12953526455)) (node (lf 5839151175) (lf 1130534360165761072) (lf 5839151175) (lf 5839151175)) (node (lf 1040507) (lf 9076590800270807924758) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4630618117) (lf 3457325) (lf 135253889826896) (lf 4630618117)) (node (lf 11208532105) (lf 13690830864) (lf 11208532105) (lf 11208532105)) (node (lf 9445602264933595545776) (lf 1062934733606715404) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 843877) (lf 1108019659154571380) (lf 843877) (lf 843877))) (node (node (lf 7453250302387237781643) (lf 3342697) (lf 8781532985775163473976) (lf 7453250302387237781643)) (node (lf 34637770711055) (lf 7822338307344378200092) (lf 34637770711055) (lf 34637770711055)) (node (lf 110514274869385) (lf 140754333892628) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870068535266164902) (lf 1153056753664835592) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 29139004497941) (lf 1144003926019784732) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702859460757) (lf 7527091336166825705524) (lf 134702859460757) (lf 134702859460757)) (node (lf 5436448785) (lf 1130511269615927332) (lf 5436448785) (lf 5436448785)) (node (lf 16309182643) (lf 9076689875064563744782) (lf 16309182643) (lf 16309182643))) (node (node (lf 101715094446217) (lf 702645106632753168) (lf 101715094446217) (lf 101715094446217)) (node (lf 516139) (lf 117661971955796) (lf 516139) (lf 516139)) (node (lf 1108007568553951382) (lf 1130537659237564472) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9445881521099734106334) (lf 1153035863883120662) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1006706695) (lf 3506491) (lf 1153018272636338212) (lf 1006706695)) (node (lf 15637815433) (lf 7379508360984463310872) (lf 15637815433) (lf 15637815433)) (node (lf 97926681079912863791333380) (lf 738675560569667598) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 6493929528659879837704) (lf 1990891) (lf 1990891))) (node (node (lf 112711552966797) (lf 3219847) (lf 8781587035567761784900) (lf 112711552966797)) (node (lf 8781505959783715651726) (lf 9371756731943835041836) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 876619) (lf 1130517865746268182) (lf 876619) (lf 876619)) (node (lf 9224444023324234301610) (lf 127552744914956) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117108257235077) (lf 1144021519279570988) (lf 117108257235077) (lf 117108257235077)) (node (lf 65424633159703) (lf 8265105214304626065460) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027423944) (lf 1130504672680280102) (lf 14027423944) (lf 14027423944)) (node (lf 13798700558169410289718) (lf 129752305074196) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 846763051944411276) (lf 864776894657298448) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 2056363) (lf 10402988040) (lf 2056363) (lf 2056363)) (node (lf 1549285556453179416) (lf 1107993270875504708) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 3293443) (lf 101166210285606) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355835527) (lf 3260743) (lf 8560181054193896308774) (lf 13355835527)) (node (lf 1417261) (lf 9371900836136794882072) (lf 1417261) (lf 1417261)) (node (lf 98531217821732469624815622) (lf 1071941932995690510) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6778560549) (lf 134149546344456) (lf 6778560549) (lf 6778560549))) (node (node (lf 95667109314694) (lf 107214061027344) (lf 9003056051943247773766) (lf 95667109314694)) (node (lf 12953460911) (lf 112161729380396) (lf 12953460911) (lf 12953460911)) (node (lf 130306155323595) (lf 11812429872) (lf 130306155323595) (lf 130306155323595)) (node (lf 909359) (lf 81373390077966) (lf 909359) (lf 909359))) (node (node (lf 3691175955) (lf 900818892459933748) (lf 3691175955) (lf 3691175955)) (node (lf 9076626847213796245654) (lf 9371900852629469298742) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5704818709) (lf 1130538757541249062) (lf 5704818709) (lf 5704818709)) (node (lf 16577896681) (lf 108861718052886) (lf 16577896681) (lf 16577896681))) (node (node (lf 1466531) (lf 864786790262095888) (lf 1466531) (lf 1466531)) (node (lf 864795044384964764) (lf 1130531058946473992) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1728667) (lf 140750777180230) (lf 1728667) (lf 1728667)) (node (lf 3522833) (lf 130853695766576) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 155655) (lf 3277079) (lf 108863999754296) (lf 155655)) (node (lf 10773348927598900822020) (lf 11677319184) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8523358271) (lf 1098963530357309448) (lf 8523358271) (lf 8523358271)) (node (lf 6510321749) (lf 1071971070926241872) (lf 6510321749) (lf 6510321749))) (node (node (lf 1122313) (lf 3457357) (lf 1153035864956862502) (lf 1122313)) (node (lf 26941055082509) (lf 6641602571436743295004) (lf 26941055082509) (lf 26941055082509)) (node (lf 963880284776317062) (lf 140747891392526) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443613413) (lf 9002749773083725561864) (lf 16443613413) (lf 16443613413))) (node (node (lf 26939175854093) (lf 109964249595920) (lf 1153055658313941062) (lf 26939175854093)) (node (lf 12282405043) (lf 123156845821996) (lf 12282405043) (lf 12282405043)) (node (lf 121510062301381) (lf 13154607172) (lf 121510062301381) (lf 121510062301381)) (node (lf 140203773452463) (lf 1153003977508569102) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118207768879251) (lf 900819991971561526) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953558553) (lf 8265042170506912530496) (lf 35737953558553) (lf 35737953558553)) (node (lf 134704470319253) (lf 882802294390292528) (lf 134704470319253) (lf 134704470319253)) (node (lf 17248985321) (lf 134150485868566) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 1597579) (lf 3309861) (lf 114362497499206) (lf 1597579)) (node (lf 12282355879) (lf 954868679756480528) (lf 12282355879) (lf 12282355879)) (node (lf 11806208975238779568176) (lf 1130494775330652172) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 139653010940118) (lf 1071986464089030764) (lf 139653010940118) (lf 139653010940118))) (node (node (lf 13490135177) (lf 3408225) (lf 8781587024572645507120) (lf 13490135177)) (node (lf 6936768500368374268044) (lf 8264961085922410414108) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729796874309) (lf 1130512368053829652) (lf 57729796874309) (lf 57729796874309)) (node (lf 6912794663) (lf 8707754990291166740488) (lf 6912794663) (lf 6912794663))) (node (node (lf 10109185075051545919507) (lf 1144003925751349272) (lf 1153052362329145452) (lf 10109185075051545919507)) (node (lf 64324987297813) (lf 109962840309806) (lf 64324987297813) (lf 64324987297813)) (node (lf 7449698375) (lf 16846340214) (lf 7449698375) (lf 7449698375)) (node (lf 7047094321) (lf 7674593210272011567118) (lf 7047094321) (lf 7047094321))) (node (node (lf 31337759301641) (lf 1144024269602144328) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288703129) (lf 116561655005256) (lf 106115288703129) (lf 106115288703129)) (node (lf 47834326425623) (lf 882806692436803640) (lf 47834326425623) (lf 47834326425623)) (node (lf 2089087) (lf 7305793441184017317910) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10000343173) (lf 3522863) (lf 17181769832) (lf 10000343173)) (node (lf 12416508041) (lf 15033171984) (lf 12416508041) (lf 12416508041)) (node (lf 565315) (lf 1130537656284774412) (lf 565315) (lf 565315)) (node (lf 942187) (lf 9076428662987640897544) (lf 942187) (lf 942187))) (node (node (lf 24740957921293) (lf 3482023) (lf 8707755016679445807160) (lf 24740957921293)) (node (lf 91277957943850287122137102) (lf 139648446742556) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912455598217) (lf 747682760361295894) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257865) (lf 8559928838321111941132) (lf 15638257865) (lf 15638257865))) (node (node (lf 83418980840614172431630340) (lf 819749701120606252) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002839869819446395028) (lf 7822284277342989189172) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 663569) (lf 1130533259848810532) (lf 663569) (lf 663569)) (node (lf 1675403389523623988) (lf 82473304375316) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 101165338624136) (lf 864774695634010128) (lf 101165338624136) (lf 101165338624136)) (node (lf 1548459) (lf 139653010145376) (lf 1548459) (lf 1548459)) (node (lf 5839167561) (lf 1130512371275055172) (lf 5839167561) (lf 5839167561)) (node (lf 17249067233) (lf 101166076067876) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 2617368583) (lf 3440961) (lf 1153049058962374692) (lf 2617368583)) (node (lf 1044936279761125512) (lf 7896026202248525037592) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 112713432342661) (lf 828747553117241358) (lf 112713432342661) (lf 112713432342661)) (node (lf 8929278100447367282850) (lf 8707538817509052563464) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7527046286980775231620) (lf 3441023) (lf 9076843027138708570180) (lf 7527046286980775231620)) (node (lf 26941189365777) (lf 7379562415175108132908) (lf 26941189365777) (lf 26941189365777)) (node (lf 1053954476615417994) (lf 1130534358420930582) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307900154029) (lf 1153011673955860492) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117110136283269) (lf 900815593925050414) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802505339063) (lf 7822284278442500816950) (lf 135802505339063) (lf 135802505339063)) (node (lf 5704933395) (lf 936839992360697894) (lf 5704933395) (lf 5704933395)) (node (lf 17114783975) (lf 1153030366190682132) (lf 17114783975) (lf 17114783975))) (node (node (lf 157234323701774) (lf 783720896249823248) (lf 157234323701774) (lf 157234323701774)) (node (lf 4362575917) (lf 1130494775062216712) (lf 4362575917) (lf 4362575917)) (node (lf 1827037) (lf 1130517868967493702) (lf 1827037) (lf 1827037)) (node (lf 3211529) (lf 129753513033766) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440925) (lf 130854232637496) (lf 77978150488493595035746308)) (node (lf 15369347237) (lf 954862082686615568) (lf 15369347237) (lf 15369347237)) (node (lf 516143) (lf 140747891343368) (lf 516143) (lf 516143)) (node (lf 6241820701) (lf 1130538760359821392) (lf 6241820701) (lf 6241820701))) (node (node (lf 40133852274697) (lf 3490127) (lf 7305739412282139934768) (lf 40133852274697)) (node (lf 90673421184014633310388236) (lf 7822194192156302082076) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1646665) (lf 10403086356) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 1153012773199069192) (lf 16443547813) (lf 16443547813))) (node (node (lf 44533509398543) (lf 1335312) (lf 1153049061915164752) (lf 44533509398543)) (node (lf 16308953267) (lf 98967723868206) (lf 16308953267) (lf 16308953267)) (node (lf 130306960629957) (lf 13959913552) (lf 130306960629957) (lf 130306960629957)) (node (lf 139654017663150) (lf 101164599672846) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 118209782145171) (lf 900825489529700416) (lf 118209782145171) (lf 118209782145171)) (node (lf 1405158271937314840) (lf 8265060184905422045248) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1098999269653364932) (lf 936845489918836784) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140753999134952) (lf 7305649325995941199894) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 1089541) (lf 3227943) (lf 134153707094086) (lf 1089541)) (node (lf 15503646887) (lf 954873077803057168) (lf 15503646887) (lf 15503646887)) (node (lf 1441187619047669808) (lf 882790748511567884) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 141302345474257) (lf 140754334613612) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 9814001136676590682123) (lf 3539297) (lf 8781713125362212110384) (lf 9814001136676590682123)) (node (lf 8707709974640019669132) (lf 105563585773596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729259970569) (lf 1130531059751780372) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 1153035862943596552) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013723795) (lf 783715955829489692) (lf 12013723795) (lf 12013723795)) (node (lf 99517816152213) (lf 116559910174766) (lf 99517816152213) (lf 99517816152213)) (node (lf 1504246260973486094) (lf 747687708499165220) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 7986913395) (lf 7674674275065304383502) (lf 7986913395) (lf 7986913395))) (node (node (lf 1677893641) (lf 14228676692) (lf 1677893641) (lf 1677893641)) (node (lf 12416622745) (lf 9371954905720602493000) (lf 12416622745) (lf 12416622745)) (node (lf 118211661586583) (lf 936849887965347896) (lf 118211661586583) (lf 118211661586583)) (node (lf 14093884496544902529086) (lf 1153029266813255702) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 11074117765) (lf 3424567) (lf 17181802604) (lf 11074117765)) (node (lf 11879620745) (lf 8264843990133075312664) (lf 11879620745) (lf 11879620745)) (node (lf 1663171) (lf 140754333827084) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 5534689829625983565832) (lf 1990885) (lf 1990885))) (node (node (lf 81000834017446539126980612) (lf 3277173) (lf 8560181070686570725444) (lf 81000834017446539126980612)) (node (lf 131404458762415) (lf 95669054717996) (lf 131404458762415) (lf 131404458762415)) (node (lf 936859236700815496) (lf 828747553654112278) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1908965) (lf 90169349013516) (lf 1908965) (lf 1908965))) (node (node (lf 99516339626131) (lf 918828892922937388) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772796967) (lf 7822320306140008218676) (lf 31339772796967) (lf 31339772796967)) (node (lf 53331750395921) (lf 1130537657895387172) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443547829) (lf 91269397528596) (lf 16443547829) (lf 16443547829))) (node (node (lf 1286173) (lf 963853888912556048) (lf 1286173) (lf 1286173)) (node (lf 1564843) (lf 698134917183275016) (lf 1564843) (lf 1564843)) (node (lf 5839069209) (lf 1130531062973005892) (lf 5839069209) (lf 5839069209)) (node (lf 141304291655872) (lf 127554355527716) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 4765048839) (lf 3547567) (lf 7231952430489609371686) (lf 4765048839)) (node (lf 90068884478223274941366282) (lf 7822320290746845429784) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8412670172896167502018) (lf 891797947900542990) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258181) (lf 101164197019656) (lf 7047258181) (lf 7047258181))) (node (node (lf 139279) (lf 89620398407696) (lf 9076870048736472842308) (lf 139279)) (node (lf 3288719377) (lf 8265006130714777223212) (lf 3288719377) (lf 3288719377)) (node (lf 44535388872717) (lf 1130538756467507222) (lf 44535388872717) (lf 44535388872717)) (node (lf 1067481769849749676) (lf 7305793435686459179020) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7822230218758660702340) (lf 918841538044854318) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 100617327796375) (lf 9371810780636921724982) (lf 100617327796375) (lf 100617327796375)) (node (lf 14295916691) (lf 1062940781927301158) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 1153052356423565332) (lf 16577781943) (lf 16577781943))) (node (node (lf 157234323701774) (lf 900814488306286608) (lf 157234323701774) (lf 157234323701774)) (node (lf 4094009373) (lf 882790748243132424) (lf 4094009373) (lf 4094009373)) (node (lf 1810587) (lf 1130533262130511942) (lf 1810587) (lf 1810587)) (node (lf 3457291) (lf 17181229094) (lf 3457291) (lf 3457291))))) (node (node (node (node (lf 1335429) (lf 3440927) (lf 108864805060676) (lf 1335429)) (node (lf 125906229502117) (lf 900819985864507408) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575599) (lf 698139315498287116) (lf 12953575599) (lf 12953575599)) (node (lf 15101304989) (lf 1130533264412213352) (lf 15101304989) (lf 15101304989))) (node (node (lf 9740205143287027277830) (lf 3359067) (lf 1153029268558086192) (lf 9740205143287027277830)) (node (lf 130303739125925) (lf 6715398554930970476572) (lf 130303739125925) (lf 130303739125925)) (node (lf 40136939708425) (lf 747682760227078164) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944167) (lf 1153022668803866632) (lf 7449944167) (lf 7449944167))) (node (node (lf 44533509398537) (lf 878296495538143256) (lf 1153052360450097232) (lf 44533509398537)) (node (lf 31339638579237) (lf 8264961095818015064110) (lf 31339638579237) (lf 31339638579237)) (node (lf 8117504253868195217548) (lf 15838961772) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976913) (lf 127552879132686) (lf 7449976913) (lf 7449976913))) (node (node (lf 963870386017198226) (lf 1144019869408149568) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12416639157) (lf 9371900858127027437632) (lf 12416639157) (lf 12416639157)) (node (lf 9003002017000365523092) (lf 1062946279485440048) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140753999036600) (lf 7305658333195195957270) (lf 140753999036600) (lf 140753999036600)))) (node (node (node (lf 4630585349) (lf 3162411) (lf 129756331606096) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 1144024264971190288) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115557171377) (lf 936833944040112140) (lf 106115557171377) (lf 106115557171377)) (node (lf 1153045214564942032) (lf 1130538762373087342) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 11476787339) (lf 3211625) (lf 7305793459875714990136) (lf 11476787339)) (node (lf 61026184060967) (lf 7896107269240841109532) (lf 61026184060967) (lf 61026184060967)) (node (lf 7047028745) (lf 1130537656821645332) (lf 7047028745) (lf 7047028745)) (node (lf 16577781959) (lf 1153051256106614792) (lf 16577781959) (lf 16577781959))) (node (node (lf 1220629) (lf 918841536836894748) (lf 1220629) (lf 1220629)) (node (lf 134702591025317) (lf 9371954891426951331886) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436448841) (lf 828752501791981604) (lf 5436448841) (lf 5436448841)) (node (lf 16443662515) (lf 1153029266276384782) (lf 16443662515) (lf 16443662515))) (node (node (lf 84122774184073) (lf 15033983072) (lf 84122774184073) (lf 84122774184073)) (node (lf 1515673) (lf 117661435084876) (lf 1515673) (lf 1515673)) (node (lf 135804116066455) (lf 1071957876786708536) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304358887615) (lf 8781541974282720559126) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13221798021) (lf 3359035) (lf 17181868148) (lf 13221798021)) (node (lf 15637717129) (lf 94568200896536) (lf 15637717129) (lf 15637717129)) (node (lf 55531042086981) (lf 1130485979371716622) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990887) (lf 1153002877594271752) (lf 1990887) (lf 1990887))) (node (node (lf 95118293049477) (lf 3342711) (lf 1153030369411907652) (lf 95118293049477)) (node (lf 7010555477762724118670) (lf 7822230229749414133804) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1044949476249731208) (lf 891797948437413910) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906726091) (lf 107761535320076) (lf 15906726091) (lf 15906726091))) (node (node (lf 99516339658901) (lf 11544059948) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424767508503) (lf 7822338320538517733428) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510223377) (lf 792724804284579878) (lf 6510223377) (lf 6510223377)) (node (lf 69826975031351) (lf 108861583835156) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1279072875734867980) (lf 783712100156669968) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1466523) (lf 698139315229851656) (lf 1466523) (lf 1466523)) (node (lf 6510157849) (lf 1130534361507938372) (lf 6510157849) (lf 6510157849)) (node (lf 3219847) (lf 135250937036836) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355786375) (lf 3342661) (lf 8707745999584586399782) (lf 13355786375)) (node (lf 11745452171) (lf 7822338305145354944536) (lf 11745452171) (lf 11745452171)) (node (lf 8412670172895966150788) (lf 1130531059349127182) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693605) (lf 127552476479496) (lf 7315693605) (lf 7315693605))) (node (node (lf 385039) (lf 94562496643088) (lf 1153035867104346182) (lf 385039)) (node (lf 4362477585) (lf 109962706092076) (lf 4362477585) (lf 4362477585)) (node (lf 100344237589254090412032012) (lf 16845668388) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1957999) (lf 1153049057351761932) (lf 1957999) (lf 1957999))) (node (node (lf 3691192343) (lf 1144021519413788718) (lf 3691192343) (lf 3691192343)) (node (lf 7010591510958326464662) (lf 112162400469046) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1744981) (lf 1098969578946330662) (lf 1744981) (lf 1744981)) (node (lf 140204310192311) (lf 96767089967126) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1351843) (lf 1144008871808172048) (lf 1351843) (lf 1351843)) (node (lf 12685058221) (lf 936833943771676680) (lf 12685058221) (lf 12685058221)) (node (lf 1826971) (lf 1130537660177088582) (lf 1826971) (lf 1826971)) (node (lf 3375377) (lf 114361021104176) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1335431) (lf 3178789) (lf 130855037943876) (lf 1335431)) (node (lf 10846928735012479320070) (lf 12214255632) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 17114325167) (lf 16845471756) (lf 17114325167) (lf 17114325167)) (node (lf 1008927826794610844) (lf 1130537662458789992) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 13490004103) (lf 3490139) (lf 9076689893756261417008) (lf 13490004103)) (node (lf 130304007577741) (lf 7527082315773431414812) (lf 130304007577741) (lf 130304007577741)) (node (lf 7047028807) (lf 828747553519894548) (lf 7047028807) (lf 7047028807)) (node (lf 7449927751) (lf 8707745983091911983112) (lf 7449927751) (lf 7449927751))) (node (node (lf 10035389090457605750796) (lf 864780748853870616) (lf 1153051262549065832) (lf 10035389090457605750796)) (node (lf 31339638464533) (lf 105564793733166) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854109071898083468) (lf 16375832692) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449747505) (lf 135249460641806) (lf 7449747505) (lf 7449747505))) (node (node (lf 1253401) (lf 963880284506996808) (lf 1253401) (lf 1253401)) (node (lf 12416639129) (lf 9371954901322555981888) (lf 12416639129) (lf 12416639129)) (node (lf 7986667603) (lf 1130537658700693552) (lf 7986667603) (lf 7986667603)) (node (lf 1007731) (lf 1153018271696814102) (lf 1007731) (lf 1007731)))) (node (node (node (lf 2483200005) (lf 3359023) (lf 17181573200) (lf 2483200005)) (node (lf 15637733541) (lf 1144026463994478608) (lf 15637733541) (lf 15637733541)) (node (lf 1153027620231151800) (lf 1130533258238197772) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 942181) (lf 1130538762775740532) (lf 942181) (lf 942181))) (node (node (lf 1155085) (lf 3244397) (lf 9076680890955053170744) (lf 1155085)) (node (lf 61026049777679) (lf 112160655638556) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035271) (lf 10403102742) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 5460875833932270125068) (lf 1908841) (lf 1908841))) (node (node (lf 46731190542357) (lf 1144021518205829148) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702322458773) (lf 7896026217641687826484) (lf 134702322458773) (lf 134702322458773)) (node (lf 663625) (lf 891802896575283236) (lf 663625) (lf 663625)) (node (lf 9224480056519836713138) (lf 8560226076996030562318) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84122707067016) (lf 774702701744422928) (lf 84122707067016) (lf 84122707067016)) (node (lf 1007679) (lf 123159530176596) (lf 1007679) (lf 1007679)) (node (lf 1108003719927611542) (lf 1107986673805738040) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9445881521099734106302) (lf 8707908120375079010326) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1543577607) (lf 3522875) (lf 7305793448880598712356) (lf 1543577607)) (node (lf 15637880969) (lf 7822230218754297856024) (lf 15637880969) (lf 15637880969)) (node (lf 97926681115941660810297348) (lf 1130493675953225742) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 6789077433839769534472) (lf 1925315) (lf 1925315))) (node (node (lf 774704907278172292) (lf 3416479) (lf 9002947964452679057476) (lf 774704907278172292)) (node (lf 8781505959783715618958) (lf 7084369473998944649260) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 614411) (lf 1044920335768289302) (lf 614411) (lf 614411)) (node (lf 1941613) (lf 129751768203276) (lf 1941613) (lf 1941613))) (node (node (lf 117110136316053) (lf 810743601377476654) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730989123407855638) (lf 117659824472116) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15034097868) (lf 882796796832153638) (lf 15034097868) (lf 15034097868)) (node (lf 13798732086115580952630) (lf 134150351650836) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 990878240020267148) (lf 900805692213133328) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 2056347) (lf 16845438984) (lf 2056347) (lf 2056347)) (node (lf 1549291054145536024) (lf 1130538759554515012) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 3350935) (lf 107763280150566) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3293511) (lf 8707755006783841157158) (lf 11208417415)) (node (lf 26941055131685) (lf 8265105198911463276568) (lf 26941055131685) (lf 26941055131685)) (node (lf 127008023060679) (lf 1071934784895041550) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906709733) (lf 135249057988616) (lf 15906709733) (lf 15906709733))) (node (node (lf 11678113930) (lf 100066497314832) (lf 9076843028238220197958) (lf 11678113930)) (node (lf 12953460909) (lf 116559775957036) (lf 12953460909) (lf 12953460909)) (node (lf 114912724082829) (lf 16845766704) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735147) (lf 8781316789903305113614) (lf 8523735147) (lf 8523735147))) (node (node (lf 47832446984211) (lf 12080930868) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076653869361651826838) (lf 117659958689846) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7852433429) (lf 140748629696550) (lf 7852433429) (lf 7852433429)) (node (lf 16577896633) (lf 114359276273686) (lf 16577896633) (lf 16577896633))) (node (node (lf 1351717) (lf 900815587817930768) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 1062934733338279944) (lf 1564735) (lf 1564735)) (node (lf 2056395) (lf 140754334302278) (lf 2056395) (lf 2056395)) (node (lf 3522835) (lf 134152230699056) (lf 3522835) (lf 3522835)))))))
set_option maxRecDepth 524288 in
private def p37946 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aec12291c702020dd478b8f1b1e3e1a648f8870d09721b5478891fb1e310e361c68f0b05a23fa21c6c2cd05963c6a0a2cf0d1fb63ff416a81008013477c08881130112022c030805d00b6002400081451fee3c547f182cb048a471c81a836904721a5c8048fcd0ce21b1445b88b90fae1f6c4108855040a0e3413e842306010516030805d00b6051441491e523a209140808f16a3cb48047f251d18596091478b4829828a022c030805d00b6474441481011e1520a602d86bb020220a28e8c14502220224045806100ba479416586bb00b620a68f884b91e2220a411c8f08828b1134088808901160184031805b1fb61aec900848d23e23fe42cd84b90d2e3fcc414800b028a3f142bb857b1ea23ffc0948053067e05bc90e818d23a148be1d18796900310743df45898b061624301400b80160004400522d861e0f82915c7510f2948a622684bf0d5a122a913c30706f1489602a816ea447481442952218046065290fc8db116922563ed88950bb9485613e8300a41f04a40cc47c58f421f12901c8c110a9477e088805f00c2017402d834d23be480c7808f751eee0b2c8e351df869a0444089808b00c2018c02e805b001200048138f131fea3f8416581f9046e192c32a86950d6a1abc11c902d20523f2c33888290d8a477c45b87d71042081413e828d242a40aa901c06100ba016c90f8f0b241e04028f3c05b24023f9422691e71fd21acc24685b724061a647f6520fa43e018402d81131fc6017478592011fca04447ed808901160b447f491e5a3ce479425c920f0e2a3f9a8f3c05b24023f9434b844d2406123432586550d6e3fb48f384e909ea20a47f38fc305361bba901c05b24023f94337859b0b6e480c7f6521f869a0444089805d00b6471c90f8ff705963c5290fc05b069a471c35d811100c2017490f91e5097247c290fc34d00b6471c045805d243a0b34165824504723c6c78b88291e11487635d844d02220224045805d00b63c3416a9201091a3ff47fc859b0b6e19bc34b90012407479c27492030d89486e314855ea433112c0fb80570059485e2b58602a42b14243775213897647fa908c6890a1e11da907c5090ab9483690486c4a417320463e8602a413481445b52078d22015c2394875914621d20a2c57d000e00040a248939126481646e8820a40722e43ed855f112a18a42ef5201897e47fe35691f0a3fb15f453751c582560f828d9c053067e05ba414c6970cde002400091c50d8a032c45e82050fbf1f7c41440bd839a02f2400c66f0d8a46a422f41458bba46cc44988dd019220040a251fb89ea46b28fcc8b923ef230444a51f5817203ea8f9c44d090d47c62268488a3c311348f051d5841a00b23f1c81d0c561f8c4574813a3aa204a8f7c6f705b947b629791eb8fc220628b2c8a50c5522368b2888ca3d31b5438451e78d3246b28f2cf111fe60b2c7ef51e38596099a8f0c6bb0911477e80b91c71fbd47760fc8236a3b704a40c951d98ab218ca89ac6172269475e1fd81e0a3ab238c45251d382c60544016415d829a057401651d19fea471c7ed41e18c3607828e7c6190b21473635b91cb889a12328e4c44d0d7612328dec1c92379471e0fc86bb046d234e3e387c917391fce46987f2a38b1a5c8d651bb839246ea444c8e31111200e4608802917f234c45f51c38c2a145a8e0c8dd10e546fe40688a68fc31f84446483b91be20ea8dec61d23770fd40f151b985fa10f28dbc8751146209a8dac3f3231d46ce005800108b6177489bc87311ba224a425c61d226d203e42588d9101d46c61d991af8da21e5a3dfc7a10f7d46b600580010cde11748d5c6c5235321cc46e88b6a34f073407d51a58daa1bb28cac2fd232923864708728a3471ac438451a184e20b628cfc2710dd2083c154519d8cae1974384519b8c96193438451998e56238647088e31185059e0b3846d0b3123163f088c48f531e7437c87a8a32f0fcc21d5195876210ea8c9c0d903c546460fd81fd07c11ff62f187fd0a621f8c448518f84e20ab289ec79d0df244f28c6c82b11b621c28c5c4e30c0545ce2009172a3131f843fd811e906f2194406c8df10191f4e1fb827105f2082c8c3850d055109be3e9883704dd461e10583f7054d212646f8848920f113c2288602920b241c482802ca30b036c10a82aea3070bdc2165181860e45f28bfc3e9157145f613883f707c145ee17982f713dd45e61fc8157086145de1fb820b055d45d60f181df07f205ba8b9c30306bd45c60af81c6a2df1a3423a516d903e1c4646d882a8e1f1c3c32a8710a2d703b4786514d81de453207fc0ff003604028b4c8ed085221b63f1886c908f1f8c42351678f3a1eb2458c7d3116219228aed15d0f59459646388e8a2c70e7c8b0c09b22bf06240e2515d91d2210e4638842907f238c41f515b825200b28acc56b0b25455e03880faa29b1e748a6515585ee1014216915383da4546431914f91c6204a8a6c6f908261eb48a5c1ed229323ac40dc8ad1035451e47188e0a28b0f141bc5143874a45061f8843aa27f0fdc154513d880e1eb489dc42d227323844718862a26f072406e913587f6078a3fcc0c703ae047c40688df0ff144ce2a1862a83c307240ac81e0886307240f0442f88620ee421751318c160fa40ea512f880a07aa896c0a7038d44ae1c38401085d44a636e83db0c05) (ReplayFast.packedGroup 6 0x1a742885369820a024a11bc07f03f20dd411b5367806606bc04a53658b4611f2975c1f325d54d8e34e9304a6c30444049535f8cda4aba93bc6d524ed4d7636b8602a6b746a495753598daa1baa45ec8bd0fd94d5e3af8094a6ab04940d28182a6a7496c04845ad8b6616b29a8c6ad091e47c29a7c44d010216dc24552cf80d64b3a9a6c6190b254d2e3568489889a01dc244532f80c21a94997534986aa47ec93953478046040a42bc8e310ae0f029a2c6cf0ccd4d0e09281a50afa01040a3530583e64c129a0c0dd02d54cfe1a68196a657168c995533d8cfe026299dc65d0e194cae22486a726564ce61a99306a66f011c05453358da202a2999c41922854cc622686ad09861222997d2730e5e22ce3ae88b3106916663b8837c8b2b16542f48598a64301bc990532d8ee216fa23ac44b08e94cae97b847ca653186c0ef53278c9a1c32992c5f90be616e2991c3c705ad201646d88048c83190431e851186a60892199c44b00a21442196c333065a0f82990d30125ee49ce0f99272a63f0ce40b6531d824a060a98dc6590cb600b2910d22101f54c66224835d0b564c1c97bd2f710fd4c5e226867f00a212ec288c51308e5140e28885030c0516b62d68602a62b1c243b08666a627018c98048b390c2235a324c8dd11661922468c8db11a14c460018182a61f07cc03092738d4a49ca04cc6d50ddd025e04b800101314c36223803708bd495e36a870ca41f06e49074873901a205213cc27907c11d7e92b88728eb71d7c321875aa61700dc926530983e61a941ae8224a60f07cc3538224a4bb07cc0d3835324ba025a982c2b504454c0e1598102a603112435185a108f94bfe02a81c2a5fb0b4407f52fb91761b1296dd1fb25b50a7634e835325b649549784295853a0a541f052f9867205ba97bc8a310654bd62f98514a5e70a7c28980e2a5e319ac36252ef8d621de432e8712a5db492445a52eb856e088a926c4470cf215ec22f45c1889a12f492645bf8b7e17c42e051e181064782974c56b0b794b9e399868d0ccd4b962be845ea2df112c8b752e380be060c0018094a5c30d7496d45ab8d4616ac23e52dfa55e018c45d92dd812a1fae45187ea86ff1adc03b848a86fb0df41e6837ea46707c491952db83e64b4296cc2b30e1d4b5e00a801103254b560088194a5a707cc111925b01294b4634e806b044912162268484a59f07cc09281a306a608940c192cd9062201e4608806a59701f4244434b8ed21dac0cb434786960f141a352c98f3a104c3d592c7a29207aa962c6132587188431952c182b2186c2c952bf8ab24aca95ecb4b25770f941f38adaa57317b42f3841d0f81066e0d981af1ea5065e0cd801d032d20063b58800a56f4adc7a981ab1e8d4ade0d881a51ef14ad60948168a567184c31946f58046034c8ba46f18dea1934378483d918e20f2958c1df025245d2957c69b0d894ab63bd8592a55709b416252a98d22086a953c28d15ad4a962c28602a547106c1bb52a18cca00b294fc12903293d062a380f10dfa3d0294ec7a10e1d4576162879d22b922f643088bca5371a248d2420583e200ec1468204a53304a40b75297816203e2858c0b101c5429e37c90b0a1474294853871521454a1e0a89286a52b07e411bc6b9046d4a4e3e68638888b105c22252918896184c30a8476a51f0bfc31dc3b3088518e631d85e70c714a36476885f878221bc42f528b91ce213e46c884ea513112c34684770c36163421852878c3610c2942c44b0d2248640a88476a5070aa4158827301c1078e0e481e2a5030ecc21d527f8f6e105c385527d8162038293dc1cd039203822b6c56d0e7d233646e88cca4f302c407d52778f621c2293ac1fb04e600b2939c355044949c620b843aa4df0acc386526d803e199a935c2cf0f6e1c2a934c44900de11f2933c825119f23044675265860e0f82931c3c907b60a9a930c05502d5497e0fc86b50ccd4976112925b8e221f9205bc071016d391e08a81171c8d496604988219042495e46e87e6a4ab1c4445a52538126494643c88db0fc9493e6de831f196d49360258474a497199c3d187390c051176223845ca493236c43c52478bde180428b5245800a033a921c1f10409490603980a8a47f0b5c38649cf939e06044e2523d84521c3291ac7a3246948ee223866f094e117291cc7f3104548de386827107c148d639a8602a4670c7c338803f040d48c633784ab0d8948760f9806b06a6088c8fdc38b1056236c42840b784e202dc07c51e7a3ce04540838f14a3cf3b040878eda81d304a40b540e581ca004c07451e58c32118c28b51df8f4218943bb87c0a3a3102c0bb81eaa32f103c07b81ec9feb18ac2168f75915622b443541738c4605ca222c27105f60b720b9c7a10f9610643e1416d82da00540b94443888a0f0c221485580aa11c23ebc023003a03ea3eac00f0fae1f52414c6d909cd202605a84ff01c5051604081448f5b18ac3d687dba28e2292246c2fb232d0e3646c8808828b11342db86b70919040620f87c481131a0c237400980c2018c02e811100123c4c7fa8fe100b60222045c67104090026088805f00c2017402d80091e023dd47bb808985960402004c1110226018402e805b001202247fb8f15071a0402044c00902220224045806100ba016c0a2838d0fb63fa435991e723e212e47ef47db80b6)) (q (ReplayFast.packedGroup 6 0x2352a28c1a10129513e3379446a89b19f4a02544b8cfa117492184e904fa42c2a24c683098a23529cdc0552735235602888d4a88f117c22e860d0aca511627c888710b5510e33d941aa8831a0ca0f52eb8d424baaa1fc287019d50f60419212a8771a844605433864250caa1cc08123fd50de27494358cfa1172a10c6ad284150963508031020a5092a19c67b040d4e4633e9390a863138436e542f860e0deaa16c2072447488c1c553f5a7ea051aa15c57d27f950a63508222a84f1a84030810d284b0afca11c09324b6088aa10c4bf2595507e25d8472a6e34dc4054541d80e202c49f3541b80760a1c921541980820c7c103541780d60d4c9b5540b80861254a058206a82b4fe445b5413860e106c1bd54118bce16f2a07c64b23e150360c38134a4ab4c1492a9230a817481445b92aea81317c43195407808619f4a02831f10ee1f7c103438fa4060e3aa02c57d08bd500e25593fca8030c7c9199223071d4ffe02482aaa7fb19f492191b708bd4fee51881791391225694687ae90fb4d942d1889510f94d0e34e920da46619c4906400f8082111c092800f26854fe69028206a7ef01dc99853f5900620929f9c35327754fc60ab83f927df187421853ed80e249e29f5c2d1252d4df6021845f040e15dc9be53e98fb221341af451f80c24d9a28cc5190bd6147a9cec04127394f9e353806f0e224c0c11153e585aa4f8e35a91dc9f23168c7c853e1916e470429e923aa6cb01b49b253df873610ea9eec41508794f6e1838340a7b304d401653d78b4a1d729eac58d08ed4f4e32a86eaa7a31c9c7e650638f0218e27c7d0631f1d4f3e3a8858ea79b1aa492b53b38b1e05ba791cf0927663c8a9cec57d08b53c8e9ce8f2309863f2a99cc41d07c13c8e7918f089e4b46743bc4f23a67201dc7e693cd1e461c6c9e58f248a2301ac28853cd80ee3f3429291cb0d663f4a9e5c6b323954f263098590a78f0e840cb4a6783560d5c2d28a66a78b19bc36253c3869a08929e0c6150a2917868fb85e0a77f22d495753bd8daa22b29ddc66f04494ee68e088b724614ede0a98134a76b19b43625375807a4dd29d9c5231f994ec633c845ea75f05e40bb8b70a75b05ec23e53ab80964ea63418472a73b4e747844f918b423e429d3c61d03bd4e962c885f90a2d4e8e2f98632a0c7168c2d29062a74311cc238868d0b254e7e179913ca73b4e6499cd3391f994e6e2c6916ea73301dc8f9539780ee467a9cac4e301794e4e69f8d410c054e46277845ca71f01cc0ca536380ce4d8a9c5c69d04454bde97b9306a70b451421e537589de48ea99cc5231f954cbe3448472a6571a6c9bb53198f9a110a973c7c70c714b7e30b81dea5a717c42c9400f9006003a958c78708854a1635d848aa33f1ab424540f381e61f528c9c06125a545d625192dea2e707249585129839245d23fcc3ef0ff1238e34e937491bf01849a448dd80de4caa46dc057250923663d2912891ab112c9c548cb893e4d7a464c05d26c5231e1aa932e91830184982464180d61902456c44b25cd22ae03793188b5711242d548a380de4ce2045c1f10115059e30c8166914318748c9420383e2080a104c1f1041108060f88200840f07c41034459888e116222dc44708b511862238460913b0e0c8b9421f83e6087a23ec44908f9088e0f98222844307cc11047af8f3a1eba3d5c79d0f55226e17c919e90df12ac9c2412790de049a40ec86f1039223e45688aa90c322b444747ed90c21fb23eec8a30fb921fe451887e8feb228c3fa40af918e02ba443c8c7110d1fee46387fa912f236444b47ff91be1ffa3ecc8df0fb1221646f888490b3238c42c4899918223523f8c8dd0fe11f4646d87d08e63232c398489791921cc22f2c8a10bc9217644d85e490b722742f24859912e17923ffc8990bc90f0642e83c08fdf216c1e047d990b20f02093c7ff024d02be3f780ae801f1f6400747d18fa2003a3eec7dd001d4e3632e86eca6530724994530780de4c1a1bfc44d06fd4c4e2509312a597113496552a983ee4aa22b6c7a30ad9081633b82049053113c414485588962152246c4170919484622592108113112c0445135839244d209ac1cb02691cfe3d1873e8f7b1e843de47c18f421f023e1c7a10f85139e22784e683bb07240ee41df8392077a0f2c1c903c9086e0fb821a88e3112c2384477889611da36ec7a50db9122e226848a862707f4189457588a215d2239c44b08e511be225846ea69f1adc9a751df883a477a8e3c083238d481e2259206a717142c239538987aa0f3c1bc53818ad616e29bbc4ab26ed089634e81f326e6089297cc33107c10ac609492f885570aac1e382b0a6ab12f48f852d180ee472a44fc5e507824e0444f52cd80d607cc9aa92cd25a14b9625592e4a70f1adc8f84487889a166c243538580824b929c1c077243f1acc8f8482b8d3620ac90f92ae86671a241995181883646029c0c8ad10b94dfe35a8708a6fb0c540b7483590c220d243cc5e90b7120ae0f98449105621e4112847d069a166c0cc537b8c4a04029bcc423071d4dde020923123524b929bad27326e749543625371802603f237ac61d0de94b96223866f25c922f603086c5117a4d9a9b2c44926c9472604191c8a54b04b4301458b8b164a929b7c1f3057e088a9b6c6870dd5117e223845ea6d707cc112451183e6) (q (ReplayFast.packedGroup 6 0xf241ed82ad03ee351461e8287039224ac30085ef08a614744a78bff819223d25e5c1cd0d4e01bc5e547ff87920f6c156958f1ade30f437b81cd089611346e88ded007a1a9c03787ff1a8a0a1c33e92432606207a3ffcd6f089a37b403786a70896374401e81cd0ffe385412b8bff0222125c04987e526071c445e5d30526051ffe6b7844d1bda01bc353844b1ba200f45e583db03920f4424a866f2b2a21d443f845f08ba4dd423e860d09d615943ff888b0a6203ac15a82d7126203344a1559580de1a9c0e6883326c64c0e111930318f1563e30081cb0bde07340fc802d0896113428e958f187a37446f6803d2b2a351411e823f17fe385408884af00c61a6c3379597a5f6024aacac1c9050e25444969593819223e2ac7c5ef0c02112c28e958f05122562ac7c44b2b1e0a2c4a884f51a7608fcac8c7231b99563e610823f0e4630e2ac6c1cb039a250c4a0802cab170a246105589839a0a1407d8c14ab0f05e40f45585819a075aabcc451089a16eaa53c5390c1203340eb94a72af1560e34486870b1d56060fd81f905ad02e630d80b90162180c1e581e2aaff182ca5f557d8ad61642abdc33f2ac555e6304950ea2bb09b4078915caaef182cab6515d85ce10448ae55758a8a55ce305956d237f46fc31555718d1a4e6c23a956f81b20792149c5f90be616f2147c29307760a3aab6c3ef018e075aab5c6170c6955a60ab8346aacf1a1c37695658cba1d4aab1c68f043555861148260aabf107c16fc7690c4a1f0216dc2df079e0b6aaaec159265154be1fc952eaab7089c1be55358eee54d2aacc1590b21555e9c482d8aaab062c0e2555385e61b8c29d950aaaa3188c3e3954f883e1f0aaa6c61722f153ee20294fa858b1c0c162554b8832550aaa4c40f04da551e076915d8df645728cac4172329551620b83f52a870ed43e6843eaa2f0ed4a8b554185fa10eaa92c4130eae5492a9fc6172a7b1f2ca98553b87e20e9c21f553985d209b437180cd05214a169a7928506f154de37d9532aa6b06341bd55338826459aa98c6230c6954be0ab81dca9af1b8c2a694d6908f0b144238530aa5b03dc795552b825a54a639c8574aa4f0da403f91daa9af0ba4a6b552583021ebc8a481eea3df03ac8f75523aa3a0b12a90c3a9087d547e3b587c0aa3b206c422551b8c2652aaa8cc40d29cd545e1fa843e88830bf4220551584da0ba414855138c461f1c31a55118d1e1e52a87c4db09f154363108636aa17101ca79550984664a8aa83c4070f554f7e20a93dea6330ed498c5505a28e53faa81c4db10b1540623c85b8a9ff104ca7354fd84160d02a7dc42929f3218c8a394e6a9ef1a2423a54f58eaa05d41be54f38df22382945c75706be4a2c3d554f182be164aa77c617226a10c402680d1029200b2a76c68d08e553ae30b8430a9d315bc09a54e78df2459aa72c3b129c7026c0e254e184160d0aa5ac3f305f652d2a6fc56b0b75537626d8530a9b74e8c28d54d982be0d12a6bc6fb11c153561da8442a9a71f34a68c55d0c71533e20c94cd8f921102a65c08123b523864709166a99347ac2984f258d623c92a63c415073a10ea44ac79d0eae0c0c44a54c5882a0e7421f54c38d6e12122d4c0f70f3a1c0c298888b11221f843ff881d11d207bc2d487aea983136c44654b9a97214b2a5fc13d03a922368b3888d0a6152f61ea82a8a97715ac2c754b9911a1ebaa5bc165086152d620b8440a967105c16e54b185021f62a57c7570f5552b63e694a8a957188431a41d987d61834066814303b152a630986348c771f3431d4847908e2242a53c8871021529635b8488a9470a9c13a86eaa94301549975141882a0e448a0549f873a110aa4ec39d2631526e0ba875506f5526611382d6a377185c8dd54978c2e078a7cbc08123e53a2e20a839b087d39863fd88189cb73e5c730806f00da396a730cf971d1601ac7304f9780be01840318f96a72f018425086a7012a494423e47ef8cfa506a26fc1b7253d0d6e261939686b350cc1909222850b0174085809084ff06b4a0c8821012d05fe0219433236e4932057c1f108921f9c3f292050e224924921930708fa0a1413f835b06b205fc3f787d509be02baa4ac59b2911456e03c915aa927045c04b54918d4e088aa47d41b02224962a46c7eb012d4f9603d93e4a9170acca44c079268e0672a3fc671006a1f9c3f292050e22022c103938b07d609b4a3f5487806a044492c945ea90b0b5408154838366520604a8009012d51fe34e806127164dac1818409058a210c3f7547d8e22088ca3dc2b301fd51e603e921ea8ef00dc0d99357a6ae4932972c03326ce1d7c97253b18b024ec2a3ac03722e9216e3f0885aa8e71a7436252d9a5b2088aa38c69d246151be2cd8484a8db03dc4e04857815a087c41cc17d0fa90aee33880350d3a01743f387e5240a1c44045820711924e2c9b5830307d60aec15e885710720a42937d26f04454cee32b933aa8d700cc256940481e71f9438887e703e6505c1a981250c8a03cc10f5469895e4f12a33c31f040151563489454a8cb19ec193809128c72084103537d8cfa4df2a30c05108e116d62da91caa8bf19c4a0d545d8d22015c23b4829816a20a2a2dc037012951660968574a8af128c9575369806201749b4545580ae11d29fad3f5040d0b2e1659296a5f71fac97d54538972) (ReplayFast.packedGroup 6 0x33a2acecc0b179e2facace869d17ca08ec5f0945f104e21d46fa559d807a19bc0e581c90d8a4ddc45b8bd72382481422f924d0fde15dc6038be10672014c0b84c0b8cde072c0e48c0b0d8a4ddc45b88bb238248143f58e3d179e2f5c01e87ef08be49345f08577180e014c718c33f02e1302e34a86970d3256743f38e311c7a302aaced1c11be9520e226802c9c7b00dc0d994812b1138c66018c41006e520a6fac69d0d361a6434b86950cde37d47188c031817302c93b8c0e9c6300dc985845d09d256747188e3d24ee3902acec6872b3a4d6471a559d8d0e1ccc3bd8e391afe566636a925e9beb11345f98df91bfa4c2c3bd8df4ab2b1a24ac6559383525202ac8c66f0ce2361c02b8d32ab1f1a6436252a18396073433192a0ab1b1424239558b80c64c760d98094a637145c3774e2786420d544bc4e158396073498d4de18ec2566439f4d4598ca14ac6cd4af58a5631924aac6550de524b66c585211b1d23de4108090827304e410240c3818633f23ffc11509de27c2061cd170ffe0f241ed82ad0c0217bc2fe892d018623dc1458d450096011c28e859115ea378470a8dc912aa04544f84e15899656426f0c28b09ea2bec4f8857d020e469c6284af58bfa17bc02580470b22180428e88f70516378427a8afb0afa2bd490f8ca49bc3012c6834d6f815a041c0674af58c0217bc22984930a3a2bd26a2c0c317b932ee68584951a25253e4f881151a1d23de5e7804b0092011c6a28723187223dc3c38c4c91ef305c6108c2f079217bc1eb85fd188a0d242cb894e8187307406188f692a313d4257845c91ef1c8c6894139904e1faca4040c382220a2c49687ff005e0f241ed82ad0c0207242f783d712a207fc0f886772836207c41387eb1976378428d88f70892018ca478091092e12746e48e0b00aa0d246548327150e2b5406181390fa123de30085ef0a3619dca0d88270fd6208c3f9881f03e20444145802f07920f6c1568e15091e35bc048802f039227c44ea88f709e2255406180550fa204e46544d6f800a017406784f11add385633b941b104e1fac41187f302220a2ca479369000a033c278895518e6379425d94789bc3254433b941b104e1fac49687ff005e07349008de1291e4da403180611bdb31bca428d629bc332ec25083c905160f6c1568df503fe0f242f783d70bfa12b46e28055069232942c983270afe2b5a65dc6772836209c3f588230fe60444145802f1976033c00280ad291e0244247878b094206cc6d5947918cd346e25084b31bc932ee33b802f07920f6c15684f11a36015465d848f098a12eca4780631bc932ee1458cba9adf31cca3c8de4997713a404487870f161d4456d8dc3063e32ea546c7871bc12546088828b0ffe00bc1e483db055a18040e585ef039a25446b7921900a6084412a851d1bda2a3427a8da71abe328c0d6806101221f9438892730efa3772546c1c9151a2b542f785fd1c2a050c2c88afa9c2b328c36884ad15e937b62f786010a3a2bf427a8da71bb2328c1918ada9adf021c130878d1aa5353622e875f0125346e3c384f51bc12546496823f12a225be0e6948492a325bc088828b0ffe00bc62e8951015a346c3f387f1019e13d469d84c518f1346e01781b3050931e6274855c987b354c3c38d4c92df08fc1248d3692a30f241ed82ad0c0217bc28d8fcd09e227c24a7c581064e2b5a4a5c05f03424c7249bc103241524b638c8d1a8fff072c0e687ff125a07dc90c8937005a37b44a5828b2b15252e2f786010a3a0f6c0e483d1187a389c4a582d91ade0adc4b780cd1261252e11f871d1c2924b63ff83c907b60ab40e583d1039a2544ac78d45129e252c16c81f9005a24b463c958b8e32310263cc4f52b1524b66a281c9125a564c61e494b9a8a0734ac6894b1c4e0ae407c8c78929756340e68103039607346cb81f9005a112c4a5558b88961c646ea4d459a8a562c61e558f92a21ffc1e483db055a18040e583d10bde073428e844b005a07e416c8bff1b2e56346a2958f18793516143828b1a89365e6cb82b9056a35ca6cbc6010bee17bc2fe8c61056e482a5ffc1cd020525463ff83c907b60ab430081cb07a217bc0e68d971852366c6998951051a1474225802d03f20b646ab958d057e040c63247ff87920f6c1568601039617bc0e687ff1b2e30a449b8d3312a21474225802d03f2196c6ab9595040a362c40f86a700de1c4411182b3020603dc63249519a660a340e581cd129e13c427a8d8f1b0e112c01681f90ca62ffc23949379852365c1e483db055a18040e581c90bde07340fb9219005a14746c384f512a224dc063890aab37357c15a8c6aab1f309460a8c21056a0a24ac647ff8ffe0f241ed82ad2b1e072c0e68ded05120a2c61081f7005a469c32f865926070f6c1e8923e9c57496c0494ded87920f6c15681cb039a255c4ac802c9ba30fa45e5c4050855253e0e581cd129e2544016495592aa13c42768c2e92ab30dc27a8dc89297254407b8c6b09ea3052495c7690b711ffe1e483db055a563c0e585f707a2073461e8d6f0ffe00b40fb865b0cc2351414393031ba256546f6892b129611ec5e58955105a4814a2f941b1c2a19ec71587090ed256663c387c0925707dc61e83c907b60ab430085ef1256253c28d8bff898a131c132492b83922ffc4955595a3e212f425d8264a607)))) (q (q (ReplayFast.packedGroup 6 0x358c11f8d3e827733f401885812906024a060c601039607242f781cd18722fec7008de90062520c24e844900c614ec71c82871a8607dc90c851709a237345598999133603040168053195a04ec3f38092827747043ea813b08b538e661c8bfb1c0237a4a41853b00c6127401880930fce1fc46b791a718e92f3e0028bcf1a252ffe2549592979f2f3c06183db079219fc5ff86d5047e382e15386ec97ff2f3c124935117fd311625684b31b912ffe67e858117fe384438f8e3897ff56d490981cd039611345e781f9005a00bc67e8bff185a30bc71e87e7238249343c38c4497ff56d490981cd039611345e781f9005a00bc2c08cfd17fe37246d78e3d0fce470492687871c152ffe67e95b5242607340e5844d179e07e40168bff0e3e37525ffc4ef005e33f438f8db71c7a1f9c8e09391273a35240298cb297af0a9c3784bd38366369a5e7cbd326a216045e980c30cfe113430081cb0bde0734adb86d5179e07dc90c802d0a2e08343774bcf81862f4cadb86d517fe2f3c67e858117ee045433f860107b60f242f782a717ae4c6aadbcbff2b6b16045fb8cfd0e3e300a5ffccfd0b02520c5e980c30cfe18042f78bff184a0184adb95b50a2e2f9404987e50e224bac9ac8c40ab6b56dc5ff8c2500c233f42c0948317a6072c0e69219097656d46108c412b73024c92d92eaab6f2ffc2c084b3186d2ffe5e9935117fd56d61e483db039a072c90c82a719fa0f44a3c82d704c20ecc5f755b380aa32a2ad8cca9035a36ba9a9c06126a64baa5ffccfd0b02520c5e980c30cfe18042f78bff0a2e4d64018844d0396073491c81f7005a014cad8806101261f9c3f291c10e224bac7038dd5196613bc9ce55b1a47207340e5844d03ee00b40298d671abe325c27795ab0fce47049ce55ab835e025a91cc0312472359c6af8d2f2b271fbc8db9390a47300c403080930fce1f94902871125d635243f78dd497ff484c5e94bd7897609841d995aa97a716040028cfd0396073461c8bfb1c0235ac5e98dcd243209925e9c061022200c427784a901261f9c3f291c10e22117431e88c10446564c63a4581800a344c02c83db07920f442c082a717ae300c91c8bf3047e0b642958bff17a556be6b98d63241314ac6304bd780b22f5c67e920907b60f4416e81cd03960f242c082a703ee083411f802d1b2e23f2ad6c42b263f3dd4899523983ee072c0e6844d23a9301e16c8bfe97cb00c401b8c2e97af0f241ed8581054e01640e683db07a2040c11f82d88b03030c67e8bd70b024c7c02c80c317ae16043688cfd07b60f4460382d905ba092491c8be4ab5745ec511523987920f4421d4c07980e0f241e89280980f33f45f7cbef05da0ba44f64bef93ce0bcc4fe4beb8cfa523a5f2d4211bea45ec57382f514452f5e28486f08b0333f402c80c30cfe2f3c37681cd0396198432f802d0b021e1c6074b0da472033a2c0c581049208fc5f58c0707920f5c5f08343050e0c8456d458197de301c33c8c0307b60f241e885ef07ae17f45f282d9056e2ffc5e98067161a014c12a8bd70b2e0d142c08bea961b2f945f0941b22da4baa2c0c58106462c32ad4c397068956968b6822280b3030c36a80592b4e5692610c03500623082ad3c67f0dd956960028d12aaf7014cabd4059800a0164689525380c6494c98953158b360daa02cc6a901861b541e483db054e56942fb83d1262a01642fe86a907920f6c15380c30d1607dc36a83d70f0e1cfcad38666a62b030c36a83c907b60a9c34595a5039a072c0fb9315005a569e36889a4a62b1aa40fb8019262956960e681cb2432123c90f8df517e6124c5f74df5895a12846e2400581860f6c0e583c9039a00146fa95a52b4e48641538d76ab4f123c90f84b717e612545f755a5800a56942588bf6ab4b12dc0024df5800a12dc6fa55a38e3a3752ad0c52b18d5567e38e8df0ab3b1fac45d93c49aef1a246bb559385662ffaac4c7270e3a381aa41c117022230da98fc111183948260858111182937d66018c178e3a33f2605c6b124ed01663e08708800b33f40e581cd00b200145e78bef24322f84a2f871d240a300c45b81cd039648645f08671255e1c9c5f98c0b17ed00166838cfd01860f6c0e583c90392073490c82a7000a308433880351bea22dc45d92050fd6081cac48315033e06a40d78c1b182e38d602a92b49beb07340e59219184219c438e92af0e4e31046198c37181712e490f40058d1237d460580049beb07340e592190d121c743938d491f9a35de2848098981719c4a2f92092b1d00160888031050e517ca43871d1046209c002806300c21fcc3f580cf09d21bbc60586d51be1016667e8059018533a667486b50d6235ea674ce350d7235ca605cd770d661adc71a436b80c611f202cc0590fce1fac8e088bb1bea48c202cd59d006e302c3378059238222dc38e92312b1e4abc34a869d19d235dc6198df11bf2358c9b4836b27ca31ba6bbc1cd1aee35ec71a8c49290a4da46414d77828a35dc93b8c412b2633926bbccf12b263132674cdb71b7e49dc6e14059806e19bc229886f08be49342bb8d012b3e0444a408093033e016403081c91aee4c7c64b4059ab3e04440498063290206a40cf81cb039a07e411d8ce9194a0164a414ce9839233a2acfc1c9182e311419c816d033e06e404a805f183533a6a93816d0672) (q (ReplayFast.packedGroup 6 0x1c45ee4005800a33f460e810717c100160028905014a33f41ed81cb0792073402c802d03ee0a9c06088f480b3016400289050982030c2c080a70996123c67e83db0792072447888f3183a341c6898d0b0cde25341538c2f019a23e24a6c3c907a208f41298cf9087634040378903070e0892482c0c3000a01642c083db07922f3c4a682a7041e083437381f704ae38549508667089a2414061800500b216041e483db129a0a9c1068e15041e07dc9508bcf0dce199c226825304ae33f41e8843b02060bdc4c8494d8186001402c858119fa072c1e881cd195a07dc345804904ae086c016844d1976450c081899105e2253265dc44d0b0224160e581cd02062412656c0c3000a01642c08d0719fa2f3c60e84e9007a33d414387ef10461fcc6b78be0985f33d46838bff808619f461787ee97c3469c62c4bcf8aba01624a7cd490a5631722c0c6890096131cac641039976341a02cc00500b207e46018581186e030c08186d50c0217bc28b8cfd07b6072c1e481cd048e08f41538bcf129e00b432886ee929f3f346d783c903920f5c0238ca90682253c18f8a87019227a22c0c6010bde001402c81f91806145c67e83db03960f240e483d7039a2f8408a824b048e08f41538e3d089a00b402380a501420d045ff8cad094e160465189d5137e04f44f44cad9b9a32b46a14e3d8e4e37346a18de909de00f4143867d24861244617d1b708b92f8602c810301861b5430085ef000a07e4601851708b630e44cdc67f0dd5116e3938cfc820733f4081845b18721ffe38e8c4088b733f40028059020608f43ff899b08b62f845f5445b8c0233f400280590bde07e4601851702060f241ed823d054e1ffc22d899b83f2072c0e6844d0d7600b405291f08fff381c38e8e0088b7266c3ff845b1b892f8614385211a912f3e61b82871f9916062c08c2e93e3063447bc77106f5040e02c824b0009016647b8059121503065e78c1c80b323dc081800500b2342c25e947880b333f40028d0f01820f241ed82a7020627c430085ef0a2e016460e8d071a26129c5f04beb8c0217dc2f785fd18660a1c9c948f787920f6c06082a71a1e001467e80c307a20b5c5f588f71b2e4f3460382871c72517c41388751c7a4dd4acd4e3d822a23d46014e3998ea0ad46b54c079a5e0ad462e48f799fa2fac1e883db05ae040c1e480c1054e00140e488f70cb625044978287019a34fc4b69355248d23de6878cfd17d604541e883db05ae040c00281cb039a016447b802c9807072c0e6844b009600b25f5c3d107b60b5c0818d0f000a33f46198c25182a043c15a844d0396073447b88fb005923de30085ef0096145c5008537014a27fa081cd0f17d6040c1ed8beb0c0223dc1e480c1054e343c0028cfd0bde301c28b813b180632b614387fe980f0f441ed82d7022a072c0e6804b1c2a00b433088fb0e1a365a601c52318b92fae47b83c907b603041538d0f000a33f430085ef183a242c4f88beb0a2e2f8424d84911b992f8608a81c917c202945ffca2d13be03344f74be1822a072c0e68be097d704540e581cd00962f860168cf5050e23d25e7c28719e927c606186d507920f6c06082a72b4d242e1ed83d1180d23de1e483db01820a9c06186010bde112c328865f263516061438d3a8277148c63541038a463052060cd0f039a072c90c86010bde145c0028cfd183a07340e581f7009200b490c8d07022a13bc4854059889a342a002c3db07a207342c08bcf0276379402c8e07000a0b64081852b18e500162c0813b17ee2f3c6f2806313e233f4a418c37000a03040e581cd03f22f847e68287049236bc47b8bff005a112c6e4849717d52ffe0318bff00aa125c6e448f79b5e32a4ad888f728cd2ffe1438093291e1f9c33e92051b92519cad94be199fa16040028bcf047e0302559c3db079224dc11f82a6827714ec09d499b933630ca4f8c1cb039a308490c8be48277030c67e80050b022f3c0608601039617bc0e6813b15662f8490c851713e22fce33f935895670f241ed81ff054e04ec67e80c3000a16045e780c10cfe46944f8cbf30a42300a49bc67f234904ee2c08bcf1a362f3c09d89371865266e2908c40926f148c8d38c14827733f40028581179e0304061860107b60f242f78031126e07fc5ff82a70276145c6e2933d08b504ee2c0813b19fa24dc1e483db03fe0a9ca4189f108960f241ed81ff054e33f42c09483039607344cd88f50059266e1e483db03fe0a9c67e85812906119c4f7493799fa16040028bcf0182030c30083db079217dc2f785fd126e0a9c9c9867f0a4232b249bc13b006233f42c09483018600145e780c10c02072c2f781cd2432145c4cd823f1ac6018404987e70fca1fc43888d6f25d624da4cdc0630c0216042f781cd0396486428b813b006233f4a418005179e030406180930a421f9c3f88d6f126f08fc0fb81cb039a134499e820d005a1b444cd44d18c020f6c2fb83d10bde17f40e682d9126d116e2908dd4827704ec3f2871119fa0a1c13e8581018600145e780c10cfe116c2688521156632b68d28d489567148413e8601039617dc2f785fd039a486428b933d0a4626668d3920a89a30a1c13e8601039617bc0e68d3f2432145c99e8df125d608fc6b1445b99fa16040028bcf08b6030209dccfd050e16040028bcf018204ec22dc06300c2) (ReplayFast.packedGroup 6 0xa9443b892d1f992f3627493bd18c92f2668b8011009a30a45e484e9179a47049de872718c930a6027804d002209f45e69205011633d25e6cbcd03961f9c43d8093012a042c0cf8d0b0d3611f42cd91a7032a31440d08c54979b0734031806100ba37b25e4c1c901c91ffe68b81c9039a362c03187ff1792024c3f387eb2382481445d8bcd1852039cac892ae985313a428685131b1e48ec6c34bcd9a2e09f4152808b1a652f260e481cd18511ffe0318d17039207346148d17039207343ff80e12b6e037c27485131b1e09f41528d87247634cc43b892d8fbe022a3ffc69b179202fc0e48051009e56446c38d330ffe039413e808b103e209c924887508fa117426d853d289d1ffe68b850d0a8e363a15dc7b11a2e0aec3ff8d8b1b36018c496802f179924b66cd95b712592f3634d8bc9017e345c0e48051009e361c69985211b1e1434072827d0116207c413924910ea11f4293944e8fff345c30085f70bde17f408581170e3a482c70395b70022469a15dc7b1057630e4acf80bf1a2e07240e680630d36024c3f387e523824814924847d0e3a2f346768cdf1baa1ffc289808b04fa039a66fc66f0e4e337c22e4ced979a02fc028804f1baa352433794350e4e337e26d94469907319493d4c75854a3f32632c50d0a26372261ccd17005e00dc01a871d0fff07240e68dd50ffe352215dc2bb18723512614c02f185130e603d91a685770f6c1e882d90576362c6cd852b01fe3192614c037006a361c69987ff8a26134615280e685771ffc03087b1017e1c745e68c29002200bc02780931a920aec2684c299a2e56dcac447ffab9e355a3d8c00518ea01ec66f87b12ba2355a3d8c00518ea01ec66f8d170f62320c61c8ced00621ffc6144ced800a016c02c80930fca1c449c586fd000a01ec03c92189873001402d80591b2630e46b58e19006256e266fc7b11a2e337c641ccf90942320c6f44cdf98ea345c36a800500f201ec3d8805b00b2337c6768c331ac6335c01880930fca1c449c592e1056656cc6fc4ced80b2001402d87b118ea01ec03c8d170daa337c6768e1d0d62388693b8c4c99db345c36a803101261f9438892492baa331c9c582b32b66494c6764cdf9bd230e46b58cdf00621a9c45580931c421f94ac695b29c3b30e460d8c251892128c4554c758f62387463a8de918de362c6198d1719064da43f2871126c6358c002923d2b3d320e25a8de5091e12bcae38dc498eb1ec4002805b00b231d42518c8300fe572401880930fca4924aeb807f2baa3152aebc00500fe345c29595d5247a3392aeac69b26c9574e36a95cb8a121baaae4c69b0946305460d95c91b431f94674d24926c9320e34d84a3000a016c68b83db07a20b5c64180311852305461288c90a5620cc620887f0daa11f4ad985a11891320e1e883db05ae0014251805b00b2345c30085f70bde17f404987e50e2233a46328c6125d6482c36a92532b66320a674c4a3000a016c02c80930fca1c441e883db05ae345c2958ce91b361b54ad992531b4133a62518d1726c656bc36a870d24a633a29dec66f08b931d6002805b00b2364c61c8c750062128404987e50e224ef466f807f1ad650ee35388c0a77b31d400287b1010e05d40428d170a56386491ec6b50daa48f270ec7b1000a016c02c8d1707b60f446108cf901261f9c90293bd1c3a08a416b53bd9bd2362c5f5808b1a7d3876002808704ca08c402d8d170f6233e470e93bd129e3514a4387fea77b495c68b4e1d800a021c132823100fe016402d8c211a2e1ec467c80930fca49243f39205003e364c6a18c3918ea337c3f7948f0a5616ac6e6867b1c3238849de8e1c99f3498c67c84a11bd212d42578de51b8a35dcacf4d459a8a362a3d8c005010e020c3d88264a84b12e4aca4c7d8d424bac11182bf18c91ec61e8800500fa0f6c04182d700b6345c3d8894d2b9a31f46cd8d871aae31946c98c29095e509263ed5cb287631f438e8c74a87757243f287112ba22324a1d8e18aba335acae7c71d1ae5573625c95c6ab97345c24795c7096e520e2568dcc8f6300143d89483096e12cc700548380fa0204041805b2b9630e466f8c751ad638e4a4155cb80b6020c040807d0e4e05f66398cdb186e359cae48031015a0ad40be55c9a6d230723d8c3d1000a01f41ed808305ae020468b8d5718ca364c6148ccb1b1e00c425a942726d2366c3f286d50d661c449708da10e161ec46d255c78a12481aae2cd67056a31caae1c397075e065aae0c78d1b4956ee27486f09b6f56ec6db55bf8d6a0b3492b55bd831a0702addc52b18cd30be5e78c2f0a56381aadbc50d24f556d60e581cd0cbe198401655b38d621c32ad8c6550dd9566e23c84d2ab1b0accac64e318b1a38c2ac9c1af22e94fd633d832727e956363888222a90700c49b480ad02fb05f43f2539d856a069c1a9828524b6087a9bad16d248549660e581cd03f2020c01647d18cfa010c322d259248505f60f987110446087c322817d0fa14c6e15a8a00a543363c70392eb1acd48666f88e3d99ca03046b94d01a2a210aa67ccd930946362a65dcc2f179d32b62928c40985f14945f0c5231be12f3e30085f70bde17f4639920b0a4231ba4c8cc611ae614946b3494d8d66495a482d20711e7142415640c389422372060c1a90b464e5a02cc00519fa3074083811118b2))) (q (ReplayFast.packedGroup 6 0x31ac2778a1882fb016c0108de524b2020403e817c9183001400f802100b233f413f8d17057619fc1ed83d11792253c356925900fa0b5c4ff8d970daa1c2c4608666929f001402d80590e6633f415d8d171866232401880930fca1c444a74bc9a48e001402d80590e6633f415d8d17097630cc01880930fca1c444a786a9151a01ec03c8d6319ae37f493b93091bf1253e02d8df125d6358c03d8cba8e6709fc15d8d1700c61ccc01884d1129e01646108c3704aa30b40d980970fca49249808c490d5614847108c40929f1ccc01a8cf51a2e09fc3998037039207341528c2901cd134601a80370392073422d8be51a761434268473384fe345c4a795b71792253c23c8cfd0e6630bc5e6c07b24f11cce1ed83d105b203fc23c8bcf19761ccc6b34bc9929e33f468b82bb0cfe1b5435486eb0dda143413e82a51792345c289850d0d521b54031870d05662f3416a8be10fa204ee09d8dc897c3045c61c4bcd9a2e144c28684e900c62f3408b8d6718ca52448c69434979b018c04987d10fca357c38894909793018c7e6811701261f9438885230e1a317415982d5292234ba559c02124d9253e0028d170576253c546807900f6007c33f86a900421b54333806300b2024c3f292490e221c3438482b32922331c2d587611af52a3635486d507b60f44559923e937b02b441c494f80c6016404987e50e22001467e82bb151a26f403f8bc90c7a1a7c620948f047e253a5e4c06301261f94924847d1792168c6724bc98a56168c62a4a8d80c6016404987e524921c44002807b00f22a3423e8bc925d6168c6634bc9800a01ec03c8e3c951b1a7c3538d72937b11e4ad78d972921232600f80210cfe1b5435486670e1223062fb83d107ae17f46f0486f9a2e07240e680e101be13a413e82a51a6619f43d8c45d236e490a22dc4c52b2909fe008800500a209fc6c384ad00220014026827f1936013c69980511b0e0aecae094071b0509fe0088005009e0134028802f0576116c3d8886f11822324124827f00c636dc4de8a8d1216253a546d5a11ba926f60088005009a32cc2958c50921725bc0d692dd104d09fe6e28ca51a7e31bc6d5867d021609fa464c01124f20012460c011000a01446fa486f8576004400288c11a2d1ec63d8845b0022001468b82bb0cfe21bc0088d631ae6242c90447b188b6004400280510576345c10e80611bea1ec44858d9711921f9438892eb04461a9c6f848c980220014026802f012602540d78bcc8f63004446080048e67018410e810b01261f9438892eb17c24a8222dc011000a0aec043845b043a1ec403086ad009e0134028802f002e004400c8d170cfe311439988c9192632a408b80930fa21f9c3f2827d23821c44a1a92eb09d24cf465948c980a2311403093670fce1f948e0871125d651ac0278d170cfa3524460c67f10df1b5437580db0dd91cce62280611a2e328c69d8dc9035e045c9b3935328ca1f946ea8dd90e221b5433387331bba1a9446091a718d5116e15d80112402116a3ffc1af23f9116e22d82bb00220014027804d00a21ffc08b886f0f1a38423ffc2bb00220014027845b0ffe014401788c9049206bc04b87e7238248144de8da7289a34da4dec011000a0144027802f137a34ec9d88c3c937b25bca198a8d1bb1266633e827e92df19f4a0c492d925a270c09f89d8925b050c0a089bc91930aec008800508b61ffc02688c90492327a464c011000a013c0268c9300a2328c33e8ca9005e0aec68b81b3012e1f9c8e09205286a490c274827d267a0044002804d0e3e32ca437cdc919523f34a038dae8fff116c15d8011000a013c0268051005e021c6af8c971a5e19f43d88d67022e56ac3f391c128091ec60088005009e072c2fb85fd245209841db87850742064c2de445b80224d4415dc2bb096e0aec3d88d17091e0ccca4142bb9a261ec40438d170392073415d844d08b621bc0178037006a00cc92c8c650ffe039c60b8c7490df116c15d87b110de23244968cdf1192345c632844d24b225bc028804d009e31ac6c38ca31a7601740858093035e1f9ca32920517923762496c7b1057621bc226892d24b20144ad18d86925b1ec415d845b10de232468b892d182e381c38e8d8e925b361c6af899900c2361c635810b125a024a60bc68928a524b66c38d97182d232668b8c65002249ea437c45b05761ec468b886f125a004402d807d2b6e363c4648d66925b21bc15d8cdf12592326639810b1c56232266fcd1707b60f444a691a705ad24b6437845b0f6224b46ab8d8f00c2337c02692e51935337eadb8d16925b26646cb892d00ba305c641c10b0125305e3f28711271657424ccc0eb125b1c74496486f88b60aec3d8886f19fa305c041810b1331305e2269259009e0134041896f179a305c6c78c39821631ca60bcd1703921434072827d182e01749724c17a85631725e6cc9b02163142437c7b10576113492c804f009a020c22d8d1710de326c6498ca90e3a1434659896f18a201743e8827d0de121bead587e7238221ba5e4c08b0d0e09f404c4999982e24b630085f70bde17f44cc47ff9a76328c34582a504360cd413442bb8f62021c68b82bb0ffe24b40178037006a2f2429a8bcd1853144c6834bcd8392073407382a51a7613541994bc99906345a496cd17039207345e4872701c256dc06f8bcd04fa) (q (ReplayFast.packedGroup 6 0x1cc63cf889684df1e7c39841f583ea09ba619c3ef186531ae20694ae859701ec1654c67808650d2632c06f29213186256930a98bb01049d845b58d6616d262ac1b92a4d137e03984de98a3186ca5b45ab80da16aa450c1c9114131261fa81e08a1f1a2c28748fd8d1a23f2622c4c92755310602b92a8987b104c8a7914718791f6ea7f87db226530f63d481eb0eaa05d42de4c398c1230de2a6862a98671844ac24c2f8a8653ca616d20706660a9a614c16303c9309618381652b51308611392a29837188c20e87c0982f11bc30e9570982b183cab64c07a29e451c0f583570f5528663088a1897d705943a8859297cb0feca774be182ee44ba5eec76b06f52f4e0f68e6102412f3e0bc81ea8ff30bd43fc44458f3a18ac3d688a50dee453c22280eb03d92f263ed87aa9647106ca4c45e589b618342f24af58ea253c2546c3f7297a5382518c11f0fee453c0f64a198192075a502c7031645143e02782a504351406280850f0c05279e3439598937b00dc33791750d3619bc9578037116e22d48e0924908be17241b54991a3da07a24b2c0350ce245d20a3c57f064e051a4a7c061271524268e0920526f923f602a93d4919313249a548c1808619f422f486f80e604a40db819890af1b54399c6b30e111806193820689a300448f842bb8c521f3a0bec46309ad04ee38487692985040e1a9822481cf039c5ee89651a2e072c0e6817d000a56dc93d8513020607e4016844d04962422081c17d000a49e40be800512ca345c4a78103091e49ec289886f039a072406f827d09d256dc1ed81cb07a20b5c15d813b180e23ec47e802c8277040c2478d1712ca05f400295b7129e49ec2748513039a072406f827d10de04ec3d884c31182373215dc7330f620aea0bec09f0207345c1ed85f707a217f4268800500b201dc03a807100e60b5c2dd817d0c02215c6c98d8b1996040c2d18a3090af1344002805907a201d41ed807105ae18040be80770bee17f403985bb1a2e38e4081885701364fea42bccc7056a3152081c1030b0212c442b460180ee17dc2fe80730b7627fc502809b0b9e27020bec4d1000a01dc2fb85fd00e616ec68b88c902fa095c300417d80ee05f2300c00500ee01c41e8807507b60b5c02c8d970c0227fc502847b17d513464b28d170bee17f4adb894f0666264470a807700ea01c403985bb1e4604ec08186a909a104ee0e681c901be09f493d84e90f6204ea4c8cd1712ca0ccc4a795b7137a26440548909089a49641db8262921349ec68b81cd0392037c13e84e9129e040c43789091a8637343d8c67d0f6126464b2927b1a2e07340e480df0dce56dc03b807500e226424dec9651a2e56dc1258489137a232403884d0937b345c4b2894f06660724244825f0496072c1e485f707a217bc1eb85fd015234a43c387810b1e0d0c2dc837902e206740e04991a60613424b4c177197d259e07b89fe92cb00440228004929f07240e682a501bd04ee09d8dc4921307240e680e109d2037c13e88c10cde1ec49e848c18e4e37223d8c0430f6121be6998d87008621ba42bd5c51b1d20e6353806f0e2249ba300c05907b60f244f38257054d134626886010bee17bc2fe8e071be2148c90544d187b60f4416c84d08e6737240878c6a85773f340878c5c84ff010c33e924282fb362c6cd807115e9039e68b827f01ce05f415d8df508b6346a268c0ff19762f3c2958de482fb039c2478cfd04fe0aec68b83db0bee0f442fe844d0d5a49640be8005010201f416b88c11b2e134424289910b7a1ccc2598e068e670f441ed82d700b20f5c3c2837713f61ccc2928cdb06a636ba399cc5506a6319a268c44d04fe496468b82bb01ce116c26884ad1abd134615d8cfd01ce113413f925902fa0164002808100fa345c1e883db05ae230422d84d10d5a123c2fb85fd0e661e142de84848e6712b46ea8bd326a505f6073848f1a2e0ccc2568d0681cf33f413f8d1705760f6c0e583d1039a039c268817d089a496425f942105ae25346cb8967005a016c04095b707a20f6c16b8d9712ca25a41eb805901261f9c3f287110e6631f46128c61198e35fc4de878d06ee2c4a399c6010bee17bc2fe8c411ae6482c42b8ce481cf039c0bec7331a15039e07391a7089a09fc92c817d00c20174630417d87a2113413f925907b60b5c67e81cd0396039c01681f72b6a05f415d8d17262e1ab4386883881cf05f415d8d17262e113413f925919fa0f6c0e483d1039a016c040807d17c20b5c4608d9710720a9412a80e709d2242401b80930fce1f948e0871108ba4a8431e822318c214946b9490999a6357c6ea8da70d424972460c6ad24ad20e65f088390e3e372495080371c5520e60e481cd1a92375401a87d1012609f43f380e7238250da0bec73319fa09fc68b82bb0cfe001402c802102fa2304484925900fa507c41c9263267a48e46568c14921309fc67e8733000a01640be88c100b6345c15d867f186600c404987e50e22242403d8d6325d64d646f84909951a32ea41cc27f19fa1ccc002805902fa230402d80211a2e0aec33f83db07a24964040807d283e0b5c5f280930fce095441c8c25183630549ce8c2c90730f5c1e88377129e357c6638c61088e13bc0568909107228624a7cc17129e334c5e48c54982f369c6338bc989de4c6a4a7c3d107ae0e041a9939d06ee) (ReplayFast.packedGroup 6 0x42a459a8403136e26d408f8a8313ce07241fb82c7070e2e0c1838c7d25a21d2c433841d23fb2f1c6b5c6fb1a362efe8a4953290cf4b743338765045e0de2163c42305ee10bc431883f21522cd4201820b136e26d408f8a8313ce07241fb8d6b060e31f496883410e9605840a78867010e023c5d686d104ce0874116822f24ea00b433380d109ca1e9405e83e101d6107416386fb178d219e10583f71ad60c1c1a081370846279c6128bbf05ee10bc433838d023e2a0c0da81750b923fc47378bc3048616626b5c42305ee10bc431914f21522cd4201811f1ad542a621182f7023e2a0c4f381c905f23fc44db89b5070e2c5c5c14d8b81ae0a9a6b3c17706bd33f630d8d8a93cf0bdc4f34b17860e4b448c087a32151279e4f38ac507d244f2527d2670e89279e4f38381260610ba4f3c9e7149e1f3c6b34a4f93ce1e8420f8a4f060e460467e85f70ed604041668378949f047c2028e1d149d279e08f89e707020e5c2178b1723f9279e1fb811f178e1e84105937d060e1dac20e92d118fa0d041bd83790ea21d2c094807f02d6065400c862513ce1f129bec405023e293c8fec863229e35ae5418b351ad62e0a553c30902520d02527c42f085a0fa45278387154d45de3bb87c49c4303fc394c0ef1e41047e08f8729160e0bc41f384071c411ca617b8728a1530c1c8c0841b0f4a34ca394c3af22ee055c1fc8df5177226dc4da811f080e1e9c3e7855104160d041ea83090e522cd417c90a9230e158c06880d70da247f401647299bea2ee42a886fb26fa1fdc46187290dbe0abc05f93baa4df1d440af8346a2ef2b141f4811f10d30bdc89e411f90d20ebc5e3841f24de047a518c76b2319047e518811f0a8e2c1c9f88bb90de2157c3719036823f21a4518815707f237d45dc82711706100417b85511ac603bc40c87fb023e02fc17c918694632b141f48b8308020ebc2a382f71ac603bc40a8bd3101a021c9d581c690d30ebc4348307178e2cd420e876b05d6100c1bc821d01da496440c914f1086218c16083bb085921a69ce8b17178e2cd41758869160e0f9c21683f902ae28c4432883b2a2a4fc43718bb8946302fc06581e50c3a2ee2434cb3505d6055c1fc8b17075e37d49548bb901da4f5443486eb0daa28c405f81e50bce4fec3e1486982ae0fe46fa8bb9166a0bac076855117062c5c1d79177017e21a408f517787f24f448bb53d5966a03b40ab83f91bea2ee41d792a905d62e0c58b855110d2047c05f81e50bce4f448bb86eb0daa4f543bd87c527f70f34a7e53d5841655a29e8c3d529f94eee076811ea7631d3c1098346a73b2c5c59a82eb158a0fa42168863229e4e729d5c13702be07543078bbea73b496459a53918a8e358c9c5c0ef231128c62a88a3090d31fdc3fd914f107e21a40f3842f085a0d4c1dd82c0a6fb453c68d523da47a28629bdc87314314d9e0638ed2a6a7151c08f535181de3b029a5c5e90b754d0603595a4a64f49ec216531d831612042df531ba58e1ea298bd14f228e1ea4a4d81eaa61717a42fc851ca60b07f470351efaa6647bc0f64cfd99fe33f2981c86325e7453c6f44cfd99fa4602972c60522f14b763d2827507c14b461fb82170e9e0d0a6fac0dd1be94aa610b874f068d4a868a79258a313462440c527ba2a207aa93bc56b258149be3b591a6a4db072c184917ca4c71b343a78794a4bb0584ab7525981da103c0f6483d907a204292ad297002242c2929c14f02c200b2923d15103cd48fe1ea82d8a47b20dc2164d8f8c32363a91dc02701f548e68a79196a453192c9935219809a4d024f3c6b503f2279c333827507c20abc02695b4a4171ba42325209a0a6411c38a904ea3fb08a404f8266a3db060453f51e7814e09aa8d3c307231b089c1bc4e3d82f63de271cc30b0e7d38ae3b4937a9c4310b470ec8631c33453c6b14e07861200b26fec2f7200537e68cb840f2a4537d630e81e49be3053c0164de1886237840f14ded85d60bc45664b1788062c5a6f4c4051ac5379603e84d29bc301340714ddd83c610c402690b09bb303bc78a4dd5a3ce3b4c7fb81091e192c5e2008b169b9b044c7694dc99566199c01380fc9a3703b40f643499a360d226e2c3e1232209d43334db781fe03bc7864daf9a0247426d5c52b2055369e8a884269b37014423b4d9780460662090c7fb0241364e26b92d10999363e23185149b1705940f24d878e0e199a090c54701de04826c1c53d2a1d35ee13a94309ae703bc8aa4d6b81da05dc0f34d6785f2400a6b1c0ef03d9357e436842c9aaf05d40e04c5187f231426a4c18103d535162fc85149a87057c2ca4d3f82ca34ea232c4650d2534ee23185949a67199c3b2823506f1346e1ea82ae9a271b443cc4d07880a10b23b2c7650ede199a67cc3f9086103ce03580f299db00fca324ce58d3a49523d6c79d0f5926f624a89bc828f00fc0a347ff895a1ffa66fc061273902e60e480b899b70fbca534cd780c24c72669c4a12b1504e601d8138999712ac9724cc78086500a65dc67d281532ce25593ba995b018492e46f580261bd2612c7511849305e3468c1697d7186c5f54ca98cda563a300c67b0c01329620e9534994715acaac4c9b87da52fa649c031290131f61fb94e08a3f12dc28f4c75807e519a639c03b272131be02193fc80830104a02489780a24bca3cfc0672609))))) (q (q (q (ReplayFast.packedGroup 6 0x102c55083832c4558ae106962a9bfb2b1495082f92c6637f45ce4aa187ca0fa4550537ba6f6358a6d3c3831b4d562e012801f2b15593617c841f04e2089c591961d0ed60e84afc837d03fa01e491d82f9083e09c41138b23074257e41be83c5061e01e46c392792c97083c1534b1d85ee0bbc58e5649841e098ab23c2a70daa1a2c37556459ff63ff438a8ff8ac87151c2af8f14ac83009400f80f8ac77008c00e80fc958b58ec562563f8ed24ba2b1ec873193558eeb19811f16c22cd45ce83ed2c7303b48aa56378ed61f12b1ac3f305f6533a1afc38506bd58ceb0792a12c630fcc17f94ce901f203c64d562f8eee4ba2b16c04d02d158ae06d82a6ac531cf42b98312ac4f453caee562588263872b11ce1d085558862098daeac3f0c3c1bc4bbf85f2089c20d8bbeac3b0be4113841b2341586e26080a8ac3316442c9874d08e5585e2b0903ea66b4cd413043118f460c441f056158cb619843845613804600540705611804603828f7d14f228e47ba194c38506514a0620b83f305f24a02584c2ef1611583e8a68bc6ac1b1beca92523d87d248f2b05c3e52279582636891feac0f0e24a538c9aac0b07dc0fc8262ac071dc43cb560189b614f429855ff808a0382afec30d06f522763ab889cabf720443fd9352a933021c0ff9498abf30e841bc55f789421a9c8c955e184c65784134558781de561aafac25d038d110620b8440a2ef10748bb55f3882a10f61cc843cabe3104c9c855ef8d5a199aa5ec6fd0a614a8658394bd05ea4a845ce95ed880a4e42af3d1511a914a8658382f5297a57bcaf694bd160e4a84af38b34abdf2f1c58382f525422cd4aab95edaa8e2e0a950c2f5254157ae3688268abcf089c17e83992bcd555e20d822705fa0e64af5881b11d61ea4a9987550dee555aaf5c39905fa104c16381eb01d605d4af2d5e5164557a61d09014abcf10543e4876b270957961ea8c20abc70c34610489588121bec44a55e18092558a945c40d2515577e17e8442abbb104c6b155db84660b5aaecc6850555575e3a687491b0d57563408752aba31d343cc55cf87da183c0a181d4ab93100421551ef882647baae2c04702d135262058d48ab831d54a8355b9901a0752adbc74d0ccd56d626085baab67009400b80e0809f013c02683408e8f142c8024743821a39b231fc7470c7e1d0aad7c40729cd361e3828d86ab5700440b54bcd85ba2f3416c55a580360044071551f804e006406f4c07881a23de603880a8783104c0f542c7882607b208fd5a5173a10141638b0705e20f9c08f83811c3a109a08fc3c12a3e106c18395a5173a047c5418405058e2c1c17888f710c60b0247bcb9d080a453c5e781eb11ee2f0aa8fd5a5173a047c5418405058e2c1c17883e717060e1ca8f55a5874a569247bc17511ed547e213951f10c556a68ed8430ab4b0f04ad1c3f12a83105caa055a18d0a1a041a3559f8a1a1bc2577c2f705ea2bbaacac56b2b23118c8e742198d0e1bb20b0c16104320d1aac6c07f05b5452ea9984132295562e07d9580ab131a2c37655858eae1ebaab8c3070e9e1d2c69942798f4a09e2ab7c6f90a8e2382ab4c56b2ab31864231858eaa8f03bc2a39189242d547e8a79216aa2b451ca99525d89be098290bc40b1ac544e630c91589be3013402783469b6f186490b43c1875a0f0259bc61d07f24972450c5730c0520fe89c82c187ce10b20f3d14f107e079c1608175043a0dda1e0c2c7078236da37acc5107f2072430e93f111421bd46f843c1966e1f241e04df19be233e298bc1f703fa0d0a566c7510c362b3259bcb3723fb103c8fe4b37a29a2cda6f6c413262d0f0616383c11b6f37b41808db6a97f1074a8f533386821a3c1a2438d871a346a6f6cded2a2a2c726fcc26d1bf10f06a5f83f926660b1c1e08b3522ba2f1a584c40f2a8d2b360b2915887832c24566438d90360f020dac817071a06d2a9dc8eb0f5d54d6131826b00ea4772a93ce610231548e023816aaa2b0bac1738aee852320f4148550f880e10b2a84c07903254a8607692a0a9e710643e4953aa9e31f3c80154ef89da319a162c4110589538630c85149bf31bf46fc535381de4d4aa5fc2c7166a0bbc07694bd25434a843fb935296134eec58454bd960e031c56254b78bf617b42c854af875a31f2a53c8370855526e13882f90551526635f8266a92340ec2bd9018a8cf183ca335483a52e004493e548188162f4aa35c60f07d2519e09f81d4a8cb157c7fb544f8312542210ac3f7042a362aa26c6590cbe1c22a23c6b50e1550de209830706f250aca1ac755263705d498d54318192074a5c7c84b171d38e62b887630e9638e26ecc5611bb12e7e8a68b9e8243102c0908d62a58f104c96395328243048440c4bbf88262efaa15c30706ed507e0d28e56a83303c478f540b87ee058406b81dca80b3f6c78682bf1ff9500e15b9050a5071bac94153fd80e6064a9fdc04501514f8e6438c0f020a31329eac5750c054f462098c6b03024b1a9ddc40f1ad54eae0768f0e865f0cbc1f0539d860e1dac1bc537d8da2099a999c419087d2efe13882d7234203ac37b8bbf03d9450610b8a8c858f0b1c5ce82ff22820b1c5ce8b8308164ccc5e38d6b166a450e20b82ff22854cce1638b9d05fe4cca981c2ff088542a624786c493cf01d494a486780ea4f8a163c3ad0846) (ReplayFast.packedGroup 6 0x560c37587a526b95aee64d8873179d5ae617982c0ad6f0bcc21456b58d5a1212a64c0f729914a363ce826d251a54dab59c3ed03a94e761cb939ca8631844a1855e3876e344a69fc7511a7d334e01a8cd283df102c0f7557f873e578a612c3f91849180601f860087b70fb4abf43c987b6039c36f83c9055902be03780ae905701bc415444588261112a25c043289516a620985a8a50b0204942540d87d25032188c1cb062145063409140ad631dc42dc56af87a6180ab56d39b06815aae305893aad530fbc0eb54a7831a4cb2937c3af24dd5036a5381d68297052ca0656a78d1a11dab52c405179d5a8e453862aad1f020424554bfa97e18aab38c6bb0ccd533e59785c516613b065ca85c51735392eb3894cf1c960444760567380a211ca6cdc5131b352daeb478b6a8e871d0cb398e4b022e3c5213dc27b0db90d261a484709fe713d47f956a1879a0f0c1a1569f804600540714edb89ea3b6a2cbc7510b2d5a76096816aad2307dcb48569b880e1eb2938c3f124e15a6630589e2ad2f182c55c5695a7a2292267ec3f919f94ede2b793b696d72dac4e45253a4a610c2b49c3e903ad5a460fd82a8ad1f175c2e889cc9be337c4858568d8dbe039aa06c57328195a2e304860714713bd614482871de95a26350921cad0f1a043428342ad0b1a0c23a56838c0e2e529ead3d514f617345de53d58ba617145404dcda8ba0d0a1a4c0570691045608a8dcc86170c241ec830b27a95a061fc9305068a0d0c0fb9252acff07dc0fc8266acfb0eac0af912caacb07dcab2567b8fc607a2b3cc473002e199a172d67711f60b9447a567785e20bac4a05675860e10741bb53b786124edaa06c309281925563258954ace71d0c085810f1ce959ae3058609157d59363048a3c9b8b0fdc6e256438c16181c56055b796da35245cd556583f20982a84c68908dd366e3448d9aa99f042c0838e44a8570fa41f38a92821350ac08494cf1db54f660de81bb27b1533e0828e74821304240868e44a97f204c0f5542b9e2a3b040898e4a8e873c343a18ff6a2a710148a953398f420c1c99c4e6d80d6040a1a4c3f700a201541a44115822a3b6c0888e74822b045408b8e449b9b3fdc6e68e6ca71301e403d942aa6e3032454452b98c122e42703d14f23a137f61fc81c92322381c1f04d9785720ad47f44bb3880a2e7e315881303d92e3e304860717652dae2e98a2e963b006c6cb4aef803a00440b841ef830207ba469c7492b6d2106619883705810b0e37d8303081a1e74174964f04da239440a88410f5e07ac1ae82c28f7f5594375479187ca35ca39dc18904660df221ec0ef1e010b2608f8b9f059237f458e841f11a62bbc21e873b0f821efc31286f705ee2dac0778b99081606040f788190fc258045c7473b8f422c7420f81c915de0fec13883e10e761f5c3c851ed82ee3c1a21ec2c905c6234c5cf841d087a2c74b268aee887b0fd421e51e382b207926b3c40b1acd328e30d8ca2921700dc48551af812a20849214f458c36078a6e4d6411b913d0e03893709e5f0e84113938916453c9e03c819485930b2480149a18d16086a3b3c07f23b91d861fa94ce8b6b310410d868b0a290b265cf89a1083e0b7c2da82c90f7e0b341688b8301de1d841db91af0ac2151c7934761832e47b478042c9973e268420f82df056616d46fe88d30ec21d9c5c18f2f033e3d0c07782c9257237f42da8b9f1342107c16f82b305f2234c08f87610ece2e0c797819f076e3d0c07782c9014e344cb2a8f212ac6478a7a1cb9f0ece1b44122825104ba12142b08547210e3f3487b8eaf170f00d4afb42c9823e2e7c24285610a8e43dc8878f450592102cb3583e322aa2f4c2518b869e5f065c8f68f8a9e4f3d0c7938f2ea5730edc68980a7225a07140a488fd033a02042694f2786aa3c9a4d0cdfd060226844694c17ac7654224d0c0ff0f2303bcb2145b5973e1dac1d096732ab62004a5f88d323be4ae420e82cd273a57e409781fd078a0c3c3c881890b6a10c40f084df0f2e1e4c36886cf182e15842a38d872032409c73a849713411e463838705032a10c40108011156605bc36795d70f2159ce5cf880125fa37f4469830101de212c2a3855f1e89590e42596429bfb234c5cf83f5083237f28f6c17723d94ec61d693b09b1708346c5566581ae05540ee437186e25992b38ced31cda0414786566f808a49f2b36c013002203eab35c41f0f420b44aa785f707c21f5c1895669804a03eab33c0c72bd95996097873b8e760c4ab31c3b703894c0e1d89302acbf104c2a880ef2cbd59863438752acab18740aa9654abc70614af15169a2d231aab2fc6f9298153663a894d8912b09b444a528b83024a2a6fac3fb1be930a630d83fb01ae30a2b2ec1771f15561620695849a37104468d565b87e653120dac1b503d559663b88194846b08d41be5657878a078a5cfcb9f178d595606c81de973f047c5b08b9f05ee582ab29c863228e56bab28c7630ae216e2925c6b72495359e40b884f1acd593e13683eb0fb1359e18183851acd58ce325868b2a69588e1d08c2086570e14195560f8026008c0b751fd8e1e1af25cfd1fd173d50d620d822708263084a1a8378a3fb234c1fa91fd08822cd2950d19b26b137f61d9843e958b2ee43718b0695430fa46b948d39bfa2b14950960f023e59345c188d316c2)) (q (ReplayFast.packedGroup 6 0x22d46278d149b4b06dc09493b29b031ac438946738f4a1e8c0fb844b0d22199a22cc6730af613b422c4cf185661c4a627c0490f4a1e8c0fb8c4f089a33c434886670d661c8c38e87271c5250947044cf1889a1e943d181f719e2199c34a86b3278a355638e8dd699e31a2c3478cf10d3a1c8c6b84cf18e464ed47164c4f99e2313c6c08d551b4a51c46e34da58c8e1e943d087090d624c846ef4d819b5a191c6d44d6f8d361a746b24d559aca191c6b04c4f8f4a1e8c0fb844b0d22199c3588c4f0e4635c42c087271ad1313e62787230e4e35549908def0b02379a6aad04d0b02383a627cdc12b1e19ac3938c4e99e333c46a9c71d1be533c638e87231c52191c6eb858119131c9c7044c4f9b6a16046d84c138e224d8c6ba852b1ac930466f58dcf092e2ff2466c66f0cda376a426d4550ab25172417d16d04fd200e14492428fe71a34ac147458dc628f2323c66f092a4aba321c3f503b918fe2bd86790e8916ce2d086a30eb9118620891970e06206ca9d44258df61eb21b0c4051fe90d6607b8df8860b03bc2a28bb2841300dc33a845e827700fc33d8208800f0a248d740058f02001c002824b1fdd0016002848f0f0a1e04b6287810efa5b7c00280072dce5bac09d84ad1d0104ee878907b1d42435c11f82452842418484b8f37006a0a144109432800f1e0400290250f021df4b6f8005091e12b42498007269e5b74754910704ae19e42bd96bf008650cc413887518f21182003c781095a001c09d82571d01001e3c0877d2dbe00143c28007092612b488391192dae3aea09dc7812dbe0014249857b060a5afc7dc832102750c163c0877d2dbe00143c280070af619e4256830500860c84a19813b103e20947de8e690e22233ca10825d0e8a3c1c7cf86430f3d0c163c0848f0d5612247444007891e14d4b7596dd04ae092c1ad934f0b36001c25290f120c243047d7885106a601ac0d5880526220d62003c4a520f500163c08005000e0c1424c83612de2092c8414361919212cca1e8e8e860b421c125943d2de1001e0028781000e40fa09dc1ab071d001e3c08007093240ca003c0050efa1e04212813b000e38446a984b304ae303a003c7810efa001400384250276123c9a783612dbe1b3c35581ab0b6612cc7e681f728aa481c2bb838f06463da4242844b060916ce00388c90f021df400284250276123c9a7836108965b7c36786ab1d1207dca2a92070aee0e3c1918e57090a0c163b185b3060a199a1c7c353071621441c787110c81109688c84b311923aea09dd6df0f020014247934f06c20d4c36783210cf6232409d84750aee0e3c0d5838a871f214c42888cd0e225b6a1b0cfbd09662324734430589c2162a09dc02f00aa5bbc1ac4007800a112c24796df0d9e1e143be86ab0f020f2c3d187a51c86384c33384b3093207dc0fc9317182637fc6aa8d8106b64d3c190877119e60d4c4bc40058896123c36786ab0f025124003942106c200141e983cb0f460f743d28c890276199cb3c8e3b03ee07e428482af1aaa36041708e2f051a0afc4a0400586c2001ca10848f269e5124b6f877d0f020c147208cf1190e06aca1e8d7f071e303c12e807700090e3e1a9803119be0d646d282511aa50c162478007060a001c24786ab09a10d8600394490f020d84a1e8ee886c351243c096df091e001c9a78ecd035631343be8efb189e0d4c182802f00ae0d64773430583ea1b3c3be86ab08ea11cc28384fb0b165b920fac5b32985001ea2496df0d9e1e143be8781000e07d412b825d0b020aac1828efb1de23b9c7768ef91dd20c8433d82890406207c3888c6508860bb417789ec860b07d412b8781060a00ec7ec43058d9e123c0fa804b08ea1e043be96df060a415c2bb832128662094467863e860b095c3c08fd883eb07d43c084a1206507d63c08e80828f1e7c6b787f3105d00368fd9306800f5124247824b047e0914b7696f3000e0154239845b09d200340d98e80801b003401a94331046209c3f987eb094200d48508ef102220a1c9228090801b3a447248eb7040a0a1c01d882306b21fcc1a68d6f1c9a4f9438c8eb8800f5bbc7b880071cae392401c860106b22094006838e800f00d40039432801b100441288cf1006207c33d821d0eaa001c6088e911cae3924212857f028e0a1c3a2800d024a0c143238e6906c208dc42682b303ea1f62003c8270fd620944018cd321423d9c77881470222001c67656f39d76128488356f1ade2128425990f6ade33abc24c8ea8addf06cc0d88e56addb3a242509064adbb5b7487b84a521ad3dc618f83211ee15baeb758ea1094a3abab75c4b3095a438ab74c03506b15b9e24984a11d415b7623c84992db95b968ac8484a9170d34a45536180624d82b71c03501255b860308092a4d31a9c93456df8f021e1480a56dda1c6124c87b50c1a18243c48308faf20f606ac1a9832107155b6e3a28643282d499e9338206a36f010c8db56d980860822b6bc07724015b5640688a722655b4e30a94aaada31854a8956cf8c2a18d2b66c62129bd5b2e2f88630a227444c2bd90daad9318642c756c78aa6155c51655ab803a56aab62d6c5036612b486056c59d423a5c24981ab1d524d3c73451b7a36e1182b61c3f12d4210faa5dc61329755b06309858f0be218d2b5fd06509264182b5ec61703c9560e3099158a6bb) (q (ReplayFast.packedGroup 6 0xdc3bc8dde99e735b46648d651ac2069c33794748b8701b472d821304a21a542e18d6d17ce33246b284a31b42069c2518c93012a309c0198299193255ec6bc8ce9a76a2e0667488b48b871a540368e5b042609442e186b11c4630346778dfb094614440d388330e221fac45a8b15992602549da8c4b006638fc14c957b1971170e34a806d1cb6084c12883d907a60ddc35e85c306a633646738b15116a1c4437e8c648b8717d42fd85bb0d2a4dac38888b51062480c325825100da1e946aa8b150b860acc17c86ed170233cc5fe8c050e2a30025c0c69500da2e045fe92f118012e063258695034e464c5c0838a9aab1a540368deb1aaa4ed46ff877b1bed355625b8bf48b871a549b58711116a094403685c3162933ce03681a709460e2c608831518812e0618a802f04352c565ed8ce109464ed4679877b19d5170e2e1848f11b9170e2e18b15180a386c2518b72962b1e8437d85a31701170e2d18b14842701b413486c903ee0f641e9837700da09a434282130f4a1e8c33985c30ccd33766ae8cd11b5a22ac6e045c3889a304c36885f50bf611342e183d907a60ddc3d08989133e269c3ab8dc11afa0d4c6774c138d562fc42508dc68d57124c2568bf484271e943d185f50f421aac3bc95790ccd01b611e824f04a601b4247821318263374a528d5499cb019c6724d5587b20f4c1bb87a30bea1e842fd85bb0ef21ac424f8d531b193376609821300da094c11e825719ba35bc2478a67093e51546d68d6519b237ec2d292cf194e16343ca4cdd982601b424785f50bf616f49cc4c4f8e3a3472609cc4f00da123c609934f089a084c129824f04ae1e943d181f70f2a1a3c33386b3095635546c44c4f87ba093c60986730d6601b424780490d221704129934f0426095c1e584b119ba160446a82ad189d33766c88c578e3a3822627d22b0435304e0368b1304252dc63b685b8963b2c7424d84a71b8d2c766f384951b952c4e24f8d0c94cf127c2558dc688b31c7471d421384ae3452036c25700da084c22c8dea842701b412b8db10e22094c6d9823d1ada093c6ca821319c249243d0806f0d4e3194983926925d61e7c159834d1c5e166c9778e1a88b3095c11e824f04a601b46ca844d1b621c446d98d6d042633843d285ff07be17d42f681f708b2386c35082b70442299c1aa924b1c45299e70d8d950d161c6470b4459828a2c72109c7a50f4201aca0b835325d61a5410f8cf11c3501b66d8871104a6093c11e87a507a61e841ec8cff189e22dc8e0821306ee01b434e936314ce1e8c2fa87a10bf6334462b8071162633bc22c8cd90b7601bc3bc92eb0d62339a22cc7a50bfe0f7c2fa85ed03ee113435b924b0ce61a2c3478cd519c633ac22c8cdd09824b2a589c5f50bf61d541aa93210b7a088466c82b72796339a533c06b282e4b8411192eb1b7237041598d8080db08f41ec83d304a6084c1bb824f1b6233fc92483dd0f461e846648a671ade359403685ab08fa35f42cd87790d620b6460980ff18c5299e109823d1992094c6ae83d907a60ddc1278db119fe313c45c91f711a217d42fd8b130d6e35f42de85a506ae299c0538b709627384422687a50f4607dc33986671ac21a3c6bc8b131afa0d5c720c72f27ad2c4e3d187a116261de2708c44d0f4a1e8c3d081f70d2a1a6433986671afa358434787791af22c4e2cd857b03561772109c23d049e094c67f8c4f116e470458986950d3a084c6b74b13849e36c467f87110f461e845898e1126c6088c9b582b3069a38bc7208e498d6e16dc3bc4e41a4921c44975936b069a088c15987a30f4239043bc86b11a3939063d287a10b3611f47204e2f869a36c438892eb2492094c7178dc11b722c749808dac9c5f36c438892eb249249cc6428e37163a37eca4a92689c232c4c11e824f1b6233fc9248e2f1aca384472487a50f42468a724d3011af938be11e82531aba093c67f8c4f117247dc45b91c107a60f6471783790426192c7248c9926ee358425e85c10aee3e5c2cd81b10bb939260398da5836e476a109c23d089a01243d287a30bda17ec0fb86730cce358434782131af231746d28c989c5f11343d285ff07be17d42f681f70d6e4d3c925867309821a2c3478d611ad235c422c8d7896272c4c0a28e2e9c8336046f94e2f847a31a2589c23d162631a6686806f19f52c4e11e824f16262c746344e118e3a35d2634c3d307ba0b6407f4b1d84a6113412b87a50f4607dc35995110ccd2c4e589823d049e094c6d88cff0e2233ec9b18c8506aa31a2589c3d907a608f41298379049e36c467f87110f4a0f743d08b1d05ae2c4c7089363056e2dd46404e118f4a1e8463182b916ea35d2589c2211626318c2608d69021e27ea58ec23d1b621c4458e822119f52c7611e824f19fe1e943d082b3163a35f415b8e3716eb1acc3894b1d847a33ec11e824f04a636c467f82b705660f641e9837900e623445ba80a7089a1e943d187a103ee03f458e859b08fe1d7433387130e5e1a3c7194b75847a093c1298cff056e0f641e9837901d611e43d08b752a6e23a43f087270a6536c6129824f047a095c0fb88b51b6236546ac8d851c22368c34e93b51b3e1e94a388d8925e222b46cc86b10b02384e6ce871b1b21384634e86c525e219bc6cc8d890ce616046c893211bf31c6c6c686b31b3936c612b823d04a6) (ReplayFast.packedGroup 6 0x170e6308d78842312bc33780370f4a1e8c34789550d321b1445b88b51176470438887eb261a1174987857709d21d4c108820b067e1bcc64c8d71035a170c04a8c2700ba42c463149558d1e12bc33787a50bfe1e8c1ef85f50bda07dc60c844d0cce492c34a86c5116e22ec8e087eb261a2554629c577067e1d4a60cc4af0cde00dc6b2947311761fac36549559afa32e403081ad1aa9231e3d285ff07be17d42f68ddf1b8e113492545ab842601b435f82690b56231c60c895518a619ac3368bdb1c59314e01881b322e9306660c858d19c52556109806d0d7e09a446389550366314a4aac6730cd619b46238e2d0532144c4aa4c53842601b435f82690b56231c60c8c530946018c23c86730d2a00bc4719473116a22ec38887eb0446025c15980f119561ac465a829b053230fc38a8c42996b51cc45c920318820c5466e4cab8d7a312c642807927d5314e3398c530062309c14c8c412af635e446588b524924c4c6be86b11aea14ac2908c631ad2142c6f84c53836633248ba829b0cda55ec6bc4c19983232640198bdb199130660d984a30ce61a543d08c1919e2128c0198cab264232e43588521196930660d984a30ce61a5402b8cf30066306414c850b264242c465c8c530d6214ac65a4cf389461e84678d175232619ac37e82b30e1e2f6c7144ce38946018c23c86730d2a1a4402b86bf00da1e8c23b94550ea6135418a820b067e142c2848c19199206cc04a91930fd20acc9018cdda6f20c02664cd71036619ac8ba4c19806200cc60c48c78b5601b435f826904262f9c0368673093e4c8460686b1118d32be02b8e308b5719cc03686bf04d216ac5fa8c778d66231e6d88c048b57084c03686bf04d219cc5ed85ab1aca37bc030866b0e2a37cc35888c71bf516ae339869108961e942ff83df0bea17b40fb924b0d6616ac61dce370e2a41322d5c6730d6616ac7148d750cd60184463c4b711c516ae34884530e2a1c6c2d58e05261e514c4198c3f0fd600c4365c4b719ad084e03682131b5219cc3658dad0d5a1acc13488c71b651b2e1098da90ce61b2c3648db28d97084c6d4867300da2fb46ae80610d7e128c3658268982300c408980928d971a543d08bdb1b6a1c546dc92f1116a1c4496c4213842636b43658db300da26f45f646cb80da2fb41098dad092e35741ee83d30f4207dc12886851b0a304436586a905b236e415b8b298df22ca2608cd851aba1e941ee87a307a61e843338b8105b236e415b86f912ed2e063d0944c91570f741e986f7056e0b64368896a84271e943d181f7089a084c6d986852bdd084e6ae81f7005e01b45f680610426370422686bf04d222ac35988c79b721c545ed8db4915719bc352806d17da111c03081f30f4a1e8c3d081f70cce1a2c3478db51b7a51a439788b7116a192438886d3044633c46dc4213889a1e942ff87a307be17d42f687a1269e16dc35b924b091e1de433486cf069a08946d9402f80da084c128802f17da35746d98cd100c21a744558dc1118e2e046d493c511761fac0d48d54970301b45f682511b66231c34e87a50bfe0f7c2fa85ed03ee112c348924b1b5a2e042fa81f7089617b43d285ff07be1a449258dad00da2fb41288db3118e1a744658dbd18220a6c9788db4982317d40fb844b0bda1e942ff83df0d22492c6d6957b1942254601980c0918f12bc2518da91b5a1adc33948ab80da00bc5f68d5d00c2334410982511b664b8441987110fd622d445584b7195236f4abd8ca100665142455c21304a200bc6d9806d17da0a6c6da88c7094622ac6d648c78eaa3374455c7330e2a36e22e1c0310cd62542243c4f508b900be109825100da170c455802f1ada338403086a5261e069c41987eb18ee373c01b8095091e304446f8315090e30ecab1821b1c3e192ca3788c6890f00440298caf090e4b3a63bc2511ada4c3c41987eb034e30ec620831511bd30ee1288d6d00c20a6417c8c3b0062024408280ff18ed00be109802f0e2a2f6c68c45ab9ad235846b295cd1ae100be2e1821311561a645ed802f1ae233246ba866b19e61b1445a92490b56338a679c4a319c71ccc6b2402f97b61a6403092730e2222d40178ce719c64bc4251873319b12f6e3d28da0805f01849398711116a20cc3f58699034e237c18a84b711c6025464992f10cd200bc10d829b053230fa399c7a50f421cca455c25100da2ff45f38bdb19e636c460286b317ea127c4554db18f4a1c546008da185365622679d2e10e2222d403687a50f461e840fb867317e2191c5fa844d0cce1a2c6008715162b1c2460245c38426094403685c3162a2ff45f38bdb181a1a7428886b70e2219cc45a923117e12c5622687a50bfe0f7c2fa85ed03ee2c546b68cc91afa017c0d386b7249619cc3478d611af236846aa4b1580c233cc34a86b71c4633bc28881a710661c443f588b5096e2c526aac4af28b533ce030844d0f4a1e8c0fb86730cce19a43478cf31b621a7403081030d8a33546758d55116d36c66798ce11b9e387c0d3803726ad36863f38d55a3823182679c4b7095a373a2e1c21304a20f641e9837700da170c3398c131cb636846798bfd17ce4fcc5f84cf39b4235546794da18f461e846708cef19b233546b787790b3611f497686469aab0d4c0d38d55114614446f54d558f461e844188833100e1fac97180950b36)))) (q (q (ReplayFast.packedGroup 6 0x230e31987ce915737cc2d08e36910736342d08da290ff1c546f9487d8566253a42ec11100c2508a3cdd3b92499084e3d286a904251ad63d283dd07a61e84384870f0d6a0b5a398cdcb0e4e373a243c03d090d1c06658872319391bce0d5887c8d970d342cd886e8d63018c01981ad01291a3e3d287a1059a511a345c72b2a2a230a339cddf209a13d462545279a3a14ac62d406d893e2fd2017c02f047e01b43398deb047236342938d528ce700bc11c823f03ee1aec2bc868b1a2a1a3c3d287a10ce51a3e6cc87a50f421c543848d9c8d0b1c8c70246738e461c743848e288af31e943d1844d2ce1084e3d0870880db01b4109802f047e2ff411c8be90f4a1e8438e937f1809084e109802f047e3452293c7a50f424dfa109c02f04721e943d1869b0946084c225869124be149c3d292f10af219cc38e8e092b9638a2339c7a51b32572c6c845798e4e1c6c6ce4527805e084c33986b9116a49249898d26842726f41094459867e143a109c2131bb61a3c01782391b121e8c3d087231ba61c746eb944d2b310cde3d187a10d720dd43bc42139a12084c2518063006e15a49de857926be22ec3f5809327c200bc11c8cff0222136c306879b10b2220c39184f8842719b4251935a805f33ec19b806d08b222d4388802f049a2fa41098bf500de4bac60286cb18c9084e19b806d0426116445a87110d3a1e943d181f7089a149c34286b310fe19cc33382b317e21a3c111800b0af63022342c33700da3014017824d17d21c741094527866e01b4017824d04260eb424783dd079612ac2588bf117f21a44a2989051881116619b806d08b22fc4348802f049a2fa4109869d0f4a149c9788c010e4e1bac2848bf88a4f0cdc036845917e200bc1268be90426123c393872317f2571c600445980da00bc126833717d2084c34e866f0c8e1b145fa848f0e3a149c6024337842600bc342882d23820cdc3588213066e233410986850e2222d4a2b8458866f084c22c84a30d0a1c4445a88330fd600bc12683370de64d7c6cf46f3805e084c34288330fd61c4445a845909460cdc03093610e46232c62386f30a1e38b219bc6910f460cdc3a9858d0f12217222cc6850e2222d441987eb105a4704109802f049a1164398870090bb147c65e47318e6219ca22cc4590e031ac446684b728e51ac63d183370d1e1d4c2bb87891bc615a633784af2619116629a856908b21c022b4c56908b31ac43c484588ad31a74455856910ba12e46c648aba152571a42ec56909721f763918dee8ad31a441ee83cb0bda17eca2a88d50b260ab42b447318e621c9c6fc47319b22379c3598c568d0b084c25b868488b311643998dfe8e0319ac3368e2d1c1a57346fb4685842600bc34287310f12378c01b87008e63084c34287310fba0184017824d04261a1467f88bb0fd64d8445a92eb26c6253c1598dd718da30c4058885d25c2335403c887f27ce371a43fc7a50f422dd242ecdd70f4a1e846c08dde8fbb00bc12682130d0a33fc39888bb0fd6253c01b82ef2dc11cc646694728e0319bc3d183370d1e1d4c2bb845f235251ca342c02f049a1a1467f46b18d221e8c19b87530b1a147c64e468580c2084c97586850d623222379c6910f4a0cdc1058e2d188e144c37946b18e02084a342c2130d3a4d8c03092eb0d0a22d445d87eb26c21ac4380c94f0d970acc94e46b1a4921a446408c4328a602c46f993e726ca01e4673468580c24bac33986910896084c01782550f4a17fc1ef85f50bda07dc34286b1249637cc465877f1c651a16391806125d619cc36586b30d091b2e33986bd2b9a38a2342c673129e0acc3d091fc8ad30cd462045278f4a0f741e987a10d6651e416b8712842700bc12a8d14805f084c0178d1484271b240fb868504220944293821300da1e943d186730cce15a46e3803718261b2c3c08dfe8d9735946fd86aba61e170e41987eb19ad15a62fa83d30f420f642fd8569092e170c1bc86ab0da2269c4c487570b72267a355cd7d1b460f741e986d117020b6471b82b712d5170e2b484970bda17ec3c0877d0da2163c4ce857b1c8516ae97b92688ad315a46ef87811bc515a66b0930f106621fc9894527805e01b40fb8bfd04a21a14364867317e208443d287a30cce2fa45f387a50f421aac4558b1484231e943d1844d2bdd00be109802f00da1afc13485ab04222f9c5f8866f0a4e2fd42b4800100ce2f540a28c0d06aa170ca39848f1b6251e460245c380da3034337869d0f4622dc45a91c111a2170c2cd875d0e5e12ac9bb8c0908be2f643478c528b8702040368c77239515a6036852717ea1a743d187a128e222d4388927326d630341a68e488a4f01b4323866f092a01bc4718c0d088e1a740f981750f361e8445b88b511764704388924904464dac23e82b3069a0d3c2cd92ef180a14ac293870117aa192403c929727ce15a45e880ab007a1f7422f845d0c1a179442e812718ba1cc2108c5ab042226f468442118b5601b435f8269042600bc0fb82111ac201842e1930f0e2222d425b869d25e22f6c6e945c39b8e1e8c3d08ddf118e16dc35b934f0cd21de424793c28423084c017866f095e08444aa85c3238222dc36294731ade05146be45c384260844257866f0d961fac45d94730b851b2e01b821304221b2c2e14955895e19bc34c86c5116e22d48e08711261e) (q (ReplayFast.packedGroup 6 0x1a1470187251c2d1a1639887270d09260601789af1302351a4d7c289050e30fa398c2e30d6a1e9434486ec8d6b00bc1ee83cb054e0ccc6b44517932a345439882e31a5a1c9c62b8dcb005e3f343d2851717f212bc35a827d0de208642748e0d18ce470445b8ca90f06383a35ac4af005e3f3402187a50f62022c27488270dd621d43438c611c19145e28b87a507a64a7435a86532b024694375947904fa13a458e87b08a2f00bc1ee85ff079617b428b46b5935e1ad400c804507b217ec05893d9015126be03886b48a2f145c5eb4731932a1cc44ca8d2d135e1c8c3928e02935f381470b84a70f12006470b802f0f4a1e8c3498e2d135e1a5434e866703f235c24d7c02f1a8e010c3cd49958f1a34b24c0c28b184525de37e86f9166525d637e8b2892bb2acc8f84943864225f249fc047127701cc498c1b7015124ae1c48ce683a704fc0e9444d85ee1132494c019055a0aa405891d4809f006420d8271060e460493681cd0792013c01693892bb506867bc8e6f03423d4a492cff31da524668248dab1e31245e00a92d49223055ca7e401997d20062483d5372292465a47cc395282516ce17882c0889b15147fa41658aae18acb1388a4803336240b280190b650596492816511f211342e68981137626cc1f28389080e10ac478c8f110c523e600c89948ddf0f9437748f1a29e451c49546ef871210aa351c3971bd9198e31187bc8a2b18243ed444f8df25a6a013c3e917b50086075844e8033244401080190d4626dc0b28027082e0bec13896ab0aae1452013c6a3136e00840b28027126225dc32fc60b0fb5009e01086a3136e059435189b7081e03b40f6914f114a155c3158d6b0c1624fa010ccf30032009c01080fb0d4626dc2a1844d1096157c32ccf15207214ac81343918722489a212c4110849194620b82fb2341149e7f69051057e3c7a28cc3f32329113e6cb94048033006428c444b87de519a015c2fd1a850066293844f17d2112c30e83f500560064218816f0c4f0ea4ad145278d462fa422589b702ca19644d789b6889f1a8c2af844e88a3104c5e7444b87ea112c1d98d9d0ca1112e1fa861b0392149c483844b08a20ecc2c7877b2a821a8c4db816517d2189ca6382e30cbe23e44ae93bb1285197e1ac89748cb3245c49488f122ba2462313c44d005600840c985bf0c4d146622785350d4626dc28c893a8ca3196432f86630ca23724679844d20a640cc2958f208b2f1044946438d8f3a104c1c645198c1646fc2cb4515937647bc8b2444f8dde149c2278cc90a31113e377865f0ca2113c22585e70dda14524acc3f527bd1bbe32f86510dde310c4ac90369b430a3414390a49b3b105c8dc4c438d46150c4db4527889a33cc62185271a1935a61ee8d6898a7314c3754d898d4626da658c3f119611eb620687ac9b0313bc2768ede93571014b5c495992b21b8c4d54d758dd6526a6b6d0191db640da6b4c02f0551336e3718cda99e7197c32c8cf30e11354e81385a31efd146632f86510896547c37685189a870fd421d4cf38d4605944db4cf1880a0fa48c14ce7ad4a45445e5490d82f23e2a481c3a12ab51ca60c08f8a82cb150c0b287290f922652394c54302ca2fa439488f11206106416f85cd1219059648882f718c6059449d4c638c160fa41b0416597d224946b983e5130205944d7c5d3135d2fa65f48c6299ab106466a4ce38a9a5b1a66ac7c92a2d165e488957712b105960b285969993072430e8906997b1d446a14cb582ee3d1a2cbc44b08a2186c2cb4cb187224f72644c3f119112f76183841d17b932ae24b8e76906f20dc0ea4c89860e0e441a24c81882a0dda636c5570c552faeb0088891015269620e939c9257541c3aa85bf02ea44ba2d9c5b3134a265449589af0ba62fa4492492b889a112c2288751279e2fac2ca85e7127604dc0af9131124a202c2e69147136624ac2dc95c1137516a626d853d0b511a8e63692e718da5b443514c7785f646d2636c9bb229a2442629c84b0dd91a8e4888c530f421a8c31787288d47008401380ef01f631643514c638b66269262ec4132add314e29a89ab122226ec26d86f9082603bc446472998861ca2625c6210b750e9e1d392708b67314c24f8c4b089616cc80d4c538896312c22690169897124c255844d0b6640a2623c28904fd310e010923a9863128425b84ad219d30663128602925718944954bd5881652fa5e8c52120a11a8e32f865917aa1c242268021004e1a8c81990530a5603ec79046a3889e1144316862f0c0516ce22685b30d4640cc3c380050f1a40bc81890070e5e12b473982571f960c845e846a3892616ce226844b204a405c3c380050f1a408481190050e5e1a8c2508e7104963f7c037835526d620c444c85b298270c1c1fb94fc92571134228892a97fb0bdc3954be9889a112c36880a709a52f6e203842a97b31b4426644f189e240725eac7a10c46241a003c677000d2f4633d804324ce18fa5c0c10501212dd602e810d096a024a0d3c05f034d2c563889249275a4daa322c063006a19120d3c035034e02524d3c4ef17fd121e33a8486933f267c7be85a52061267e2d185a11f1126764ce8f550af63d7a4cec57f0afa40824c4c5231e3d200e33b880292d70e8c0e0495592aa40d424f902692ab12c424c9028920b010c22f48cd897a4e62463c3972455) (ReplayFast.packedGroup 6 0x2d4a380c6ab0206084c0348d2d0e62230c6848d050ce205fc38088df137a37dc41080430ce21e8c8e09205120a319c13f82070aee0c543a986870dc637ba46fc5f50bf62fd4604877b0b72303443fc5a117511c063808d0c904322dcac7877b1bf51c06a03817f0ce21e8c34d8cbb255e0c5445b88b52382492448293650aee208465b875304861a1c380482199821d7e09481b7008e2422398d1e102051aae08182130d56084c08184b7093e12c48f08bf51bce16046f7887f0d1e1c8c6c646aba3c2299a081c2130d7e01a4017810304cd19261c195c88a2f52942dd4103842601a469687a10a2e230c3388103127e1dec3558d7d1aba326434c923303624ddc4129205280235848fb88b70846012c34686c50f9e11d424f86290aee359432485da8d573414081893f1186324434e8671246606c418f9377104a481490188b7071651cc1aa84b1093e1dec6fd8e0f1bbe16043998c3a820733ec4618d05198219c42fa85fb06a601ac2888cb3020620b424f920524661dec2de8d0927364e6465346498b363e5a28bc21300d200bc2ff85f50bda17ec4d985171a7234c432486ff127e33141a9806b1966040c69e84b1093e3f349c987330b02352c38a8d468c9300bc69c8d310c9233140d5868586a64b6a324c02f1a9e0f641e583430d7e17fc2fa85ed0bf624fc2c98c950afe2d3c24f8795269e4e4a28bc06904261afc28b893f0dfe1e549a7821300d2145c01783d907960d0c5a9802f07b20f2c1a183dd0bda17ec53384b1093e012c6f38df7248216040db8def0b261a14653850b0afe30d415792a68a2f01a4109851700ee1afc9c387948a2f01a41098b131a1a341467d88dd19810afe6fb83211b59084e68a821304ba0afa1adcb590dc62b6a15fcd151a5a084c03482bf048a0d6c3c38c0886b72f9c0178be317da1e943d183cb07a60f643a0832106860d6c3c08c0c86b700643aa835506f225e428b42bf9a2a084c6968069048a00bc1ad82bf0c921aac6a742bf805e34c469c83dd07a60f6425984ad09423f3469e8d4128421ccc34187810422317c1708d4b06f2354415f835512c11aae0178d3100c234e42ff85f50bda17eca3b8d3d0d061aac9c993210f023542355c02f1a6234e41e983d90f0208441bc8d5106aa261a1adcd15042634b40348245006a0d6c32487810d561cc46e0875f1af91cc601a87310f021aac01783d907960d0c68281b310420c8446f46ab9b7a35e43558e3e904335e4190817f12fa358434182108e63341401a87311bee35943afd4331042335a398c03500c6334c3f387e5240a4924a1993010f0238fa324cd150f0e34b21adc35b1a2a1b3c3d186ad0f4a25721adc4a11a19084e68a82130f4601a43d280192aca145a109cd1500d234b401783cb07b2084c3c38342842734b40348d15042601cc3c385ed0bf60d6c341804b08ea24c42c9435b80e61e1c3af85fb0bda163c6848d210af62d3c24991ff1a19084e696878700d21d7c1e983cb087617d42f687a10bf61e042de87cf0c6619242c7873104262d0c5a485c7168d084e1ad893b04251cc62fd85f50b7a0f641e9837b1b0a33343988da2842700bc1ee83cb04260bcc35a82a915b124ee2fd87870bda163c01783dd0796220c10986b505520bcc56985c715ad1ad63d2899a842700bc3d283dd0796084c35a867f0a1a382a35ac02f07ba17fc1e583d30bda0aa428e82ed179a27e41788ac88c930d6ca2486b50b02192456c8ad113d20bdc44147dd870e58823afc7870dfe011c3c0893b0f0e092c1e9875f079610ec01789810fba33da4c0c5fb0bea16f41ec83d306f633446ae8dc106ba16945b482f714391f761908d208ebf00bc6c28d350642367a398c3570b4a2cfa37fc02f0dfe34e46a7832319291bfe9278321064e3282324c02f130234d4615828d1b31145e364934489bb00bc6a8831f19711126639875f182101b637c8b5a80d31cc4034851705c600bc4ca806d010e09920f8c0612dc501b628b806d0e66313a0dcc077076e4fea036c517037207c40368a670b02127c3ee41f18a2e01a44ca8d2d1ade17d42fd87890f0626cc2dc89af116a1c4492481f11afa37ec9b18c65260e4d9464282b3069a522467741f183e200bc4d788b7116a481438884491a823594a2f936325c230d46388cd9008a01c40dd80a88893492401785a1260249a402d83b71a624feca2f8c2683e30b8c4db4069837214d4696802f0f06091c8f08ab317c630345fa81f10ce21a64224806d0f124abc60488b7116a1cbc2d0924911a219243ae875908fa103403486ff09ba2232559d1e1096e34b43c1802f19ee349c686867126264bb4ac749bb8d324dda28bccff1a5a06e44618517087226ec55984b704b21e9424f84ab17ea2fc43998c050e2a300434495ca95671a7436288b7116a48143888ab304b22f7a559c035129e022c15992149377090467d48c3805e33da28bc789136506e669689950a2e230c0dc4731932a34520dcc7311b2a364425887311b2a00bc69a86711ab21a743c487830d8a367c6d188b7116a4814388860125c232746668129037226dc03983a1032526de0178264936700bc338866d1a9d26bea3986c50d3235f2461c51711861a3c67f48c38a2e26544618e131b29230e69687318bea17b43d0843911851a162f685fb2741145e4ca85170e62))) (q (ReplayFast.packedGroup 6 0x3b740548ed70d3a123c005c00b1965308e0fc8017003e07dc01285ed079633dc67d8d1508623784338869d036e13a4054848f044a46b463484bd1a1130461d08009002e07ec00f81fd03ee00947708d1f202234847ea80df122a26bc6118fff18220f840ed8f5f063e2514178897a982307e47f5841b2c82304478e4c23804a005c1d0801f00123b8406f89af1a422454808830103ee3f546908d1f03f607f420d83e103b63d7c18f897e983703b44af4c1185ca0ad44b14c0da3e216fa48ac1c912290e36b20916a801303bc004838d003e07dc01280fb18133c241468f18980b454c217400987420022062c2e32b1500260628009128259049d5400983ee03147e381f91fba198432981fd069a0acc20d8c2106f200244169205040a1bb48064009a60e088410f90070d3a00249a7900b098639ba5fcc37717eb59641bc40c5818a255a49ec5211e2524ce053937c863306ac72c422f8702007c01481fd0da21dc4b028301032a3082062c381018a08bc1c681fb063207f40fb893d12660f825f6c9f11fa20a1c7fd49f1851a0a2c7e2493d99ea0a3468b4933818e24e41fc83f5125f248c4bf838913250e3633086530dd90c66330865303ee33dc376828d1a3108be05f81f9002e007c0fb84150836590418082612c0a375426580a8818b031c1c081f903fa08bc06283192cea4a8c49e915d125d0c660fc81fd03ee0c641a08343036e5594133838d0efa0de21c6c41508360c0218cc0c703f20f0ca1b89a51279031611780c7070207e40fe81f7126603141c68175036e27c41bc875506322fb43b5893c97db07e40fd879d082607ac40a881b11d61ebc37b964f125e2fd4170431986320c5c7a649f1871a05d41f583ff083a106c0f5893d2c8224bc40a879d01da09b43ec83191df90e361f5838103f207f40fb837725461074b20892f127a03b41368f09062e0e32062c0c5045e031c49989f10cc22fb41468bf91cfa086473c4bf9820a19843298bf50dda3c625fac01f2cd12fb600f81f7004a2fe24f8c1f703f20e04133819f003e00941908fc31cd604140898f091f9a03e4a1082b32bee3f2a117c0cb070202fc32981f9002e07f40fb952f2aba2fb44d4897f0c3a2fd419081e31cd6099c1e186d113e20ddc4d18475250a08ba5fcce6b020a03ec7844bf583f207f430e93a703c606dc5f8c3c306ed2fb605f952f0ca61994aae87530cc207dc7ea828d0dda412a48ac41507ea4642489c913018e24521afc30306bd2fae29d94dc8adb1ddc312856d12c204023a2c74513e92fa616e893105ad2f9e00d801101c12f9668081ea97c732f4903926e868b0c1c1ca834497b752b43a94bd797d628625e7c541175711ec2994b719ac615149c54b69825210c227bc4db0a7a1fec44387e1023613dc297808708a6566a5adc7c7162d2d462b295029693181c0b24775902631b2015c3b300551dce3ba87730ccd2d1e1d781c0906f188c3e584190f81009e1f48837004d2d0e2c98e350b1d2cfe368922a967705d4599d14f225d2ca630b94aa963b53248cb4b178c2e54c2151c03500c24dd49b54297852e0a8c1f048d1a8661cbc40f88d10eb92c4e311870e91c70d5c1a9906a90df3e741aa8f928147028c04e802c853b19ac14e88e3044a3dcc7eb834d00e604a4437882b0b6e3f2a56cc07b29092b5e01b84a900c23532067c28b019d2b4e058804d00312b2632a8397060e195c325890495671dac60d4a6780ba320a50ed36324b60a12086d03d1e3e043473f4a058ed648ba4fcc621270126f6310856b16e126de96994a8816b1b5c05a84e6893b1274a4940198032456a4d9c01924a526be00c9680933700646e2499580324c124c3c0191bf9234e00c88d293030064ab849618032361a4aec0192bad1bd600c86f49277006458b493180325662484c01917c9241600c8d328ecb00643b2415d8032057246fc01923a522b600c927490ff006492f46678032199a016c0190059208625494ee8e631a740308671006a1cc49b58821012a0e14a0a9472904319c497d47318d3a19c49b94701853e42c237fd1f10caa139a35cc06128fe07c2355c6250ed21ef226ec07726a911f61cb9226857f08bc73984931ce108be25684a1202d040e025847080d3040c8f08068842700d402f809480d3006438086ab020607e410986bf00d200bc3d285ff0f4617d42f685fb045e4e4c34d82bf09ba1cc435c8667115a19a437f92af116a49249b2836b08fa33145f1805b06ea3692398c0190bf617fc01785f50bda4e4c15f81f90f4a1e8c3d085b917561e54346925f0cce352c1158a0489bb040c11785fb0bfe00bc2fa85ed27260afc03482130e021aac35f83cb07b213743aa85b916a25ab43ca44dd820608bc01780690e021aac0fc87a507960f646a886b9115a0d0c5a942bf805e166c2d085a31aa20cdc662422f803201a410981030e021aac0fc802f0f4a1e8c1e585f50f420f642fd8671057e1a349cd866706821a5435c86c50b7222dc90284dd16aa2d44103822f007e2cec3ab8cb889bb006403481030d561e8c3d281f90e020afc3468667273617ec2fa86b90b72137443f8dad063e329a26ec4dd1b810afe03482130ce2040c38086ab0e620afc37f869b255e015445a88bb24921fac9b28d050642334c6758c0900fe24c2398c02f07b20f2c03483430d56) (q (ReplayFast.packedGroup 6 0x652070c90f01c21f1c4cb80e10f8e0bdc62140e197b6198432981f903f6007c01280e10c6e188c07d96150c72076c89a94970dda0f0c1708301071a0d9c062829d05c90d9e00b801f0152392a14ec4c71c95076e3de863901c218dc31185f50be2185ca5581c90cb6005c33281fd004a076c071896d07f60a5414e944925121e643c783670ef10a760708617002e00945ed94ab0c6e17c42fa86230f7a076c07183fb086225b413e86390aba123c33086530dd615dcb0a801f0cb6472c07d86d109a6096414e8c6f203e405c2958f1083b702fc31c9615003e009407d81c903f207ec0fe884b0a16473c0ed800907c20ffc21082db05c64e423dec0e10c6e188cb0a801f0c2e009407d8bdb0ca607e400b81fb005219943a9816f225210c41e183fb05c2038c1808639071a188cb0a801f004a03ec0fc850b170e26744b846378c2e52ac0e48bdb002e00a433294a90c6e05bc894857508620f2c1fd87b99012180a070cbdb124603845ed86390f7252a4b0a801f0c2600a400b81690be21644a8d8195136e194c95b878b0f7a11cc28492088f7b58543308653018a1bac90447b980522f6c00b81690ca619943a989ad133a11dc2ac847481c3038431c45ef81f60422070c01f004a03ecb6880e087fb198432d87bc81c3188ca5486530cca1d4c3d086610cb607e400b81fb003e07f40fb80250dd6038423b855d2a2617bc68986d10f1e1da48e584d304b20aac1fe83e1083e1ee41c6967712322e1c49247bd8f8230443de4c4392fe582c4dc4c3fa29a26e261dc61529b530d62d0903297b72f6c487879112fd25b6330865310960fec37596908e1707e40fb800920063fc47ed8fc50f0e1e047ff8e2720010b9600b802501c6198432d81f905ca59043858ffb280a2496492896c97b72f6c4c94997a29a265a1c6c96305de0e325edc3b7121e196c32986650f9a4c649818c3504ba1e643cb875317b6546c31180090ef130d61db87cd2606243c00f8029038a071c61a94ab0012067261ac0170052184c30b8170984f184ca894bf583f2007c01481fd082a2fd4613400d801a2472615c1f9002e007c0fb93352c09309e0fc81fd190124ae1f2892a86bf1d5c1af4c238742306e36887949823107c3864bf98c2618c25c3c2eb2809260e17b939092f7156431849699f223e3a4afc175078116a630685a892b706342cc491f8c1a245626d94448fef206c47594e6801b04643fb891b001a00a400f819302ee3de23fbc923001a00a400b811902d224e409e8f5287a30fb4b03422f8c4a58fa006c029003e064c00641e783ce0e141c1891e83cf246c1c3897a801b00a400b811902d200340fc81fb03fa079c11783e107a232d448d43d18052005c0b48f47070a0e0c48f841706a62454477422f99320d4c64641e783ce0e1449141e7823206c448d400d802e007c01481c9023205a4006819303ce08bc4b4891a845f00a400f800d032607e40fb822f1ab634dc6678c9f06ba0c9c6df8dbb0ef6370a117c1f903ee08bc18f8cc306a634ba117cc9706a6322a0f3c029001a005c0e4811902d2247449a8979027a323a006c3d10019046600b802903fa07dc1a183410ea205aa062c5590c7100360fc801f005207f45fc400b8ce20464a39400983f2005c00f81fd03ee009400483a100161d04006898306f20ddc0628343135e0d1c1f880df036e3b5411780a88233089445b800127f103161d0898312b600340438009128a07e40fe837702ea046406280ef2a4e07a208cc1fd12be306c136840f05ce04640f387f69307256c006808700161d041d0800903ee105420e841b2d4225ec4c18c1b12be251417895271a35256e00f802501f60e840fe81f9001630445c3841b06f205d43b581fb03f2106c16b82fd074207f4a1a895b132e3076202927b13552e1e0fb8b8698230e840fc81fd001607dc9518b87ac8203bc78783211e11003600583a1001207dc0fc826104ce07f41a686d1001a0c04159841b18420de49a78b871346304480384a11cdd30460fb8c111ce63f2c0d996e89823194c15f84a10932235473a4b8783f207dc7678ed11daa391476c81b3170d00360fc801703fa07dc012834d082a0de41bb8781269e53141fa80df1d9e3b4476a8e451db20c840d9800c80170e840fc81f70016105420d8c1d074230440058415083607e4613837d0efa308a613cc27002e007c054819f069a00241d0800b08360f0c32d81fd03ee06dc0c68341091624546158ed51d923b64767831f001930ae00b802501be4fbc0714915ac8207e40fb8fdd1f863c2c48a8f4e984f002c20a841b07421b44611c3012c0930761808260853b07e40fb8fc71f863f3c7848fd100ce0a7248ac31f1835002e60883a1001207e400b81fb03fa00941a6837906ee002c06f8c1f183a0f8476a81f71d9e005c3be967f1dba0dfc764833d036e4ad21bfc31f246606c4911400b83f20e840fe837706f20024329801703f6007c3328025069a07243b8876b0efa5814b3f82e31846261c1f087530c36309c0ef80e3001624541bf400b83f207dc24784631856002c7ee8fc31e9e501c7ef4c2ba0163f3c80d94071eb50dfe04381f903fa0ddc0ba837906fe268c4aa853502461fdc8a7912f0782265a005c69d0aee123c231800b200a3f249068f54984f15dc0fc8017003e076c0db858d1da2) (ReplayFast.packedGroup 6 0x22441dd8d5e886b48e44524021804225cc177890e804323d4010899303f2194421987a12c290b9620f83e080430b8c16187ac80171c3482981f70e1a3f4c0fc83c303f6002c20b843505860a9c13e896d2d22590417285130a1a3c6c274901f207200843d8855511f5002e38681f91fd20f0c00f8029001610743d9905113160d541ae900f1f0a0edc0c9400b8f9e002c3d7c0271325002e006861708620eb418a81f71fa607e47f481fd201e0d0c3c3877b208641441aa800b091e12ac9cd901e8e1b1c343db96148e1b1c340fb8fd90786198432981fb0f5e09f415396910dd6144c274850d204a40fc25287b08f5f07dc7ec90030cc2194c37682c3209e0a243d6c17f12911c36330865b059e1c323d5c03b161a490a3bac021280a3c6c15b8f0a8eaf1844a06438d871a0b0a389c4051b4e3522385c0bf272114a640688a718d910de3ba925881f359040fd81fd01da58e462c8f0d1e420f8c07c83e08867105c17d838c853b0bbc14e442787da28621fec6230f8503e621a80f9083a1f3a1bbc55718c503e617184350cc2196c935837708421ecc4c9801f004a03e40fc890f12e6149c0768f0b180a0d544c54377886a107c3e7429da4b203b48c441218a86318a08cc40517c903864da8027853a009c09089390846038408c83c307ee0fa438983fd0f8e0dda1fec2df06ed0a762118436804f07e4090842301c20ebc4ad81f724de24e421180e10c420a741f48423004e0f0c1fb843306ef44f44dc4027880a0fa40fe81f7068204dc4dc89ad1316183c01388f703a90a763e3876907f9076e3e382de8243108c07089b103b624e40fc837707ee048414e880b229e35244d2898a853b26a430883e90cc2194c0fd81f703ae02fc14e412183b60ddc1fb8405136224e41f481fb003e00a448782f70242248c0ca96a502f2453c65f88632672109c1c3898a82430bdc30a86230cb6007c0fe81f70f8e2acc1d7898b0c620d0c1a0812123960ff42ac877d273630c44d144618726469a1bbc1db12ae0bcc31189390f8e2acc4c5840110825b3c4d441db88460384230838106ee04641fb85291246255c1c3898b03b61d54203817f0f560b8c41f443383f207ec17184332c2a0b62294c42301c211841c0837702320f0c0fc801f005207f449383870f5a26321bbc461127207dc21180e124de0e041f481f903fa26c44dc89ad080e183c2b287570e1614a41e1931b06ed14a6203879d084603841f481fd03ee0d0409b81d51016453c8a3885903da14a43d7470b937226c49e8898a88c324e4385840503ee108c070926f075e0fa44d889b9135a183c3ab8be502ea11840c0898a88c30ebc0fc81fd254611844b948f585ee243a3abc1f903fa07dc3aa875713160df41bc8175078607ac1a08815026e56e2385c42301c2196c0fc801f005219940fe870b0ef20e5c08c83c30f5b06541bb470b884603841d68029003e108c07081db033224e44d8870b131a38f4493470b880e0fa42158863228e31ac4c541db83f20e5c0ed837c8c770e1c6d74637a63e10ba21bc3ad01c105fe161865303f2005c00f81fd03ee00943d6819f076e5814ab286d10c7610dc18a926f08ea1c2c4d796a1068e06dc1bb88f50c6e1e04b6f800520ba42cc0bf909691eb005c01280df126a23fc9b389468e1707e40fb87870efa41b482e9093216a425c1aa867d008650b221bc2c30f5a0edcb02863b0da207dc477870b026e10dc3c08600886f10dc3c948ef8f0e400a385c2c30f5a0edcb02863b0da207dc38587812dbe001482e894321651c2e16187ad076e581431d956503f23d440db837d0c6e1c2c47f48e38f0e1e24b0246019f8a3ffc8008f510cf61cbc2bf8327149e1802437cbed0f823b7a3d6c7ad075a30aa3d6c2c30f5a24bc4ab892310de0e844c595c910c6453c5f0486f83ee3fc47e382890cc25814ad3900c8f8327c476782891da51ef60fc81fd083a57e23d6c3e507ce251231dc63b0e270bdc17988f48c77240417a8948886f0b0c0fb96df000a25f44c78f7122f641720f3c1e712f226141c4891c886710cc4a082f312c510ce17482ed12910b0e0fe81f708660f0c16183a906864ac421b46378c6e18ec4378f988c770d7447190688c6f42444718f9c8b2f1c0c07b9524858710cc20b84150832255c4dc897f13160b0c4b94437874a5812219c3b312ae10ec1f183f107ea110c4bf9605127207e40fd81fd0f9a1f243688781136a26e44d195f90c16154c4c583030b2e25cc16c86f70f590e360fd81fd07e65a44b4683e086cf0e740c9400d81c22f6c006839d17e900361b38017004a038400683f501be00a45ed8169003e07dc0c9838d086e4adc48d88ef12263b3c764831f1da90e3631d80e0801b03843e68bdb002e007c01494c5071a05a40c983b3256e00321c6c0e10f9a18e4a62836717b6196c00b81fb003e00a433281fd004a072430b91bb0c6e2c5ca558de10a1617d43bc8199018a0f848e596150152105c1c682bf1f0a4ebc490436781c21f345ed81fb003e00a40fe83f3298a0d9c0e48617295618dc0cc85f50c460f8400f865b23961984a5a87130cca1de442581f912da5344219848f071a3fa47c2902d11ba403a1c6c99f12ed0d9e07087cd07e607ec0fb863905ca0bfcb48850d054d0b96330865303f607dcad9829d8dd60aba0edc01f0052)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9240e344539ec2091480084c9097639fc8188117035e127429087e720a2481416a8249225a404c4e082e918e908761258e7e822700ec800825d1cfe087481884bb233e508481e825b202612cc089421d8076400412e8e7f007e02bc81e94491dc606bc2508061012a04e43f2904d27ce004c22d41ff8076400412e8e7f006a01e403e8f89018240c2092c12527e902be01d900100de411412e8e7f096601bc822803b2002097473f825b202606cc01a8061012a1f9c3f292050e2250cc82a81ff1ec24e6c25d903127ce319405880ae83ff01bc822803b2002096c809825d1cfe00d403081b3012a1fa490187e7240a0c7c63a820704fa18f48c982b319b9044e01d900104ba39fc01a8061036602543f292490b3649a49099030815f0acc2908ee320a204e49e6904c80df00ec800806f1dc602c444b898080df03ac01d8d2500de39fc25a81130e361ae2037c69d0ce200ec8008071015e40c424d806f014e096480988dd241a3e247b08129105501be025803b200202a412c90130d3a2374906806e815f012c01d900100e21a7433884bd0152096480984b1241a39b4037cf61036e3e2201dc03b206201bc73f80af20462324822820300de39fc01d9031015e408c46481fe815f02bc10e903c815f02bc78f806f1cfe00ec818871f20a251e42618288843b02bc78f806f1cfe00ec818942103ff2464822810f8e3a4142057c03b206201bc73f8077015e043c81e891920a2480438e9044815f01bc73f8043007640c403b80af207a1c9c9989044815f01bc73f80af1dc6019c15a80eb08a600ec818807705c60874260891927f6414416d92eb13fe20b4902880304fe413413e850d1402039422a8a0319464e62057c0670cfa01bc73f803b20620a1c3f78107015a207c3d5871109de4bac81e891920a101be0379023095a07fc822806f204619f401a8061007640c447d8ee3015e3c7ca10903d022e261456b87d120a213a4276827d267a4132057c10b015d07fe0379023007640c439184eb0e3a4134159894d20a101be030803b206201bc82281ff25d64d8c8288f1f28f213ce25c82038e4e40f20ffc035105a1c44902891f28be200c24780fd9dc60ccc826406f806a018401d9031097601bc07e8f1f056a299c3f387e5240a1c444018223209a18f4199941b1dc503f601d9031284251e481e898520a101be04382e303fe0874259903d00de0982057c2b50cfa02bc401827f209a09f407e84eb04064112275c061095e253c388891e84074cf482884ad125d03f6274850d15ae40f2057c8270fd612b4533406f807640c425f86ad0d064804008878d0ac21214a8d8474807703f401d84a11cfd00ee07e803b0926408a01dc0fd0076126481e403b815e311427486a700de0b8c0ff85812892413477187c1040a00ec0a3881f28fa3c7a07ec0af0d4e01bc17181ff01fa39fc101903d099613ac8118581289241341558ee30f8208144f7881f0e220bbc11144eb815e03f473f8203207a132c23c853d0b56097c80940fd815e1a9c037803509d640f407e8ee311f6044442e8677125e0acc82693cd20a113ae01a80af0d4e01bc290811720a207c435487e70fca4814388880304464134159925681fb00d40579449204619f407e881f10e2200c9218c67209a09f4add40fd8d4e01bc38882230f3e0acc07f8f1e815f01bc8228671107203f473f88fb015d03f682288390e3a3494101903d01fa517c40f88270e461c449248875209a4d8c934858120462ffc46084f309d62fac2b2885a9073127c82240fda08a127c057cee30ce21a9c0378d25107239fc01a891f0e2250ec4a78f1f056602c407e80791f122c540578094923f00d433887e5103e024c17a9242907319c49df86cb8e2250749b18f1e8407080c144c7272089080e2918f1f0d963b8c022941d103e21c4a25902309920ccc826825f0cee200c1449013007e080c7b0832127364152365c52120a21c9c82286a90e4a413482c86d50f0e20e482a881f288516ae2d594071ec116ae353806f0ebe20b443d936b0d9649a229ed03104be3e2433e821d1a4a404c1be88a306a620b42d58a17238248142d388c118ce311ca0d853d123d261608b892f83e2496c49749838e2a41424c0c721209925f69b28f8892f319bc12c824f0486404c7eb8fed1cda501ca388f891ec21d7c45b4971835e06a47b08ad31f11258e36795d0800b1e4c002879892b71564a704949895a51da0ccc0150022066243fd19b10fd251e1f389469277189449d494785e625162a1836092870fa44318865229e203489781a503a90c3e20d83d5061e2fa2489cda11dd5183e1cb8912852f00bc14b402b882e00aa0dcc4c10371074e30781d286b30ba41ac494180c24d8249dc18d2c5d1ef63b587bc926b184ca86492f80c24baa493c3a312b50e4620a8390924b0e5c5ee49218cfa5b6209dc327027514163e38ab2816b141405a491d879635a22bcc1f90af1246e3738d7a923313049c149058836241244ac3eb1129244e20d8980869354241a443d787f226ca185c3d70615240633f963291ff0e5c49d48fb8076523a47bc67f2281211e1d794d8907f0e8cb0147c381de30140d98bd28f6702fc3d8c40513051eb61f38d7285835894160470d82b237d22d9c4050b650b7e20c87c905bd19462b785908aab100c2f18531108e) (ReplayFast.packedGroup 6 0x2bbc9a38f1e83e304343f28711129e0acc3f39205012e00ec01a808b200209f482c84390601044608687eb1176001c247803911fa41543369472821b0184003848f010e00e40888fd70ce200d40f88095033e043425c903103523e24094821311fa415446588b510561c4403c9419129d084e094805508c6142c283912901d1043681e806f0219044604b8007091e093480089411dc600e404b83350a1e413412687232001025e003848f0072404c088873120023f5c0fb822504263b8c14c8c412af641543368e6d1f122b4c04b850b28ba31440724097891e021c08681b3012d089634e8007091e00e43f287eb0e2222ec28893b51f12415409488fd2af6212c65742138062123c66b411182220b8c35f808704d1044e7c48ad31e3d044608782e30d7e021c135410f820e400402f903100c61a6c0fc8007091e00e46918d270d2208ec809871d20a2043c771803102221c8c049904d0fd624c445d93b520aa23f4abd87370e6a140414b87bb05a61c3a087d0310d36021c003848f0d7e043c7c484d50a161bcc2bb945c821f00e45698f1f021640c434d8087000e123c35f80390366135404b850b0fd623f445d93b520a9041e02f90310d36001c2478107202608ec7eb810f1f1206a49b292510425043e62a8038820f06cc4b282391fad017e00384b9207a017c04840fd8e4e400202fc007097240f439390012b7e2602003c00707021afc01c939b0f29001e01c939b20aa19b480980071fae07dca2a8577049a094c11d90011cfe3fb425b94730e3a22d445c88bb20a21c448fb87eb26c6250478f8ee328f22b4c4b8899f0bb9001e809810f1fda091c73f803504824004083803918aa3e2402f81a9290e001c07e410fa026041c01c939b20aa19b4692869d0076400412c8e7f006a0184a398225116e22d445d92050e221fac04582070446025418d8325081209b40d493e8820f041c7f6803b2002096425b8e7e820f091c73f84a3020d024638d9050807300e4800811320260a2c04890450072400408990130536043c73f84b71ec219c419988bd1fd90cce01c900102260904809429b8d3a09047f64113822640c40489045021e39fc25b803920023d8414d8fd70e6248341bf8fed0d2e0d3482882cd238d0a6e0489045021e39fc0899031096e00e48008f6104723fb434e851f0fd622ec978904d0536573481e871b25364142089cf61021e39fc0489045096e00e480084790d36044c80981c70d6248343f28fd70e2249241b5859b133e08e47f6933f260d044e04890451ec2043c73f80392002044c145c24d1fad044e0d78964821f043c7eb81130072400404890451ec2090c12c8fed2686404a143d1e11fd9044e0489045093e12c4818903d0b0224644c1904c821f00e4056c24f200100e60878091208a00e426382028073044c8188091208a043c0568fd703ee00e478f8f6128aa481c30c82870b26094c80981b1047a3fb438e9051051631043cb80ff0aee127c159848d12ba31943e788310c521782145d22b28a90a1e0568fd728aa0244087858304a61e52089c49d021f00e478f8091022640c482282870516043a143c2032089044e73f8091208a080c0898f6100660244ac990448227024482280ad1fae1c7482886910cd6574c826410f89724b2a056c0391e3e02440568113209a39fc01d8fed208a043c81884a300c6521c38e8ee320a202c456c410f80763fb4822810f0d760b5492b40ada08a033c2c08202807302b401c8e7f097a131c2294039815a123c01c8fd7012241147b0803f00ba299ca4382870fce3b8c82692050d12144c045827d0132043a143c09102271c8c82240ad80723f5c0489045022639fc02e8723209a0ccc7719487015a1c74251801120a2487c8184113809602b40898ee2820f478481840ad8ce2041c05682870f561c8c274932f2099044e19980cf8e46413201ccf610d22033c01c80331dc639fc24e90310a4640f426388d4819f044c73f823d022639fc3488091208a3fb49b1882d0fe212748188523207a131c2c0920711aa41342748ee3020e02b4067449d8122411426e828b8d66043a089c091208a3d840d78113051613cc818428b8d221c8c2958523209a4144ae9903c822728747f6920723c240c43918523209a142481e40919ec2044c78f849d2002024481888c91cfe00cca1e8fed00763f5c90980811f12337c12a90128123127480081131e3e3d8425a903d289213147718039028e31149038e7f01223f5a0a3c1471fda512477180ad020e13a4284904d019e1fd4413823f040a3f5a0a3d4491dc61314353803b1fae571c903904d09d20a2c0a344b58226262224ec49d04ba39fa24ec1131e3e3d840438033035e096c12882452026071c7eb831f040240f408684b30a4640c425d89c884033fb478f805d28923b8c5c087e70fca48143888201040e081413e863d209a088c6bb852688a740c4291903c82273d84089807900e201f403d8f891cfe40c44a88fec8227484c0899030843b0944800411382263f5c12b8e7f047e3fb47b081af00660184060939709423e242cd80950fca1c44632948b260d044e7b081131fda09148008453207a5124a108ee320620874048c287007e04440d7806319da024482a87e7240a31d43c5901288a73d840898fed048a4004229821d010e045c25981af1392)) (q (ReplayFast.packedGroup 6 0x3d847c481b70ebe04a48d98fd680bf001c8118043047a3f5a01cc095007240c4003902300be39fc01b8019208a22ec3f58063012240f2031c019208a001c811805f1cfe00dc45b91c118f24ef201cc0072046017c73f8037003241140318647116e22ec8e087eb277a024c27493e1007102465ba8f1f28f2024204ac00720460064822866f255e1b148188019208a1a74143405f8032411404a90310d36017c7f68007204608f41238fd72026501c3238f61116e22d43af924912f90256143805f812a413400c9045000e408c02f8fd7049e400404c903d0aba13a42868ee3007a4ef48e088b728e1026600c8288812b017c7eb8019208a1c8c056408b800e408c00c8979208901be902808b23821b8c9de405f8032411401d9001000e25e481140398aba40f200cc0191cfe017c01c8fec803301bc02f8fed000e408c01b80950b86017c7f68007204600dc00c80c110ed006604c8fd700be3fb40308007204600dc00c903101863e24040920118c240f482a80f50c7a19d411180af209903d6003902308ba010427684ef1ec2413422c8ee28187006481880991fae017c7f68061000e408c01b8353282e190410f86a108ba0acc82893cd209a13b481e82512842400466f8f1e81831fb466b401980be3fb4983834f18ca0acc45180991fae006482693cd0dfa414200cc061000e408c01b81f30cea082422e80190fce335a057c2b300be3fb412893cd2806400200ccf8903ee001c81184471a4a115c0208f6101fa014c3ea80ab01ea006478f409980be3fb40308007204600dc692867d012a242c7b080af0fce1f948e092050e22492463388c104fe081ca19860d04fa0c5c18e80c1207a0264a10903118ca4c1c934826d06a2159426d889e81334154340827d000e408c63384e911824924388805f1fda19f40f984471a4a3c7c0618099209a121c14086e11dc6569490090310d4e319493488b1057a159442f826e81fb159c09385e481873fb4828852728510306003902318ce13a402f8fed00764004030803708922084771904d009a4cf43809051284e3c7a057c05f1fda001c8118095006e335a04ac007095a408a02fc0072046092c73f84ad012a3d840039023047e3f5c33e824b1cfe00dc1249013048a40040fc805f2062018c47d8ee301821f9c8e0920518ce200c13f80af09d2413413e903d267a2f42060c007204600dc53381a7022502be0039023047e3f5c33e82452002092c73f805f2062018c47d8ee3006e200c13f904d04fa567a02fc0072046092c73f80370492404c11f8fd7015e1f9c902943300bd02be04a8f61000e408c1258e7f006e09248098245200208fc7eb81f914ce069c78f8f8928422b4c81e89a71dc502560039023049639fc01b824920260914800823f1fae06b44b788270fd60a1478f80af2062508481e809509522662057c4970d61025681e8e7f022e0432037d0130f1a416202fd0550f0e4162003c05f1cfe001c822806f04963fb2037c007208a017c73f803984ba095c800803b1fad001e01c8fd700be39fc00384c7207a025481885231e3e01bc7f6824301f9025e95790308073001c02f8e7f0072025c82a858d11fa55ec19f884b014e05b204bc007091e0254818869b012e33a47c4409780be39fc04b823d1fd9025e02f8e7f000e00e409481b7012e41543368073091e02544159030812f16348d9409580be39fc46484bd000e411202fc05f208a025c7c480952062020490940958072017c82280951fae095480980971f1208fc7f68129036607dc25080af1e3e01e45698ee30062324c9cb87e50b361c44983834d033902be04a8fd700be411411f8fed0942095480981b3043a50ec085948d1065025e02f9045012a3f5c12a9013012e40c4061823f1fd9025e01c805f208a02547eb8255010e05d40e2901303661a0c02a84bb242650f4a20939b08ea00747f690550aee0e3c18a8c41109605a204ac05f208a025c81884bb287a3fb4a1c8f89035202540ff91fe812b00e402f9045012e40c4a1e8fed0076400425d939b20aa00d404a903d0402096c1909012812b00e402f9045012e40c4a1e8fed0076400403084bb2736415401a84b3012a1f9c902943304b6404a04bc05f208a12840318107006a02bc7f680971f1206a404a87e70fca481492493650d3e41440608f1f0a4640f40a3810d848a4002060c24505aa40049e688032099025e0578fed03f200e402f9045020e13a401a808700aa04a4124807f202600b4669809701561f9c82a87f12736131481e898903f2091456990011dc6391ca1f40af8072017c82284a1006a015406086a71f1202bc81e944908b63b8c8268677040a0a3409c881f054619140cf8711069a04146328f1f0566305a057c035015d041e01a803900be41143418055288211cc81884c5207a041c7f680af81823e242918f1f00f202ba083c03900be411402a9441206223f482a80970492404a04bc67b006a334c190946280bf00e4003848f012e3fb402f90310d36041c47e9055021a3f5c4b288cb036606a445a90131f12492403f8369262a483a083c10f207a025c7f6810701f9043e003848f0072142c2848ee3209a04347eb8139033e06a41098f88821b025c0878fec812f001c0888463021a1f94388894f0566025c01c805503e23f5c19a824d18824004425936302e2) (q (ReplayFast.packedGroup 6 0xb1a1c6c4cd0d6e364a1bbd46110aa4b7a1a8ca4506a20ddc53f8b99023e10145ae837f9c3a1bba1bbc351148a2a045cd84050aae0bdc3e1435197860d441bb8a4506fe0bf43b0437fac6a0daa1bbca4506e745345e2436f95862f14305855708890dae561957516050d46522834f0f4e0d421b4c4190f9254821a7c34f17890d465988bc52c620d64581434fa7762cc219ac7030a725302199c4150732350a192c6fd01ee465c8f58bea863b359c8e8431b8f9a52d218bc3e7273d0b4e17684031fe90246176809085970c1c1c99434858b18442098757180e5a4a161c7cd29890af64528c36856305d411742a38d1a11ba14ec7512ad10a6e3b68763012906260c480d8834f594c0d3400dad72003443140d981a60364016405180a24a22145c3b722590a2670c88a4801b089c006428781324ca2142c7cf05910a0609b896a84df54cc29282c684db1f34ab5425b86ba4b3212ac62125d10936056802d08da164211fc0690c0508e624291f30c960044239422588e652ea111c08123e1087e238846f0022503a10ec04b00ee02a2109c307072a3292108c4172a85082637c92c6840718544bd42018c2a47620ffc7c7018907f605381c483f70d7415141f9823e291a0fbc0c9053907ce27d92a52449009e77a8912804b009401341f185f22c8a0f3c6c9041644fc47b8a8d04ea1d2c04a41ad8a1254220d3c3e72d6d0486179812082d300b40b4816f01a23d120bfc84b0ac505761fd81e2828f0bb489e41438f8e198a09cd4e70a8e4662093c127027229340a18a6e827304f40a08ab4824f2a7452e813f169d01261938a4f040d002600480488077002401d412580122b4a08bc0090ad9028e00480a2822700243b9411180122b22027c009009d043e0048928821b0024108410780120f5a07ec00911a503e6004860e81eb00244b040f380122572070c0090de9033e00488fe8187002448240c180121d92057c009180502b6004815c8133002446f40978012242204ac0090ccd00b6004802c804301ac98440178afe00fc09240098012005c4b6802102fe264a049c3e50fb900a630b92c2804300244b682c2802f0024330865b0ca607e43328017058609f40108cff20060e34219927f1b9250144b940179326002400b8095001207f447194af02fd005e4c980930f5e002400b802903ee05a404b88e30f9e05fc3de827d03ce00847f887830c01025e004809591ea400a049c993001207e40fb83b704c607f40bf88f51f8a3fc44778fff18fa0c844bf40918a861bf407b85551765022e8e89151225501be3048bd480c309b4162405f87ca1c4a013cd811dad00966b68d8109e1007e8958177248d00368a3914f00be07aa005c545207d002648782e300c2264c004893906ee0382004c061132601bc3d0800b083e243c17186610ca6005c0fd801f03ee00940e48987232225fc1f183fb0dda255c00689b50012262c2008303070610a4432886b004e223c0458789076e248c2e685d70ba626c44d189ad187255a44d4408ba01a3f1c68194b0801b01bc3d0800b083e07ec012801f002e0032013cfd91a5652c4827400d930e0032005c06100de1e8448782e3001625cc07c899280170184180897300de1e844c981fd004e44d40e4800b052901be4dc914d121d01864878c3f121e198432d86530cca106403783f305f625cc6e4806080df243c17186610ca6007c01286ed12ae00244c5840b01f607dc9c880ef1811002e37e800a80c7107c1fe406181da316462d919080bf53d43d4404982ba476a020cbbb14322b1a01dc61b11be456201cc2690092098a019c37306de0f8200cc039207600cc00c84bb273500ce1288ff704aa402411f8fe304ae39d47ac803b006606b4909807d01023c547bf80f3050900ee01c8019207500e612b8e75047e3f8c03082511fee095480481b312924064909807d01023c543a18f7f038a0ad41a989c12bca271200cd01904ae08fc12a8e751fc64024256803719ae1f94388930f0efa001e00c9045000e408c25580410076001c00c84d3007100ee01d9001000e408c0208e7f006e0064822805f0d3a1a5c14d8fed20a2404cadf81b3047241347eb92fd1e3e01746aa806f0fcd017e0039023003241143379373003241140208e7f0076400402f8f1f00fa018c0458ee3192606cc80982411fda51ec4a7408b807640040208e7f00324114165929710fa3fb2031c00720460064ace904480bf006482280072046010473f80370f364154337805f0ad215dc97d80411cfe00648228007204601746658f6126d23554771819f036606a4026901305623e2202fc019208a001c811866f235500ee00c90450e3a41440678019000e010401c84d300763fb48118e7f006e411436a894d05aa3c7c53387e7238231849de905509d24db201dc00720460064822866f28e6010473f800720460064822803b1fae07dc03088b511761c443f593631aaa250478f89711dc5010600c9045000e408c02f8fed28e200e4031903d098240c400c904500be3fb434e808b2002001c81188b500821b2c01e8ee280c7022c04c900080bf022c80080390032411402f869b20621304101405f81164004003902300324114337805f0e3a1c9c828903d1232025c020c00720460064822866f116e470422f8577116a492401c84c120621e6c020936520aa) (ReplayFast.packedGroup 6 0x18941fd8629109601442a2855b025e04940ee84311eb2035ca3085e9203216e43ff8081015239d2092c84b0c4a24fc42a9019024a020490f917723b5049673a800704fa16e481385e90a7a4c4c0ae831510f60494902874312421a42097c769000e212c312865b0b7a16fc7bf815d0ae614f48f09461089224947f1901900ee0d7473a81a9095a2992028c84b01261da431287a107f6072424e869f0986077421880d70bd216e4040844924f204bc33a80511b3612f4a20878f0e860a542a287b7206e40d438a90388ceb1da400385450da217be80c8f59137640d2261c6250ed2127442581290986489402a867508ee476c366848100e61352261c6250ed2127409487a107f607245ec80810326112420e86750d3a05bc26180130bdd19d61cb86748d3f212c90d449d8b7a127429e469d89ae011c456816f065a0f8419887948d230a647e6468184ce51742694675883a1ddc1fd81c928164ce4a1782730ca706440c7802c8a4f241c50140938126149c42582bd1852194c51a85d713a11996a538487a3c2249a15eca410ba228d2049c5271492024c293884b2c9a0af45148407090e28f450883e50d3a10ac1c18a1f031a240c2b4c907140d121e3aa87712a0e23b44368a110ada287a15ec0930a4e212cb2684870cca4c742b485e90bce28f461e82bc8ccb59343aa950711d6223c61b8a3c890f024c293884b2c9a072433280cf090d1996293884b0d021d5498e85690cb605d434840938a4e292433a8acd1852186c293884b2c9a0fec943843102d2120433285bf02ea064434889d11422024c50f469d9eea30da348ca25142a14e45ea4665959a1d543b8964d0d02101ca8388ed10da1992340ca25142a10345e48c368ceb149c333466b93a6174c521466793a2174c520449d8b7e196c240849d02b919964e886638dde2842330c44902b9194e3298ca28ad30fec0ab814b0ad1196e2f494108ca753b493b46498dd21b9c04a45558aaa00b2323c6071481191613882f9054d190e3c783390f2d0cbe017832e8c833abc0d48fbc8c7b489402384d28c1f1b1c36680948c033e940d48e968bcb15c42de45e18dfe180a2eec56b01fa0a6c23596c88aab22b49ca448384e20be42aa4231890608c435e45c3874209822d5c5710e7d15561fd8d8a842b09c417c91870aea08542aa4583831a23e22bac3ab05f2082c04d95608adb0f9432444ed831613b22b4c1e508930344224456780ee06fa290c6070a411556068802c8a4f45345d084050a4e186c0ae80bf05ee2dc2293d14d0a4e2e8229ec3fb0bd215cc0ae843101ae05ba295c0772c35149e4258b8f06090a26144862a8a4318245da451f83165392288c56b0c322bd227cc0950e1e246a279c02d263a1e0c26e44f1838a13be03b85be89db061c0164335881e03dc19a44eb830e05240e044b5a81612d226ec02d01465552243c9fd081e03dc24344b582ae052ca9780d1005a062c5a344a981a202f42f5815c893b0344083448793fa28ac19a8a2488db0fec488445d81de03fc78a445b803a00440b744598df22232163c54b058d115e2ac8463099d0dce065837288a7182c182444981ae00b21b9c6e309f10dbe37e92aa869f1ce4098857484230e5ca0941f78dfa2faa00fca4503ee007c17a8b02803f007c1088a4503ee14641778b30842307dc52282f7173507de0fb8b03148a084456180c7069e57c45e2436b87e2550a1a7c36b173607dc5818a4504222b0c063834f02e61bdc2a380ef01150dae5228211158607dcb338b0284230d3c0fb8b03003e29141b5953f07ea2f14aa4821116610dae5cd81f71606007c1a7954d16be0fac1b9836e869f2f0c0fb8a4506d60d3c522801f178611245e28c4916922ef2224cbc3148a07dc1b58373803e33541a7c1f7148a2c0c3d68b9a83ef007c0fb837307e60844522801f03ee0dcc1a783f32a950dce5cd8a4506e607dc5ad8ac3154229121b7d13d17890d461f681d683ef2f0c52281f706a20fcc4258449082e0beca66836e88932f0c52281f710962b0c3058557166210963f1925886a307dc5e18a450aae2e6c631884b158507de5e18a45003e2edc22481f716620dfc5af835115860324afd842686a32f0c522801f176e11240fb8351166107de3048557084a07dc5e28cd5158511265e18609060a2e6a223c64f2719111630a862d0ab208fa21cc073033910ce5f39278874f0fecb32437f85f60e9a1a8c2fb148a212c2ab9464863731b44099216858321ccabb41ff82aa035c321401f948a0d4400f82f705ea0bbc5cd8b0306362cc200fca4506e629141a88a81003e03bc2a381ff0a0a2ea45bf808f2901022e3fc87fd26a5007e522843317360bdc2198b9b080a2a045228351003e0dfc5e2808b05822c0a045ca8101162efc5bf437f880a2edc91e8ac306fe2c0c065939086ff1e840e4840501162dfc8c0837f16bd007e598801f120e2f1200fc0ed0872101400f44398a0a2dfa219cbb7148a0dcc1a88a4502e61f2c37b953f158610cc21c80ef17ae0f8c1f68d9d074a2d7a21cc2e306a21f2c5408a45166203b41738b0307e657cc07f8b7f032e47b2219c0c901de2f5c1dc939088531bdcaa8440982ee3072201c7a324590ff61f88440804b00946b643d7832e59721cacbcd0dee2faa1c7c1a91f150cce17f83328237398408d42c7a312)))) (q (q (ReplayFast.packedGroup 6 0x1924307829b08fe1e5c3c78381075e1d4421788f10cd509d62478e391a5a09c4159859b209e079c13a92fd059e0b349368fef02fe12048199269110220d46324275a0a6246c3078715208d079e1fb9184831717e40b3c2bb0f4200cc049841f24da189411680511c7238ac3b480f502ce0c1c1cb92d082cf1d3c003862903160ebc93187950ab6059c2b086830cfe17a46a2418b8e9e085c003827107ee059c37482af227e036c168817f0ace4864954878d08ca2daa0b3c2172d3209f4314855f0a8618ac81d8fcd114e22bc406886d02ce1a2433f9019206a15ec663416784e20fdc157913f017e0b8c1669693085e3f8c1aa89da82b718a42a1961680670a5404986290066056c3e78d291a5a1f3c1d78167084220fc493818d049607120b3c20b075e38e41fb81670eda1654324827525ba0abc06a80db09da538c4ca4167875e1e4c3cb874f0d9219244cd81e7066257d20adc033052a024c11686290f9e03fc790946d0ba6175c4b3829d0a4e19aa019c29501261da4019814b075e03fc0ad818b09e1056e1d7817f02b602840e3403381261da431287a1052a0fdc233856b0ea208bc2b3934d02ce054c0194467845a199a15ec65b052616fc2de849d090211fc0bf864901b6119c98542958bf218a4049869f0d5208b414a8be305791aa610987ce852b024c34f86290abe0ebc10586d1014e0a5426a469f8bf21a7c028822d2d3218a43e7822f02ea150c3158b3311491a7e028822d2d3218a407f855f0a863c54315946d114a174c8a79197140517e6314855f0a8640fa2cac3af05ca0a6c3a786cf0f310d26237868d0691159e2b585b901024ba2116c051045a121cb358304801318a404984871c721d442b58625045e1da471585b90a8a157c07a80810012343c10b8469019e49bc8ed8594890f024c3a8856b07ee18a42889569269a059c243806902a60b943e78625045e16e40408033915a00b48ed81cd00662692243c0930ea218a4ab485452c2d10ce3058c6c845b0144b2183048127024c514805101265a6421984872266229c457880d10da44c41ed856d026e27441168a1e890f01440498487086701440499699226622bc4368432890f0f942028487114a22bc8a7886d225e465c0f6856d179610b40ba89d701d6276c1c082e32bc9121eb4c913288672294453914f101a10cc8974093812601442b385f9090e2abc3058c6d114a229c8a7880d084e5acc1ed81372b2a29ac0b29217172624ec5b244878bf2159c02885450d3e182c63688a5114e453c444880d2b9e05940779217172e59ec5b3862502ea121a34fc545155a181c077816518da2e7cb3d8ab1114a102c0ba86251112121c55245f98ace2d2a2f7c625090f1ddc8bb84870b7d159e3c880510a03114c55144878dee11e42994093812628a42a1805101265a6431588a5229e44bc0ba88af10da229c4068bb3080a10cc1f2856d0dde0d845e582e30702121c898813703822742243c0eb13b603dc3b88f2f13ad10ce0ba89d907d244c45e581370702068c0e089c2845b0e8cade40938a8a024c3148008824f182c55740098ad601a42b0903f1a1e1f3c3128769045e16e4a1c8081206a487c8f88e2b22ee40e43e2864b0caa03fc1e787150e3a40dc7fb86eb053e18649ca850100124e92049c5450125042624a90328127049c31480510ac240fc3e787690c4a1e9c049810902021c1c2ad84870bd217e42b885730316192428d927901b605fa084c6290ac203fc1168187031605fc06d8108824f18a40288561207e1f3c3b480070c4a049c20f81010126156c2b880f50866121e2df921f15de159a219c48708664bf416a811503761b3cb24448784e20be43a18dd5090e0b5a2adc5bd0b72062c90f40938c5215840b68092824f18a42b0903f0f9e1da43d39643024e156c1164487836e518412585ee845b18a42b0822d090e16fa2adc175031a156a2eec76d0bb91a762a784248d230fa4563467580964cba330d10f0e2a44522add67b17aa18ac07688af16222a5c4368cf08aab277c51795cf1419130e1f489e2896b12d426184951955130e81484af1ce512d680b901b094639c2084c0a1021112760e588a085cb1da43e7422d9efe166c00385bf238e3f8c03581dd8d4a0d743ad88d7106a4daa0bfc55501aa00b2093c16d0c52338c2b180939eb2024c093415d925a27844e6813d141d024e2e885d714f501461fd809302ba014430d8c2902b2079406884ed045d04963d0827105c901460ae809300a20634493822d024901460ae84b502ba024c3b486250f420fec0e48051263a04940c3844910960e9c45684ed095203fc20f81010e0a05fc16886eb231d014602882bc82bb024c0ae80510ccd05fe325864f0c9a0c4c91b416980f2476a028c09307f6014430d8c29045e05740ac84ed01a207920aec22f0ed218942b585b90102186c5668c2907f604bc0a88168825f0fec218407d8abe002a028c0930ed20fec314805100fa062c097407d81261da402885bf024a01f403b801103ba478432d862904fa05fc425800702ba1d0c2a2847105323dfc7f18e7520323f34352867d03f50776049876907f618a498e8125025f061c224812f03b90a568e38266825f061c224862502aa06dc27688ad109612a407f81010abe0b4408a41258ed2189432d85bd0ae61982028c0930ed2) (q (ReplayFast.packedGroup 6 0x106c088417b82f60d7a027c3f7009d13e6255879a88ef15144e5444f870e11da09dc54309f204ec2868b39045a113a286c13b09f22c6c28a8b208277024427c813b0c12241c5c944f989f21014286822d0c562294457914f10da07ac0ba8a5917c21bbc58c8925161d143604884f9963e4ae409d44f18c1204ee207813a89cb18243038a7688ef0fa4ae4443b85de0bd456544038a7228921e7c7892bc10ae671c874f012909ee272827a812750ac04992bc84eb1e0c2df40d58f0616f200cc275095100260049281003101be07b8a0880b3012c23b401980124a3c07f800905fe0fcca63806f0032002417f83f301aa01648e38247047a092c21d83cf054e0aa4289850d0999035600c806f001201648e382ff07e60ecc06a843b09aa134c1e7850b11e5016600c800905fe01641f9884b2d320ae420c840308750ae6387877509f101be201801900120bfc02c83f30876212c20c96990c52150c2b0870f09f240e478a82b91fed006600482ff07e6531c07f840300120bfc314801900de219c11e824b2a6a192c32a855f0a8613c227cc7db141113c637580ac80df100c00482ff00b218a42af854300dd0ad69038c2d055101be78a8ff720123f8c15a89fb06a601ba00cc40300120bfc1f986290abe150c00c91c7087610643878658803313c424780590a8618a42af840300120bfc13082691cea3c547fb90091fc6006481382b50d4e32b403744f180b2150c314855f09e2471c27c8e750942409a27cca2d064a27fa278c0590a8618a42af840300120bfc1308269240e39d478a80192032259c24b902680df280403789fa83f71a940fd44ef8c3211ac2c842b7a8be1a5c15b9340862309c4b158271113608a407a831102fd12a63d08c18891b19fcaec44878bce4bd2233c5e90bce16ea232d2870891117638e9038885f15ac21a842f015110d602580470b2110be039807729bd0f5696b8be707a9083e0c585bc80b30164004820f0886100e1d9800887ab58440c943498f46192448e4331838e23f42694233899a066c26a420f85fe00220cdc04b2d4d062ea1c85b880f701ec038826880b300249408058830f066c72881b11cdd016607f80590da2002417f83b304660fcc31494c7030e027c052818b13ce08f48ee84030f2a195c3258655250605fc55381292b2a1d4a0c5c00905be1c3c02c86290466061c17f86d10766098c107854506620d242af891b053616fc3ca86bd02ea03f4b21818a869340e47fb871d20690cc625e84c106610cb632593d2830f0fcc17f94c70da20ecc13491c70da20bfc26984d50abe142c72540db8bfa09d205bd009036639d2056c32d2145016600483b3091a03fc05b805901b6028404d817f030e02b43c086c9181902b606d80b70142016404d817f030e008c00482ff07660fcc31494c70382100c056826328aa15842a28331a06a40647f18ff719ca3c52196c10922161c7488841098e321c8c88640db816e016400482ff07e60cb43c387810d92095c19880db02110cc615582a70c920f542d5432d816e016400482ff07660b7c314832d01b602a403b807500e616fc131876d0ec6083c27c432d85fe15846ea40b781fe02da0f3c1cb238902de00482ff0c5215843a1405980120bfc11983f300b21b3c05b825703ce59bca5182aa83cf016405b86c90f0200246718629046659ac17f832d013647c40f385be865b158c19842ad8dae1baa05bc6290012158c17f8233016e18a40048563085d02dea41811480b3002467186290ac608ccb3582ff07e60d2419680eb290658ec02c8435016e461c15382ad2c9608f437589270cba0c4c96e83ff173d10d617f8114865b00241d982ff0c52338c2b183f3085e10ec7fb9035298e3c541e78435065a0aa221ad207047a40646728fe2885f0bfc3a14403a38e4a542df43498ac60bfc19894831e860452198c7431baa2f9c9fd432daa6a24049e9432b8c1229e2172c78109a50b3e2f4865b299616e215ed2352ba90aee2b5853c8467212c119429588061922119c009005609ca0c8c2330322166213ac5fb2c520f82139c6290a8a157c22e40bd805a112405e422d8c122caa10bc27309510426054807309dd03568e387810d5e1d9c2df409387da2aba03ec303027a0caa028c4b709563a6a019c5d11761002e08490468013002406a955f0066014400596990fb628aa005c00900fa035404987d30015035601980d5145104ee07b8b9e81ab0024710407d801218a403e4009806628a409d80d50c5200243e7413b806628a415d80d5083e1e843d38271012609f42cd8e391c561da407a82170e9e08b43669263000e482c31485570abe3f34687903b206a0cb439786991eb21d6409d87df11ad08b604980d51c5638e407a874f042e0fdc31485450ac23f3444d8769062a09f41a48007207640643978921104a233c31f4167886a44ca06ac0d5006628a206ac0d5090e151431480510126059c06a87cf2c8618943d082e51c7203fc15e81e782ea062e077967a82cf155c31480ff1bb1035601980d51451056e266804b09a90356019855700a259ac31588a5229e496458f40338066059c0498e3904e208b40c5827502b60a7406a86e70dd20a6c3078797075e199a06ac29d07ee0ab40f380d50cce052c1d784dc84eb08b401981672abe062c0498e3905c6056c13a86e70dd2) (ReplayFast.packedGroup 6 0x168c87b427984f203e21f7c3ef0c1607523f6c80d2d321fb44f144778a9a11da3f6d6a913e91fae17a8a928fcf09dc9ca47e58c9e192c3bc45118a7a0e6428887e506d20ea42bd8415060e1fac45285c50fda30943f487e70c551fb64e693bb14f91fae8a78ded24b2274a3f4c60b14a11f9e2ab89d08fcb17341cc47df97824f445bd461f8aae287a288c3990a7a173428846058da209aa288c09114d90e661cc801e806700cc5e043998c3e14f41cc85112cd6059a288c53d0c3e0e64288455fac8610dc5204425886e278a1ccc00922f24fc430286f10c52150c2af84250731187e30f853d05be03dc08b840f03da206c47587df2a6e1dca3f1ca5708ca2a4a3efc9071509187e30f853d01222e6a3eecd57225d187e29e80910c3d1f56b4387948f3729b42e98b948a231444b218166853b18943b4822f053a15ac3cd85670b72476c8ff88c68c3f14f4004835915e114f658781538c3e054c29e865f167114f654c91790c0a14f20a9c36902a50dbe2ab836e8fa3150c5ea443982be0ebc288912d17c5054e30f83af02a60fdc00487d102be1d4442383450612070421c91708fa3054c00494ce82a7187c1d786290fa2057c937875122e20704b3e809b04ae2f8c3cc87950a22054c0ce876b0f9d1f465978acf0c0e2c7c503840507ce11323e5c54d06dd1cf630387da8c3f2c3c39e8a5906d2187c59c865f15311cf652c861f163e119454c461f98a2174c597436f83022f52174c2e906dd0c4e39e83128617187c185429f9b1e0a7c8f247c5875a1e523e1d64322651f061de8a8482a715bc0a9934c8ee7175c2e685d317621dcc5e247bd8c160fa422647bb959e55d454c47b785220c0431494f08f5f2b1c585957714911e6e3a891388ee70a745e0476f838e55ec3cc424d8c3209323b6c1852bf91ae6390900a80a31db402886b88edb129425884b31d391d9e73c81af1eb91d967a381a91ca11d86755849f1d451d7e02a84728eb702040ca4759a67648a43a947578eae06c40d98e548eaf3d940d78e948333066495a474bac7a47421e8c61107a11cfe35891f08e730f145f84737861a0534a74473187de54e2396c56b168508d63b782348e5314fc5d541ef81ee1bf40f7951d25551c4e20391688e030c0c1c1928a8deb0eac89646f3883a58da376c0f30f251ba6af389aa84db188413646e18df203bca9246db8302292a36bc41b044e0e84060961e8dab184c2c944bd897a3522366c3c704ee3782365c6112d251b1617982f7137d1af638f90428d7343642568eaa8d631acc8f082da8d5f352452246a98b662a0c2828a790d5229a43e3955f1502065c39446a9864a2962353c7c72abd1a7e3b481428b672a142ccd14d13a105861fb81608af72a149e88a688a73065c48640498cf60122296d69f2b4a06520a0c52d153e050455e452d827a04fc5ab452787e2531225ec81b11d65612215c7510f310ef608b832f8b9a007a108c3e704210a4621d8bee851f0f9c30482118a720bcc1b041918f9257ca0c7c2770b55058e176842c82c3082c322412381961b8c17a872d051e5264091413b93da30cc4ee4117822e0a4453c404f819e0f7c0274117852204ec2cc800902c218947158769097a1bdc2a1811716ee0e1c20095c910d6223c31585e3171e058c2b5950082c712f42158863111214b208bc13b02c200242cc85b30522045a0b0c0090b3216cc14881630322058410883e7031e174c5da42118012174c57d418f842221a4b45416183222b3434f8161031d08462e9844d14710646203840116f1058e29386290f9e0024378813b0b6604442cc904f06b60e24af441178222045c2028b8f097a2d641c495ac822f1da471586250ad6186c11780f30b2616e42b3858f02c6487ca2084690f2a0d8c08b4161959a05842158863229e0c5c1de418f880a18ec5bc4161871215ea088c771083607241fc839702220c1c71c8211032209e404a818f01f24ccc0b0802d068609dc197469f87ce0f9456a466b880a18ea31fd6d507b516ce2cc829108ca2afa2ccc52705222e422bdc3871679149e148857b027600acb3587da877b4744570422d8dc60bcc1f38841077a08b2148c2910a9a0024314855f0de2149c81b42918522182409d85990a9e18ac45288891c561bdc0778bea8b33150c00486290abe18fa148c5430012182409d862b114a22bc8a7886d0cd6292414885990b662e822ccd1d115ca16645794291827600245248609052218aa335c6090c565414452463f8de20e663a2903686e7089c13342918a9e22948a791d1114e221430483990522136c1b94399882e2294444914f01de58040f486f702ea0bf41cc8227247e30822d5c41b24c9166689781750b2b1dc4481404f872e013a232c3e90b2a11945e5880b03562cca2cad13107d211940d88bca89e326ac54342918fb62b92116cc33019a0a4209dc22d09e204ec2bdc2df177508b6483822d0fb513c629c84f102760b7c304853d8fb62ce2289c51309cd149e3718a568a271b6c1f0450d8df21bf452d44bd87ce2bf2201c545080501be077806e817b22b405e44658c16250a21dc2f708750426392810886770fec232407d87da01f2197c33b065d11b61d5846c80c30ba4030440d88c6256a0bdc40d02f51186004801e86d30fc41b4421d897a08720f8c27103e10d7e20d84608223))) (q (ReplayFast.packedGroup 6 0x4ee09080eb001e10140f6914f10c613c41f2842d05e645544ea412188120484201855f0c1618ac453880d027655b40a3842715d1157e07289dd15122aac0659350828f003c0a3426f9016203413796a2881318a400781210abe182c2b189ed15a210242a18437226603bc1f68acb114e3c54b3d880d0ac205d4ae781d703aa2bac05f81370e6e1f9c05181be8ac755d4514455f955e04862af8453024227d22afc00f0abe27543c88a868abf0f9c20289ab05e6150c4318ff5229e37a4b4c44658fb627da21cc359163d109659d822e868b07341a243af8ed60e620ecc1d9107a1cc2137d14f228e09ba0e5c17103964a921ccc3a30e76106c3b6802c86bf4c2c8e743458c32180c271824c8637056430d92c10b221d34b3942e594520b2e3808a1e8583051417242139f76168c87a406587ca01920afc70f05220c043e790a682a70bcc31b4147aaea2b4207ad5cf1426305456e406587061c4a007c04f00ca4b940af80f5062a019400783990b36051c18a83990b8a054c20783450b8a10dc51341919742058e9e88b6c82bf03d418a800f07321714032859b15fe051e61282cb19f903d618a804f00ca055c00783af0732312466a81c701ea055c1fc8959049e4f6a032c315001e013c1cc80652c8659ac0af87510425019618a800f073217142e58163028e054c212804f075e0194520815f03820a2c0ba8c1d1445058e02794f302c6003c3db4163862a003c1cc81630b8a0fc418a804f060e211c007855f02a5058e18a800f0732051c0a9842500ca5a540884147862a003c0a9840f009e0e642cd82c1028e24943b5817503d6172c8a7886303220c6ca15816286370ebc18d8b3f15cd06464d283f10f9206441228a04828f0b0418a800f02a60e642cd835f0b96013c1d786290f9e10e4a1581470ea2344c57b4147828e119221cc31b15ce1d44af1435f860e0c54027800f07320fc4423858285830b0418a800f02a60e642cd804f0872172c2c1815f0ea2158ca15963906bd158e3838d3b15cd10e6a79804e86bf0a2c4f742c1862a003c1cc815305824f449dd89ea858310dc4fb406585824962007c04f001e01946248c2519fa2b34165c0bf003e0b2c1af89ab10c6453c6a4836e86bf2b8c4fa82f72a8d0b2e5788b6d14520bd4aa34279803e2294457914f10da3524adb8405135607b407789ea80cb013c0078439003e0194027815f0ea2150c315966b0427172c69d969680cb013c00783af02be22948a787dd009e003c3a8815f00ca0d7c1658c8917410196027800f0872007c452914f1a920444554400f809e084c032800f0c76007c13c85630c0e1ba45bd4563880a17141a2c3e7089a290213cc00f0ba503d62e287de80cb055c1fc81c9060e106c13c8344801f18ec0278213075e003c3798b8f128d003e31d84230c52013c109815701ea1f3c3338315009e052c1d7815727621bcc2a18629176618ac452914f225e05d403281c30142029c04d80590ac600b48718f69015615f44a9800e8e0f2b7c57487cb15d918ee027821302ae18ec66a80f51d8118ee31396830c751bce0a5815707f22cdc30e81e501a60364351c4ed0136070a333c60715fd119658085c516090c6e57585c515d9084e18d821313e90ae63578a1e81eb0ebc71c87691c561c1c38280f5057256843ca431b88ca0c6cb2187db158d119618d804f075e2b042e285d11586119455c463b8fb62e8218dc2132c860c6c30fc7db14910c6e30f804f075e0c6c2e285d102422e6c2328b888c3f0b7c52285f78b8a290218dc1211729084eb21804f075e0c6c1098a8f0b8a17445488a8b08ca059454a421388a615ec10985d3803e160e2e28afe8427013c16f8213081115ee3ed8b0a863755d418d801f0b8a2b0218dd5752c86013c18d87710b05144620387bc88cb38e43b48e2b24c603d218dc31b1551102618d8ade86df37a450f42898a8a0a2219ec0792b19063e0e6818e86570cf497c413b82762892088ca1f0c3e55cc571404f82220c54288862922860cac067804f0bee34a43e789a5059a1bca195c11108c20a741b78477065618ac452914f1a9229a21b7c3150a2204448a18461053a212c3f4840914c60dbc4e3440993a2114c528429d822217342304211acda42c2088c111053a0ef41958a5714da084453c429d82220ef41b481170af61f02088c465053a31440888a5714da29ec17983e70c0e2512088c111053a31449ea4111862a144414e846518a20444204863b0ba62dea204c6072d062bfc2048b7a88cb0a742328667003e4f542e58d3f14e5199e232829d05be2b3453d873d15091196232832e8aa7155c2a98a3488cb0a7418a851105be2b3408884648c7705dc3e8446588ca181c32385d7a29a2f02232c4650fb62e12232c17717aa155c333429d853a175c5368a510242295a14ec29d0bae11945578ac30ff22a4a232c5d708ca17345cd435f8ed60d7a14ec6a3053a1f8ca158465080a18ec4d58ac71552218c59d8924853b175c3cd829d17411a8e2eb83150a22104c32f8aaf152650ac31d89ab1552218c20d83070d4515ee18a851106d22a04aab857a8baf0da42eb8a850fd21f6a2ebc32f0ee61ff43a895690fb6175cb4b47fdac861f6a3fcd6a522a226aa3fac7d71e4d12a631285bd0b7212a40ba847909b226423f8c3070b5600bc1a147ef9f7a) (q (ReplayFast.packedGroup 6 0x49a03ac099084a02640f2838907ca01d44958bcb02322b0c4358175111e08bc3e141e580ea0604557415381de0dea04cc18100ea02640a9800d07ca35ccb4c81f282a710cc528412782ce27f204cc07503022abc0938a2914da150c315828901de229c205967b101a2db40ba82812d6501d603a8153001a02641f281e51ae627420f2c3e5071224ac08c82b1003d054e425809907ca35ccb2681f280eb0794004809902a61eb403a4153801a27444fa86470712054a0f9c543080a0f9422682d30626281a0f2c1e5001a4f520f2c84b01320f940f981e5001a1b1413c828f06c1079604c854307ca07945c783138c5622bc436856d114a453c5d9836f01d607c20f2cb8f080a113451e8313140d045e1e39394813307243d0831f03ca18943b481170ad636dc2b384e301320a1c28191ce83cb060400f81e50b9a29b20f2c181063e186c00681590e1a0fec21c8c2903ca28a420180d109ba18ac452914f075e56da18fc1810f360c7c272c84b00190c7e0c09683022e13945148b91114a007c8a78b95063e358a272c117003e17143158a270a9e2e3226ec437163d12a642581f288ef169c297446585ee0bcc4f94117822e00240064439a5725a0c3868126886729b422989d0883b003c50843ef801a003c530432f801a55d452b4181865e0602166c539003d06060c083f507de1f24220418187de58d421983ef0f920b7c166801f032e10747c586db030255d4529443387de58d4006429584e20bec1f98c7707920a52212c60b0c7d0fbe1f7832f85be0cba1f7d63107dd10760cb89cf1f150fbe00683ef001a29621f7c35914ad03de07b89d687cf13dc40c43bda6e22ba21cfc40516e10df690b8de916dd046e077811b242d03061d180c10f2d0dee07b8a06868b186c8f142cd88320e74400876b293e53141669144863f0efc5a8431b86365572189c54d05a50c463b4855b0d550246048853c849b0d1412642cf874213c214ec64f0dad0a3e23b86a884f31394354426f833e0a72099c133062507ce0cf83bc83db0b54188415f8a0e07ca09cc63d02dd04462f382ce80931be409c403f807e0122019c6fd15350036019801f001a0b7c0f64033822200cc0af826f086607b40068c49076a1f24452914f1a9249643dd8ae30ed61bb4400426f822227d20f6c15f022209bc30581ed18d909be0af860b022211920f6c8a5229e27d4aee8b0a82bf00340198c4902222a4a09dc26f149104460af9575006600340f682df003e04ec3e4815f0c16312466d9133147a22944538463229e20343f68d4907de02fc0888137140a200449b835e83db057caba860b0c3d057e0af800d006604ec624800f03da2b1c62487eb0f920ed462480ef06b22a6417e8f2d2cda258c10d84f483db45340afc033001a31244f1413b8276057caba8a3482bf00340af813b0c16154c31588a7101a00340198c490cbe1eba013c0271f9904ee006803318922ae40068033189204ec563815f85be172c00f413b9892048e8a689e28147028c8af802c81a7466c10d40338066034c57f40f58a9e46fa069c03301a6003466a86070af5034e019800d0246034c5a480f482430f1ca5940f58c0e003c54a852901e9034e303846480670484019800d01a633542eb412180662902069c033148255d45604033824200cc069800d19aa0ed43038557086e18ac452914f014e00ac0e2895f1671034e0068cd5076a292420985c5148a13ac0698745147a535c50384171a860b8c61740d3acaa46f406984dc8243003409181212aea04843038165158d0486006812102470b7c2e2801e82431cf452440338242003466a86070246059401941238ba2181c3ed8a368243003400785d10b8a048409182df169255d455d4123aaea2ada090c555148a202c16f914729fe28da089c0ef179d04061da81c481e72d045af93d116c500360798af1001a18240798a290a9e18ac452914f076e040490b8b6c82031824514854f0c5622a446287fb114e20ec34e8b1f044e048a006c0f3001a2e42079c0f3001e4aec0068afd022618242028c39114a22bc8a7886d225e07b42b68bcb085a05d4075810107020b8caf2829082271824007830513d1040622689ea81e70a3c00683e71ae628f2006c00d15e2057c3d0800d024218740e480f30c4a28a408081590ad636dc2a184ef09c203bc08984a882030034514813b063d03ce090800d0276007c0af8a29063e05642e58b891a76564421c85f101e6553c3bd8100827722940af800d04f204ec444914f0a8a03bc90b81e902ea17bc5b64279827622948a780ef03d205d413c88a90ff6057c090861d05ea4d4c05f841d07461dacb2b837a863f5a0c63641c3873e0dca0afc13b001a45345d0413b94520036006813b10c64bcc006413b880a003c95d9182801b00344fa40758cce0c12006c7ad001e04840068a1100ea007c4d5894710c6109432340758bee056430e89ab10c60bcc8a7805f225e287c0ba83a3028e1dac20e81c306fa0dec03a813a801b003400f8121001e18a43e78a1102be0564aca8ca30ac2150c6208fcd1ed20c7c1db90ca82bf191c4a3400d880a18a4524815f27a2287c1d1800c89eb1b448f344f1883e28c209dc0d9078a0792090c13b024228a4aba8af08813442c86c84f51de504ee557812182760484075860b0a862eca0a3c1850e6d) (ReplayFast.packedGroup 6 0x59b46ee927923360f1496f821b24ba588a091c0f30746003c0518123292e0f1409d416787ca460a0a3caf10dc62e42051c097226a0e9c068801d0145047e079800f023e013c8eb81e1078a04ec093c55d063617c4959411f874603cc30b800f0b36072408f812725be525c0aa8149078a513c016814709c6059620d82272c460de426f87812a52099c22285b4828f03cc0939497078a4b7c08f83a3001e106c5ad859b044e588c09d837909be3e5c1bb8781096a2ec209dc3a30836089c49980a72c460de462082c0824f0e8c007812700c355fc0304127817e03cc08f8b5b0c2e003c36695a524f2048c1bb841b044e2c8c17082e3233a466c3a981272bda2e82093c55d0de2290c51b87450a7e444a091c0f3023e569493c8617001e1b342cd83a30836089c05386d105c24f2c340411fa2c6025a079c0c1001e03cc1fa919481eb0024164406585ee0192079c00900821e44523400f81ea55340078b0f01ea2d6caa6800f01e60fd4aa1841516c6165c5a040f3823e03d45ad954d001e166c091813b024e03ca09dc11f01ea55340078b4b257a58e2093c3a32a9a025c89a884b074e034400e80bf01462d2c5ac8b5301da0bac163412381ea2d6caa6800f16c5047e07a954d001e284207ac00f0182039e00481f8818300245b040998012047a048c84b0ab9013e0ac92df0746013a030d16101b1013e0a381890381003e00783e5009e281c030886916710186004804f16b62cd2027c04f001e0f94b1c404f801e0f9402782ed16b6292437d953300ca23a450f88430746458404b89f502a60182027c0092c72291a007c04f07ea003c04c809101ce281a048c00f009e024404c884b07ea030474580ff0e061e9c387841102a6549450f8ae31e820ba42ac884516e6218439440c1809e1f3404cc0090122212c0078a47166a45745834091809e0fd4007809101320304073c7cd1d161b8458c40c18132003c0278c4907ea03b40608e8b01ce1c0ca9285a916ed039eb068b7a8183013c3e680908133003c027809107ea281c3e68e8b143e225498189f481230024027800f1772291c59a86fb05de154420980ed2a4a23845c183331589013e007804f10960a4418087a701fe1c3c37c8f2b01de1e9c38789fd0df254b2027c00f14522c7c5c880ed05de013c8eb955d0de20c0492a8af10dc63ca2027cb910b522e52020c0091739003e027804107ea212c66a800f16162ce420782e701223a2c0f78b84812300243e68bc6809f010462480ff19aa2ce45dd804f178101060048040809f01bc38786fd0aca183426d81f718fe216a020cb9d16b62e82007c009149254fc523400d8ee24632004c00d001e013c048837f013207a402081e500124f440c88511143d0266048800d001e09c4027837f07ee002431487cf1a5234b42d5404181ce0034027800f01220dfc0048a4908a62e82006c00d0cbe0102006c00d03d9010600680991545003600680410182182c07a812308c20cbc29483da824703d42e6860b012255d4288855714ae29b431582fb07e622948a38c6b298e29a207ac60b0012274409d83da8183048c020c00d01ce00245248a850b9a059a006c1e90cbe01040f483ed0c1607942e585c501220034138800917822ec452484630aae18ac45288a7115e453c406886d06a25acc05f81371a7656441af94b70e9a1d242fe86e70c1e030420b83b507e60f8409381328183002431487cf01820592020c1e907da182c04c80091776292407a804083d3039c091c099024505960048ba10ada2e12093c09118ee0bec1f982712c96106c15383c9052e0c3c07580990012292402081e9052a05d411a40e7824e0266073822f062e07cc0b2809904de2b6a117c165013209bc0f6c00916c50596073809907120f945e58863228e56bc04c80e707120f945e58863229e04640ba866b1256108c004801f02ca0df451041658b2a0242073c16503da026407380910df24b1c0bb9557143d07ce254809883db28a40b2d14d01cf039c015809081cf00245d0409981ce453404c40e780122a142728099229a039c304800d07f600242908c49068a2e4c05f82f7073d039e0b2830503ca00340488009051215140778c6d077e102cb3d88a501ce136c5c98b7905f62562073c88908ee216204cc9d10132024400681e50a3207b49e880e703ca02649e880910392003428c81ed03e6033c2e28a1a83e7171450741ed813207940068091177e0b920f2c461001906063c48b4282cf1184aba8b0a824f002456340e7943e3094508409980122922048c099229a024204cc09900122ce204cc09124b220643f080ed086e155c2f194bc8123281c483809100120264230835913ed026600480990b9a274a04cc009001a059c30396990e1a290a048c273001202445048515140102460048a49066a28f203ac3fb0892463a004c09100ea013c007800904e20fdc3d0841f24da18a41058575042a0be48c3949b013249bc93c8bcd0dbe02d416b87b501ce07b4185917c813301d40278091001e09c41fb841f0aea0be48c38bcd24f217e40f682d680eb01d409380990a022842093c12700ea02640c092bd1ae61072093c84b0132101403a8a1116b21824144409980ea06045a54091813201d4048409980ea060404c826f1695026603a818107de026421c8a6c813301d429e84370302))))) (q (q (q (ReplayFast.packedGroup 6 0x446b883524e5058e2d1902880130024354415980122cd20abc0090bb5055600485de828f00242ec412780122a0a091c009175904560048bc6821f00245d740f3801228ca058c009164901ee31094ac80e30c8c0d88a5e80c733842d18dea807301c46f24025ac3a0be4058802500c60f1417c81f1044e0e84368807b04d2029c079402585f202c42ae961d021e2fcc01c848d08e6018c1e28227083657e43c082ab04ae002401281150c7228ea087c0b12c3a0be403183c5021e0cb416791e8821f07c4b0e82f901621574155920728f200944aa8ba28073587405882f9041a0aac11393590cfe0e8401c40f3844e4a8c20d800d244102c600480b1074203cc35482f903e249e403c807b12061e04b6f81ab1f1502c60f882f9044e02c4150966f0b85035e1c78e8081630be4b0e81f1044e09c40588be72c2649f4aff810f041a4d6433f826480c709c4b23918e80c300240308b8900c62e6c5148b9d01de45345d080d702aa1ca206bc00914522e74031914d1742224440e85052b6d01860048063173628a45ce85591722018419280ef17422c7c06b842917d5035e514888b1122203440e95871ac629b41dc800514322aba031c00914522e740ab8b890ab22e44030832501de2e8458f80d700c6477cb008b6d1122207490b40d7801228a45ce80ef0ab22e4429a862f02b229b40918aaf01ae2bc4378814701963c641088ede81af00241928b1f083e1e845ce8a2904e20fec89a843101ae03440f3802d0902049c2058b6d0eee194c2df4127817e03bc6b1939110320b8c3f08394824700245ce8a2901de15645c885350c22032409381d702460ee426283e71ac505660048a29173a028c0ac8611155d05660048a29173a028c55780c9024e109ca188b4b026e1bd20abc00902ae2e74514914d0d4e2e820abc53514522c7c07682ef232e1bf440c87e1118a14cc24f872a8147185c8bc80a282ab1bdc37e9551163d05261db81c680c700245ce86f70df2018c5d0413b8c420802093c811110e1fec405888909b6360c07793530e3214c2091c00901922e740e99431172a04dc309957c823f1e8c3d28094823b01dc2454117803200141d5846d02ae007c184952f074e0344351844881e7006423683090429036e0048e6f1ef207140d486a881a7185c67c40bd800a007c05e8617258614d45ad80a30032284452482f3080e1884a8581a70e8a0e0c1008665143d02f60048a47014700640518af101a6001400f80bd0c420804332861d258614d45ad801901462d2c1f58ba102462e245b6879d08260bd437c94ff01de0c0c02488e511d21f643fd87e1050614cc251811c81a702f45ad80a300c22e8205ec0410147006495d8d72812f187406c802d022e078a032c50b28c10066002801f00320ed4275851900c901d61fd88ad08920a9a032c1ff0a3e00b407f82168033001400f884b074e025c0048005003e00643b480748033002403a8005003e01940518271074e0fec312841f1c56036c2ad85bd263a13b400c821681470e9c1fd8771031a0e6432d80d103c50196002801f00ca1da41d3884b0146025e30b92c3012e006c00e86210c6a13cc2ae40a3801201d6142809c80cb03fc002801f074e0fec10b84ed0b7e0a4c32d843100ca01dc1d38005003e085c2769662803309c41fd8005003e072420f8e2b0fae49e48fa870525fa0b5403a964b124e1bac30e8018813b0024523406582aa052405e405f85da281a002c005001f55340734005801e03ccaa2800501e6017c42592bd16b62d2c508886916c5017e002805f00ca03cc5ad8b5916c6554c56d406581e6001450887b32269017e00280f314162d145ad965f16990016079800f2a8a03cc032884b000a2d6c02f809d01e62d6c00280651096058c02f4065876e019204ec40501a6218c8a7914718d60dba032c0f3000a166c04e811f024e0ddc09d80a30de20b2c0328b7315c62ddc5bd86e308aa4072093c1592aba5694093413b81e602740028b5b00bf017c5d04127a5be0704b4f819c80bf292458582f100bd047e002859b02760a2c05386d1029207140ce807f01021a0204ec0f3012e026c04e40d382ce0b2a02fc05f170902760798097038a020403f807902ea475c04e8377001e09c40028b5b05f209a416b833d0d7e0ffc37b80d3023e4b1c29a8743146e14dc51f411f823e459c47388e9109e231444e8bfd143d047e15f8bb081a7475c051cb890b8e2e5204ec0f3012e02740e2800f00fe013a030cb912cbe28a2027c2f92bd5001602780f301460314b2a884b0746003c20d8b5b0b3655fc113916100c200b496f949704ee0f141f1962306f205d426f875501a60b8c08f81c30efa049c00284072276541a002c005183a2be2093c005286a2e2a08fc2510edd034e16c80d304c1028e079804f0746003ca6880a30746089c05389330da21dba027c0f3023e013c093813b82b20a2a08fc0f3001e166c08f965510960e8c30b81c92afe4584030802d25be525c27183c502c9048e57882f518b9047e079812306ee047c1d1800f08362d6c30b859b044e458404b86f10d9a04ec17181890322377407d82d1078a09ec1bc829d01861dec3c0869283230b8437b819107ca101c89d91668323051c62e8a2883130e8c1278251038e0714abd879506e250d209dc6170d9a089c20d8b2305b2) (ReplayFast.packedGroup 6 0x1f1c07387692a3652ac97381130cb6020490087590f1d0b26252802a84df0b7c020809c8223212c00440e78222039a0f8c74f0fa906d60da826e83174ba42b5818a83b7402435c900c822318943b487c70a0a076c32186d103e218c41648311022107c63b487c703b6190c36896d30ab9076e3e396d30ed21f1c0ed83cd07860eb40f8834104ae0742173c5d500550b9607a809c85b31d8c2f242d58b4616847ce42d39f36169484f42ab8c2a0aac426851a85974b240e942c78a26180a13cc12903261dc494f419982521f343688199036e0ecc0f095c50856548a0ccc19904f2134c079855911f909e63e68129028a02043cb83b506cd06663e68799076a0e741d4819903c309b40fb8196833305b40cc86130e59044e310827880671be401941098f9a067c1a683d6811f023c01540ad93a2042437c80092526156401580ad2a3223a43f0811303c10b062a0802a821354fc54240ad87ea1f34a628a688133042405682c101310b0e94892c2858302b438d8721215d020e35d80830c42472a130c6f90dfa28220ebd1f31f2e0714ad541d1838e061c00441a1834206ac0eb41bf825a04c40df82c680fb0744130807c836b06cc0da42bd82f225da158c60f04d5014602884d700550a5e2a4802a84c31c9c22e4245848a3fec81b87272081091612287210e463fda122cff90e4a40d20e8cff90d7a40d20dac1ab1cc5069e017920728aa13ec6db417b82f64052005c02b001640920bdc1b103663d8c26f8e80806f00dc33784af2b2d048e23d802a81e71354130802a818f02049e540b1896a00aa045c455005501f67fb871b1ff900ae15880b116a6022c079802b15720fb409e81d100fa2bdc0638a3480fb022c079802b1572048c64d87cd0bc609f41f9807d16e61414af98bb105f61be451a8b270a8e2c7203ec02b15720fb4079808b027a0744ae78123070a0c74205817723a21d540da8815102e20dc0188849109e2ec403e81a702f619ec9218893028d022e0458a72816302c40458a73146a2e9c1228bb10b920b7c5d4424581e600ac55c808b14e6519c1dd844b15ee450c5848b26816309140588526848b048c3e683690246546c5b98bb127a22ea2079c80b229e048c079824505be1414165801e848b022c14b40f38246202c8a782bd01e5083e3b88cb1041e1e5a079c80b229e007c07991d116e503ce09187cd073a1dc43cb80f31962083e122839081e71dc416f81230f9a083c405914f16aa0f040ba825501e5083e405914f0246083c160801f057b352422882bc8583048c0458a711a922dcc2828296857b2dcc2828bb0841f048c3e6820f16e6022c15e80091c0e202a15ed6d302450a5e53a95dd1391083e091802b062a022c1ce87710f2e52aca8d949d0c2a097414b410f873a1dc4107879681e718841ce87710b7a0a4c32d85fd057903c6b09962c811703cc09180b129aa022c17e96d112ea1c3c07f8f1b01e2259a079c12329a202c63e6812280570b0415880f301ea1f2408793bb005602c2160c2b12a7e07dc160861d0f9a52ac5d88b73003e0fd425e844112e90b0609194d10f9a0ac61588b88831f063cb0742b185862ec415882c102450ac65938a350f5a0ac2165cd4916e50ac657b82cb05622ae45ad81228563048c1658a3505a6007c6788863229e352415842d38d4e048a165ca3505a62ae4161884b05950b4e5508a3485a3101c3778863228e0e2449587a905a20462161c40705862ae4a7c83e9080e10b417b8a3485870b0c8a6884b062e27ba161ca3505862e8a15ec793057a1e5a168c1750eaa095400f42cf84a25b0a165c2c317490b262f496ca858f069400442c382461014b2f8bb116b62ae48bf8ba326f628d2160d6d1064a2e8a15fc5a3205d0ac62828b72854f11cc3f98470841b1e24375820c817702ec1f042a1901e01f214ec6b109110a5e060800885171b8c55f40c182da061a04cd0ab0e2e42b2020c04101320302020c791008108961458224852b1a849b7428f81960ef40638aaa851752ec02a958285133adc38a8eb8850b0e941a0420d841a198438b871b223d0a0e9fd93fe82cb1a940b242818362401a13cc8790c69032e06480cb152509de02592fe84e70e4c609426f9f4606a474940719d0e1d0409b83471d0615fc038426184c212cc25884991d4909863b084b7094243ca0b3c1671e3508d673d81a91f0908be7c281ab201d086e47e812b276e373210bc5e92811085610a90ff0b4a3eca10ac5a10b463f0206dc0db035606cc72c41a58eca06bc0d28e5884231be437e8b2c841b449c8908721222d07fe2f593a283f3196c9614143890a530c359814281870e8406141f787ea0b0a0f9c56b0ae605ba0f8c3ad0f2d07be881872321f507b63e6852682e7101c22c41338266180a0acc2fd02b2022e17f82fd05c6022c0b941e9800a0786136801e82e72ce42098a0702e61c2c8dd41739672104c50381e12721022e17e81e905fe0b8c0b9953f0dee078454c8a0702a6151c04541e985fe0bf456741e7881a17cc95f41059cf23b7c0828f1883cb192cad841e1940e2a640638ace83af075c0d981b11c9d075e72f81af1e91074e58586e31775070e1ec802f0681069e181813d0651042608480ad0e3e1c9c88d4191899615720c6c4c9009611d20c4c89302ad059e291902c82cb0d5439788d10eba)) (q (ReplayFast.packedGroup 6 0x16e02081090c2e072404282db032e20a41f9403980820dac08482e705f21b4413283fb0c2e078c152802f0012072402d803905b620a40df83f38c42180a0dfc01f032e042a01cc03924f1042e0bc8f771f021c8c7c1405b80820424368826507f6185c0f182a5001217c40df82bb0c6a112400f81970f06016c01c800704da042c0bc83f31eee0d6401b87231f550fce7338e5d0e463992085c10b0b4a39621f8c1f30b790446020810902210dae17c836a87b73de42d1900687572d6c020436b80820fec138861703c64fb416b841f00820eac1fd861703c64fb416d83d707560b9c1b5801f1e4a267a1ebc07727950eae02082e706d6042430b862106fe011c0f985bb0a564b0a1bfc04107f653aa1b5c04102120fec30b8b6927f909a617c826885ef16fc169c31f003d085600f819705a608544b483ab0ce242a445b88b5240a1c4413f879f20f20b062d28f94852f0b0414b8a3c8163134c05842e584a20bda143d135008109b634c835883d307a424580b083d3472c26941e188ae010204ec01127510106020809c822b004c0088045050d03d614380450676038a020c04101ea1f248a68114815b0b940f480ad0f9a09b40f08369921a007a076c0ed2a4e496217bce5903560e220f4c1e905cb05649dd82e50f920452173c84b0049042e0d48f0102163dda150c1b31a09094604381b307110166344805881f31e941ee83df07960e5c07c87f083db15cc625405f85ee017a0e7c303005643a209fc32306220b2474c40cd819a38041818bf6819b0c8c17d8bfa80f701ec50f809d0f9a53141f9813f0e8a073c04e87cd0c7214d4a8d8a45184e28f43088a49019a104c3ce84db0df224542cf859d297107661ce87cd07e21d441838cb10f3209441a1413f80f6287c09f809d0f9a07641b4837f2ace1d1482741d9827e073c0b6815d013a1f34a6283f30e8a1bc47b6413f83da287c03dc09d0f9a04fca688a3d00f607641dd800880f70274a5685f10c260ea403d93ce83b318443a58a10827f290404e87cd05420fc41d4843f082e0dac004813f03b21c3c173826101fe08bc0a981991dfd0a86150836b813a1f341b583bb8da20eea1b5d4d301390da61da809d26321f343cc879304ba071c0e2819905be4d3c98187450de20f6a150c09d0f9a002450882a10e820ecc68982e6854328f430882a083b302740ec8c2714810766205836901ce291420c809d147a184450896bb00124c64aa183f313ea07640ac40bdaa9a02f2163cfb90b4a442210dc6f92209033651e89e3019a27d2084d54d003101ee03d810907e20b1c1eb88fd2d42086c930836b01390f5e1a3819b03a10b1e03d809d058e23f43e696c2858f01ec3a8834680f70274a2e92070c2654f40f686272cfa1c3c130800900f6065c117407b813a01eca2e41ed83da02720fbc58728b102ee05d82c68213027408481f7143d042604e954d001209b408442d5ab5e1be48cc42d385aa0b4a0cac4fb00aa162cb42418f97ce584c0ca416b8046004c2b581f302d60fe40c742c3a732122432582c2879b0f341eb831b21a110468db8c4687330e64015831d202d103e8468309211d103693c91f50a390ef61de8d9c871f1a941c7440388063a6c18e90cc880700ac1848ea287ef16b4a61423f8c5e08fa1fac52512790dee3af858b0037192c1bd801b23e10fbea15913c87db4fdc80343eba016096473b43e781024a7c0c343e18da203ca140c2811ead0c3e7409025061e40ca05dc0bb0c050f6e1ed8ea706123a7a1edc02b063a43421ebc3cd21c90e9673d831d20590dee326846b09cd0a2e1458a9286ef0c6c7394325864a438c1918ea0864b0b240158eae86270e9473b430b86e218bc1bd8376860b0c2c189901b060a40a2189c3250626405a1e6c333061243e2185d02720320c2c81a4127824e16ca1e4c4fb0b150f065428127824e5b4400443bf824640ca1dec3c326450eee05395e3076e1e5c0e2814506610ee62b7859285eb1b144e382f514a90ebe31096b08427084c2d285a11f610eae1d585a50b423c0a1d5cf3d0b463c121d3ceb306663a821d2c3331ce10e8e1d18f3306663ce21d1c30906363cd21cfceb306363aa21ccce73061239c21cac005003d0e4e3108db68723192c244438f80420d74459437786ee406a1c4ce6f03523de21c2c55923c90dfe1f98e8a857f0afc7c3437d8f0618d21b3c36720520c2480d437b86660bec80c4377859240d21b8d0250666411a1b7c04b054d0d9e18d8333202d0d86a55835f8bd2196ca528c4a86b316947c0435186a218841a080d50982085a1a8c6210c7218d4260934a868318841a0434f809611c41a2c6132c310d062dd85e904ea52aa19ec621042e145c0fc416382c63e020aac48f02a90cd6247845e828f123c0a3402b895a00aa199c4ab00550cbe2a5802a865314fc0154325894e00aa191c4b300550c7e2e7802a863b1284015431b893e00aa189c49b00550c4624c802a861f125c015430b892a00aa184c49300550c16248802a860712dc01542fb896200aa179c6c300550bc6360802a843704a410d400d88360032142c3f10509050e0738142817b108c05e42ef876e24ca14ac06705290bb62d8834e83870f2c0e1418d8d060632175c61725be011c89442e9a7325ad402842df8d061d7a137c9172569039e13786a70d3e) (q (ReplayFast.packedGroup 6 0xdc1d68038806f01042f680350862078c2ff83df0bf617d431a8445047e042400280410bea17b431a8783001201341d683a1006e096402e929923b6159c0cb405d808217d42f686350f421c3c2fd80d5046a0af466040378f420e841d687830f461e9430780ff0e1e09f4026802f07ba0f7c2fa85ed0bf60aa4196935d1b364a6422d80d523ba007c8e5806311561a5c10a4005808200d42fa83df0bfe17ec2f68635088a0f4c3d080051a860bfc17e80ad0de21c3c13087451c51001602087a30f4a17d42f686350bfe0f7c2fd8445047e00d4307843103c60134017800502120344004805d013e03d401b8107253100de02085ed0bea0f7c2ff85fb0c6a08fc22280370011017613382e5025201fc2244005808201742fa85ed0c6a0f7c2ff85fb047e1e8c3d28445006a183c21881e3005e37846ee86f106025694b4f806d0186099c1b9868f0456047c33480f1033e028c00287451c2e38a40aa869723f242a2078c00903260b92061c04107a617d41ef85ff0bf617b431a823f0f4a0f743d187a107b2029c26084c70486583c170858f23361c243bd80c3137a024e0c9812480db01042fa85ed0c6a0f7c2ff85fb047e00d4222802f07b255341a180f900121dec0c982e52b6a1304092405d808217d42f6863507be17fc2fd823f0f461e9422280350c1e10c401783d90562098c05384c1098e027c02e8de10126583c1a1874f0ef601b408f40938f4a17d42f685fb0b1e1dec07e806d8b7208ac00f82911105017602085ff07be17ec2fa85ed0c6a111400480350862078c026823f01a20cec0839299006f56d40854035806a0edc02080350bea0f7c2ff85fb0bda18d411f8445006e1e8c3d2860f005e17b42fd80a705de071402e858f0f2a11a414d833680bb0cc435d80fc806f010401a85f507be17fc2fd85ed0c6a08fc222802f0f4a1e8c1e983d90f9a183c03681c5038e05d409480f1097202040a28795006e07c408f857908fe0de40ce40378f461e94307802f07ba05c4b30804d055e024cb36860505c6044451e87450ce6300470b8dd318f61a6402e803682231e8408281d308264c9c1478c1e81e3071c0e2812901620cc402a834302e101b602085f507be17fc2fd85ed0c6a08fc0538035808217d41ef85ff0bf617b431a823f005e0f640368035098203c40e18343008e044407485bb026504f63bd899e822300bc1ec8751068503c61d6806c806b010403685ff07be17ec2fa85ed0c6a11140048041027a324418a85f507be17fc2fd85ed0c6a08fc5ef82a106723484461867b006a081c413920510ea22dc6308d09098a12e468a88cb1a1901b602085ff07be17ec2fa85ed0c6a1114004802f07ba0444036813d192203c40b6935d055e230c60f8d1901960a3457e413d835e2f7a036c0410bfe0f7c2fd85f50bda18d42228009047e1e8c3d084c1098e0544a5b813d02ba4a84b3088c3192234844ce8d1d064e01b20aec0410bea0f7c2ff85fb0bda18d411f84c1088a002401783dd055e0aa4b098259256e4ff41d7818e827b1bc468c835b051604f4648415180820024ae2812903da042e085801e822301042ff83df0bf617d42f68635088a00240888151030e1e24648859302b9054601783dd07be17d42f685fb01e205b49ae82af0e8a3462088c0410bea17b431a85ff07be17ec11f84c1098e0444648816d2b8a163c09481ed02671dec092c99f003d044609b94b702b9042e0bc8cc081bb480499240b58cfe1a1c3ca407588920a1a027c0410c42476c1f84039808244d401c822b044e01d402780b502221de432e87e507f60374085823d1ae9044602083fb0c2e07243d0862302660492085c0410212037400482290892089c0cb822b07f6185c172823b04921dfca4d81e91b3605441dc40b5808200e4113810900ea065c1fd828701ba002405a949b047608f41724075809e00e4115822905f2120c1fd827101ce1d8c03a8111021606fc8c7964b0c920ab20dfc041090600e4114804f01ce01d4088810b044e04241fd8617016a526c11d95a90082042406e82e50011044611582f9123a0d2435a8041005e188430b837d04d5042e020862102120fec30b81c90c0612740f984492d7901d60208621045608a417c848307f609c430b81c9047a1914a4d80750ae647a405a96af1799013e02782870082188401c8229044e04241fd8617089215ccad485bc809f01040858039044e04240cb822905f20fec1388265109600240d08111009e1b440df4265821600e411483fb049608f43ca864529361a1c06880dd0dd6197407a9660837f467c17b4111856a23f460d410b807208a41fd824704760924322949b0676366c027d1c9016100e602083fb0c2e10c4020804f0c4200e41b582e70212042c96b91db2532159c0df80411652013a085c11100720dac0858265036718040d981ab1cd10996020804f0c4216f401c836b037f1e04134410b8082013c08482ba812353ac020404f90960104084801f00720dac0278008810b05e400f404f809e0c7a01cc04107f6185c01c843080b7016ca0f8e6880b706bc0d48f4a8073010430b803902120b9c17c836b07f6212c0f18639258600243c68265054a06fa01cc04102120b9c17c836b07f6185c04886d10ab20994004802f03c603441528039109a236c2c284b900b605a4b66810b003d) (ReplayFast.packedGroup 6 0x195c3258e1501161d4c0a5802d037a16bc98581c101660cac08f83ff04c60b8c0244067800e019c0b2404986660122055c0a701ba0d9a04bc06b0006044c053802701ba0d9c0aa809b014e062407380ad00d205341db8535014252948f084890f2a195c3258753029600b40de8a290b5e070408f826305c6292419982d48117055405684fd093a00b40e681bd0ae216bc0f281c12cc21f4c456833c80d7009c06e8189022602b41db80a70cca026c050811709d6025c20681e5091201ac0ab90c480d701ac0518061022e02f41c189ea80d7028c007811700d627a2001c09b0226029c06e8189015a01a40a684e9076e02840018117001e028c275809701b200b420680ab088e59844d081e5091242dc82f8eef21aa022c3d5832100d702f450540038136044c05380dd02aa02b4034814d020e0edc050819f044207040358183294a478408f80028307433c2df90950e461c741e68c0b21a5047e0aa879505260cfc0e5406b82aa041c121824f00061deca5290d5216e433c7d3907120be0c84342400380d205542cd85bf0526487c24481cb0d2a0c540018fa920ea439c08f90ba80070bcc00190bd217e41bc7d0806b0df20772001c18300063e3408f905a830741e48778fad0dfa4872001c00306aa0d5c7ca40038716214c4289205100a081c00080032692060c7ca42218226029c06e815500d2028427681bd0b5e0d9a089c113004d0626053803506e105360aa856b05a2053412641659e220ccc78b411f80d64d22033c11f00ce0fac1999004823f3f9c7f287151fd1044e053855c81bb097c1f6824b01ba0acc9fb811f1fc2044c003411f8f0240ca089c59b0eaa0d543528221106222643ae872f02261e1c81740dd8d9e1b2408f825d037e092c12b8027014e026c05081550b36062407887810f0e0374003849d005a073411f8571012a082c13e827b12323f847e58165205d09f61488571014e19242ae420b9f8a3f6c0b28ffe80cf019c9a44189804e029c02cc1f1015a1572013c0a70b3601640ff8109054e009c105825704be092c3c08787052e438485c8fcd20e6059486f4027814e07fc02c82a7052e029c0aa80f900b204240c780270616097412b8fcd0cfa40dc7fb84110f0e5242014c02906cd055e19990b681cb00d43cb408b8116433c33c90fc811719bc33690d480531e042df4027804e029c0458a40804f029c2748103033e0cbc14a82571f9a4064045802704fa09fc41291f70b36055a013c0a7005201642748103065e0a5412e82572032022c7e6859b033e0394013818904fd0a56053832f09d2040c04d82950686487c1a04343814e13a4081832f052a026c86c8309243e43ca14ac0a7065e13a4081805900520a54b3784090666437438a90da852b029c19784e902060d0c7e68345052a47841a0830921e50a562748333081244348428f3f01ca0a5413e882e868b437486d871521b10d0e127809886830c6c19990cc867b108419542db8ad229220fec15105b6033400985e0837b02b40e6918a829314ec2a38a3c816b0fa46834059831e016410a833d016a01440db821702aa16ec0de80ad065a07f424440b582121e040fc821702aa16e4040821702aa04243c096090b71016608480b50f0e063c0a48215015a0164105c215014e0c2a05ac0b5076e0854056834704161bc205ac14902aa042410b80b50f024fdc2dc40b5831e0854056814900b20c2c0a483b703820854056818f00b213342db8795016a1efa19ec05524210cee0aa858881270cec1888092867742e418490c283db0bac2b581b705b501060f6804083b3076402040bd817a0102161c2c300810cde8318040847f08fc020430b86160102198c36f00810c9e1a8804085ff0d7c02042f786c20102177c34100810baeb66804085cf312c02042dd870a010216dc34500810b5e1a7804085a34f2402042c98726010215dc3af00810ad6a9e80408107020c02041998332010209dc13b00810ac61758040855f0b4402042ab85560102156c33d00810aa68e18040854f4f0402042a58daa0102101c2030081044e089804085430a9c020402980520102112c225008107e60fc804085372fe40204143828601020f3c1e70081085e10b804083ff07fc02040d381a60102051c0a300810a3e2228040851755ac0204271a5ce010212ac25500810806100804084d730ec0204269926a0102132c505008109264fc804084832c4c02040c5818a010211ed4bb008108eeac18040845721340204229ad82010210ad2c3008107cea4b804083e352ac02041e9aa3601020f1d4a90081070ea688040837f4c6402041afa5be01020c7d2c5008105c6948804082bb4a4c02041558c4201020a8c613008104ce311804082231564020410b8f8e0102084c6390081041e31a804081f318cc02040f58c620102078c62f0081034631680408187185c02040ad8c2a0102049c2c9216d01b6036902706124062036c3110592405a031d02705f640a202ec311063640d201bc0410c4224d43c0818a806b1f34020402faa260102002c0410bea17b431a85ff07be17ec2228037006a10c40f1804d000a3774ad2969f005e1f34180829119fd00be02083d30bfe0f7c2fd85f50bda18d411f802f0f4a0f743d187a100ba090417782e10f060eb41d08733009e024a02ec2d710fe0b7201bc005006a)))) (q (q (ReplayFast.packedGroup 6 0x1be81985a31f15018e00181f108f2119a024c149015a03e201fc03f014e01bc01f81bf00f601249cc806301de3c4c18d8f1680f70bf407f406f837e097401f406380920e5403182b5015a04b2031c1bf00c60bf41304063837e0bf40ae8035009200fc0df83b100c63a2c07f83c704ba029c04d80a1021a4e642ae8185005a4e5428581530745018e031870f006a012401f8a45072a279403d80c501fe01bc9cc814c80c701243878035007e29141ca80f700f603149cc8122807f0ed401a80cd007e012403140cd876a033201fc101007e00d41da8793038e07140cc939b073100fe0df803f02060e6c0e381c5006a06641874103807e01241ca8035076a1df411481c7038a04a40818aef033900fe0ae8683098a00d40ac82fd007e090437e83a48203040425f815c82031ab4024968f02010126024803500b20572081c035059d012609d8049076a040a024c04900ce0ec408980350f32066c0c44113800611e40aa81510ad607a49c082eb036e4ab2024c3b5009207140e3815d0332157207bc9e513b603dca92410382ba15740c880cd838e06640e240b3819a044a049cf7907b616949fb88cd071a001a00ec093015a0c7c1c4819f003e055407c80b3256e011c99b852b003a56ac803912906121d1a049c389063e067c04980b3003d024e1c481030aba0e240cf809300ee4cdc95b418f882a4e12002c3cb0009006e028801b01e5060e32b822305b105fe93982c0828f3bfc0d88f308117051c89b833480c71e5c3cc94c3011602c202ec05d00c50476025811d015a085400f82c30652409c02e85a1066e001a08ec04b020611cc325818f023a007c10b82d7052e24fc6a941578652084a071c12f01c606ba091c123043504362218243021904b603d89e2821b1ce4a62406b80f603da01fc1e300d6041a010ce79063a00848154037832a0b7a015c055025a44a4b4e4021804200ac73c402182ae00fc086803702fe06ec8f09089015a345c191910b09f6060c82680211f2e007c2d28fbe80431a9468b859b02aa180c2d78fbf06ba008441888071132252c7208f6b273644720ddc17f02ae00fc0868d172d6a47fc0089685059213ec0c7417f807e439435694391f565ad42cd91e120ee055c056810d1a2e05fc2d6904d071e1cbc875878721d905fe0aa82d909c21b3c04a4157807e043401b8d1702ae157419190da82af08e40aa81570542004c00891f10dfe192c23785890449043670b8dd30d06043201bc03f1d3e3ac434186ad006e134423940378d06300468b96b523fe004423a82c909f600da01fcd1706063a7c60082fb1d5a00fc75a939b1ca606ec05684fb030647848268e8d02fe166c0aa86030b5e096c73341bb8d1a0a8c2398013002208e437f833a807f0bec7568c011a2e00fc826818d83ea060c35b94c302ae47c400882a0830702b427d83f6807f0bec7568c011a2e1cbc01f80ad09f64784746817f0b36055430185af023e399a0bfc01f1f2e1694733403f9802345c9038e85043e15dc01f8e53047205540abc37b10a905360918f3a829715acb4e413f827e3aa41888eae827f0c8c18e90f6823f1cbc1c7411b8636342a08bc1cf074d044e73b831d205102be09786f08157245c920406d8aba02ac1968489015619d403640ab865a02ac0e894a10aba01440578781090a50e40fc40ab8f1a157407980510156542206ec313060600ac80d40cd86060dda04ed043060639ea00dc01b013a47fa00dc0dd047201a42b5815502a20334301801b08e61d7c00881fc81bb0224237810308e2192c26880f2816705540a8842e815f04fc20140ab831e08e4174408ba736071a035c0ad08dd019e001847902aa02b4100806b0ad610d4175824900d2019a035c097006a022c0018479012e01ac014408b8116025e02c81088117000c23c806b06ce092c0dd859b0f021e1c003808b04ba095c105840e81170554001847900d60d9c3c085b9042e157429a81b70f0e267433281752ca2039c04386cf0d92025404586f723d24b1c9858a4916fa02fc08d408b923611945ca406b8006012c0c6810329ee11d4a2a80ad042a019418d866901ce466c2748fcf20823b74821828d040a1b4c41188bf0dc9019e0aa84ed0b6206f2024c0ad02aa009e01a81068007055400180ad020e00d401340038006029c050847308e20e440f640278006029c04d80af00ce06341db80270091019e0c781e90ad6157427d828e8093000c0538665013602840aa810308ea5154056864b042a019427d8069093a00b40bf87e7060254d2013c09b014e47d402482ad004e019c05e806080cf028c08b89f480930edc04d8003015e029c0508155036e0cc40568215020e08fc2b582ed031a45bc3ca402782aa03fc159809b23ea02841db80e7000602bc053819f05fe0ab417b81c10b0208fc9cd80690ad6072c0c68475062a1e548cd94a50092090c01381ef0e3a1c6487c404980ce0bc402490c71f6a487483f4067a0fa43ec86296891f65012617887152192420490e8fb6804f427484c87152135000e1db80e701ba009c053866501360284043819f0312044c0568069029a000c1b3921f294a478424487950cae192c0458753081a0c540b2806f00ce1cfa001c09700d6000c04d8113014e009c06e818901ce05540568069029a0edc33280a1015652948f084890f2a) (q (ReplayFast.packedGroup 6 0x7c09980570212267c6a987830f024adc0b1815b002e05bc095871b045e0904b118f24802f015c0848155003e00ec4cf878101e601543c18045256e056c6a98149013e0384a9180230fae04ac63e80df04d6302c00b40578076055400f8109133e1e0402e40558076055400f80550be2267c6a981090ef61e040a4955900b9015601d8155003e012e068806e807705540cb803b0a6a01540688059008900ee025803b02aa245c022810900b601943a892b500ad01960aa801f0be20a9426f80b70292556418f405b82aa179c2f895c30301012e01d8155122e0114074804b00af05540cb87f507420a0402b805b0362148c787405b8a463bf202bcf5903624022025c155032e034402283a100b100ee02b805b00760194088804a80cb015c02d815500761b4426681970742137c48b80450bce45cc6cd81db03623d647ad87211eb900ee02b805b02aa065c48b806507c20344088803b2d4e1e3c1b6879880cb015c02d8155122e01142f384cf01a204448b98063025e4a64ae1805880c70554296405b82aa245c05583992d0a02ca02bc15500ae0b4c022405782aa17c402b84df2b22012a02bc1e1029205540cb804500ae02dc068805982aa05ea02bc1e1029201561b68155003e001c2d08155003e409c0688c34809705542f3891709be4e3c023c02301c5011609985b2807713140444017802e1962015c6f72295006e1db80090036052400f802b0c8200de3c180070b4a3dfa015c0030292006c00f802b013e09641eb91cb065a0262015c2130f061fba00dc003003604ec0a4401b80060c9c00d80a10211006e001815500f63e2c08d8eaf03520022001c02b00360edc001804b015201cc177801f133e1e0c08140038006006c1b3402b8036000c059401b876e049c1698003076e00ac01b801b04b2087403b93fb055204240368244803700ac001801b005603da01bc1ff00570e841d683b701ce000c2ae80590f061e240348037008a00ac01d84fd0526020406e8259050614aa01dc00301ce0edc1d080590f0601a41d6855d0f1200dc01d8045005605b48f081550306011c42b86490462037412c852b002603ec0b28775133a0a740778a02808f000c07383b7074201643c18069075a15743c48037008a00ac056851d03720372015c55d015a055410e85090a1613ec155849d05f21c3c02380810055011e387821d032600ae04e802b0a1901161db83ad0aba01643c1878900d200dc1d08045010247c4325804700aa4b5c23a405580060372023c0450102487c00183b3076e01641d6855d0f061e2403480370076011c0b680ad0a6a039c12c821d04a606e428e84d900aa03ac437899d160205cc5754055853a0a44b22404580060edc02c83ad0aba1e0c3c48069006e00ec023816d02aa011406a4047835a079408040458aba0edc1d98045043a06e49854045834a0f0417a83ef14d900ee1db83ad0aba01643c1878900d200dc1d98381109600ec03b808108b602440d283e307820bd4a7d8a6c80770164034855d02aa0edc086884b075a1e0c3c48037074247c40f2803b01aa15cc06c930a807715740aa81c9015a16bc11f84ff25ae45ca01bc0ad02aa15ac12a8567037a00ec5a1402b82aa16f412a802b0349000e1db878d00061e3404b40038742065c0014021814a027c016401787ea059a008c14b05cd002e00184c10211000e00180210212005c0088f8b006e09641298247033e002c48c807727f6411c7f790031fb2414c15b8ee4806f067c0108109002e004401880470a56002a018c0311f1500860088f8b0042000c12f8031a02a068c7b140038022000c09340218022029c093801104be3e2c0d59014802f00440318011043a070c056810702aa026a008c011027e0c9400b8021221e0c8c759402186060bec7574017ad6a055413480f5015a0222008c017002200841cf8303063a4402010c021022e01a40c64021981e0c0c7124011802e045c7c580370b4a007c0aa85bf25d208ac0d68065004200c48b7801123c2487c02282891d65011618190671dee422c33b828d03f500c601b85a5006100de75e8303224900c68f080310606422c08f912280633aec0668e8e802f00c423c830f002e016c02a968505d60b4a00bc03108f20c3c0348f8b063a168c607801f02aa16fc17587850efa5a1413b8ebb006e395c0d3801700e100c67c58031008a3aa418781a900aa015c7b390650246007c08e82c6825b00fc093411d9d5206a408e41239f1616fc08ec77d002e441a022c03100224802018c0452d0a3e2c01882eb013500c69d4868302e25a1428484fb28921afc29a8069284250f4b5a814302aa062c2b582c90bba5b7c3b88c0f190e4f8c6bf8c4d11b20d4c01886f71442337c34540458aba0c3c05681f12d69005600a80450561046e0aa820282270b4c093410d8392142c0f981af07f20f240af4103877e007a013c0ad004d040624480dc81ef02b410a40f18752083a066c5a5023d029e0db80028143000c0e2815500f7085c06a4067acc6000e053806708f2000c9cc406780f61574033801f00c602843c0899e814301ec2ae8067003e267c1db81c100c601ec2ae8067003e03c4068806906ce058c08d84fb0c060f24a95407b80c601ec3c0811d060901ee1568157003d018e031810900f6130404dc06f003d01ee031801f2732) (ReplayFast.packedGroup 6 0x47d40118019002601346f08e4b020a0f14180943503a500660078001018603e4013802d101209ec07e80368007003c00080c301f2009c00d800504020434093800300320374a1c83988033003c01380152481000e000800f011e000c06180f9020e009c95b80190632005429580290225006e00085350091005e00b914d001d005e00d8017001e002c077801c802f00bc138810b015a005c2ae401b801e03bc8a683c10016006c00ecba1001e1a448aa401b8216039c13282cc8033003c0478e6f127e0072007c00b1452006c01c8009004a003c00c80bd13e900964f1802510c6453ca828a490076039c15c4025803628f41168dd1016a27d402f8025143e0e0c5088161017e1b2c162880b1492453c07386ae807300e45208043143e0994524804513c6309450883e5055d01160218a1f04ca292420380391482006c51e83d1045a28444fa8751060e0e5c63e40438072290400d8a3d0802010c26189e30c220f442278a1110c621943a8914f101a075409b823b0d5d010e0bb834d008629241c3803914824f4408c801f07ca2b345084043833e039c0858539148900e600d8a3d007251ac406886507d208b422789f5143e09940128a4900be543a01cc9e3075629240e4801b147a0b6caa9820913ea05dc01c80cf143d00fe8c0803880471b64384401b807e000452480432b5e108c011801b11da21b405680f9062e27d42cc82db0fa6198a00dc01b1491010e0058a28807f02b4017401b8036082201dc265149100de0619172806b17ec0b54033818602ba006c3a10019005608a801480631cd40fb4005800a3442013c03f0145008e20984051455004604881f3009a05ba005c3b3000200d40f180352bbe0004013800b006a080c145803a8017000401b80e5002208dc00580350f32009c101812d00460a2c01f81450d02066c0a2834b07aa305c387814704c200cc10880c91d8a3afc763932b1d85004609680310017000401a803701ca1e64013812d00460a2c01f816d2b560cfc1fe929504ce02940008199006a0a2c01f83690016004201bc6d1004f009c2ae815c804f00040134023800200d401f80230ee203943c986cf006e002410180f1021e062c39a8752806f000401a80230ee203948d8818b006e00d4011877101ca0974125818e806f000401f80350516008c07880c08047008c096803506d100c601a8030804704b402181870002011401a8051040600fc3fa804304ca021c9c784c70996596c8d8804b1a2604c4186837505a200dc1718159049e0a14000870f006a0a2c01f87f5025a007c0118055028208447b7402380021c3c01a828b04c2008a02ac0cb01d90116000803500a2080c14d804500e646c43688d13239a08ca028c03f01560112025c2fd044e0ef2022c12d030e010e000803f122e00d4145826f03b203a2011c035004500deb2d8cb12bc1008e00080370b3600fc4868917032e03a41ce81470eae02ac0118203007703bc03540378002078a011c44105fa0482000c155003e00dc0688001007e05540118197025a0e7402c4023800204b40bc8022806f05740004023806a3e2a000c023000204cc5d04001800204cc0118a4880032a840aa8001072a04cc563802388261fdc000841303d6006e0ba8066802f03141dd400182aa179c2f88017000200ec01b8003003602043ad80c7253e472c32885932b22192c32a84b90419006e00b8001007600dc01180450096000c0be801a804705542f385f1119a008c2c78789001500de01d8001002e020c02281550be6179c2f88043273223342608d930b1e16449e7865509be00dc16e81e70a1e086414f8262806f055401b40438076000400b804502aa0f9c0aa80430f321e5406894c302fa05240da40438342163402880d1036500ee0008017008a05542f385f10d5a4fdcb5a84bb2396163c040878b05c9008e0aa93c68003005c01180010076008c0008043002e01140aa8055030e075cad591cb239a1b1c3ca4055875a008a025c0d101ad010e0aa801701a6053c3ad804500760eb4172403b82aa4e649fb88cd09820e343e240018046005c02281550002034c0a783390eb60b949cc84c100ee038401bc149010a3dfa000c023002e020c0228155003e000448b819701021d6c0a28f972b8603a423e91cb030e0f0c32a86c709822a9c139824f2b120912000c001034a0ce41724001862a020c0aa939927ee2334260838d1b26042400386950f120d6495b8093067e548c3eb8f230ce242a445b88b5240a1c441038001008605fa011c017008a0554011803b02da00dc0d292b7273213043c48108806f008c00b8155010200da01dc023008a179c01d812f03be012c0c381a500061e240628062809700ec04883c70786179c0ef812f0046005c041815527324fdc1eb84c127da04241708301079d00ee011801702aa116c01bd1cb0cae192c3a94023802e01140aa801f004600ec22d929f23964f2c8e691f30c96195436387950f1e314c068801b090e17040038235006e1c6c1ac403b802e01140aa85e70be202440ef83c50076069409a939927ee2334260807701b20e3400d87948077005c0aa803a8047005c022815502da008c01dc197028a308c7cb402382aa069495b939927ee0f5c260825900f9005e01d8155003e012c01d8155003e005c09e8108802f015401d804502aa))) (q (ReplayFast.packedGroup 4 0xbc00d80050026007407f870f002a4cb400f899f0f0608bc15e843c802b000400780c301f2000c2ae80270012003426083a105c9004e00984c10742036a009c6f1265a007c4cf8755002605e41654013a056168c7c1400d8002003c06180f9000615740178027001605d400984c100e60054006812909be01d401082bb004a1bc401a8018801b003c0018013002a009c0618175005e002c1bf8091035e00cc1e2852d001a009400cc30108763fea00ac00f00e6009c00a80c327fa476c02340138002003c0ba80270006002406180f90aba00bc00980190de2008c012876702d2476cad28104804b08240e94023801e1bc40ba80090da20e84058818711fa308c3aa82790596569403c8104803300040078013004e000c06180f90aba07241fd828706fe04a403a807f00321b4413382992bd500760e4803e803300040948107003600143c687830162006412483ad2449006600081972b860d941b1845b0b0a02ea009c08100260dfc09480748027003c0008081018603e4001855d0972041c013801b000a004c3c48019003a4a7c29681ae803b003c00080270392030c11e85af0f7200da00cc00f004e0e8496b40138002003c00186f10102051406180f90aba12fc0138009005e072400d80050016061c3ca812929964a7c23f85af0c06) (q (ReplayFast.packedGroup 3 0x1e0c003801305b2120423f823d01aa0a4c2b980750de20eb402780112cda014c02683c70d26041404a81d30dba03bc0154013801e007c04283591cb23e1c7bd826d011a13e2005c001002e0034061810700161e0c13a8124801700040078017004e000c004800d04a24adc06180f90aba002c72c8f7d09963e04009869b001e000406180f909963e042638f7b0cde009c3eb93ed22ae3b2c15880b9007a15dc175803109f20afc045400b801e000400680270006002406180f90aba041c00580850b7e537c020878102720fe40f980bf00c21ec40074013887a003a002c001001e003401380030012030c07c855d020e) (ReplayFast.packedGroup 1 0xf0002005c061802701f2000c2ae8009001a002c26080db0002003c01380030012003406180f90aba13040d284b9097e0014083802f0f12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37946 : (runProg 6 (evenMask 217) (s37946,get4 s37946 0) p37946).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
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
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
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
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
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
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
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
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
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
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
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
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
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
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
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
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h15 h16 h39 h44 h56 h62 h64 h72 h79 h80 h84 h103 h108 h120 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s37946 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3413,(R (R Z7432 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R Z904 u20 20),(R Z4817 u72 72),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1554 29),Z6012,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2326 109),Z6606,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z129 65),Z3651,Z7601,(R u65 Z129 65)⟩,⟨Z1102,(R (R Z5045 u62 62) u126 126),Z1102,Z1102⟩,⟨Z1800,Z6156,Z1800,Z1800⟩,⟨(R u113 Z2550 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R Z4006 u72 72),(R Z7786 u64 64),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5493,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1956,(R (R Z6306 u16 16) u80 80),Z1956,Z1956⟩,⟨(R u39 Z2803 39),(R (R Z7053 u16 16) u80 80),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4464 u62 62) u126 126),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1413,Z5697,Z1413,Z1413⟩,⟨Z2156,(R Z6448 u64 64),Z2156,Z2156⟩,⟨(R u124 Z3083 124),(R (R Z7301 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3489,(R (R Z7450 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z958 u20 20),(R Z4848 u72 72),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1604 u79 79),Z6046,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u109 Z2409 109),Z6666,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u84 Z181 84),Z3741,(R Z7659 u64 64),(R u84 Z181 84)⟩,⟨Z1138,Z5122,Z1138,Z1138⟩,⟨(R u44 Z1827 44),Z6192,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2588 49),(R Z6847 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z378 u16 16),Z4082,(R Z7839 u64 64),(R Z378 u16 16)⟩,⟨Z1322,Z5541,Z1322,Z1322⟩,⟨(R u39 Z1983 39),(R (R Z6340 u16 16) u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u56 Z2852 56),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z567,Z4572,Z567,Z567⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (R Z5752 u62 62) u126 126),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u44 Z2197 44),Z6486,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7343,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3538,(R (R Z7474 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R u84 Z1020 84),(R (R (R Z4887 u62 62) u72 72) u126 126),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1656 u80 80),Z6086,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2494 49),(R Z6706 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z255,Z3823,(R Z7696 u64 64),Z255⟩,⟨Z1169,(R (R Z5176 u62 62) u126 126),Z1169,Z1169⟩,⟨Z1851,(R (R Z6236 u16 16) u80 80),Z1851,Z1851⟩,⟨(R u56 Z2634 56),(R (R Z6886 u16 16) u80 80),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z475,Z4314,Z475,Z475⟩,⟨Z1354,(R (R Z5596 u62 62) u126 126),Z1354,Z1354⟩,⟨(R u39 Z2037 39),Z6368,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z2946,Z7148,Z2946,Z2946⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4737 u72 72),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5852 u62 62) u126 126),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R Z2240 u108 108),Z6528,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3260,Z7386,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3613,(R Z7530 u64 64),(R u1 Z91 1)⟩,⟨(R u84 Z1036 84),(R (R Z4989 u62 62) u126 126),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1737,Z6118,Z1737,Z1737⟩,⟨(R u113 Z2517 113),Z6770,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3880,Z7746,(R Z295 u72 72)⟩,⟨Z1200,Z5445,Z1200,Z1200⟩,⟨(R u109 Z1905 109),Z6272,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2744,(R (R Z6943 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨Z502,Z4374,Z502,Z502⟩,⟨Z1386,(R (R Z5645 u62 62) u126 126),Z1386,Z1386⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6412,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z3026 124),(R (R Z7200 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4761 u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1499 93),Z5974,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R u44 Z2268 44) u60 60),(R Z6566 u64 64),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3335,(R (R Z7414 u16 16) u80 80),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3434,(R (R Z7436 u16 16) u80 80),(R u1 Z10 1)⟩,⟨Z908,(R Z4825 u72 72),Z908,Z908⟩,⟨(R u29 Z1564 29),Z6020,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2331 45),Z6616,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z146,Z3680,Z7618,Z146⟩,⟨Z1108,Z5091,Z1108,Z1108⟩,⟨(R Z1814 u103 103),(R Z6168 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2554 113),(R Z6805 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z357,(R Z4013 u72 72),(R Z7796 u64 64),Z357⟩,⟨(R u93 Z1286 93),Z5502,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1962,(R (R Z6312 u16 16) u80 80),Z1962,Z1962⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z7068 u16 16) u80 80),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z546,Z4476,Z546,Z546⟩,⟨Z1425,(R (R Z5715 u62 62) u126 126),Z1425,Z1425⟩,⟨Z2179,Z6456,Z2179,Z2179⟩,⟨(R u124 Z3091 124),(R (R Z7305 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3496,(R (R Z7455 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u84 Z968 84),(R (R (R Z4857 u62 62) u72 72) u126 126),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1628 u64 64),Z6054,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2435,Z6676,Z2435,Z2435⟩⟩,⟨⟨(R Z189 u72 72),Z3761,(R Z7666 u64 64),(R Z189 u72 72)⟩,⟨Z1143,(R (R Z5136 u62 62) u126 126),Z1143,Z1143⟩,⟨Z1831,Z6202,Z1831,Z1831⟩,⟨(R u113 Z2602 113),(R Z6855 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4120,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1328,Z5550,Z1328,Z1328⟩,⟨(R u39 Z1993 39),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R (R u56 Z2864 56) u64 64),Z7113,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4614 u62 62) u126 126),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u124 Z1452 124),(R (R Z5777 u62 62) u126 126),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2205,Z6496,Z2205,Z2205⟩,⟨(R (R Z3232 u47 47) u64 64),Z7356,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3564,(R (R Z7479 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u84 Z1024 84),(R (R (R Z4903 u62 62) u72 72) u126 126),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6094,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2505 49),(R Z6730 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z262,Z3837,Z7701,Z262⟩,⟨Z1177,Z5418,Z1177,Z1177⟩,⟨Z1860,Z6244,Z1860,Z1860⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R Z6902 u16 16) u80 80),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z486,Z4326,Z486,Z486⟩,⟨Z1358,Z5602,Z1358,Z1358⟩,⟨(R u56 Z2042 56),Z6386,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u124 Z2975 124),Z7177,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4741 u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1487 93),Z5907,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u44 Z2246 44),Z6538,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u124 Z3297 124),(R (R Z7401 u16 16) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3617,Z7567,(R u1 Z101 1)⟩,⟨(R u84 Z1040 84),(R (R Z5000 u62 62) u126 126),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1752,Z6128,Z1752,Z1752⟩,⟨Z2522,(R Z6778 u64 64),Z2522,Z2522⟩⟩,⟨⟨(R Z299 u72 72),Z3884,(R Z7758 u64 64),(R Z299 u72 72)⟩,⟨(R u56 Z1205 56),Z5455,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1924,Z6282,Z1924,Z1924⟩,⟨Z2779,(R Z6970 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z506,Z4383,Z506,Z506⟩,⟨Z1394,Z5657,Z1394,Z1394⟩,⟨(R u45 Z2095 45),Z6420,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u124 Z3031 124),(R Z7271 u64 64),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R Z4800 u72 72),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R u29 Z1503 29),Z5984,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2314 109),Z6578,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3355,(R (R Z7419 u16 16) u80 80),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3455,(R (R Z7441 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u84 Z923 84),(R (R (R Z4836 u62 62) u72 72) u126 126),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1568 29),(R Z6027 u64 64),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2338 45),(R Z6626 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z162 u20 20),Z3688,Z7641,(R Z162 u20 20)⟩,⟨Z1119,Z5096,Z1119,Z1119⟩,⟨Z1819,(R (R Z6176 u16 16) u80 80),Z1819,Z1819⟩,⟨(R u113 Z2558 113),(R Z6828 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z365,(R (R (R Z4044 u62 62) u72 72) u126 126),Z7808,Z365⟩,⟨(R u93 Z1299 93),Z5521,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1968,(R (R Z6320 u16 16) u80 80),Z1968,Z1968⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z7072 u16 16) u80 80),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z558,Z4516,Z558,Z558⟩,⟨Z1440,(R (R Z5723 u62 62) u126 126),Z1440,Z1440⟩,⟨(R Z2184 u108 108),Z6464,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3100 124),Z7318,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3503,(R (R Z7459 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u84 Z972 84),(R Z4862 u72 72),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R (R Z1632 u16 16) u64 64),Z6064,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R Z2482 u108 108),Z6690,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R u65 Z221 65),Z3765,(R Z7684 u64 64),(R u65 Z221 65)⟩,⟨Z1147,Z5147,Z1147,Z1147⟩,⟨(R u44 Z1835 44),Z6216,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2612 113),Z6869,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4136,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1343,(R (R Z5575 u62 62) u126 126),Z1343,Z1343⟩,⟨(R (R u39 Z2001 39) u47 47),Z6352,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨Z2916,Z7124,Z2916,Z2916⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4686 u62 62) u126 126),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u84 Z1456 84),(R (R Z5788 u62 62) u126 126),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2231,Z6504,Z2231,Z2231⟩,⟨Z3242,Z7362,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3581,(R (R Z7484 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u84 Z1028 84),(R (R Z4919 u62 62) u126 126),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6102,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2509 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z281,Z3850,Z7736,Z281⟩,⟨Z1184,Z5432,Z1184,Z1184⟩,⟨Z1867,Z6252,Z1867,Z1867⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (R Z6933 u16 16) u80 80),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z492,Z4336,Z492,Z492⟩,⟨Z1365,Z5611,Z1365,Z1365⟩,⟨(R u56 Z2046 56),Z6396,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u124 Z2988 124),(R (R Z7190 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R (R (R Z4749 u62 62) u72 72) u126 126),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1491 93),Z5956,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u44 Z2253 44),Z6550,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3317,(R (R Z7406 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3632,Z7588,(R u65 Z115 65)⟩,⟨(R u93 Z1070 93),Z5015,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1760,Z6136,Z1760,Z1760⟩,⟨(R u49 Z2526 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u39 Z310 39),(R Z3976 u72 72),(R Z7767 u64 64),(R u39 Z310 39)⟩,⟨Z1215,(R (R Z5462 u62 62) u126 126),Z1215,Z1215⟩,⟨Z1940,(R Z6290 u64 64),Z1940,Z1940⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z7008 u64 64),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z510,Z4394,Z510,Z510⟩,⟨Z1402,Z5666,Z1402,Z1402⟩,⟨(R u109 Z2121 109),Z6432,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3035 124),(R Z7291 u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4804 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1527 93),Z5992,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2318 109),Z6586,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3373,(R (R Z7423 u16 16) u80 80),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3464,(R (R Z7445 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z929,(R Z4840 u72 72),Z929,Z929⟩,⟨(R u93 Z1583 93),Z6036,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2360 109),Z6658,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z167 u20 20),Z3735,Z7654,(R Z167 u20 20)⟩,⟨Z1133,(R (R Z5113 u62 62) u126 126),Z1133,Z1133⟩,⟨(R u44 Z1823 44),Z6184,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2577 49),Z6839,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z374 u16 16),Z4068,(R Z7816 u64 64),(R Z374 u16 16)⟩,⟨Z1310,(R (R Z5530 u62 62) u126 126),Z1310,Z1310⟩,⟨Z1973,(R (R Z6332 u16 16) u80 80),Z1973,Z1973⟩,⟨(R u56 Z2844 56),(R (R Z7077 u16 16) u80 80),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z562,Z4553,Z562,Z562⟩,⟨(R u84 Z1444 84),Z5738,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R Z2188 u108 108),Z6476,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7332,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3527,(R (R Z7464 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u84 Z1016 84),(R Z4869 u72 72),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1650,Z6078,Z1650,Z1650⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6698 u64 64),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z233 65),Z3797,Z7689,(R u65 Z233 65)⟩,⟨Z1158,(R (R Z5155 u62 62) u126 126),Z1158,Z1158⟩,⟨Z1845,Z6228,Z1845,Z1845⟩,⟨(R u113 Z2616 113),(R Z6880 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z460,(R (R Z4182 u62 62) u126 126),Z460,Z460⟩,⟨Z1349,(R (R Z5586 u62 62) u126 126),Z1349,Z1349⟩,⟨(R u39 Z2032 39),Z6360,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2933 113),Z7139,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z594,(R (R Z4730 u62 62) u126 126),Z594,Z594⟩,⟨(R u29 Z1468 29),(R (R Z5809 u62 62) u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2236 u108 108),Z6520,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3255,(R Z7369 u64 64),Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z87,Z3591,(R (R (R Z7488 u16 16) u64 64) u80 80),Z87⟩,⟨(R u84 Z1032 84),(R (R Z4977 u62 62) u126 126),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1733,(R (R Z6110 u16 16) u80 80),Z1733,Z1733⟩,⟨(R u113 Z2513 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z291,Z3861,Z7742,Z291⟩,⟨Z1196,Z5437,Z1196,Z1196⟩,⟨Z1871,Z6260,Z1871,Z1871⟩,⟨(R u113 Z2719 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z498,(R (R Z4364 u62 62) u126 126),Z498,Z498⟩,⟨Z1374,(R (R Z5623 u62 62) u126 126),Z1374,Z1374⟩,⟨Z2067,Z6404,Z2067,Z2067⟩,⟨(R Z3020 u60 60),(R (R Z7194 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z696 u13 13),(R Z4755 u72 72),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1495 93),Z5964,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R u44 Z2263 44) u60 60),Z6558,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨Z3323,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3642,Z7595,(R u65 Z125 65)⟩,⟨(R u93 Z1083 93),(R (R Z5027 u62 62) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1765,Z6150,Z1765,Z1765⟩,⟨(R u49 Z2530 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z3992 u72 72),Z7782,(R (R Z347 u72 72) u79 79)⟩,⟨(R u84 Z1228 84),Z5472,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1948,(R (R Z6298 u16 16) u80 80),Z1948,Z1948⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z7030 u64 64),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u15 Z519 15),Z4422,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1408,Z5679,Z1408,Z1408⟩,⟨Z2144,Z6440,Z2144,Z2144⟩,⟨Z3051,(R (R Z7296 u16 16) u80 80),Z3051,Z3051⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4813 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1532 93),Z6000,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2322 109),Z6594,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3393,(R (R Z7428 u16 16) u80 80),Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3417,(R (R (R Z7433 u16 16) u64 64) u80 80),(R u1 Z5 1)⟩,⟨(R Z905 u20 20),(R Z4819 u72 72),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1555 29),Z6014,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2328 109),Z6608,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u65 Z130 65),Z3671,(R Z7604 u64 64),(R u65 Z130 65)⟩,⟨Z1105,(R (R Z5049 u62 62) u126 126),Z1105,Z1105⟩,⟨Z1811,Z6162,Z1811,Z1811⟩,⟨(R u113 Z2551 113),Z6795,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4008 u72 72),Z7787,(R (R Z352 u79 79) u103 103)⟩,⟨(R u29 Z1255 29),(R (R Z5497 u62 62) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1957,(R (R Z6307 u16 16) u80 80),Z1957,Z1957⟩,⟨(R u39 Z2807 39),Z7059,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z536,Z4466,Z536,Z536⟩,⟨Z1414,(R (R Z5700 u62 62) u126 126),Z1414,Z1414⟩,⟨Z2170,Z6450,Z2170,Z2170⟩,⟨(R u124 Z3085 124),(R (R Z7302 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3491,(R (R Z7451 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z959 u20 20),(R Z4849 u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1606,Z6048,Z1606,Z1606⟩,⟨(R u109 Z2411 109),Z6668,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z182,Z3756,Z7661,Z182⟩,⟨Z1139,(R (R Z5125 u62 62) u126 126),Z1139,Z1139⟩,⟨Z1828,Z6194,Z1828,Z1828⟩,⟨(R u49 Z2589 49),Z6848,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4114 u62 62) u126 126),(R Z7841 u64 64),(R Z379 u16 16)⟩,⟨Z1323,Z5545,Z1323,Z1323⟩,⟨(R u39 Z1984 39),(R (R Z6342 u16 16) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u56 Z2853 56),Z7089,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z568,(R (R Z4582 u62 62) u126 126),Z568,Z568⟩,⟨(R u124 Z1449 124),(R (R Z5759 u62 62) u126 126),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u44 Z2198 44),Z6488,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7345,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3540,(R (R Z7475 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u84 Z1021 84),(R Z4888 u72 72),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1657 u80 80),Z6088,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2496 49),(R Z6708 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z256,Z3826,Z7697,Z256⟩,⟨Z1170,(R (R Z5181 u62 62) u126 126),Z1170,Z1170⟩,⟨Z1854,Z6238,Z1854,Z1854⟩,⟨(R u56 Z2640 56),Z6891,(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z478,Z4316,Z478,Z478⟩,⟨Z1355,Z5598,Z1355,Z1355⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6378,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R (R Z2969 u60 60) u62 62),Z7150,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4738 u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1484 93),(R (R Z5855 u62 62) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2241,(R Z6530 u64 64),Z2241,Z2241⟩,⟨Z3261,(R (R Z7398 u16 16) u80 80),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3614,Z7537,(R u1 Z92 1)⟩,⟨(R u84 Z1037 84),Z4991,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1749,Z6120,Z1749,Z1749⟩,⟨(R u113 Z2518 113),Z6771,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3881,(R Z7747 u64 64),(R Z296 u72 72)⟩,⟨Z1201,(R (R Z5452 u62 62) u126 126),Z1201,Z1201⟩,⟨(R u109 Z1906 109),Z6276,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2750 56),(R (R Z6944 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z503,Z4378,Z503,Z503⟩,⟨Z1389,(R (R Z5652 u62 62) u126 126),Z1389,Z1389⟩,⟨(R (R Z2082 u72 72) u120 120),Z6414,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u124 Z3028 124),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z721 u80 80),(R (R (R Z4766 u62 62) u72 72) u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1500,Z5976,Z1500,Z1500⟩,⟨(R u45 Z2299 45),(R Z6568 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3339,(R (R Z7415 u16 16) u80 80),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3451,(R (R Z7438 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R u84 Z920 84),(R Z4827 u72 72),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z6022,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u45 Z2333 45),Z6618,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z148,Z3682,(R Z7622 u64 64),Z148⟩,⟨Z1111,Z5092,Z1111,Z1111⟩,⟨Z1815,Z6170,Z1815,Z1815⟩,⟨(R u113 Z2555 113),Z6809,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z359,(R Z4016 u72 72),Z7803,Z359⟩,⟨(R u93 Z1287 93),(R (R Z5508 u62 62) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1963,(R (R Z6314 u16 16) u80 80),Z1963,Z1963⟩,⟨(R Z2835 u120 120),(R (R Z7069 u16 16) u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z547,(R (R Z4506 u62 62) u126 126),Z547,Z547⟩,⟨(R (R Z1437 u20 20) u60 60),Z5716,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2180,Z6458,Z2180,Z2180⟩,⟨(R u124 Z3093 124),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3498,(R (R Z7456 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R u84 Z969 84),(R Z4858 u72 72),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6056,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6678,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z194,Z3762,Z7673,Z194⟩,⟨Z1144,Z5139,Z1144,Z1144⟩,⟨(R u44 Z1832 44),Z6204,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2603 113),Z6857,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4130,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1330,(R (R Z5557 u62 62) u126 126),Z1330,Z1330⟩,⟨(R u39 Z1996 39),(R (R (R Z6347 u16 16) u64 64) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R u56 Z2865 56) u64 64),Z7114,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u44 Z575 44),(R (R Z4616 u62 62) u126 126),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u84 Z1453 84),Z5778,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2209,Z6498,Z2209,Z2209⟩,⟨(R (R Z3234 u47 47) u64 64),Z7357,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3566,(R (R Z7480 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R u84 Z1025 84),Z4909,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6096,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2506 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z263,Z3841,(R Z7711 u64 64),Z263⟩,⟨Z1180,Z5420,Z1180,Z1180⟩,⟨Z1863,Z6246,Z1863,Z1863⟩,⟨(R u84 Z2664 84),(R (R Z6917 u16 16) u80 80),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z488,Z4330,Z488,Z488⟩,⟨Z1359,(R (R Z5606 u62 62) u126 126),Z1359,Z1359⟩,⟨Z2043,Z6388,Z2043,Z2043⟩,⟨(R u124 Z2976 124),(R Z7187 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4742 u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1488 93),Z5935,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u44 Z2247 44),Z6540,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3300,(R (R Z7402 u16 16) u80 80),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3618,Z7576,(R u1 Z102 1)⟩,⟨(R u84 Z1041 84),Z5003,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1755,Z6130,Z1755,Z1755⟩,⟨(R u49 Z2523 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z300,Z3885,Z7760,Z300⟩,⟨Z1209,Z5457,Z1209,Z1209⟩,⟨Z1931,Z6284,Z1931,Z1931⟩,⟨(R (R Z2781 u120 120) u126 126),Z6974,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z507,Z4384,Z507,Z507⟩,⟨Z1395,Z5658,Z1395,Z1395⟩,⟨(R u109 Z2110 109),Z6426,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3032 124),Z7278,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R Z4801 u72 72),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u29 Z1505 29),Z5986,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2315 109),Z6580,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3357,(R (R Z7420 u16 16) u80 80),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3460,(R (R Z7442 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u84 Z924 84),(R Z4837 u72 72),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z6028 u64 64),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u109 Z2356 109),(R Z6628 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z164 u20 20),Z3726,(R Z7642 u64 64),(R Z164 u20 20)⟩,⟨Z1121,(R (R Z5100 u62 62) u126 126),Z1121,Z1121⟩,⟨(R u44 Z1820 44),Z6178,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2574,Z6831,Z2574,Z2574⟩⟩,⟨⟨Z366,Z4050,Z7809,Z366⟩,⟨Z1304,Z5522,Z1304,Z1304⟩,⟨Z1969,(R (R Z6326 u16 16) u80 80),Z1969,Z1969⟩,⟨(R Z2839 u103 103),(R (R Z7073 u16 16) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z4546 u62 62) u126 126),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u84 Z1441 84),Z5724,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R Z2185 u108 108),Z6470,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7320,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3505,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u1 Z37 1)⟩,⟨Z979,(R Z4863 u72 72),Z979,Z979⟩,⟨Z1637,Z6066,Z1637,Z1637⟩,⟨(R (R Z2483 u80 80) u108 108),Z6692,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z226 65),Z3767,(R Z7686 u64 64),(R u65 Z226 65)⟩,⟨Z1148,Z5148,Z1148,Z1148⟩,⟨(R u44 Z1836 44),Z6218,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2613 113),(R Z6873 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4138,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1345,Z5576,Z1345,Z1345⟩,⟨(R (R u39 Z2002 39) u47 47),Z6354,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u113 Z2921 113),Z7128,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4688 u62 62) u126 126),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u124 (R u84 Z1457 84) 124),(R (R Z5800 u62 62) u126 126),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨Z2232,Z6512,Z2232,Z2232⟩,⟨Z3244,Z7364,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3582,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z69 65)⟩,⟨(R u84 Z1029 84),Z4954,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1712,Z6104,Z1712,Z1712⟩,⟨(R u113 Z2510 113),Z6759,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z282,Z3854,Z7737,Z282⟩,⟨Z1192,Z5433,Z1192,Z1192⟩,⟨(R Z1868 u108 108),Z6254,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2682 49),(R (R Z6934 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z495,Z4341,Z495,Z495⟩,⟨Z1368,(R (R Z5615 u62 62) u126 126),Z1368,Z1368⟩,⟨(R u56 Z2047 56),(R Z6398 u64 64),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z2997 u126 126),(R (R Z7191 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R Z4750 u72 72),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u93 Z1492 93),Z5958,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u44 Z2255 44),Z6552,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3318,(R (R Z7407 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3633,Z7589,(R u65 Z116 65)⟩,⟨(R u93 Z1076 93),(R (R Z5019 u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1761,Z6138,Z1761,Z1761⟩,⟨(R u49 Z2527 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u15 Z314 15),(R Z3980 u72 72),Z7770,(R u15 Z314 15)⟩,⟨(R u56 Z1216 56),Z5463,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1942,(R Z6292 u64 64),Z1942,Z1942⟩,⟨(R Z2785 u126 126),Z7010,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z511,(R (R Z4414 u62 62) u126 126),Z511,Z511⟩,⟨Z1403,(R (R Z5670 u62 62) u126 126),Z1403,Z1403⟩,⟨(R u109 Z2122 109),Z6434,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3037,(R (R Z7293 u16 16) u80 80),Z3037,Z3037⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4806 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1528 93),Z5994,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2319 109),Z6588,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3375,(R (R Z7424 u16 16) u80 80),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3465,(R (R Z7447 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z934,(R Z4842 u72 72),Z934,Z934⟩,⟨(R u93 Z1590 93),Z6038,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2362 109),Z6660,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3737,Z7655,(R u84 Z175 84)⟩,⟨Z1134,Z5114,Z1134,Z1134⟩,⟨Z1824,Z6186,Z1824,Z1824⟩,⟨(R u49 Z2578 49),Z6840,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z375 u16 16),Z4070,Z7833,(R Z375 u16 16)⟩,⟨Z1316,Z5533,Z1316,Z1316⟩,⟨Z1974,(R (R Z6334 u16 16) u80 80),Z1974,Z1974⟩,⟨(R u56 Z2846 56),(R (R Z7078 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z563 u79 79),Z4556,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1445,(R (R Z5741 u62 62) u126 126),Z1445,Z1445⟩,⟨Z2189,Z6478,Z2189,Z2189⟩,⟨Z3105,Z7334,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3528,(R (R Z7465 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u84 Z1017 84),(R Z4871 u72 72),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1653 u80 80),Z6080,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6700 u64 64),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z239 65),Z3799,Z7691,(R u65 Z239 65)⟩,⟨Z1160,Z5156,Z1160,Z1160⟩,⟨Z1847,(R Z6230 u64 64),Z1847,Z1847⟩,⟨(R u113 Z2617 113),(R Z6882 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z466,(R (R Z4184 u62 62) u126 126),Z466,Z466⟩,⟨Z1350,Z5588,Z1350,Z1350⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6362,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u113 Z2934 113),Z7141,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z599,(R (R Z4732 u62 62) u126 126),Z599,Z599⟩,⟨(R u29 Z1470 29),(R (R Z5816 u62 62) u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2237 u108 108),Z6522,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3257,Z7375,Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z88,Z3594,Z7491,Z88⟩,⟨(R u84 Z1033 84),Z4978,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1734,(R (R Z6112 u16 16) u80 80),Z1734,Z1734⟩,⟨(R u113 Z2514 113),Z6766,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z292,Z3866,Z7743,Z292⟩,⟨Z1197,(R (R Z5441 u62 62) u126 126),Z1197,Z1197⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6262,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2726 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z499,Z4366,Z499,Z499⟩,⟨Z1377,Z5637,Z1377,Z1377⟩,⟨(R (R Z2078 u72 72) u103 103),Z6406,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R Z3022 u60 60),(R (R Z7196 u16 16) u80 80),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z714,(R Z4756 u72 72),Z714,Z714⟩,⟨(R u93 Z1496 93),Z5968,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R u44 Z2265 44) u60 60),Z6560,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3324,(R (R Z7411 u16 16) u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3644,(R Z7596 u64 64),(R u65 Z126 65)⟩,⟨(R u93 Z1088 93),(R (R Z5040 u62 62) u126 126),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u39 Z1770 39),Z6152,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2531 49),(R (R Z6789 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R Z3994 u72 72),Z7783,(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1229,Z5474,Z1229,Z1229⟩,⟨Z1951,(R (R Z6300 u16 16) u80 80),Z1951,Z1951⟩,⟨(R u56 Z2796 56),(R Z7035 u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z522,Z4426,Z522,Z522⟩,⟨Z1409,(R (R Z5691 u62 62) u126 126),Z1409,Z1409⟩,⟨(R u44 Z2150 44),Z6442,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 Z3079 124),(R (R Z7297 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4814 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1534 93),Z6006,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2323 109),Z6596,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3395,(R (R Z7429 u16 16) u80 80),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3422,(R (R Z7434 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R Z906 u20 20),(R Z4820 u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z6016,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨Z2329,Z6612,Z2329,Z2329⟩⟩,⟨⟨Z139,Z3672,Z7606,Z139⟩,⟨Z1106,(R (R Z5056 u62 62) u126 126),Z1106,Z1106⟩,⟨(R Z1812 u103 103),Z6164,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2552 113),Z6801,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z354,(R Z4010 u72 72),(R Z7793 u64 64),Z354⟩,⟨(R u29 Z1266 29),Z5498,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1960,(R (R Z6308 u16 16) u80 80),Z1960,Z1960⟩,⟨Z2828,Z7066,Z2828,Z2828⟩⟩,⟨⟨Z541,Z4470,Z541,Z541⟩,⟨Z1416,(R (R Z5707 u62 62) u126 126),Z1416,Z1416⟩,⟨Z2171,Z6452,Z2171,Z2171⟩,⟨(R u124 Z3087 124),(R (R Z7303 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3493,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z29 65)⟩,⟨(R Z960 u20 20),(R Z4850 u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1617,Z6050,Z1617,Z1617⟩,⟨(R u109 Z2420 109),(R Z6670 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3758,Z7662,(R u84 Z183 84)⟩,⟨Z1140,Z5127,Z1140,Z1140⟩,⟨(R u44 Z1829 44),Z6198,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u49 Z2590 49),Z6850,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4116 u62 62) u126 126),(R Z7842 u64 64),(R u1 Z408 1)⟩,⟨Z1325,Z5546,Z1325,Z1325⟩,⟨(R u39 Z1987 39),(R (R Z6343 u16 16) u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u56 Z2856 56),Z7091,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4584 u62 62) u126 126),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u84 Z1450 84),Z5760,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u44 Z2199 44),(R Z6490 u64 64),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7352 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3542,(R (R Z7477 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R u84 Z1022 84),(R (R (R Z4892 u62 62) u72 72) u126 126),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1658 u80 80),Z6090,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2497 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z259,Z3829,Z7699,Z259⟩,⟨Z1172,(R (R Z5185 u62 62) u126 126),Z1172,Z1172⟩,⟨Z1856,Z6240,Z1856,Z1856⟩,⟨(R (R Z2652 u20 20) u60 60),Z6892,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z481,Z4318,Z481,Z481⟩,⟨Z1356,Z5599,Z1356,Z1356⟩,⟨(R u39 Z2039 39),Z6382,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R Z2970 u60 60),(R Z7151 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4739 u72 72),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1485 93),(R (R Z5862 u62 62) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u44 Z2243 44),Z6534,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3263,(R (R Z7399 u16 16) u80 80),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3615,(R Z7538 u64 64),(R u1 Z99 1)⟩,⟨(R u84 Z1038 84),Z4992,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1750,Z6122,Z1750,Z1750⟩,⟨(R u113 Z2519 113),Z6773,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3882,Z7754,(R Z297 u72 72)⟩,⟨Z1203,Z5453,Z1203,Z1203⟩,⟨(R u109 Z1917 109),Z6278,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2759 u62 62),(R (R (R Z6945 u16 16) u64 64) u80 80),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z504,Z4381,Z504,Z504⟩,⟨Z1392,Z5654,Z1392,Z1392⟩,⟨(R u45 Z2084 45),Z6416,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3029 124),Z7244,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z722,(R Z4767 u72 72),Z722,Z722⟩,⟨(R u29 Z1501 29),Z5978,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z6570,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z3351,(R (R Z7417 u16 16) u80 80),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3452,(R (R Z7439 u16 16) u80 80),(R u1 Z12 1)⟩,⟨(R u84 Z921 84),(R Z4828 u72 72),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1566 29),Z6024,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2334 45),Z6620,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z152,Z3684,Z7633,Z152⟩,⟨Z1114,Z5093,Z1114,Z1114⟩,⟨(R Z1817 u103 103),Z6172,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2556 113),Z6813,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z360,(R Z4028 u72 72),Z7804,Z360⟩,⟨(R u93 Z1292 93),Z5514,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1966,(R (R Z6316 u16 16) u80 80),Z1966,Z1966⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7070 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z548,Z4510,Z548,Z548⟩,⟨(R (R Z1438 u20 20) u60 60),Z5718,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2182,Z6460,Z2182,Z2182⟩,⟨(R u124 Z3096 124),Z7310,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3500,(R (R Z7457 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u84 Z970 84),(R Z4859 u72 72),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6058,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2469,Z6680,Z2469,Z2469⟩⟩,⟨⟨(R u1 Z195 1),Z3763,Z7674,(R u1 Z195 1)⟩,⟨Z1145,Z5141,Z1145,Z1145⟩,⟨(R u44 Z1833 44),Z6210,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2604 113),Z6858,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4132,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1336,Z5558,Z1336,Z1336⟩,⟨(R (R u39 Z1998 39) u47 47),(R (R (R Z6348 u16 16) u64 64) u80 80),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7117 u64 64),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z579,(R (R Z4666 u62 62) u126 126),Z579,Z579⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R Z5781 u62 62) u126 126),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨Z2229,Z6500,Z2229,Z2229⟩,⟨(R (R Z3235 u47 47) u64 64),Z7360,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3574,(R (R Z7481 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u84 Z1026 84),Z4911,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6098 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2507 113),(R Z6747 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z267,Z3843,Z7733,Z267⟩,⟨Z1181,Z5426,Z1181,Z1181⟩,⟨(R Z1865 u108 108),Z6248,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u124 Z2668 124),(R Z6931 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z489,Z4332,Z489,Z489⟩,⟨Z1360,Z5607,Z1360,Z1360⟩,⟨(R u56 Z2044 56),Z6390,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u124 Z2986 124),(R (R Z7188 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4744 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1489 93),Z5939,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u44 Z2249 44),Z6546,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u124 Z3309 124),(R (R Z7403 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3619,(R Z7577 u64 64),(R u1 Z103 1)⟩,⟨(R u29 Z1044 29),(R (R Z5010 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1756,Z6132,Z1756,Z1756⟩,⟨(R u49 Z2524 49),(R (R Z6781 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3886,(R Z7762 u64 64),(R u15 Z308 15)⟩,⟨(R u56 Z1210 56),Z5458,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1936,Z6286,Z1936,Z1936⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6981 u64 64),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z508,Z4386,Z508,Z508⟩,⟨Z1396,(R (R Z5661 u62 62) u126 126),Z1396,Z1396⟩,⟨(R u109 Z2115 109),Z6428,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3033 124),(R Z7286 u64 64),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R Z4802 u72 72),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨(R u29 Z1506 29),Z5988,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2316 109),Z6582,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3359,(R (R Z7421 u16 16) u80 80),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3462,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z21 65)⟩,⟨Z926,(R Z4838 u72 72),Z926,Z926⟩,⟨(R u93 Z1580 93),Z6030,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2357 109),Z6654,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z165 u20 20),Z3729,Z7643,(R Z165 u20 20)⟩,⟨Z1124,Z5101,Z1124,Z1124⟩,⟨Z1821,Z6180,Z1821,Z1821⟩,⟨Z2575,Z6835,Z2575,Z2575⟩⟩,⟨⟨Z369,Z4062,(R Z7811 u64 64),Z369⟩,⟨Z1307,Z5526,Z1307,Z1307⟩,⟨Z1971,(R (R Z6328 u16 16) u80 80),Z1971,Z1971⟩,⟨(R u56 Z2841 56),(R (R Z7074 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z560 u79 79),(R (R Z4548 u62 62) u126 126),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1442,(R (R Z5736 u62 62) u126 126),Z1442,Z1442⟩,⟨(R Z2186 u108 108),Z6472,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7322,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3506,(R (R Z7462 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z980,(R (R (R Z4866 u62 62) u72 72) u126 126),Z980,Z980⟩,⟨Z1641,Z6068,Z1641,Z1641⟩,⟨(R (R Z2484 u80 80) u108 108),Z6694,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z227 65),Z3793,(R Z7687 u64 64),(R u65 Z227 65)⟩,⟨Z1154,Z5150,Z1154,Z1154⟩,⟨Z1837,Z6220,Z1837,Z1837⟩,⟨(R u113 Z2614 113),Z6875,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z455,Z4142,Z455,Z455⟩,⟨Z1347,(R (R Z5579 u62 62) u126 126),Z1347,Z1347⟩,⟨Z2030,Z6356,Z2030,Z2030⟩,⟨(R u113 Z2927 113),Z7131,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4702 u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u124 Z1458 124),Z5801,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2233,Z6516,Z2233,Z2233⟩,⟨Z3245,Z7365,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3585,(R (R Z7486 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u84 Z1030 84),Z4955,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1723,Z6106,Z1723,Z1723⟩,⟨(R u113 Z2511 113),Z6760,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z283,Z3855,Z7738,Z283⟩,⟨Z1193,Z5434,Z1193,Z1193⟩,⟨(R Z1869 u108 108),Z6256,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2708 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z496,Z4346,Z496,Z496⟩,⟨Z1369,Z5616,Z1369,Z1369⟩,⟨(R u56 Z2049 56),(R Z6400 u64 64),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z2999,(R (R Z7192 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R Z4753 u72 72),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 Z1493 93),Z5960,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u44 Z2257 44),Z6554,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3319,(R (R Z7408 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3639,Z7591,(R u65 Z117 65)⟩,⟨(R u93 Z1077 93),Z5020,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1762,Z6146,Z1762,Z1762⟩,⟨(R u49 Z2528 49),(R (R Z6785 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u39 Z316 39),(R Z3990 u72 72),Z7774,(R u39 Z316 39)⟩,⟨(R u56 Z1217 56),Z5464,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1943,(R (R Z6294 u16 16) u80 80),Z1943,Z1943⟩,⟨(R (R Z2786 u120 120) u126 126),Z7011,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z512,(R (R Z4416 u62 62) u126 126),Z512,Z512⟩,⟨Z1406,Z5671,Z1406,Z1406⟩,⟨Z2133,Z6436,Z2133,Z2133⟩,⟨Z3042,(R (R Z7294 u16 16) u80 80),Z3042,Z3042⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4811 u62 62) u72 72) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1529 93),Z5996,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2320 109),Z6590,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3378,(R (R Z7425 u16 16) u80 80),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3467,(R (R Z7448 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z936,(R Z4843 u72 72),Z936,Z936⟩,⟨(R u93 Z1592 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2364 109),Z6662,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z176,Z3738,Z7656,Z176⟩,⟨Z1135,Z5117,Z1135,Z1135⟩,⟨Z1825,Z6188,Z1825,Z1825⟩,⟨(R u49 Z2579 49),Z6842,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z376,Z4074,Z7834,Z376⟩,⟨Z1318,Z5537,Z1318,Z1318⟩,⟨Z1975,(R (R Z6336 u16 16) u80 80),Z1975,Z1975⟩,⟨(R u56 Z2847 56),(R (R Z7079 u16 16) u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z564 u79 79),Z4564,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u124 Z1446 124),(R (R Z5745 u62 62) u126 126),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u44 Z2191 44),Z6480,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7341,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3531,(R (R Z7466 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u84 Z1018 84),(R (R (R Z4874 u62 62) u72 72) u126 126),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1654,Z6082,Z1654,Z1654⟩,⟨(R u49 Z2490 49),Z6702,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z244,Z3800,Z7693,Z244⟩,⟨Z1165,Z5158,Z1165,Z1165⟩,⟨Z1848,(R Z6232 u64 64),Z1848,Z1848⟩,⟨Z2626,(R Z6883 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z471,Z4186,Z471,Z471⟩,⟨Z1352,Z5589,Z1352,Z1352⟩,⟨(R u39 Z2034 39),Z6364,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u113 Z2939 113),Z7143,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z605,(R Z4733 u72 72),Z605,Z605⟩,⟨(R u29 Z1474 29),(R (R Z5841 u62 62) u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2238 u108 108),Z6524,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3258,(R Z7376 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3595,(R Z7511 u64 64),(R u1 Z89 1)⟩,⟨(R u84 Z1034 84),Z4981,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1735,Z6114,Z1735,Z1735⟩,⟨(R u113 Z2515 113),Z6767,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z293,Z3868,Z7744,Z293⟩,⟨Z1198,Z5442,Z1198,Z1198⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6264,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2731,(R (R Z6940 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z500,Z4368,Z500,Z500⟩,⟨Z1380,Z5638,Z1380,Z1380⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6408,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R Z3023 u60 60),(R (R Z7197 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4757 u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1497 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R u44 Z2266 44) u60 60),Z6562,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3325,(R (R Z7412 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3647,Z7599,(R u65 Z127 65)⟩,⟨Z1095,Z5041,Z1095,Z1095⟩,⟨Z1789,Z6154,Z1789,Z1789⟩,⟨(R u49 Z2532 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z3996 u72 72),Z7784,(R (R Z349 u72 72) u103 103)⟩,⟨(R u84 Z1232 84),(R (R Z5479 u62 62) u126 126),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1953,(R (R Z6302 u16 16) u80 80),Z1953,Z1953⟩,⟨(R u56 (R u39 Z2797 39) 56),(R (R Z7038 u16 16) u80 80),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u15 Z524 15),Z4430,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1410,Z5692,Z1410,Z1410⟩,⟨(R u44 Z2151 44),Z6444,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z3080 124),(R (R Z7298 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4815 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1552 u126 126),Z6008,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2324 109),(R Z6598 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3399,(R (R Z7430 u16 16) u80 80),Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3427,(R (R Z7435 u16 16) u80 80),(R u1 Z9 1)⟩,⟨(R Z907 u20 20),(R (R (R Z4824 u62 62) u72 72) u126 126),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1557 29),Z6018,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2330 45),Z6614,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z141,Z3675,(R Z7611 u64 64),Z141⟩,⟨Z1107,Z5089,Z1107,Z1107⟩,⟨(R Z1813 u103 103),(R Z6166 u64 64),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2553 113),Z6803,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z356,(R Z4012 u72 72),(R Z7795 u64 64),Z356⟩,⟨(R u93 Z1281 93),(R (R Z5501 u62 62) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1961,(R (R Z6310 u16 16) u80 80),Z1961,Z1961⟩,⟨Z2831,(R Z7067 u64 64),Z2831,Z2831⟩⟩,⟨⟨Z542,Z4474,Z542,Z542⟩,⟨Z1419,Z5712,Z1419,Z1419⟩,⟨Z2172,Z6454,Z2172,Z2172⟩,⟨(R u124 Z3089 124),(R (R Z7304 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3495,(R (R Z7453 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R u84 Z967 84),(R Z4852 u72 72),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1627 u16 16),Z6052,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R (R Z2433 u79 79) u103 103),Z6674,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩⟩,⟨⟨(R u84 Z187 84),Z3759,Z7663,(R u84 Z187 84)⟩,⟨Z1142,Z5133,Z1142,Z1142⟩,⟨Z1830,Z6200,Z1830,Z1830⟩,⟨(R u49 Z2591 49),Z6851,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z429 u13 13),Z4118,(R Z7845 u64 64),(R Z429 u13 13)⟩,⟨Z1327,(R (R Z5549 u62 62) u126 126),Z1327,Z1327⟩,⟨(R u39 Z1989 39),(R (R Z6344 u16 16) u80 80),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u56 Z2859 56),Z7099,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z573,Z4588,Z573,Z573⟩,⟨Z1451,(R (R Z5772 u62 62) u126 126),Z1451,Z1451⟩,⟨Z2204,Z6494,Z2204,Z2204⟩,⟨Z3211,Z7353,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3543,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z63 65)⟩,⟨(R u84 Z1023 84),(R (R (R Z4896 u62 62) u72 72) u126 126),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6092,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2499 49),Z6729,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z261,Z3830,Z7700,Z261⟩,⟨Z1173,(R (R Z5192 u62 62) u126 126),Z1173,Z1173⟩,⟨Z1857,Z6242,Z1857,Z1857⟩,⟨(R u124 Z2662 124),Z6895,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z483,Z4322,Z483,Z483⟩,⟨Z1357,Z5601,Z1357,Z1357⟩,⟨(R u56 (R u39 Z2040 39) 56),Z6384,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R Z7173 u16 16) u80 80),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z4740 u72 72),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1486 93),(R (R Z5868 u62 62) u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u44 Z2244 44),Z6536,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u124 Z3296 124),(R (R Z7400 u16 16) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3616,(R Z7556 u64 64),(R u1 Z100 1)⟩,⟨(R u84 Z1039 84),Z4996,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1751,Z6126,Z1751,Z1751⟩,⟨(R u113 Z2521 113),Z6774,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z298,Z3883,Z7757,Z298⟩,⟨Z1204,Z5454,Z1204,Z1204⟩,⟨(R Z1920 u103 103),Z6280,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2770,(R Z6958 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z505,Z4382,Z505,Z505⟩,⟨Z1393,Z5656,Z1393,Z1393⟩,⟨(R u45 Z2090 45),Z6418,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u124 Z3030 124),(R Z7264 u64 64),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R Z4799 u72 72),(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u29 Z1502 29),Z5980,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2313 109),Z6572,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3352,(R (R Z7418 u16 16) u80 80),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3454,(R (R Z7440 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u84 Z922 84),(R Z4831 u72 72),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z6026 u64 64),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u45 Z2336 45),Z6624,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z159,Z3686,Z7634,Z159⟩,⟨Z1118,Z5095,Z1118,Z1118⟩,⟨Z1818,(R (R Z6174 u16 16) u80 80),Z1818,Z1818⟩,⟨(R u113 Z2557 113),(R Z6817 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z363,(R (R (R Z4042 u62 62) u72 72) u126 126),(R Z7807 u64 64),Z363⟩,⟨(R u93 Z1293 93),(R (R Z5519 u62 62) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1967,(R (R Z6318 u16 16) u80 80),Z1967,Z1967⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z7071 u16 16) u80 80),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z554,Z4514,Z554,Z554⟩,⟨(R (R Z1439 u20 20) u60 60),Z5720,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R Z2183 u108 108),Z6462,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7311,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩,⟨⟨⟨Z35,Z3501,(R (R Z7458 u16 16) u80 80),Z35⟩,⟨(R u84 Z971 84),(R Z4861 u72 72),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6062,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨Z2475,(R Z6688 u64 64),Z2475,Z2475⟩⟩,⟨⟨(R Z218 u13 13),Z3764,Z7678,(R Z218 u13 13)⟩,⟨Z1146,(R (R Z5146 u62 62) u126 126),Z1146,Z1146⟩,⟨Z1834,Z6212,Z1834,Z1834⟩,⟨(R u113 Z2605 113),(R Z6862 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4134,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1341,(R (R Z5570 u62 62) u126 126),Z1341,Z1341⟩,⟨(R (R u39 Z1999 39) u47 47),Z6350,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u49 Z2895 49),Z7120,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4668 u62 62) u126 126),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u124 Z1455 124),Z5782,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2230,Z6502,Z2230,Z2230⟩,⟨(R Z3237 u47 47),(R Z7361 u64 64),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3575,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z67 65)⟩,⟨(R u84 Z1027 84),Z4916,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6100 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2508 113),Z6748,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z270,Z3847,Z7735,Z270⟩,⟨Z1183,(R (R Z5429 u62 62) u126 126),Z1183,Z1183⟩,⟨(R Z1866 u108 108),Z6250,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u124 (R u84 Z2669 84) 124),(R (R Z6932 u16 16) u80 80),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z491,Z4334,Z491,Z491⟩,⟨Z1362,Z5610,Z1362,Z1362⟩,⟨Z2045,Z6392,Z2045,Z2045⟩,⟨(R u124 Z2987 124),(R (R Z7189 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z671,(R Z4745 u72 72),Z671,Z671⟩,⟨(R u93 Z1490 93),Z5954,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u44 Z2251 44),Z6548,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R (R Z3314 u120 120) u126 126),(R (R Z7405 u16 16) u80 80),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3620,Z7578,(R u1 Z104 1)⟩,⟨Z1065,Z5014,Z1065,Z1065⟩,⟨Z1759,Z6134,Z1759,Z1759⟩,⟨(R u49 Z2525 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R Z3974 u72 72),Z7764,(R u39 (R u15 Z309 15) 39)⟩,⟨(R u56 Z1211 56),Z5459,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1937,Z6288,Z1937,Z1937⟩,⟨(R Z2783 u120 120),Z6992,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z509,Z4388,Z509,Z509⟩,⟨Z1400,Z5662,Z1400,Z1400⟩,⟨(R u109 Z2116 109),Z6430,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3034 124),(R Z7289 u64 64),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),(R Z4803 u72 72),(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u29 Z1508 29),Z5990,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2317 109),Z6584,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3366,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3366,Z3366⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3463,(R (R Z7444 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z927,(R Z4839 u72 72),Z927,Z927⟩,⟨(R u93 Z1581 93),Z6034,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2359 109),Z6656,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z166 u20 20),Z3733,(R Z7651 u64 64),(R Z166 u20 20)⟩,⟨Z1128,Z5103,Z1128,Z1128⟩,⟨Z1822,Z6182,Z1822,Z1822⟩,⟨(R u49 Z2576 49),(R Z6838 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z372,Z4064,(R Z7814 u64 64),Z372⟩,⟨Z1309,Z5527,Z1309,Z1309⟩,⟨Z1972,(R (R Z6330 u16 16) u80 80),Z1972,Z1972⟩,⟨(R u56 Z2843 56),(R (R Z7076 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z561 u79 79),Z4550,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u124 Z1443 124),Z5737,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2187,Z6474,Z2187,Z2187⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7323,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3517,(R (R Z7463 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z988,(R Z4867 u72 72),Z988,Z988⟩,⟨Z1643,Z6070,Z1643,Z1643⟩,⟨(R Z2485 u80 80),Z6696,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u65 Z232 65),Z3794,Z7688,(R u65 Z232 65)⟩,⟨Z1155,Z5151,Z1155,Z1155⟩,⟨(R u44 Z1838 44),Z6224,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2615 113),(R Z6877 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z459,Z4156,Z459,Z459⟩,⟨Z1348,Z5580,Z1348,Z1348⟩,⟨(R u39 Z2031 39),Z6358,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u113 Z2928 113),(R Z7136 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z593,(R (R Z4704 u62 62) u126 126),Z593,Z593⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (R Z5805 u62 62) u126 126),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨Z2235,Z6518,Z2235,Z2235⟩,⟨Z3246,Z7366,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3589,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z71 65)⟩,⟨(R u84 Z1031 84),(R (R Z4964 u62 62) u126 126),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1729,Z6108,Z1729,Z1729⟩,⟨(R u113 Z2512 113),(R Z6763 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z290,Z3857,(R Z7740 u64 64),Z290⟩,⟨Z1195,Z5436,Z1195,Z1195⟩,⟨(R Z1870 u108 108),Z6258,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2713 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z497,(R (R Z4362 u62 62) u126 126),Z497,Z497⟩,⟨Z1370,Z5618,Z1370,Z1370⟩,⟨(R u56 Z2050 56),Z6402,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3018,(R (R Z7193 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R Z4754 u72 72),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u93 Z1494 93),Z5962,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u44 Z2260 44),Z6556,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3320,(R (R Z7409 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3641,Z7592,(R u65 Z118 65)⟩,⟨(R u93 Z1082 93),Z5022,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1763,Z6148,Z1763,Z1763⟩,⟨(R u49 Z2529 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R Z3991 u72 72),(R Z7775 u64 64),(R u39 (R u15 Z320 15) 39)⟩,⟨(R u56 Z1221 56),(R (R Z5471 u62 62) u126 126),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1946,(R (R Z6296 u16 16) u80 80),Z1946,Z1946⟩,⟨Z2787,(R Z7026 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u15 Z518 15),Z4420,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1407,(R (R Z5678 u62 62) u126 126),Z1407,Z1407⟩,⟨Z2136,Z6438,Z2136,Z2136⟩,⟨Z3044,(R (R Z7295 u16 16) u80 80),Z3044,Z3044⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4812 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1531 93),Z5998,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2321 109),Z6592,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3392,(R (R Z7426 u16 16) u80 80),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3488,(R (R Z7449 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z957 u20 20),(R (R (R Z4847 u62 62) u72 72) u126 126),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1594 93),(R (R Z6044 u16 16) u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2381 u126 126),Z6664,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨(R u84 Z177 84),Z3739,Z7658,(R u84 Z177 84)⟩,⟨Z1137,Z5118,Z1137,Z1137⟩,⟨(R u44 Z1826 44),Z6190,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2587 49),Z6843,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z377 u16 16),Z4078,(R Z7836 u64 64),(R Z377 u16 16)⟩,⟨Z1321,(R (R Z5540 u62 62) u126 126),Z1321,Z1321⟩,⟨Z1976,(R (R Z6338 u16 16) u80 80),Z1976,Z1976⟩,⟨(R u56 Z2850 56),(R (R Z7080 u16 16) u80 80),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z565,Z4568,Z565,Z565⟩,⟨(R u84 Z1447 84),Z5746,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u44 Z2192 44),Z6484,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7342 u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3536,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u1 Z43 1)⟩,⟨(R u84 Z1019 84),(R Z4875 u72 72),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1655 u80 80),Z6084,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2492 49),Z6704,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z247,Z3813,Z7695,Z247⟩,⟨Z1167,(R (R Z5163 u62 62) u126 126),Z1167,Z1167⟩,⟨Z1850,(R (R Z6234 u16 16) u80 80),Z1850,Z1850⟩,⟨Z2628,Z6884,Z2628,Z2628⟩⟩,⟨⟨Z472,Z4188,Z472,Z472⟩,⟨Z1353,Z5592,Z1353,Z1353⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6366,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨Z2942,Z7146,Z2942,Z2942⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4736 u72 72),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1476 29),(R (R Z5845 u62 62) u126 126),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2239 u108 108),Z6526,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3259,Z7383,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3596,Z7522,(R u1 Z90 1)⟩,⟨(R u84 Z1035 84),Z4984,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1736,Z6116,Z1736,Z1736⟩,⟨(R u113 Z2516 113),Z6768,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3875,Z7745,(R Z294 u72 72)⟩,⟨Z1199,Z5443,Z1199,Z1199⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6270,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2734,(R (R Z6941 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z501,Z4370,Z501,Z501⟩,⟨Z1383,(R (R Z5641 u62 62) u126 126),Z1383,Z1383⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6410,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R Z3024 u60 60),(R (R Z7199 u16 16) u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4758 u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1498 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R u44 Z2267 44) u60 60),Z6564,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3328,(R (R Z7413 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3649,Z7600,(R u65 Z128 65)⟩,⟨Z1096,Z5042,Z1096,Z1096⟩,⟨Z1799,Z6155,Z1799,Z1799⟩,⟨(R u113 Z2549 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R Z4002 u72 72),Z7785,(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u84 Z1238 84),(R (R Z5492 u62 62) u126 126),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1954,(R (R Z6304 u16 16) u80 80),Z1954,Z1954⟩,⟨(R u39 Z2801 39),Z7049,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z528,(R (R Z4462 u62 62) u126 126),Z528,Z528⟩,⟨Z1411,(R (R Z5696 u62 62) u126 126),Z1411,Z1411⟩,⟨(R u44 Z2152 44),(R Z6446 u64 64),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z3082 124),(R (R Z7299 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z883,(R Z4816 u72 72),Z883,Z883⟩,⟨Z1553,Z6010,Z1553,Z1553⟩,⟨(R u109 Z2325 109),(R Z6600 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3410,(R (R Z7431 u16 16) u80 80),Z3410,Z3410⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37946 ok37946)
