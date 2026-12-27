import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s25327 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 100066832859176) (lf 90119) (lf 90119)) (node (lf 61026184060967) (lf 138004548485228) (lf 61026184060967) (lf 61026184060967)) (node (lf 12618104422856248672278) (lf 130854232637488) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 141303956300009)) (node (node (lf 13624500363) (lf 698134917183275016) (lf 13624500363) (lf 13624500363)) (node (lf 135801968418983) (lf 1130538762238869612) (lf 135801968418983) (lf 135801968418983)) (lf 8523604055) (lf 3178761)) (node (node (lf 12147925125) (lf 738675560569667598) (lf 12147925125) (lf 12147925125)) (node (lf 12684992669) (lf 140751985016844) (lf 12684992669) (lf 12684992669)) (lf 16577781959) (lf 3490145)) (node (node (lf 127004935774343) (lf 118758262923300) (lf 127004935774343) (lf 127004935774343)) (node (lf 15638012041) (lf 1071975468637208598) (lf 15638012041) (lf 15638012041)) (lf 131407344877742) (lf 109962437656616))) (node (node (node (lf 9463472261) (lf 9372080988917983051816) (lf 9463472261) (lf 9463472261)) (node (lf 1071961176664227982) (lf 1071965573368102982) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798002144061472918) (lf 118760544862278) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1024123)) (node (node (lf 112711552835723) (lf 1130512367248523272) (lf 112711552835723) (lf 112711552835723)) (node (lf 136901614297257) (lf 1153003977105915912) (lf 136901614297257) (lf 136901614297257)) (lf 15101272273) (lf 3440925)) (node (node (lf 18790662164) (lf 1130534357884059662) (lf 18790662164) (lf 18790662164)) (node (lf 1581121) (lf 1153012773601722382) (lf 1581121) (lf 1581121)) (lf 128108608430249) (lf 3195253)) (node (node (lf 57727649128485) (lf 101166211096614) (lf 57727649128485) (lf 57727649128485)) (node (lf 15906480331) (lf 936838887815643172) (lf 15906480331) (lf 15906480331)) (lf 68727597867061) (lf 117659421818926))) (node (node (node (lf 2617368583) (lf 9371909854331165917228) (lf 2617368583) (lf 2617368583)) (node (lf 1089971177462849682) (lf 1098992668690514000) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1810635) (lf 1153035867104346182) (lf 1810635) (lf 1810635)) (lf 14093884496544902398014)) (node (node (lf 11745222791) (lf 140754333794312) (lf 11745222791) (lf 11745222791)) (node (lf 1564861) (lf 972886380290555912) (lf 1564861) (lf 1564861)) (lf 7047258149) (lf 3211569)) (node (node (lf 1843393) (lf 1130533258775068692) (lf 1843393) (lf 1843393)) (node (lf 5839069255) (lf 9076861011850404134926) (lf 5839069255) (lf 5839069255)) (lf 16040943787) (lf 3506559)) (node (node (lf 1044928033423917192) (lf 1130538757541249062) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1712209) (lf 8707800041680603316260) (lf 1712209) (lf 1712209)) (lf 16443547829) (lf 138550679928886))) (node (node (node (lf 1122313) (lf 9372062977818008420398) (lf 1122313) (lf 1122313)) (node (lf 9002839869819446395028) (lf 17181925592) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8389369933) (lf 1153051260938453072) (lf 8389369933) (lf 8389369933)) (lf 141304224555201)) (node (node (lf 10134659219) (lf 1130517865075179532) (lf 10134659219) (lf 10134659219)) (node (lf 4362575925) (lf 7305649320498383061004) (lf 4362575925) (lf 4362575925)) (lf 7986815079) (lf 3547567)) (node (node (lf 1026919682362613892) (lf 1062934734277804054) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1477237857281687560) (lf 7305649325995941199894) (lf 1477237857281687560) (lf 1477237857281687560)) (lf 1135037413930598572) (lf 6641602571436743295004)) (node (node (lf 59926672416805) (lf 138004682096688) (lf 59926672416805) (lf 59926672416805)) (node (lf 1777875) (lf 1044936279760633894) (lf 1777875) (lf 1777875)) (lf 140204310421687) (lf 2064508)))) (node (node (node (node (lf 1204357) (lf 9150485872852442087464) (lf 1204357) (lf 1204357)) (node (lf 91276186993368266130636814) (lf 135252279517302) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 122610110881943) (lf 118761215098928) (lf 122610110881943) (lf 122610110881943)) (lf 136905775325369)) (node (node (lf 42333143932939) (lf 698139315229851656) (lf 42333143932939) (lf 42333143932939)) (node (lf 135801968320663) (lf 1108016360619688046) (lf 135801968320663) (lf 135801968320663)) (lf 17114587351) (lf 3326217)) (node (node (lf 5838921751) (lf 137998239137806) (lf 5838921751) (lf 5838921751)) (node (lf 4362592311) (lf 6051207674188580175886) (lf 4362592311) (lf 4362592311)) (lf 1908841) (lf 3195235)) (node (node (lf 1035927981531660455) (lf 1062939682415673380) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1663051) (lf 9076861016248450646038) (lf 1663051) (lf 1663051)) (lf 1990771) (lf 98967589650476))) (node (node (node (lf 10000375941) (lf 7527082324569524437036) (lf 10000375941) (lf 10000375941)) (node (lf 35737416605737) (lf 1107994370387132486) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711885015) (lf 1098992670636671056) (lf 16711885015) (lf 16711885015)) (lf 2056435)) (node (node (lf 11611119757) (lf 138003205914632) (lf 11611119757) (lf 11611119757)) (node (lf 1116998273120780468) (lf 747672308155727880) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 843877) (lf 3195173)) (node (node (lf 237595) (lf 140754333843470) (lf 237595) (lf 237595)) (node (lf 175926223028272) (lf 936849887092932622) (lf 175926223028272) (lf 175926223028272)) (lf 1117020816129425608) (lf 3187075)) (node (node (lf 101716168335525) (lf 936839992360697894) (lf 101716168335525) (lf 101716168335525)) (node (lf 14027432077) (lf 891813892295540772) (lf 14027432077) (lf 14027432077)) (lf 136905641320629) (lf 139649654702126))) (node (node (node (lf 4765048839) (lf 98967723868206) (lf 4765048839) (lf 4765048839)) (node (lf 11363716799950764785700) (lf 140751448268880) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1827019) (lf 140751985492038) (lf 1827019) (lf 1827019)) (lf 9445881521099734106334)) (node (node (lf 14026924173) (lf 698140415009931276) (lf 14026924173) (lf 14026924173)) (node (lf 2056381) (lf 1153035862943596552) (lf 2056381) (lf 2056381)) (lf 15906709733) (lf 3424565)) (node (node (lf 10773348923201055662084) (lf 738675561106538518) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 127008023060679) (lf 140747420860436) (lf 127008023060679) (lf 127008023060679)) (lf 68726792478765) (lf 95667980976156)) (node (node (lf 11745468587) (lf 16845832240) (lf 11745468587) (lf 11745468587)) (node (lf 1513262256791060552) (lf 1153035864822644772) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 69827109511255) (lf 1572928))) (node (node (node (lf 11342520455) (lf 117659958689846) (lf 11342520455) (lf 11342520455)) (node (lf 30239992635415) (lf 1130534363923857512) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101305037) (lf 1071986468182671468) (lf 15101305037) (lf 15101305037)) (lf 9482770506747171569856)) (node (node (lf 7748434236364146507923) (lf 1130531059214909452) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094074925) (lf 936825693676109836) (lf 4094074925) (lf 4094074925)) (lf 7449927751) (lf 3457353)) (node (node (lf 30239724199943) (lf 1107970730551590934) (lf 30239724199943) (lf 30239724199943)) (node (lf 15638012103) (lf 101165136478230) (lf 15638012103) (lf 15638012103)) (lf 1135037413527748780) (lf 95667980976156)) (node (node (lf 130303739125925) (lf 138005219033136) (lf 130303739125925) (lf 130303739125925)) (node (lf 1810649) (lf 8560226090190170095654) (lf 1810649) (lf 1810649)) (lf 140204310192311) (lf 6715389554328785485864)))) (node (node (node (node (lf 80273610948740) (lf 112161460944936) (lf 80273610948740) (lf 80273610948740)) (node (lf 131403384971431) (lf 936857584546742342) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804116164807) (lf 140751447654448) (lf 135804116164807) (lf 135804116164807)) (lf 136905641238745)) (node (node (lf 9887652997285959254020) (lf 1130493675550572552) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 9076626847213796245654) (lf 140754334679156) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 193520556818524) (lf 3244301)) (node (node (lf 100065692762246) (lf 936833944174329870) (lf 100065692762246) (lf 100065692762246)) (node (lf 8523341879) (lf 7305649321597894688782) (lf 8523341879) (lf 8523341879)) (lf 13282196222757368004680) (lf 3228009)) (node (node (lf 1384489) (lf 1098968479434702884) (lf 1384489) (lf 1384489)) (node (lf 13758980235) (lf 747687701318516772) (lf 13758980235) (lf 13758980235)) (lf 16443662515) (lf 117659287601196))) (node (node (node (lf 1220741) (lf 7896071249239915102252) (lf 1220741) (lf 1220741)) (node (lf 1466419) (lf 118761215713360) (lf 1466419) (lf 1466419)) (node (lf 16711950553) (lf 134154915610740) (lf 16711950553) (lf 16711950553)) (lf 14020088513050138345532)) (node (node (lf 112710479093893) (lf 1130533257969762312) (lf 112710479093893) (lf 112710479093893)) (node (lf 516157) (lf 1153012773199069192) (lf 516157) (lf 516157)) (lf 1990885) (lf 3211559)) (node (node (lf 10478020865789331144716) (lf 85222083657748) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1679561) (lf 972891878251429902) (lf 1679561) (lf 1679561)) (lf 1117020816129196200) (lf 3416479)) (node (node (lf 128105521160359) (lf 1044926383417786406) (lf 128105521160359) (lf 128105521160359)) (node (lf 15906480269) (lf 7674737337554715590692) (lf 15906480269) (lf 15906480269)) (lf 139104933028069) (lf 1474612))) (node (node (node (lf 13355786375) (lf 109962840309806) (lf 13355786375) (lf 13355786375)) (node (lf 103916265447589) (lf 129756868862060) (lf 103916265447589) (lf 103916265447589)) (node (lf 2056403) (lf 1044953874765250640) (lf 2056403) (lf 2056403)) (lf 9408965512754617893054)) (node (node (lf 1155209) (lf 1130494775330652172) (lf 1155209) (lf 1155209)) (node (lf 2056383) (lf 140751984984072) (lf 2056383) (lf 2056383)) (lf 16443613413) (lf 3359035)) (node (node (lf 95119098552453) (lf 85222217875478) (lf 95119098552453) (lf 95119098552453)) (node (lf 126457260597382) (lf 1044936278552674324) (lf 126457260597382) (lf 126457260597382)) (lf 13429720636300764741676) (lf 138548935098396)) (node (node (lf 15772016811) (lf 138002668585008) (lf 15772016811) (lf 15772016811)) (node (lf 123159329734856) (lf 1153049058962374692) (lf 123159329734856) (lf 123159329734856)) (lf 69826975031351) (lf 1671244))) (node (node (node (lf 13490266249) (lf 139650862661696) (lf 13490266249) (lf 13490266249)) (node (lf 101717107957927) (lf 140753058881640) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810589) (lf 9076861061328427384936) (lf 1810589) (lf 1810589)) (lf 3162371)) (node (node (lf 29139004465171) (lf 1130534357749841932) (lf 29139004465171) (lf 29139004465171)) (node (lf 8389107757) (lf 972886380558991372) (lf 8389107757) (lf 8389107757)) (lf 6912794663) (lf 3359063)) (node (node (lf 10847144907794660253702) (lf 1130494776941264932) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 128107668906183) (lf 936849887629803542) (lf 128107668906183) (lf 128107668906183)) (lf 8523735143) (lf 9371864809538799108124)) (node (node (lf 846771849111306380) (lf 138001998348358) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16443449493) (lf 1071975469710950438) (lf 16443449493) (lf 16443449493)) (lf 9150697582724241866934) (lf 94569274638376)))) (node (node (node (node (lf 2483101701) (lf 123156577386536) (lf 2483101701) (lf 2483101701)) (node (lf 855780147877691534) (lf 1044943975603830854) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9076798002144061571270) (lf 17181638704) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 141303956185273)) (node (node (lf 10537246859) (lf 137997836484616) (lf 10537246859) (lf 10537246859)) (node (lf 101717107974313) (lf 972854494452875272) (lf 101717107974313) (lf 101717107974313)) (lf 15101321433) (lf 3408153)) (node (node (lf 117659959222406) (lf 1130531059349127182) (lf 117659959222406) (lf 117659959222406)) (node (lf 17114341567) (lf 9002749776382260445198) (lf 17114341567) (lf 17114341567)) (lf 13282196222757367775272) (lf 3244397)) (node (node (lf 26940786663433) (lf 140748495478820) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928820162573) (lf 8560036937906308562980) (lf 59928820162573) (lf 59928820162573)) (lf 9224480056519836713138) (lf 139649520484396))) (node (node (node (lf 1543577607) (lf 9371846803936382615596) (lf 1543577607) (lf 1543577607)) (node (lf 16308936883) (lf 1062963871671484496) (lf 16308936883) (lf 16308936883)) (node (lf 761939) (lf 1108013064030961768) (lf 761939) (lf 761939)) (lf 9445872513900345000124)) (node (node (lf 3154239499) (lf 1130537656016338952) (lf 3154239499) (lf 3154239499)) (node (lf 516147) (lf 140746615554056) (lf 516147) (lf 516147)) (lf 133056612319460) (lf 3457321)) (node (node (lf 12684861581) (lf 936833944576983060) (lf 12684861581) (lf 12684861581)) (node (lf 1876173) (lf 1062968268845580302) (lf 1876173) (lf 1876173)) (lf 16040960235) (lf 3359103)) (node (node (lf 128104447385737) (lf 1071947981182058534) (lf 128104447385737) (lf 128104447385737)) (node (lf 7449747471) (lf 9002902910864219226148) (lf 7449747471) (lf 7449747471)) (lf 16712114357) (lf 109963377180726))) (node (node (node (lf 11208417415) (lf 9298122879135705120814) (lf 11208417415) (lf 11208417415)) (node (lf 134702859460773) (lf 138005085618292) (lf 134702859460773) (lf 134702859460773)) (node (lf 9224371956932425629850) (lf 1108004269548552272) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304358969569)) (node (node (lf 114358739894408) (lf 138001058463756) (lf 114358739894408) (lf 114358739894408)) (node (lf 1400987) (lf 1153051256106614792) (lf 1400987) (lf 1400987)) (lf 16443547813) (lf 3408193)) (node (node (lf 125906229502117) (lf 1130512368188047382) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874311) (lf 140751985082388) (lf 57729796874311) (lf 57729796874311)) (lf 139104127590605) (lf 92369446043676)) (node (node (lf 26941055131685) (lf 138004279394352) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728659) (lf 118758396264486) (lf 1728659) (lf 1728659)) (lf 140204444672215) (lf 138552827412566))) (node (node (node (lf 9597722763) (lf 139652339056726) (lf 9597722763) (lf 9597722763)) (node (lf 101717107859607) (lf 1130537662727225452) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826911) (lf 9076897092324469669996) (lf 1826911) (lf 1826911)) (lf 3293443)) (node (node (lf 12147925139) (lf 140747891376140) (lf 12147925139) (lf 12147925139)) (node (lf 16980123837) (lf 8707800028486463782924) (lf 16980123837) (lf 16980123837)) (lf 15638257831) (lf 3375457)) (node (node (lf 96218610196615) (lf 891802896575283236) (lf 96218610196615) (lf 96218610196615)) (node (lf 15638077641) (lf 972886381230080022) (lf 15638077641) (lf 15638077641)) (lf 140203773485231) (lf 139648446742556)) (node (node (lf 8707709974640019669132) (lf 16846094520) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1098999269854691476) (lf 1153052357631524902) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 66528440393833) (lf 95668786282536))))) (node (node (node (node (node (lf 1161938600137375748) (lf 105564391079976) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 61026184060943) (lf 130854233006190) (lf 61026184060943) (lf 61026184060943)) (node (lf 12618104422856248573974) (lf 118760543928368) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 141303956299961)) (node (node (lf 7453250302387237781643) (lf 1130480481410842632) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135801968418967) (lf 140754334613612) (lf 135801968418967) (lf 135801968418967)) (lf 1040479) (lf 3211529)) (node (node (lf 810733704834072708) (lf 1130493675953225742) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16980091053) (lf 1153049057351761932) (lf 16980091053) (lf 16980091053)) (lf 16577781927) (lf 3514795)) (node (node (lf 100617059360903) (lf 138003206144036) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107668971721) (lf 140751985098774) (lf 128107668971721) (lf 128107668971721)) (lf 139654017663150) (lf 112161460944936))) (node (node (node (lf 10000343173) (lf 6641611587432091074604) (lf 10000343173) (lf 10000343173)) (node (lf 8781505959233624260750) (lf 1130534361642156102) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798001593970114710) (lf 118761215950928) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1040507)) (node (node (lf 10537246853) (lf 936833943771676680) (lf 10537246853) (lf 10537246853)) (node (lf 106115288703145) (lf 738665108900970504) (lf 106115288703145) (lf 106115288703145)) (lf 17248821465) (lf 3490077)) (node (node (lf 18790662152) (lf 1098963530759962638) (lf 18790662152) (lf 18790662152)) (node (lf 1441187619047702576) (lf 101164599607310) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 136904835899561) (lf 3252619)) (node (node (lf 57727112224777) (lf 138001058676774) (lf 57727112224777) (lf 57727112224777)) (node (lf 13758980237) (lf 118758262046756) (lf 13758980237) (lf 13758980237)) (lf 13724918087124272316468) (lf 1425454))) (node (node (node (lf 4764852231) (lf 136350985551916) (lf 4764852231) (lf 4764852231)) (node (lf 1482805) (lf 1130537660848177232) (lf 1482805) (lf 1482805)) (node (lf 2056413) (lf 1044953874094161990) (lf 2056413) (lf 2056413)) (lf 14093884496544365527102)) (node (node (lf 95667109314694) (lf 698136016963354636) (lf 95667109314694) (lf 95667109314694)) (node (lf 1548467) (lf 1153030365385375752) (lf 1548467) (lf 1548467)) (lf 7852630117) (lf 3244337)) (node (node (lf 15033958556) (lf 1071941933398343700) (lf 15033958556) (lf 15033958556)) (node (lf 6912925767) (lf 1153052356020912142) (lf 6912925767) (lf 6912925767)) (lf 9224444023324234301610) (lf 3539327)) (node (node (lf 1044936279962468488) (lf 140748629696550) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5436448841) (lf 8781587017975575740452) (lf 5436448841) (lf 5436448841)) (lf 9298276040563618513076) (lf 139650191573046))) (node (node (node (lf 4899020807) (lf 7896026217641687826484) (lf 4899020807) (lf 4899020807)) (node (lf 9002857884217955877012) (lf 1062977065811017832) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6241755165) (lf 1062977069904658536) (lf 6241755165) (lf 6241755165)) (lf 141303956119745)) (node (node (lf 12013707411) (lf 118757658820620) (lf 12013707411) (lf 12013707411)) (node (lf 4362575917) (lf 7674584201973245181964) (lf 4362575917) (lf 4362575917)) (lf 7047274567) (lf 3162439)) (node (node (lf 1026919682631049348) (lf 1130533258909286422) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1477237857751474184) (lf 7674584207470803320854) (lf 1477237857751474184) (lf 1477237857751474184)) (lf 1067481769849749676) (lf 94568469331996)) (node (node (lf 59926672416781) (lf 134150821412912) (lf 59926672416781) (lf 59926672416781)) (node (lf 14564352149) (lf 972886382303821862) (lf 14564352149) (lf 14564352149)) (lf 135805995245751) (lf 2080894)))) (node (node (node (node (lf 1138823) (lf 9371846801737359360040) (lf 1138823) (lf 1138823)) (node (lf 91277957943850287122169894) (lf 138005219573878) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 135804250415303) (lf 1044949469739221040) (lf 135804250415303) (lf 135804250415303)) (lf 141303956283625)) (node (node (lf 24740957888517) (lf 698140414741495816) (lf 24740957888517) (lf 24740957888517)) (node (lf 7010591510958326464662) (lf 1130538762373087342) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 139653010940118) (lf 3457291)) (node (node (lf 47832446984211) (lf 138001058480142) (lf 47832446984211) (lf 47832446984211)) (node (lf 4362592303) (lf 6125057700878335901710) (lf 4362592303) (lf 4362592303)) (lf 66527500738633) (lf 3309923)) (node (node (lf 1035923583082487942) (lf 1130533259848810532) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 630859) (lf 1153052356557783062) (lf 630859) (lf 630859)) (lf 7986913395) (lf 100067101294636))) (node (node (node (lf 11074117765) (lf 7896017206044386557996) (lf 11074117765) (lf 11074117765)) (node (lf 1369121227842879528) (lf 1130538759688732742) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 123709622509769) (lf 127557845844072) (lf 123709622509769) (lf 123709622509769)) (lf 2056427)) (node (node (lf 13758603405) (lf 1044920334828765192) (lf 13758603405) (lf 13758603405)) (node (lf 1116994424628740264) (lf 828753600028393480) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 1594336947366314084) (lf 3227941)) (node (node (lf 1286299) (lf 738675560972320788) (lf 1286299) (lf 1286299)) (node (lf 175926223011888) (lf 1044936278150021134) (lf 175926223011888) (lf 175926223011888)) (lf 1117020816129425576) (lf 3219847)) (node (node (lf 92919941079177) (lf 1130517866820010022) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306155323533) (lf 936849888569327652) (lf 130306155323533) (lf 130306155323533)) (lf 16980549875) (lf 100067638165556))) (node (node (node (lf 9597689991) (lf 7896026214343152943150) (lf 9597689991) (lf 9597689991)) (node (lf 11363716799950764670996) (lf 140754334384208) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 2056415) (lf 1153049061244076102) (lf 2056415) (lf 2056415)) (lf 9445881521099734106302)) (node (node (lf 1171593) (lf 738675560435449868) (lf 1171593) (lf 1171593)) (node (lf 1564851) (lf 1044953869933412360) (lf 1564851) (lf 1564851)) (lf 16443580645) (lf 3359031)) (node (node (lf 10773348927599102173188) (lf 1130493676490096662) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 127007083520135) (lf 891813891221798932) (lf 127007083520135) (lf 127007083520135)) (lf 68726792429613) (lf 98966515908636)) (node (node (lf 11611234443) (lf 108862053597232) (lf 11611234443) (lf 11611234443)) (node (lf 14027432137) (lf 1062968270321975332) (lf 14027432137) (lf 14027432137)) (lf 69827109511223) (lf 136352327729216))) (node (node (node (lf 13490004103) (lf 138550679928886) (lf 13490004103) (lf 13490004103)) (node (lf 34638307581975) (lf 1099005862830047336) (lf 34638307581975) (lf 34638307581975)) (node (lf 16980386013) (lf 1108015265201700972) (lf 16980386013) (lf 16980386013)) (lf 1157564759124213952)) (node (node (lf 1220629) (lf 1062934733606715404) (lf 1220629) (lf 1220629)) (node (lf 4094074909) (lf 118756651433996) (lf 4094074909) (lf 4094074909)) (lf 7449927719) (lf 3391821)) (node (node (lf 56628540203047) (lf 140747891458070) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490512009) (lf 936831191234248726) (lf 13490512009) (lf 13490512009)) (lf 1957999) (lf 9150368772665060474908)) (node (node (lf 103915460010125) (lf 17181138992) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832836757) (lf 8781587019075087368230) (lf 14832836757) (lf 14832836757)) (lf 9372063017957968363734) (lf 7379472340983537303592)))) (node (node (node (node (lf 1089541) (lf 9371864816135868874792) (lf 1089541) (lf 1089541)) (node (lf 105015105872015) (lf 1130517868967493702) (lf 105015105872015) (lf 105015105872015)) (node (lf 118211661586583) (lf 127557845188656) (lf 118211661586583) (lf 118211661586583)) (lf 136905641238713)) (node (node (lf 9887797112474035109892) (lf 747682759421771784) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 9076653869361651826838) (lf 140754334695542) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1585320401457348688) (lf 3162383)) (node (node (lf 117657878806662) (lf 1130517865209397262) (lf 117657878806662) (lf 117657878806662)) (node (lf 8523341871) (lf 7674584203072756809742) (lf 8523341871) (lf 8523341871)) (lf 13282196222757368004648) (lf 3309929)) (node (node (lf 26940786663461) (lf 1130537657895387172) (lf 26940786663461) (lf 26940786663461)) (node (lf 15772246155) (lf 828753601907441700) (lf 15772246155) (lf 15772246155)) (lf 16577880275) (lf 1409068))) (node (node (node (lf 1351813) (lf 105564659515436) (lf 1351813) (lf 1351813)) (node (lf 3691421747) (lf 138003206504528) (lf 3691421747) (lf 3691421747)) (node (lf 16711885001) (lf 135254427238518) (lf 16711885001) (lf 16711885001)) (lf 141304224719085)) (node (node (lf 112711552966797) (lf 1071941932593037320) (lf 112711552966797) (lf 112711552966797)) (node (lf 499763) (lf 101164196954120) (lf 499763) (lf 499763)) (lf 1925351) (lf 3227943)) (node (node (lf 10478164998020038606868) (lf 138001058529300) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 13758963845) (lf 8781587005880947834894) (lf 13758963845) (lf 13758963845)) (lf 1117020815994978472) (lf 3441021)) (node (node (lf 128104447402121) (lf 1130531060959739942) (lf 128104447402121) (lf 128104447402121)) (node (lf 8707854109071898132620) (lf 972886382169604132) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16980582645) (lf 136351522422836))) (node (node (node (lf 10134610055) (lf 9298077843139431333934) (lf 10134610055) (lf 10134610055)) (node (lf 101716973625493) (lf 138004548747372) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728667) (lf 1062968273274765392) (lf 1728667) (lf 1728667)) (lf 141304359002361)) (node (node (lf 14026907785) (lf 85221546786828) (lf 14026907785) (lf 14026907785)) (node (lf 1466539) (lf 1153049057083326472) (lf 1466539) (lf 1466539)) (lf 1941733) (lf 3473723)) (node (node (lf 99517145063557) (lf 137998776008726) (lf 99517145063557) (lf 99517145063557)) (node (lf 1035945575462789254) (lf 1153030366190682132) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 139104127639757) (lf 139648446742556)) (node (node (lf 15771984011) (lf 14496784432) (lf 15771984011) (lf 15771984011)) (node (lf 1728595) (lf 9076861023945032040484) (lf 1728595) (lf 1728595)) (lf 140204444672243) (lf 138552156323916))) (node (node (node (lf 900812293645844612) (lf 139651399532616) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 101717107957911) (lf 140754334580840) (lf 101717107957911) (lf 101717107957911)) (node (lf 16980353229) (lf 1153051262549065832) (lf 16980353229) (lf 16980353229)) (lf 3187075)) (node (node (lf 3557007381) (lf 1098963530625744908) (lf 3557007381) (lf 3557007381)) (node (lf 8389107741) (lf 8707754992490189996044) (lf 8389107741) (lf 8389107741)) (lf 16040927463) (lf 3490135)) (node (node (lf 10847144912192706764806) (lf 90170355744804) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 119310502125705) (lf 118759605059606) (lf 119310502125705) (lf 119310502125705)) (lf 7449927727) (lf 117658213859356)) (node (node (lf 1062952877763674276) (lf 114361558589520) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 2007261) (lf 140751985229862) (lf 2007261) (lf 2007261)) (lf 9372063017957162926262) (lf 9150359772062875484200)))) (node (node (node (node (lf 1409392645) (lf 136350717116456) (lf 1409392645) (lf 1409392645)) (node (lf 1071961176664260774) (lf 1130531063107223622) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8191327264458147414166) (lf 140753058463792) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 141303956054201)) (node (node (lf 11610988683) (lf 101165472743432) (lf 11610988683) (lf 11610988683)) (node (lf 136901614297269) (lf 972855593964519432) (lf 136901614297269) (lf 136901614297269)) (lf 15101321425) (lf 3424537)) (node (node (lf 963870385950048390) (lf 1062934733740933134) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819292335) (lf 9076536752677232869390) (lf 12819292335) (lf 12819292335)) (lf 13282196222757233557544) (lf 3342703)) (node (node (lf 57727649128487) (lf 140754334023716) (lf 57727649128487) (lf 57727649128487)) (node (lf 12249124504285802504266) (lf 1153012775078117412) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 2007157) (lf 98967723868206))) (node (node (node (lf 2617319431) (lf 112161729380396) (lf 2617319431) (lf 2617319431)) (node (lf 12282388627) (lf 1130533262801600592) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825608356753915930) (lf 1108015263054217324) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9445872513899808129212)) (node (node (lf 3154239495) (lf 1107970729612066824) (lf 3154239495) (lf 3154239495)) (node (lf 516123) (lf 936849886690279432) (lf 516123) (lf 516123)) (lf 1876069) (lf 3359023)) (node (node (lf 8117414155484147122316) (lf 1044920335634071572) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1679493) (lf 1071975468100337678) (lf 1679493) (lf 1679493)) (lf 15906726091) (lf 3383707)) (node (node (lf 128105521160329) (lf 1130534359494672422) (lf 128105521160329) (lf 128105521160329)) (node (lf 6375923727) (lf 1153030367264423972) (lf 6375923727) (lf 6375923727)) (lf 16980549861) (lf 112162400469046))) (node (node (node (lf 13355901063) (lf 136351119769646) (lf 13355901063) (lf 13355901063)) (node (lf 6936804533563976614036) (lf 135254427000950) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510321741) (lf 140751985573968) (lf 6510321741) (lf 6510321741)) (lf 141304358969537)) (node (node (lf 1543675923) (lf 891797947766325260) (lf 1543675923) (lf 1543675923)) (node (lf 2056363) (lf 1153052355618258952) (lf 2056363) (lf 2056363)) (lf 1876133) (lf 3473729)) (node (node (lf 125905692565637) (lf 936833944711200790) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453641) (lf 8707908119275567382548) (lf 44535120453641) (lf 44535120453641)) (lf 139104127590573) (lf 9150341751067296202780)) (node (node (lf 59926403964941) (lf 129752774836272) (lf 59926403964941) (lf 59926403964941)) (node (lf 16309215443) (lf 1044926379994775590) (lf 16309215443) (lf 16309215443)) (lf 140204444672183) (lf 1835104))) (node (node (node (lf 11476770955) (lf 139653010145376) (lf 11476770955) (lf 11476770955)) (node (lf 135802102669479) (lf 1108015258624950299) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510338135) (lf 1153056760375722092) (lf 6510338135) (lf 6510338135)) (lf 3449251)) (node (node (lf 99516339626117) (lf 140754333827084) (lf 99516339626117) (lf 99516339626117)) (node (lf 12685058221) (lf 1153035863212032012) (lf 12685058221) (lf 12685058221)) (lf 16577847527) (lf 3408225)) (node (node (lf 127005338443943) (lf 1130512369127571492) (lf 127005338443943) (lf 127005338443943)) (node (lf 14027399305) (lf 1153030366324899862) (lf 14027399305) (lf 14027399305)) (lf 140203773452463) (lf 94569274638376)) (node (node (lf 1062952877763625100) (lf 127555698122856) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1761367) (lf 114361557975088) (lf 1761367) (lf 1761367)) (lf 206716307161204) (lf 98967321215016))))) (node (node (node (node (node (lf 1106053) (lf 7896107275837910876200) (lf 1106053) (lf 1106053)) (node (lf 34637770711055) (lf 138004682702958) (lf 34637770711055) (lf 34637770711055)) (node (lf 135804250415315) (lf 1062958370958917680) (lf 135804250415315) (lf 135804250415315)) (lf 136905775456473)) (node (node (lf 1155085) (lf 698136016694919176) (lf 1155085) (lf 1155085)) (node (lf 105015642742935) (lf 1099009161364930670) (lf 105015642742935) (lf 105015642742935)) (lf 15101321431) (lf 3227913)) (node (node (lf 1237015) (lf 747682759824424974) (lf 1237015) (lf 1237015)) (node (lf 16980091037) (lf 9076861010750892507148) (lf 16980091037) (lf 16980091037)) (lf 15503777959) (lf 3539297)) (node (node (lf 127005338427527) (lf 1044925283906158628) (lf 127005338427527) (lf 127005338427527)) (node (lf 128107668906121) (lf 8707908120375079010326) (lf 128107668906121) (lf 128107668906121)) (lf 139654017630382) (lf 117659019165736))) (node (node (node (lf 11074084997) (lf 7379481350381815316524) (lf 11074084997) (lf 11074084997)) (node (lf 35737416622125) (lf 1098987171132375110) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101272279) (lf 1044949475108126800) (lf 15101272279) (lf 15101272279)) (lf 2072827)) (node (node (lf 11610988677) (lf 1130517864806744072) (lf 11610988677) (lf 11610988677)) (node (lf 136902151184565) (lf 7674584199774221926408) (lf 136902151184565) (lf 136902151184565)) (lf 17248821457) (lf 3522845)) (node (node (lf 18790645768) (lf 1107970730014720014) (lf 18790645768) (lf 18790645768)) (node (lf 175926223028284) (lf 118756785651726) (lf 175926223028284) (lf 175926223028284)) (lf 128108474212521) (lf 3424633)) (node (node (lf 57727649128457) (lf 891803996086911014) (lf 57727649128457) (lf 57727649128457)) (node (lf 130305886871693) (lf 1044925280483147812) (lf 130305886871693) (lf 130305886871693)) (lf 139104933028083) (lf 136351119769646))) (node (node (node (lf 2617434119) (lf 139649520484396) (lf 2617434119) (lf 2617434119)) (node (lf 64324987297813) (lf 1107999867945271376) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810587) (lf 1062968272603676742) (lf 1810587) (lf 1810587)) (lf 141304358953199)) (node (node (lf 9597722761) (lf 698139315498287116) (lf 9597722761) (lf 9597722761)) (node (lf 1548459) (lf 972891877848776712) (lf 1548459) (lf 1548459)) (lf 7315693605) (lf 3309873)) (node (node (lf 1351717) (lf 1130534358286712852) (lf 1351717) (lf 1351717)) (node (lf 5839052807) (lf 7674584206371291693076) (lf 5839052807) (lf 5839052807)) (lf 1941613) (lf 92369446043676)) (node (node (lf 1044936279962452104) (lf 140754334040102) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 6510223437) (lf 9002947946860493013028) (lf 6510223437) (lf 6510223437)) (lf 2023543) (lf 112163071557696))) (node (node (node (lf 4899282953) (lf 9371864822732938641460) (lf 4899282953) (lf 4899282953)) (node (lf 9002857885867424645268) (lf 1130533264412213352) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8389369885) (lf 1071984269159415912) (lf 8389369885) (lf 8389369885)) (lf 1157564759124410592)) (node (node (lf 12013723795) (lf 138003205947404) (lf 12013723795) (lf 12013723795)) (node (lf 4362575901) (lf 972867688861040652) (lf 4362575901) (lf 4362575901)) (lf 7047274535) (lf 3293511)) (node (node (lf 1368103) (lf 1071941933532561430) (lf 1368103) (lf 1368103)) (node (lf 14027399367) (lf 8560027923010472411158) (lf 14027399367) (lf 14027399367)) (lf 1135037413930401964) (lf 6641611578635998052380)) (node (node (lf 59926403915789) (lf 138005084799024) (lf 59926403915789) (lf 59926403915789)) (node (lf 2007251) (lf 1153030367398641702) (lf 2007251) (lf 2007251)) (lf 140204310323415) (lf 6420241649148895789096)))) (node (node (node (node (lf 1204359) (lf 7896125290236420390952) (lf 1204359) (lf 1204359)) (node (lf 91277957943850287122169870) (lf 17181376667) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119311441649815) (lf 1062963868517138480) (lf 119311441649815) (lf 119311441649815)) (lf 141303956283609)) (node (node (lf 42333143932933) (lf 1130485978969063432) (lf 42333143932933) (lf 42333143932933)) (node (lf 9076653869361651925158) (lf 140754334629998) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1843297) (lf 3178765)) (node (node (lf 118209782145171) (lf 891797947900542990) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523358271) (lf 738668407435853838) (lf 8523358271) (lf 8523358271)) (lf 57731139051561) (lf 3178857)) (node (node (lf 1035927981128999046) (lf 1071946881670430756) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 614411) (lf 1153055655092715542) (lf 614411) (lf 614411)) (lf 7852679219) (lf 109962706092076))) (node (node (node (lf 1155205) (lf 98967589650476) (lf 1155205) (lf 1155205)) (node (lf 1369129474381430824) (lf 140750777180230) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 136904298930391) (lf 129756869099628) (lf 136904298930391) (lf 136904298930391)) (lf 2072701)) (node (node (lf 13758734477) (lf 1130531058946473992) (lf 13758734477) (lf 13758734477)) (node (lf 1116998273120780456) (lf 972868788104249352) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 1892581) (lf 3309861)) (node (node (lf 1269907) (lf 1130493676355878932) (lf 1269907) (lf 1269907)) (node (lf 17248559289) (lf 972886380693209102) (lf 17248559289) (lf 17248559289)) (lf 1049465172316979368) (lf 3375485)) (node (node (lf 128104447402149) (lf 118758397141030) (lf 128104447402149) (lf 128104447402149)) (node (lf 15906611405) (lf 1044936279626416164) (lf 15906611405) (lf 15906611405)) (lf 139104664576181) (lf 112162266251316))) (node (node (node (lf 10134560903) (lf 100067235512366) (lf 10134560903) (lf 10134560903)) (node (lf 101716973740197) (lf 127557845606504) (lf 101716973740197) (lf 101716973740197)) (node (lf 1826971) (lf 9076861042636729712710) (lf 1826971) (lf 1826971)) (lf 9445881521099733975230)) (node (node (lf 14026924169) (lf 1130493675819008012) (lf 14026924169) (lf 14026924169)) (node (lf 1564843) (lf 1062968268442927112) (lf 1564843) (lf 1564843)) (lf 1908965) (lf 3424567)) (node (node (lf 10773348927599370608644) (lf 747682760361295894) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 126458200129735) (lf 936849887495585812) (lf 126458200129735) (lf 126458200129735)) (lf 68726792233005) (lf 112160655638556)) (node (node (lf 15772000427) (lf 138001997414448) (lf 15772000427) (lf 15772000427)) (node (lf 15101206733) (lf 140751985213476) (lf 15101206733) (lf 15101206733)) (lf 66528440148023) (lf 139650862661696))) (node (node (node (lf 11342520453) (lf 136352327729216) (lf 11342520453) (lf 11342520453)) (node (lf 65424633159703) (lf 1108013062084804712) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810637) (lf 140753327816812) (lf 1810637) (lf 1810637)) (lf 1157564758855778496)) (node (node (lf 1946329107) (lf 1130533258238197772) (lf 1946329107) (lf 1946329107)) (node (lf 8389107765) (lf 118759604977676) (lf 8389107765) (lf 8389107765)) (lf 7986798663) (lf 3359055)) (node (node (lf 10846928735012546469894) (lf 140754333909014) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 119311039013063) (lf 118757322522646) (lf 119311039013063) (lf 119311039013063)) (lf 8523735147) (lf 9297942725255005323292)) (node (node (lf 130304812884133) (lf 17181925424) (lf 130304812884133) (lf 130304812884133)) (node (lf 2007257) (lf 1153035864956862502) (lf 2007257) (lf 2007257)) (lf 9372063017957968363702) (lf 7527046293573482151976)))) (node (node (node (node (lf 872488965) (lf 8265105207707556298792) (lf 872488965) (lf 872488965)) (node (lf 131404458746023) (lf 118760544624710) (lf 131404458746023) (lf 131404458746023)) (node (lf 135804653068487) (lf 129756868476976) (lf 135804653068487) (lf 135804653068487)) (lf 136905641107641)) (node (node (lf 9887797121270128132100) (lf 1130494775062216712) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9076653868811560468630) (lf 6051162634893771505672) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 193520556818512) (lf 3211535)) (node (node (lf 117659959222418) (lf 118757658837006) (lf 117659959222418) (lf 117659959222418)) (node (lf 12953575607) (lf 972867688995258382) (lf 12953575607) (lf 12953575607)) (lf 13282128667113555558440) (lf 3342697)) (node (node (lf 22542605918217) (lf 1107975678689460260) (lf 22542605918217) (lf 22542605918217)) (node (lf 128656552321162) (lf 7305658340891777351716) (lf 128656552321162) (lf 128656552321162)) (lf 16577880243) (lf 136350985551916))) (node (node (node (lf 1105927) (lf 7527172396562072010796) (lf 1105927) (lf 1105927)) (node (lf 12282405043) (lf 1044949473161969744) (lf 12282405043) (lf 12282405043)) (node (lf 1117015867454570696) (lf 1062977067757174888) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 141304224653533)) (node (node (lf 7527046286980775231620) (lf 1130534357481406472) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 499739) (lf 118756382998536) (lf 499739) (lf 499739)) (lf 1990887) (lf 3309863)) (node (node (lf 10478164998020038606860) (lf 891797948303196180) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1876169) (lf 1153035863346249742) (lf 1876169) (lf 1876169)) (lf 1925227) (lf 3506557)) (node (node (lf 101716168319113) (lf 1062940781927301158) (lf 101716168319113) (lf 101716168319113)) (node (lf 7449747527) (lf 8560181053094384680996) (lf 7449747527) (lf 7449747527)) (lf 139104933028021) (lf 138550545711156))) (node (node (node (lf 11208351879) (lf 117659421818926) (lf 11208351879) (lf 11208351879)) (node (lf 134702591025317) (lf 130856380489838) (lf 134702591025317) (lf 134702591025317)) (node (lf 2056395) (lf 1071975472529522768) (lf 2056395) (lf 2056395)) (lf 141304359002337)) (node (node (lf 1712269) (lf 137998104920076) (lf 1712269) (lf 1712269)) (node (lf 1466523) (lf 8781713103371979554824) (lf 1466523) (lf 1466523)) (lf 15906676901) (lf 3350935)) (node (node (lf 125906229469349) (lf 138001058545686) (lf 125906229469349) (lf 125906229469349)) (node (lf 126458200121478) (lf 972891878654083092) (lf 126458200121478) (lf 126458200121478)) (lf 139104127639725) (lf 6420223628153316507676)) (node (node (lf 1053937981860438154) (lf 16846094384) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1761491) (lf 101166210220070) (lf 1761491) (lf 1761491)) (lf 136905775538391) (lf 123159664394326))) (node (node (node (lf 1006739467) (lf 9372081008709192351820) (lf 1006739467) (lf 1006739467)) (node (lf 105015777091751) (lf 1130534364192292972) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832738461) (lf 1153052362060709992) (lf 14832738461) (lf 14832738461)) (lf 3195139)) (node (node (lf 99516339626131) (lf 1130537656284774412) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953559221) (lf 1153030365653811212) (lf 12953559221) (lf 12953559221)) (lf 16577798375) (lf 3359067)) (node (node (lf 10847144912193109417990) (lf 101166076878884) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 128106595147913) (lf 1044936278686892054) (lf 128106595147913) (lf 128106595147913)) (lf 8523735087) (lf 136349911810076)) (node (node (lf 1062944631225090188) (lf 138002669437008) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1810581) (lf 1153049059096592422) (lf 1810581) (lf 1810581)) (lf 9372058511608756486326) (lf 9371720700947792756776)))) (node (node (node (node (lf 2483134469) (lf 138549740404776) (lf 2483134469) (lf 2483134469)) (node (lf 1071952929991475342) (lf 1062958374113345606) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9076798002144061571222) (lf 1108015258624950320) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 136904835801273)) (node (node (lf 13758472331) (lf 138001058430984) (lf 13758472331) (lf 13758472331)) (node (lf 106115288719529) (lf 8707502788712033533960) (lf 106115288719529) (lf 106115288719529)) (lf 17248821471) (lf 3375389)) (node (node (lf 1543675913) (lf 1130533258372415502) (lf 1543675913) (lf 1543675913)) (node (lf 17114325175) (lf 1153011674090078222) (lf 17114325175) (lf 17114325175)) (lf 136904835915977) (lf 3482023)) (node (node (lf 57727112241161) (lf 91269867372582) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249052440094493458444) (lf 101166076002340) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 68727597867123) (lf 100067235512366))) (node (node (node (lf 4764803079) (lf 9150503889449974857772) (lf 4764803079) (lf 4764803079)) (node (lf 16308953267) (lf 1071971070926241872) (lf 16308953267) (lf 16308953267)) (node (lf 1827037) (lf 972891882009526342) (lf 1827037) (lf 1827037)) (lf 9335178535360133824700)) (node (node (lf 1215997189164187654) (lf 1130538755527983112) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1007679) (lf 118759604944904) (lf 1007679) (lf 1007679)) (lf 7315726437) (lf 3457327)) (node (node (lf 1581213) (lf 1130531059751780372) (lf 1581213) (lf 1581213)) (node (lf 125358017413252) (lf 140751985033230) (lf 125358017413252) (lf 125358017413252)) (lf 15906726059) (lf 3408255)) (node (node (lf 828755251310133384) (lf 1130537658029604902) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7449665551) (lf 972891879727824932) (lf 7449665551) (lf 7449665551)) (lf 139104664461493) (lf 123157516910646))) (node (node (node (lf 13356032135) (lf 138550143057966) (lf 13356032135) (lf 13356032135)) (node (lf 9002857885867424759972) (lf 138005219836022) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8389402717) (lf 1153049061915164752) (lf 8389402717) (lf 8389402717)) (lf 141304224751841)) (node (node (lf 3422724115) (lf 1130512367516958732) (lf 3422724115) (lf 3422724115)) (node (lf 2056347) (lf 1153055654153191432) (lf 2056347) (lf 2056347)) (lf 1892455) (lf 3506497)) (node (node (lf 125906229436549) (lf 1044920335768289302) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259986953) (lf 1153049057888632852) (lf 57729259986953) (lf 57729259986953)) (lf 139104127393965) (lf 9297915703657241051164)) (node (node (lf 33538393350181) (lf 138004547862576) (lf 33538393350181) (lf 33538393350181)) (node (lf 14430134419) (lf 140748628820006) (lf 14430134419) (lf 14430134419)) (lf 136905775308983) (lf 136354475212896))) (node (node (node (lf 13624254603) (lf 139654620758136) (lf 13624254603) (lf 13624254603)) (node (lf 135802102669463) (lf 1108015261108060268) (lf 135802102669463) (lf 135802102669463)) (lf 794719) (lf 3514795)) (node (node (lf 10537312389) (lf 698139315632504846) (lf 10537312389) (lf 10537312389)) (node (lf 12685058205) (lf 1044953870201847820) (lf 12685058205) (lf 12685058205)) (lf 16040911047) (lf 3440993)) (node (node (lf 100616656707719) (lf 936838892849070116) (lf 100616656707719) (lf 100616656707719)) (node (lf 15638143177) (lf 972891878788300822) (lf 15638143177) (lf 15638143177)) (lf 139654017663206) (lf 95668786282536)) (node (node (lf 1433647) (lf 138004280049768) (lf 1433647) (lf 1433647)) (node (lf 47834326425623) (lf 14497022000) (lf 47834326425623) (lf 47834326425623)) (lf 206716307161192) (lf 9150395800859894513704))))) (node (node (node (node (node (lf 1138821) (lf 109962437656616) (lf 1138821) (lf 1138821)) (node (lf 61026049777679) (lf 138005085356148) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311441748119) (lf 140750776483888) (lf 119311441748119) (lf 119311441748119)) (lf 136905775456441)) (node (node (lf 24740957888523) (lf 1130481580922486792) (lf 24740957888523) (lf 24740957888523)) (node (lf 135802505322663) (lf 1130537662861443182) (lf 135802505322663) (lf 135802505322663)) (lf 17114603743) (lf 3293449)) (node (node (lf 3691175955) (lf 85221681004558) (lf 3691175955) (lf 3691175955)) (node (lf 1564735) (lf 828743704826249230) (lf 1564735) (lf 1564735)) (lf 9076870068535266164902) (lf 3162467)) (node (node (lf 819750800968704134) (lf 1130531060825522212) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8560262142083443769480) (lf 1153049058022850582) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1144045712696983726) (lf 1376296))) (node (node (node (lf 1122437) (lf 95669054717996) (lf 1122437) (lf 1122437)) (node (lf 35737416622121) (lf 1130537660177088582) (lf 35737416622121) (lf 35737416622121)) (node (lf 14564384969) (lf 1071971072872398928) (lf 14564384969) (lf 14564384969)) (lf 2089211)) (node (node (lf 13758472325) (lf 118757658787848) (lf 13758472325) (lf 13758472325)) (node (lf 136901614280873) (lf 1153011673687425032) (lf 136901614280873) (lf 136901614280873)) (lf 9445746397716005191888) (lf 3178789)) (node (node (lf 1269787) (lf 140747891392526) (lf 1269787) (lf 1269787)) (node (lf 1441187619047702576) (lf 140747018207246) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 136904835670185) (lf 3449251)) (node (node (lf 10920940888539839889416) (lf 1130512369261789222) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 15906513101) (lf 140748494602276) (lf 15906513101) (lf 15906513101)) (lf 16712114419) (lf 138550143057966))) (node (node (node (lf 4764917767) (lf 7527082325669036064814) (lf 4764917767) (lf 4764917767)) (node (lf 11363464594523139899412) (lf 1130538760359821392) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1827027) (lf 1071975471858434118) (lf 1827027) (lf 1827027)) (lf 141304358887615)) (node (node (lf 1171597) (lf 1130484879725854732) (lf 1171597) (lf 1171597)) (node (lf 1548443) (lf 8707800026287440527368) (lf 1548443) (lf 1548443)) (lf 7852564517) (lf 3391797)) (node (node (lf 10773132750418941878276) (lf 140754333892628) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 12027736550504451858438) (lf 118757188304916) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 68726792478797) (lf 94568469331996)) (node (node (lf 3154485291) (lf 12349300784) (lf 3154485291) (lf 3154485291)) (node (lf 6510223433) (lf 9076734923155465437220) (lf 6510223433) (lf 6510223433)) (lf 69827109511271) (lf 117660629778496))) (node (node (node (lf 9740205152082650513412) (lf 117659824472116) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1499191) (lf 1071984265065775208) (lf 1499191) (lf 1499191)) (node (lf 1843421) (lf 140753059381352) (lf 1843421) (lf 1843421)) (lf 1157564759124410560)) (node (node (lf 14161207443) (lf 1044920335097200652) (lf 14161207443) (lf 14161207443)) (node (lf 8389140541) (lf 891789696731316236) (lf 8389140541) (lf 8389140541)) (lf 7986864231) (lf 3342663)) (node (node (lf 30239724216359) (lf 1130534358420930582) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564270279) (lf 1153012774138593302) (lf 14564270279) (lf 14564270279)) (lf 9298226494919463764140) (lf 7379481341585722294300)) (node (node (lf 95119232770189) (lf 135250333057072) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728661) (lf 972891879862042662) (lf 1728661) (lf 1728661)) (lf 140204310323383) (lf 6641602578033813061672)))) (node (node (node (node (lf 1204363) (lf 8265060171711282511912) (lf 1204363) (lf 1204363)) (node (lf 96218744414351) (lf 17181925560) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804250415255) (lf 1071971067906097200) (lf 135804250415255) (lf 135804250415255)) (lf 141303956283577)) (node (node (lf 42334217805837) (lf 738675560167014408) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653869361651925142) (lf 1108019659154571380) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1585320401457348688) (lf 3195149)) (node (node (lf 118209782145159) (lf 1130512367651176462) (lf 118209782145159) (lf 118209782145159)) (node (lf 4228309039) (lf 828752500919402510) (lf 4228309039) (lf 4228309039)) (lf 66527500509225) (lf 3211625)) (node (node (lf 1035927981531652230) (lf 1130534359360454692) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15772262603) (lf 1153056754604359702) (lf 15772262603) (lf 15772262603)) (lf 16577896691) (lf 112161729380396))) (node (node (node (lf 11074183301) (lf 7896026213243641315372) (lf 11074183301) (lf 11074183301)) (node (lf 1369129474381414440) (lf 140754334302278) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 15101272265) (lf 130856380727406) (lf 15101272265) (lf 15101272265)) (lf 14020088513050675216444)) (node (node (lf 95118293049477) (lf 1062934733338279944) (lf 95118293049477) (lf 95118293049477)) (node (lf 1116998273120764072) (lf 8781397851398063046664) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 1925349) (lf 3162407)) (node (node (lf 1269899) (lf 1130494775867523092) (lf 1269899) (lf 1269899)) (node (lf 1153027620231151800) (lf 1153030365788028942) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 9150634525732254580904) (lf 3391869)) (node (node (lf 101716168335497) (lf 138003206160422) (lf 101716168335497) (lf 101716168335497)) (node (lf 14832738445) (lf 140749837729828) (lf 14832738445) (lf 14832738445)) (lf 16443662517) (lf 117659824472116))) (node (node (node (lf 11208302727) (lf 105564793733166) (lf 11208302727) (lf 11208302727)) (node (lf 99517816152213) (lf 138004280311912) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728715) (lf 1153051260267364422) (lf 1728715) (lf 1728715)) (lf 9445881521099197104318)) (node (node (lf 1712271) (lf 747682759690207244) (lf 1712271) (lf 1712271)) (node (lf 1564827) (lf 1071975467697684488) (lf 1564827) (lf 1564827)) (lf 15638241445) (lf 3506487)) (node (node (lf 99517413531813) (lf 1130494776001740822) (lf 99517413531813) (lf 99517413531813)) (node (lf 117661167575174) (lf 118759605043220) (lf 117661167575174) (lf 117661167575174)) (lf 13429788191944845590572) (lf 1277980)) (node (node (lf 11745452171) (lf 114359611818032) (lf 11745452171) (lf 11745452171)) (node (lf 15101206729) (lf 9003056033251550101540) (lf 15101206729) (lf 15101206729)) (lf 65428660084791) (lf 1638472))) (node (node (node (lf 13490004101) (lf 138551351017536) (lf 13490004101) (lf 13490004101)) (node (lf 11437512784544503578646) (lf 1130538761970434152) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2072797) (lf 140753462034542) (lf 2072797) (lf 2072797)) (lf 1157563659344150720)) (node (node (lf 3556941843) (lf 1071941932861472780) (lf 3556941843) (lf 3556941843)) (node (lf 4094009373) (lf 1044936278015803404) (lf 4094009373) (lf 4094009373)) (lf 7986798631) (lf 3244369)) (node (node (lf 10847144912193109426215) (lf 747687708499165220) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 128107132035271) (lf 140747555078166) (lf 128107132035271) (lf 128107132035271)) (lf 7449960495) (lf 7896026204447548293148)) (node (node (lf 130303739076749) (lf 108864000450630) (lf 130303739076749) (lf 130303739076749)) (node (lf 1777813) (lf 1044953871946678310) (lf 1777813) (lf 1777813)) (lf 9372063017957968232630) (lf 7895981175048344272936)))) (node (node (node (node (lf 1409359877) (lf 9371909852132142661672) (lf 1409359877) (lf 1409359877)) (node (lf 131403384938639) (lf 138003206422598) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609976533143) (lf 130856380121136) (lf 122609976533143) (lf 122609976533143)) (lf 141303956185305)) (node (node (lf 9887797121271134789636) (lf 85221278351368) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 106115288719541) (lf 630578717843881992) (lf 106115288719541) (lf 106115288719541)) (lf 193520556802128) (lf 3244303)) (node (node (lf 963870385950048390) (lf 1044920335231418382) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953575599) (lf 8560027918612425900046) (lf 12953575599) (lf 12953575599)) (lf 108807751456828358694338600) (lf 3195245)) (node (node (lf 57727112241189) (lf 1130538757407031332) (lf 57727112241189) (lf 57727112241189)) (node (lf 1679437) (lf 7674593222366639472676) (lf 1679437) (lf 1679437)) (lf 16309182643) (lf 138550008840236))) (node (node (node (lf 1006706695) (lf 109962706092076) (lf 1006706695) (lf 1006706695)) (node (lf 12148170899) (lf 1130531063778312272) (lf 12148170899) (lf 12148170899)) (node (lf 778333) (lf 1099005864776204392) (lf 778333) (lf 778333)) (lf 9445872513900345131228)) (node (node (lf 1171471) (lf 1098963530357309448) (lf 1171471) (lf 1171471)) (node (lf 1007677) (lf 1044909887320358920) (lf 1007677) (lf 1007677)) (lf 1990891) (lf 3326247)) (node (node (lf 10537312397) (lf 1130512368053829652) (lf 10537312397) (lf 10537312397)) (node (lf 1646725) (lf 1044953870336065550) (lf 1646725) (lf 1646725)) (lf 7449976939) (lf 3539325)) (node (node (lf 128105521160357) (lf 1130533259983028262) (lf 128105521160357) (lf 128105521160357)) (node (lf 5436399631) (lf 8707755005684329529380) (lf 5436399631) (lf 5436399631)) (lf 16712114405) (lf 139650057355316))) (node (node (node (lf 13355835527) (lf 9150548926545760272430) (lf 13355835527) (lf 13355835527)) (node (lf 103915996881045) (lf 138004682965102) (lf 103915996881045) (lf 103915996881045)) (node (lf 1663131) (lf 1098997070293794896) (lf 1663131) (lf 1663131)) (lf 141304359002305)) (node (node (lf 1712265) (lf 101165472776204) (lf 1712265) (lf 1712265)) (node (lf 2056371) (lf 9076861008551869251592) (lf 2056371) (lf 2056371)) (lf 2007269) (lf 3375425)) (node (node (lf 99517413499013) (lf 891797948437413910) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646665) (lf 1153035863748902932) (lf 1646665) (lf 1646665)) (lf 130307900154029) (lf 6715371533333206204444)) (node (node (lf 1417261) (lf 127553751547952) (lf 1417261) (lf 1417261)) (node (lf 1990867) (lf 936839987327270950) (lf 1990867) (lf 1990867)) (lf 140204444672231) (lf 1753174))) (node (node (node (lf 80396297311661228071944203) (lf 138552827412566) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 105015777091735) (lf 1099008061853302892) (lf 105015777091735) (lf 105015777091735)) (node (lf 16980353181) (lf 9076870070726705397868) (lf 16980353181) (lf 16980353181)) (lf 3219847)) (node (node (lf 10537312403) (lf 1107970729880502284) (lf 10537312403) (lf 10537312403)) (node (lf 12953559213) (lf 972891878117212172) (lf 12953559213) (lf 12953559213)) (lf 15638257863) (lf 3318163)) (node (node (lf 100617059377319) (lf 138001058660388) (lf 100617059377319) (lf 100617059377319)) (node (lf 14564335817) (lf 140749837615126) (lf 14564335817) (lf 14564335817)) (lf 13503584176538450182190) (lf 138548935098396)) (node (node (lf 1062952877763674252) (lf 14497022107) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 2007189) (lf 9076861025044543668262) (lf 2007189) (lf 2007189)) (lf 2039929) (lf 7379481348182792060968)))) (node (node (node (node (lf 2483200005) (lf 139649252048936) (lf 2483200005) (lf 2483200005)) (node (lf 1071961176664260750) (lf 1130533262130511942) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076770979996205891734) (lf 140753461166128) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9187586568371679461560)) (node (node (lf 95118293049483) (lf 891797947497889800) (lf 95118293049483) (lf 95118293049483)) (node (lf 136902151184567) (lf 972859992011096072) (lf 136902151184567) (lf 136902151184567)) (lf 141302345441489) (lf 3391773)) (node (node (lf 153933104447496) (lf 1071941932995690510) (lf 153933104447496) (lf 153933104447496)) (node (lf 17114325167) (lf 972868788506902542) (lf 17114325167) (lf 17114325167)) (lf 136904835915945) (lf 3178869)) (node (node (lf 26940786647049) (lf 137999849750566) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027432139) (lf 891802890870849572) (lf 14027432139) (lf 14027432139)) (lf 68727597867109) (lf 112161863598126))) (node (node (node (lf 1543626759) (lf 117659287601196) (lf 1543626759) (lf 1543626759)) (node (lf 16308920467) (lf 1130534362313244752) (lf 16308920467) (lf 16308920467)) (node (lf 1810643) (lf 8707800060372300988486) (lf 1810643) (lf 1810643)) (lf 2089087)) (node (node (lf 11745222795) (lf 140747891343368) (lf 11745222795) (lf 11745222795)) (node (lf 94905178124558540946620442) (lf 1044936277747367944) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 7852597349) (lf 3178801)) (node (node (lf 1843357) (lf 1062934734143586324) (lf 1843357) (lf 1843357)) (node (lf 1630279) (lf 1153049057485979662) (lf 1630279) (lf 1630279)) (lf 16040943819) (lf 3441023)) (node (node (lf 1044936279962468516) (lf 1107976778201088038) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12322920488879407054918) (lf 8560226089090658467876) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 16980549813) (lf 1490998))) (node (node (node (lf 7305658333200028598407) (lf 139649654702126) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9002857885867424759956) (lf 17181638811) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510321693) (lf 9076861048134287851600) (lf 6510321693) (lf 6510321693)) (lf 141304224751809)) (node (node (lf 5570207763) (lf 936833944040112140) (lf 5570207763) (lf 5570207763)) (node (lf 9224227824150015983770) (lf 1153056753664835592) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 7449944167) (lf 3522881)) (node (node (lf 1026915284316102788) (lf 1130531059885998102) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 57729796874249) (lf 9076861015148939018260) (lf 57729796874249) (lf 57729796874249)) (lf 1135037413930598604) (lf 9371702679952213475356)) (node (node (lf 26941055082509) (lf 130852286480432) (lf 26941055082509) (lf 26941055082509)) (node (lf 16309182611) (lf 936849888703545382) (lf 16309182611) (lf 16309182611)) (lf 140204310421719) (lf 2031736))) (node (node (node (lf 13624270987) (lf 129752774959212) (lf 13624270987) (lf 13624270987)) (node (lf 100617327796375) (lf 1108015258960576620) (lf 100617327796375) (lf 100617327796375)) (lf 8523620447) (lf 3547567)) (node (node (lf 12147990677) (lf 698140415144149006) (lf 12147990677) (lf 12147990677)) (node (lf 16980091061) (lf 1062968268711362572) (lf 16980091061) (lf 16980091061)) (lf 16040911015) (lf 3473761)) (node (node (lf 127005875314855) (lf 1130517866685792292) (lf 127005875314855) (lf 127005875314855)) (node (lf 14564270217) (lf 1153035863883120662) (lf 14564270217) (lf 14564270217)) (lf 1144045712696983726) (lf 98967321215016)) (node (node (lf 26941189316623) (lf 129754721378412) (lf 26941189316623) (lf 26941189316623)) (node (lf 65426780905495) (lf 127555697705008) (lf 65426780905495) (lf 65426780905495)) (lf 141303956300021) (lf 8264961092519480180776))))))
set_option maxRecDepth 524288 in
private def p25327 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33bc0c884bb1b4f13e42954cef9b1e33ba6bcc5d3097133be6778d7917790a06140828705bd33be2548bb1007a33bc27c84f3172e2f0c5de8da300ce1a1c37b86b51b4e05c2677cbbd0976345a2b7cbbf19de15ba384c72b0e1212aa6dac4cd0a5d33be5d58cef1b672e5c6d8c199174133be27c8cef1b5f2d8c6cc8bbc8adf2efc66a856e9b5b14e42b14dab86d214a22bbc27b031915be5df8577172e363c2b74d9f8a7216022b7cbb10ade16266d18bbc8adf13c401e80670d061a24343872b0daa1bdc38486e70d6a0d1c69e817103fa16245e385cf095614d42b78d9e8b1313c40b881fd0b1136a61fd8267022d15de5df85771b1f36845d54577977e13e42bb84c91b522eaa2c4c4f51b1e12dc2c484ab0ade16045e14da9836214aa2bbcbbf19aa15da6d3c2011741369620b84589b4318645e44d9589de09b40b94d7989ee0dc41a8457797822efc5d88577177934f627881728e3713e4677463f9af22f0a2bbc03d1b46019c34486d50dce36545cb8577178e35b45b184f919de2eaa2bbc03d1b46019c34486d50e3636545cb86e70c0a15dc13d8baa8aef13e40c781fd179234f42bb84e9178619146514577868e0fec2f7863f0c8a2f0c29b85769b2b00f46d180671b2a36826d1c0171b2d36865e384f10d061a24343872b0daa1bdc38486e70d6a0d1c0b981710b9e07f425585350a6e367e5e18d9d89e616026cacd951b372d8c6ccc11d1b2f0fbc5a24d95881e2eac6c9c27d022936460ff81709a7b17c469e83fb178613a41a34d8f89e205cc1a3826707f617c26c6c1fd0185362e25184349adf35bc35b4d898bee103c6c0cd810869361e08483469b0b1bdc35a4d838c362f226c0c4a3179135fe0b98d7102e2099c5e381fd1afb13ec3228d3d096e161a204c409080e11626bdc20102e135e63228bc8884317b42bc84b8883f107c22384209aef017465e4d7587aa10726b9c58f09ae12e26b8c26d1ab535be36a87150a2535b627683ff068d35ae37b86869ad3013403942938a0201441a9429185220b2c1494d678996184c2974d65807e01d40014d6383fa160a34bc1ff02e202f435987230d2d358620683529abf002400281109abb00140894d5b89ca01140b9426580ae0d42130c26505860982656c05d19593566205834c9aaf0de408cc4cd0a51045608c800d022915a607081028acb15a425785649aab138c28b4d5389b6058a6a8c3e708b1353e26b85c29a9b0c6c1454d4b81c2044a6a4c6d50e29351e2698ca89a8b00740f281489a87163c69e4d4181c201e400845f38c4e189433445ef8bde12d42f94d3f8a06063a393c31719691b36137873f0e4e1b3269ec4fb0c8a17b269dc3d70b3134e63878d378e561c8269ac1cb002134ce02483469a6308d416f4d2f858e0b640f84d2d89fe12e2695c5850d0134661ad8d189a5306bc27f804f0315349e03386a98d521cac3414d258e221b0e39186c29a4714540b88d218b0a1c3268fc7290d7d346668c80670e521a0268ec35f06b2228268dc4b90c52164c22c4d198d5e1b8c0b985cd068d345e1be85289a2b13cc295432386160c8a399c6fb09211c9639985fb0cf719ec3924d138e521b8a688c2190b01343e27985289a1b1a443554d0b8b7e18e2684c627091217a4326432786160c9a683c5bb0b5612e2178c2f10a9a18c2682c7010e061b72681c53919fd340618c864e8c7711cc31d4cff8c4a18e431d858f09a212e267ec02509b209540da816099f7000c33bc6770ce933e631385d30c9a111c2cc4cf78926190c67ac7390df11a6e393869a99e70c7c3284cf1899e06b42964cef84f206c40c64ced89be1462675c4c1029133a61f283f308b1339e11e82de99cb11b41d94ce38b72187a670c23505190c9e173832699bf10341aa4cdd85fe0c0c0b14cdb8e521c32328c6270ca13366019801099af0f5422c4cd586d2332a669c1c903e1247e490891f08b1334626d80330679333e39586a8999b10341b6834e86df0dbc665c4f706a13326206836d06a5331e07182de810704bc0414cc58a0a086a661c5390af933065b7832d16d132fe313818f09fe140c3284cbd8a0a0d4265dc0e5022132e60708110996f03f407b8010996b072410f4cb38a0a0d52658c505031d1a4639186908ddb1cec37647198e461c62657c6250c7532b6282818c8de31cec3784cab8d3e1bea379c72f0df51b3e38186f28d931bcc38186ce8c971b2439386a08b43189c32542ed8b420bb43174ca98a721582653c4fb0af932960e4821a8a6713d429445318a6212b42994ca3896a12dc2be4ca1895a12bc2be432986521cd264fc0850a8a326a64ec4fb0bd932561758c9484470a541698222993707240fb4c998722116264bc6250606157431e47078c421c1a64ac62108ca16843174c9399060c92648c6d90d3f1cc434f4c8f829e0bec0f84c8d8db21b1e39886c6991703ac2cd83f8991308d4643c1c905f60b7a642c12908ca04ca641c72f0db11c1e232862e8dbf1a9c2c2c7290d5d160e2c184b30b0919fe33f86de8ce719cc38384aa8d7b1c7435e46bb8e761aea640c0e1002131fe1ea83f88e5f1cc439747398e761ce2351c08503ed19f617d81f2892f12ac38687290e0d0cae39c873b0dad0ca633e86a285630cac1588328892b04a422f82e5026510de24b8437092931f62a182d908b1) (q (ReplayFast.packedGroup 6 0x189c324464d8c4e1932327c6270c9d04ee095813a8a8718ac2a146398c4a18e231bc6250c6d18f6312863c8e0f0bcc383471580b21c6a35bc31d1a111abe02e8cb0880f11cc64b43a987520cf20fdc2d3059a0a32077c1fb176203bc02186b687e30f5420c41fb8d0e0fc420381fb1755101e343836b172e1a1c1f8804d080e0d3c1a88413082e12b427e8bc31bde1abc35bcde116251abe343840709ca25f44bf8041040e05c435787290d7e009c19e846d08b22e841d183a11b9208aa0fdc1af1b2d07d60fa82c503f50fc634383f1009e2ef438a86b701dd1c563438bbd07e2013c5b1804717621ade282837306a119d61b5835087e32d8c5cb8bbd0d0e37143438407008a03bc31f8bc709ca09b45d0819b1ab61adc36a87151afe17e45e286b10e5619d457183f1168935fe6fa8513080d2b8e34380db01a237dc5714d7d804e0dac0394d65833636fa5e4c0510e4313f41a8463f86e6102c14940ef880e03bc390863f06ae2ef41f68bc50bf2362231fcbbd174218fc5e48bc699b714e42af4bc981de336c203463f9bea2eac39080ef0bee101c5d884e30d0e376c207827d172e17bc0cd8dbf0c7d1c8607785f7080e2ec4271868716c6366c5a280db17562ef4390850f07da2f142fc8bc71792376c5cb80cb01a22c4c571801b1aca19e45d086f70d6a35f2390cba116c62ef46fa8bab01de101c3438721172e376c5e38cdb8bf237a2390cbb101de17dc6bf8bc88cef138c6d48cdb1aa903be5de8ba107de03bc5a2451189a636da077c687080e2ec433b851103360fb45e28bab1bea138c06880cb15c62c4c00d807503fe05c43588d930e562f1c33a858b000603bc39046778a22101c0cd8bb109c61a1c5b180db019603445898ae303fe006c0b88d650cee1ac26fbc01b1ac9378e2718d550e1a1b8e39486af0dc63742644c31b191114463438b97009e14441ab802700e606bc5d547218e42168a288cb97080e2ec42718bab1bc61b9437b8713177a101c6fa85109bc71a1c6ed8bc7080e2ec427183471ada0fec6f18b629beb101c25f8de89afb101c6ad82671af9376e02781af0aed35fe20384e3033636fc5e18d7f1bb637ce36a86b69be319142f74da98d5e1b8c0b98da9068d37be0cd8ba09bdb0e441d94deb84e20b7a6bec17103fa08046be8bc29bc3032c3434d8189f636026edc40709c61c5428a4dbf8402348a6d5c02706fe35a26c5c48919e504e609c80b49b07186c6c54d598a0235626a8c3f51aa11a1e3438ba09b0319142f5428980b20a2469f4aa588ce129a343cbbd0d0e360c5d546878d0e2ef45528d9b168a36042068daa9b032ef434383671b01366e1f78bbc9b2f09e46564d4989ca36c2343cbbd154a101c0d28bb106ba35245d586090c2a2f1c5e28ddb0e261bdc3438d969a932eac5d88407154a0d746f081a51a922d8c1f78b45002e366c5e38dbf1bb637a61f68bc49bb712fc2fc8d549b7f00f4203835d1bb5366e6cd8dbe8aef140c2bb4de78a7219142be4de1880e14240e08d4916c601646f08de58a0a337a6f0c4070a1207146a48b6303822a946f08bb09bc709e408a4de1807a101c1ae84e304f204541fd83470dc61ca43408d979b2e00f4203835d034a377e00b80669b1336245e34ddd86ce0d426edc1a51b431c4c6ccc6f70d0e019a659c05d196535266cc8aa4977f1a246a48514882b3524344440797562efc6d08406882310542084d618d0e08ac37b86c48adf016c6b04407977e133420343e387c61162203c56f06ae2efc20384f70a51376623683f89ba701441a84d8f86ae0d4267bc05d06a1102623f8cf6880f101c6c78bbe880f101c5528bab08122efa203c40717622efc5de83ef168a374c2798bc3023a2d8c02983bd162537266e48ae28e2f1cac38b4407977e363c2034dd7804e2f060d98072880f2ec45d5840717791a4e3948692880f2efc2038409837615bc1ab8531177d101e2b7835717422a945df84cd1ba613e45cb83ef168a04745b18bc1001212cc4bf897d0226101c00383e906760e542044bc183322f026e9cbbf0ade0d5c08c4bc189e200f44bf897d067a11b41f0840907460e845718bc103c6374c58981ff1b62375668f822a9ba7374c35787290d7e01fc677c0c303fa08aa204c40919de11626e9c4f11b6b34f40b8826703fa04446d7c00f018536ae08e8b628da3008c03945898e761b4415f456f8ade16240288aa500b636ba34ac4f71b5516262b78bb10b121a545de4da389ea36d234ac04f172e012c5898ba1009a2d8c0688ae30d2a365a6cdc32d17911a5606d801b0d2916262b78bb11b362e5c2788aa51b462e840298b13006a06646d886af0e521a042c480669b6306646c84da3954a2d8c5de8da31b362ec45cb80351b62019c27886890d0e1b5437b86e70d6a37461a381091a79366e5528bbd00b2366a6e7c4c91b59373625b85808adf15bc5528bbf17560e040dd8dcb804e01ca6e4c1e317811a56024807503fe359433a872b0d2a02f26e3c2d3043137160658b129b8705c41168d1f9a3e1aba6e0c2c5043136d61c08db49b6f00b46db4d93881e364a6dfc27d055936f629b85509ac313dc1b88d609b7709b46b68d3d1b0b36143724db9899200b41b48db787620cf26d9c3af074611626d5c4cd1b551046208845899df126421a456f977e15bc6c78cef1b66) (ReplayFast.packedGroup 6 0x1ad41bc8d6b0752019c00a8b0494fb31dc6788c4d06de36c45408a7d00aa383470583b518bd38360198ccc9c1713341bc83a9160a30745e981f503be1fac6ffc1b118750ea601683a89af7033c62f4d0b807200ec6858b8899e30dbc02b8cd4999b06b4666468d89d635ea1b7cc1d18ee34f456b8b410d1a16146ff8bf707720ef462f8c4d00ba0dba346cc3b1c0a34f456b8c1d006e36c463b86810d1a019c6788b0500ea382c5af8ddb077a3132705ccf1160a0d5c70284cd0062380c19e8bd3072e077c04a4cf199e231346ed8e0996be381e1f78c6a9c0b34f456b80130032005c5e98b5f1c0706dc2678e0184a605826ffc4eb0de937f6265860b0a5137ee02d8cca9be313ac00a8df09bf3184c63c4543871e150a6fbc235051d33c60168cf09beb13dc1b48d669be3081c6f7c0671b8b34ac0b84db19b6237146388d3d15ae30740cc819f17ee30ec5e98715005e36266c48b889bd318741c185309bc313dc30e83710a5d376e69e8ad7023a2e242b78c6a9baf04745c44dc99a7a2b5c08e8c3b04a62d7a6e2cd3d15ae069460e4dbf86d20cf26ddc505031536c669e8ad71b622f4c0cf8c1c99e334f456b835706b633c26d8cd3d15ae30ec6d88bf7033230726d8c1911a7a2b5c60e81a518e2133c38a81611712094c6c4c11d16bd34f60688d3c977317dc5dc84349a7b34f40388d3d032230ec0d78bf7183a36c45c48045037631c427281b517a62c1400e81df19d61a9c2c28d911682012c0b8820118ee333c3878d890e4231346db80cd18bd36de1ac85149a7b34f46358db7004e0dfc0394db780a2012c62683b7168136c65828c6b1b5630ec6358c1d032206d40dd81af17a631c45fb84c103be13946cd86a70d56333c2c286c30e1e34245a080cd18be1454115835706b208046268c77081a2e5a6d4c3fb094210d26cdc01d03be05226c9c40d1a7136266358d85897e0fb463c4d8389b20582692c22b1a4a14626c0c02500e535fe17d8c9a9adf013c0394d65899e057a6a4cccf0e1e14526a2c0d1076534f606b8c5e9a2f01242788d7a9a172fdc38a8c3a99e3317c26683a8999b13e42678cb1831a062c0b08c8902bd2f3e26d816097870b340fb4bbb89b6057a5dcc49f18f52ed6272819d02e12e863228ba08e63085c27f818e87d7085c39843e387d60f8a5d4c5a509712e5618a832e962f074425c4b158966157a03dc07b03a900fe58b803f06fe2c5258bcbb9162e00fa58ec48d02852c6e2798b19899214aa58bc37f06d62eca588c31d05bd17d665185f4961f11ac31b4b0d809a352a585c4fd06a92c263018df08d2f14e46b9403f807e013c34b8dcb035e2c3a34bc03f009e372c077803f009e1c8c0d78d0a852703e4074403f807e0a4c58c8b0f178a2c52149c0ef076e00fc38e80ef05262ea45dd86190a610a4e1db81bb0e3a2ea201fc03f05262c2c58b8b0d03361e0414981bf162a360c58e429381de34e406883b7176a2e545cf8ae11a2e1a5a01fc0ef007e0a4c585804f0e46375c6664293962200fc5848d3d01de0a4c58d8bc5007e2c3a58dcb11007e2c240778d3d05262c660dd8b0e8527333458b80510526139401383ed163601cc58c826d0bf2064425f8d6f1ab500fe01f804f1bae2f0a5e2c61d0a612f0e01f804f0e46009c03981af19e203ba01fcd3d1a7200fc5e28bb9876e03ba5ccc02716c3133419e403f9a7203bc5cc803f076e345a01fcbcf01de34f41f68bb916222d8401f8cb103fe05c41db8585176a1c3425f85130bee2f0c21a4bcf89ca13c45da4b99972a0d645cc4bb9979e0d645dc4d3d962a03bc69c83b717652eb627a86070a5d2e7611d80e897272eb45c9819b1739146e19e84d707f1146628d84a90a3134ee06d801b00ea33ea69cc051069d1c76028871c9a330e440414b6592f225ec22c4b6196ca0d645b042238636088a588c0271621345e5da8b9503362e7a588c04d01de0d3c58880730376345a588c04d00e601341a780ef01a22c440d78d17961e342e1db8ba8962306440df8b11076e2c5468584a31639342e21a82a102292c465da8b11172a2e7c570869789ca01d434b4d09808207fc27281709a0313f41a94cf1975a0d645d44ccd962e0d645884cc98bf2144a658cb9f06b22e9264bcd8516c531f630b8434978f128c5d34bc5978610d430b8bba9787128c5dd4bbd89a60cf25d8c5230c0a18442cc84b8975734e42d14099813200425d0cca31b011cee2798cc28e6313fc0c5472b8c2e1b82394c26702291c8e28283528e3b13dc1a9470b89de3462210c4fb08411a5e02086968e0713946b247018c5631f237bc0371a911bd601d8db08ddf01246dd46eb8bf230aa178c62105e11ba63128d0a8dc3133468b4133825204ca09ac129026904c609481308c83188c32042ed8c420bb2317c6210c5d18c631086308c87188c32146a58dc21a9236ac7030e011a2636a86888cf31bdc33c46e58dee1b9203bc71d00ed1b4e38e86e88d731c7435c46cb8e621baa21dc73b08751a3e39d86ca8d171c8c37746718e561a3a001c729000512ae38584aa88771bd421d42bf8da60afa03bc68b00ed000e33880028cf319e40014b9789fa0d325b1c0491a792d163148d3a962713146a2463b8c4a18ea571c6271a0125fe02d8ccc92fb016c664471b89f233c2074c12d01d1166631485988c93))) (q (q (ReplayFast.packedGroup 6 0x2e410286bd18d62d7c626807709e237fc5fb407789762a045e98daf06de02e46358b5f189a2ee435e82051b6202dc69e8ad714f629fc5828b89183a361461d81b117ee019c3418681199e1614689814916c60d1c0ee81d904d609a408582bf19f60e3403b4b05983a0dbc05c8c6b16be31346c486810b0a365c02984bb15022f4c6d78bb91b6234f456b8d85160a01e40614d89950236bc6c444bb98762f4c635836f0d7a13cc25d84c71bf214a2540c36f017231ac5af8c4d1a7a2a0456b4bd38d7a2f4c1024c8180a632026d7c6bd1c0a30ea635c6bd06fa31aa6cbcbb91b6202e41b781fd042e2fdc6c7c4f102e136265dc8e109b0b349c6cd4d0b83fa099c638c3fb1b092f4e5e981b718752ee635e8d3d1a162b5a35ecd3d15ae1af45e98bb9007200ec01e8b8917ee31346cb8c3a97732ee4626836f0172382c5af4bb99a7a2b5c5dc80171c112ee669e8ad718e20d742718e110d0216146898bb9068d36160298daf023533de029811297730fec35e8bd3040a2ee45c48e151b622fdc63dc72916c52ee61028db1021230ec5b181a917ed0ba60848b62841b130400c86830d02333c2c28ceb02962ed417481c704192d0600c8d271c491af669e8ad70d7a313401e8c711b62386235ec0b90d7a031c58246bd98e20dbc27e80b900ae363c69e8ad7003205141028db1183a38940e281c10d5a1cc46b5827900ce00e45c4420d89ca00ec5da820d02e508161028c1c841b08cc187820d0d7a0afa102cb411a7a2b5c1b780b901be2fdc01d8db1040a2f4c00c80670d06333c5dc8b5f18f62c14712836918e1337e2608514977331ac6268bb906de02e406f8bf71a7a2b5c1028bd3007636c470c837d18e132c6279860b0a5531ee06380b898bf121c3264bb9968236c44034b4181720dbc69e8ad706ae2d7c626835d168231c25afc0570e412d061b784f319ed08161b78d3d15ae08145a083570e4231341ae8c7109e6133c2964b4196822d7c01784db02c2094c61d4b41840a2d04626836f09fa0d5469e8ad718d610346eb4b4198760dbc05c80df17ee13c41028d3d15ae00ec6d883eb1b92094c5c48b5f1b6a34f456b801706de02e406f8bf7007636c4364cd990d690fae26d803302c1081669e8ad706de02e406f8bf7007636c4002805700a631345c4820518e20d7461d8dc902c212ec6f185f7055e0cb463d43bb89b60ddc1d442058172014c5c48005099e37240b040df80aa0faa05cce070171037625a8dcc817330ec5af8c6b1a7a2b5c08e8b41196231c469e8ad7002e00dc5dc8bf7033a317c03386810b0a2ed42728173040a02e4626836f09fa2e2402d8cde8173005c01b80670d02344c3418347077602e467d80db01be037413786c90801317e69e8ad706de0d7c1ae8c5f189a13f44be8dd6996334f456b801717722fdc5a0803706de13cc6588bd3032a376c6268c6b09e2187460e8d910d6a35ac033835b1aae317a658cc1d036e133c1b784f31a7a2b5c00b8bb917ee2d0401b81991bb6313463584f10c3a1bd429786b506ae36625dccd3d15ae2ee46388c3b0e2a385c5c44c79805e380a63bc1ad02c12f3e26d803319612ee65dc836f09fe31dc69e8ad71b122ee41b784ff179e31de02c818d04f230ea5e7cc77177234f456b8b41183a00dc5c483f718f236140098019179e2f4a6c2cd3d15ae2d0401b8c1d177231dc5c483f718f206940338683199e36145e980311c4a33ac58281d71a7a2b5c0d281370206003c05a8331100d361663b8d3d15ae2d0401b8c1d17722e241fb8c79005e2f3a63ccc79097e34f456b81a50486388c3418ccf1bba052c6c24ddd9a7a377456b4e239a7a2b5c0338ddd803236166e48bd298ef0dbc27f8d3d18ee2b5a5dcc36f09fe2ee4626805d1bb92ee669e8ad718d6388c6c28d3d15ae0d742718b41006e30740d280670d02344c1a383fb076e317c1bb8d6b0e262ee46aa4e27882e0d52711c0191c4538962608d9a9c4738545e94e1f8d8608aa70cc4e306ba00642608e1a99ef0d5c678c4cd0a5931de1ab835d19ee31321b7cc771b620dbc6388cf1160a386470f8bd3183a352626084df1a92366a710c015006e019a70fce1f0d02161463b8db11a7a2b5c7108bf700761a3460e4e219c3e35ac3898e1918ee0dbc63884df1b62145425d84bf006631e461d8255035205826cbc1a91b2d387e70f8b891a7a2b5c7108035007600f45fb8c4d1bca31aa710ce191a7a2b5c6788b05002a36c40334e1f9c3234f456b8cf1160a00546d8803900ce31ac6b587131c3231dc1b78c7109be36c46c285149c3b005426f8e1b977e019a70cce1b1c322e2270dc36f18e234f456b835f18be0d74626897f18d5386669e8ad71c2f31ac08e83ef16bd33c61b78c711a7a2b5c678835f06ba317c6268c6b1c1e12b41f7897d1b1138466d88d3d00ce2b5a678ce111b6234f456b80c7168200dc03380c7168233c46268c7706de31c426f8db11ad61c4c28a84bb1c1e0ee462f4e15835230ea709c207176937766ee8c6a9c2331dc6788c4d1a7a2b5c00c8bd309b6383c62f83b9018e2d02707c3650751382e1b38c6a9af7094c0814cf198ee0ef41da8b410192317a53ec4cd06f20ea21b7c36f1a7a2b5c6788c4d14fa2a061ad8d7a94fb31dc6788c4d09d234f456b803d183a36c42668a7d17ee08041da817118be) (ReplayFast.packedGroup 6 0x7f410b89b1033213c40b886b1199e2c4c01989849c3700f425e81a506ba138c70d4bbf807a078c0098075177e00cc01889851276067c5898e698d4e1aac001869101da02425dfc4bd034a0d742718bbf1c41395673481e31432069473586b10d8208ac0fe8031126a39044868d09134a047427f818f1caa255a735c457025a11342228453025e333c5898cd916c939a627e8e5d86ca0d42520c70103c601847178a41073228d401981a501de389472dc6ab0d8608ac0fe8e4101b1290622b844507660b1c16c81f703c620ea506c35706be2d7c50c472b866e20d2380c1e304d638bc00982c705b207dc22b812b088a0b543808145098a067c6cd86a71cb61cac1d98a0d007a36141ad8a410062098c49c82450ec220a452fc08901da000a506ce5b09e601840098a0d06ae03645af8e5c941b067c2628d9b0d5a35ac355869103c636147108001012a0e644888a1106d22d7a395c26b09e61cac6ab8a5f0c3227da395c4f30e561874370472b8e56283272ece5d0dc2185c5164e5d888a114c7354e5b833e13146cd86ab0d2213cc0f180130996397404a80011b0a0d5c72d85289cc328541ad8a309cbb067c2628013073239741ab837906d2361401e8a109cbb0e641f68a3109e6355c72dcdfd0c262832380c26b1c5e04b409787011cb633640f18061058e0b640fb844508a606f47308e691cba1874735c03107f139a62798e69133218646ab4e6988ae11147344e6183c60b1c16c81f708ae11143098e5d1cc239a61d9883a9cc313cc6ab4e5d89e60e646ab80ee9cb71c040f18061058e0b640fb8e3d1c6a1fc26fac12f042e030a380c701035a396a380c26b025a04bc66c80df00c225d406c8de9130109ae71782d9059e09ac10d8e5d0e02067c0198e4c8e0339740c882d9059e09ac10d821f088a113422b84530e0238bc16a8e611cd2397c0d088ab113613e42668577097216646b38df506f2227c1da88a29cd30b64167826b1ccf032c10f4e61819622ca72ec26b03fa38bc72e8e611ccb009c4404e63999e1b02730c1e304561b046678b131cbf00cc013888e9cbb0b64167826b043607f471780131c7a38b472684c50292396670f86aa9caf09e46af4e5584f227ba726c031125604b408e8975129209e4088426b9c5e0b1c16c81f71c7a38b47268e5104d6223c7298e551a3e25ba72ace3d1ca209ac729888f058e0b640fb8e2f1c9a38b40098e551cae063c72c8e5b836225d272cc88f038a09e44a4811d006224aa72bc4dd0a0a13e44bc8985007a12f41ae8e1a9cab04bc3f2820301862402729c88f032238d40d2818b09f22612135ce511c7a09ac0c88e35033e06840c584f91155391e067888484d7391c16382d903ee38bc71e8e4d0a6e38b42628b130d561c642a883990d86393c2a7822b045e08047298e2d025e09ac061891084d70b1c16c81f7064218b422682cf04d6194465f864f0bb612943374e53920a033c4d44e479ca20b1c16c81f71c5e38f47268e2d0026232c44084c5033e052435385851c8e394c467803b0d19394e46584c50026067c0a48ccf0e1e394c47381b111ad394e26f851506ba236c47180311bca231408e88c89c8f0b1c16c81f7025e391c3f24e51804e38ba727c20304553936716898d1c9a009c4594e4d9c9a067c3bd4e4d91de115c2228027006222cc4a18e4b076628f43c7c3990f1d392e096812b023a280c52a89650942044414e81429a3f0804275803b0456347c0b84e49819e246a723c2030186230a716ce471c5a23aa723c1df03c62622722ce45040607fc4dc4e4588ae11342228453120a390e100891e9c8304bc0614e3f8186241a71ec12d025e336271dccd9119538e616c82cf1a2137be09780c303fa37ba71bce33070238d671a8193033e224a71ac96f0332223a719ce330342066c4b74e33930a064c4d84e3186d60da40e04e2f825a04bc0084e2d83c2232a374c46f05fe1ba25e7c50500ba2f3a715c08f026938a6315853f08b1388e22f8b889c2f0f542114e1582fe0702708c1cf043d16f62d685bd0971313623f8a7f19ea124253fc31114fd02c6058813a84431764244864c843b0884166821c85e3116c62682f09c1705dc1484e09863605dc0fd821a9c0f121c32c8e05863e193a701c503031137fe22e82ec9bf30f74074418780aa061a6d7c4d502bd32c60758cb08e4b1c9438342498466092253fc47f14fd118623082f09a9b16d431c467983063532255c67909551b3e2408dae88031b3c2004dc988d60c0c2438655063a32bc326864f0aaa37226eec0a51bb9378e0e4831f043d377604d80109bb7053c0de465d8b6619726ebc44f07651976181865d08d618e26e6c4ff0311372627d8cfe9b6b1ce43214bdb832a2f6a6d8c183018208626d7c5c90c81365e17984650a8a18c26c4c14f04b934f61ea841a9963166c12f4c6b80aa00421bac4b106e9313639a8c3b8daa123a60ec1b51b012fde05681f68beb13ec2fa4bd38a020d325dcc5750c852e260798132960b0b4c0f9473f8cf61cfa56bc317043d2a062e8864084df04241374a7f8b961902367c6cf0e8129ee2808dd28e3b0e5422c46bd8d3e1a6225dc1f1039a157a1c6c03117790dd625b855e86df05dc10c42bf853a0a7c298426b904e15d4422426980b60d3a102c02502bd07761ba871c8173132c658407786de)) (q (ReplayFast.packedGroup 6 0x33640f887308e03023c38083570eaa228c1ac8e8d113d1d56380808f06ae0d7c1ae8e8d1421023e096812f19b2023c38082bf02561d54440888f03be068471286ab114e1b0c11783210286128c45f4755825a04bc0d2835f06ba28c446f8a3d01de28440ef8e250d561b0c115820113523794008895b0062047449c408f8e020d5c15f804305b20b1c71e81f1105a0d7404788e311b60e9c1c68e90811f069416382d509be023c4c68a5503be0e9c1c6894307da2a141318e4b01e309143f3408f998a0694047898101e22452047ccc5034a0b1c16a8e6f074e00c41f68263011e24ac47e80f183be38947318e4e811f0b641678cc5043e0694284812b01e2077c48082030eaa023c07988468eab32f43aa40f1802a06945128671199e3a144808075006e080c048882301e233ea512c6c1023a393c11588ff1bca391226fc1a508ae1134222845316ca288450a81df09823894737803109be1aac667893507da1b0c3878a250456047428985f903fa08044ab8a2905122692416c2c705b238f40f882bf00860b54440888f03be229c737803111120fb445b8263048a20b2662c2d9059e04bc0618cc504c91c06096812f19b21c02398c4d31cfd1c0668082bf1d0606942848701002a39343988e751bea260273ac36d100e32f665e81c09c9b138c01e8e1900ce26046b587130a2a12fc1f689908e030afc0d288e31196130400c8e8b057e069438088ef09be145420a8e8e9a030afc74181a51c9a34044714e4d825e04b466c82bf1d0639f43988e4d1cea37d2726c2bf1d0639f439881a50a1204b4097898106ce201c0088e4d03813a365af80d89cfb00540d2812f09c600f45a080ef076a0edc4c689011bde030c10b896e8e6306942848457089a11142298b651682352401d8037007228844d2890d12ae037c3988279038937d60d28b411a9200ec01b8a55135a37d448a4e75834a077c7128b410d5600dc01c86c3045607f473a8e4111fd34067468e931196130400c8e8f1ad61c4c28a84df09c20d9c4778e7d08163402747c06700723a3a749c1a51d1a04b40978011005e3a46462811d1d1f39d44644e8d825a04bc66c8e8b9196236c70cc03d1c313a2606788a28e0701243814e8789f6379a742c1a11c493a0e44082bf00860b6409682c7025e33640f8888f03be06846a488b30a72134c096812f0ac63a0641b8333002139fe1d38dac9cfb069447b89951682352401d8037151226fc6fa89249cf739ec27f84fb137d39ee5448503137139ce01e83469caf14e46964e3f832e25ca4f1c9cf12fb134c73642bf9c7e275c717897d057e009c44b42bf834606744b989c7133a00bc4988e57057d25f671f89d71c5e39cc4e9804305b20b1c4f18027112e0d7c1ae89cf139600cc01883a703e224c44be8e798966158a73ac12d081a044a4f1ce2f004e38fc4eb8e2f1cf2004c4e988971cea278c0334e79898200cc4b949e38d06333c009803313c625ca73bc15703e139d6096803d007600e44e5899d12a2103408d8279138d39ce26980429ce306440d189c71c0225ca737c4d306ee39b61d3833c93c7052c1f783ed126209144f14e6589460cb40a146118c223992735c21b0185396e26483830a5138fe02184c913a60df471f8e5b0a512ec629c8529176214b2734c37d058e11141d38d570c221594732c6170c7138fe16c82cf025e13cc27c84f713be086c4e583bd1c7d397e2d983f89cab274c297c37d0c3a14ba021ce2f008600cc0138973112e274c72a8191034606544eb89c7133a13341be861d1cbb13e42974e55858e0b640fb8e2f0086276c46989d3006625cc0f280311262009c44b801316261aac35686911ad639544eb8e5d139e0e641af80950002019a72ec9d712e62c4c3568d6b112e0ddc72e897d139600f41ae806692fb25f415f4e5d93ae25cc5898ccf0e1e1a9c2c281e5098a225c22682cf09ba39741ae89cb0e021414280899d0382279c328803b02e61fd42e585129cbb25cc0f28897025a1fac08e8e150222254272ac03312e6276c4698b130d4e16140188931004e225c72f8e551cba272c27c899d16c604741338d5f12a1397e46989db12e6079449882c705b207dc22b844505aa0ecc4e7839907da278c1318245105139766ab8e5b8c2e27aa72ac56f057f04744a840439c5e010c15f48f981ae28e2380c36d0e410cde0db89fe857f004c0198027006238b44c488af127e067c19b870114a204744b082bf14c633ac3538585025a357c08989ff04ce103413c8a1d16c626d215fc013023a2584095856f143a00f4033835b1472357c4ff84a1057e050a380c19f0d06333c0a484c714ee0fb452840439c5e009c0218701114d09ae03a8094829b115c222814c80870b1c16c81f71c5e1c0473281e308ae11140138043029b0ecc3c788a2808738bc1358701004e39940f180131cbe00c41bb8889029a0ddc390889f0086033c442807511f1010e0218e46977f06440d0889b1bd222aa0a6c4c5028a078c589814d032238d40d08245113613fc4558d67116d23e673488888c23132c30885288e0309ac38088f911b613f471e8e5d0e02018471780131c5a232c262819f1cb62efa47cc70104d638bc0098e1b11ce13cc47186e10c2e23e25dfce2d0292232a520c4f11bdd1c061358e2f00261c045208e55007a2efc70d89171c82) (ReplayFast.packedGroup 6 0x227c02e889303fe036c07888ab0336342435986c3012622bc362822a81e3000c44f80db113603c42648de1114d03c606d88970002000c44f805d112607fc16780b705b208644408005058e07dc4578d6503c638d43f240db912e0004001889f00ba224c0ff82cf016e0b6410c8881058e05d4001889f01b60da406d84c90006227c27b800100b614a427b844d08a60d3445f86010c2e107206dc1910002000c44f889700ba224c0ff8881006a0014163812b088a22ac0e081c309ca342435986c30e56024c45784d51b8608ac19081d70286058c1e684a504aa18e42b2409383c608aa048ccd1074e07da001c0b701b203c404888a7110201d4000800505b20b1c16a80030352136c73783ed03ee0fbc12f81628007000402c888b1102225c01a888f0126007406d80030d4e3a1468088aa81e302dc06c88a71102225c000800505b20b1c16a8e6f07de0fb40fb88af111222dc0f18bbb111e098c5df80f08d8b075c362472b816e03620bac1f7115e078c4134091914e0cfc4408075016e225c000803505b20b3c449821900be13c40ff80d9077a22cc2c1872b022a099c0ba86b10122024e1f78888812319c400d8cfb01da024404981d703c6077c1cb88af111e13546d6472b825612840a1844d059e103c326832d11351b160ef8daf111d1846096812b002e250c6bd88c48aef107469c4563894a18e21bdc4d3004e0dec736436d9cb23a1215fc457089a111422988db03be2d92047c5391b390006728800080730b641678df480030b64167812f06da00e4395836d0002228c2b182bf11be023c66a82d9058e38f40f88577036227ca2bbc0ef03be2844308844d08a627cc38a85770846256c52283ff0fdd18460cf80ef13e631e438a8333927204744ad403986da000445182bf025a04bc01c819f19b203ba01cc039008614e415f808f06da158c66a84f30b0200044518a11007a289416c82cf0666086452089a88667010c29c82bf011e0db42b18cd509e6160410b80d880730db42b1800111460afc0478cd500860b6409682c7025e0d5c73088470c21000601c8333144a0f0c15f836d072e023c2b18cd50086115c16c812d058e11342228453025e33640f88dcf0ec233bc5b28a21033e077c4ca86c10d8a19c46678d6b028e019c0008091002203cc018893499df115c226844508a604bc01e83b5076e263448f819f03be030c03381fd1ac11d863b088da944b04b40978cd912850cce01c8397057e023c1b6856319aa010c16c812d058e04bc44f8cd903e2373c5124039825a04bc01c833319b2223a199c0390ac6227c1998a25876a22ca395ce6b01b10cce16382d9028a07c415f8043011e0db42b18cd5099214e42798dcf0ac20ccc19882c7088a14a42968a250379184626486108073010c15f808f06da158c66a84c908ae0b6409682c7089a1114229812f00720d5c1ad8e6111b60fbc66c893503e22d940cf81df0e56265451086118a7213cc2b086110a5126560978e4f04563634486472b802a1b0404bc671199e025c079814680730afc1b6808f0ac63354096812f0072236c395819f1c751d861da88ee8e5704b40978e3b007a010c26482d9058e051400c81f1076a23bc29c8dcf0ac20ccc46783b709e237bc461403980721d8416382d9028a07c44ca872b1c5d265616382d9028a07c4096812f1d011d8615f836d011e158c66a804308ae0b64163844d088a114c71e81f116ca005426483b5131a14e46e7856106661d824bac1b713dd00e600a82bf06da023c2b18cd5025a04bc0ef80390d02344c66c8457089a11142298b6512ea00f43b081b10e2a15dc4a48d6d13291d8601e8e3512de0edc2788def12010cce279812d058e111416a8453025e34b400883330ec214a201cc2bf06da023c2b18cd519de00f401d8039134a255c38a89ee99df0afc0ef801506da023c2b18cd500ce066467789a512f227bc38a8c791a57255c08e893499df0afc0cc81df025a04bc1da83b719b225bc4c68e53042e240266ac8e7115628d450c803d06b60054096812f19b226140cf81df00ce1a1436183b719de245a2b1c08f0ac63354455812f025a0044018893b023a25746f28a4c998b04744ae4cbd835a14aa414c4c905aa114c29c8b1b0972184c30385988fcf019c695868c8ec316942cc86010c71158e66a833f06da023c15f812d025e239c4558a35136200540cc803b0ac6299c66c898501b228346c284a91bdd158e01d8199025a04bc100868d0d661b0c11581df19b226121b6c761011e158c45582bf11ce1f9c53382d9025a0b1c167812f06da331410f8917040620a466c81f1130a077c65e87e4905306440cc8dbb13610db61b68a4c8ec3023c2b18a19011e158c45582bf11ce010c16c812d058e04bc66c83a7002207c4018876107da29323b0c93b130a077c0cf803d002a0b1c09582d514d6098c26382451b3620a43b080ed0d4e0224001456385b204b4163812f108e158a712c9b9134a0ef44824df5843639026abc19f12e9158e02184c9088a114c1d38379071a158c2b284b31cd2397c6ab4d018362226a542c29b04bd289630c86130c71184616384450c21250e00c801511951f9e02187e70e6123f6279857c908f33640f8482d8ba615f23f3c2c705b238f40f84755836e226a380c617117d023e02182d9025a0b1c097808f0e02)))) (q (q (ReplayFast.packedGroup 6 0x13241e48385000200140b080b700060b6416782d508a60a3c36286df00aa062410f8539097216a42cc46df934206644e346c583222c621c2c02b07090f2605b8191079213e4362889b0d1622fa362c0b70792064436289731aae13e44cc868b89921a2a362c4f9099206440cf8e55138d1a2e30c852a879338d44ce8973032a225a1c2c4d503de057a05bc0b7009a394205bc0b707de0f2219bc06b1ca102de19b84c9016e0644163844d05aa114c10683c9070a01cc025804f00a20fb412f81610d1610a46d184228d17035c01f89c7032626821e4c0b713ed0cde19b80b713f50cde05b8337138e066c4d04337809e3942093c0c5000102de0c881271ca2013c026894d12a2066c0c9895d129231e467e80b6824f049c106c00500420002093c12701ae3944269810503221134229804b009e014419b820d0ec22eb4211803f0792064c4d4888112090f264e78881120d0836719820c866f0e0471b820d93ae38fc4ce412781ae064416c844d059e135467e816102be094c0f780010096013c10c80b7024e14e42c181070c9a111422989ff07f1049e000804b009e08340288127139608b61de89de841b1b1448341278d8a22044d4819b1469041e27d8580816f11142298381178a0fe2021c043147202dc1bb8a50816f049c05b891b0096014c11640b7866e26d40838127000a010c51c82d9058e0b3c16a80b7041a2584026805b115e28741ae8a6314a229f41f783ed127e29dc1e4898903f2098c12289db043207fc716882287930fbc53e82d9058e0f240fb8bba87930b6416382d5036e07dc12f8d52841b010c51c80d7041a22ba19bc127009e0164116cb41115d08363a28a50820f049c01a8005008628e416c82c7041a08b4457833700aa016448d896101aa276c0fb88eb002a388403a8683079205f43dc810719f50f263f58bbb1c590cde0218a391c9226d411688af041a049c01a8043147203544ed88eb03fe388403a8233977e1a02106c0431472083419b823314c50cde0d289da8467049c0028043147229f40c882d9058e276c0fb819f1aca2622116c04311f1083606b88ae83b31b7c0a44127808628e4085c0d50001010e085804301a223aa085c8af19aa04bc02188eb005a04ac16c820d058e07cc05a83971312276c0cf810b123600dc00c887f024e0b3c03386830d021a1466785850d861a2c19b8a1d079233bc4da82191a1236440ff8a63095205b4116822b06d2052c11982e3061207643b3858908be1a7409a4cef825a04bc02e801094830da468749ff825639923fbcd2702910836096812f19b2083450e833782160edc48d420d80ae246c02888af006a290410689b505b20b3c19b89db043207fc0cc87f706ce294219bc91b148208344da804311d600ac0c8833714c627fc4ed81ff0dee1acc35a86c31ad608ac03381d7002e354c129893e948329044578cd599aa2d0652889610e8b0fbc3a24a419c7a0d5c02188eb0056014450e835914c606e46b280ad1731083671e805500ba083448d4745823a24fa106c3b71439042e02180c711d5010e0428d01123633fc6b08a41115e010c0cc89da8087083452088af1a02246c1e080851682298c02180150076019c3408d130b0a1a0c22b8445010a0ecc095805700a628744b089ff09e22d8c1a381b702161e0c3a2808919f52d0652088af002a00ec03386811a2616141068d01123604b409784e502e6336402b8053143a361c4b0420d948222bc00a8d0110fe049c4c48cef14c60d7c0d184c11af626d401d8e1d00ce2d041064d7b9a02246c0428055008535864da8055000133fe52088af010a33fa677c4cd0782115c222808507663584677833c9ac30df45284a419a02246c0428a409a03021468088af076e287402880429a0302dc1e0808500c2036267fc3c108ae11141d9835b06be287453184cd1b7e33be002804299ab0d6c1af8a1d14c615bc5284bbf8d2602f25d8c0c1000129060258042944b015c7204a0d86b628324cac4bd033a145249ac9cf147a1a344d448bb88ca0bcc31848b7939e0ed44e548b393d606644e1489393be06644dc488b93ae0d744e548898eaa22061dc83b71441212e02e8dba908f1194318475588ae113422284531222247c1da890c8d8b245c0cd890482eb05d44ce81a5136105d60cc819d13ad053674588e681b7005470d4003912e000c44282c705b2036c0fb80cf110222bc0f1814c81e3379c67f40db81e20004001888500ae01540298881112e001406d817503be1b143aa888e81b71324449889705b20b3c0c8889b0ec222cc10d820101b620a627a86070a551d86279882882eb03c40008003110a01544498897006a1cac45984f302e91cae1008dd50d19159626482d508a613cc5d841758a7203042c040f18002000c4428057113e015444984f100a6222c4408897006a22ac0cd80f1040222cc0ba88a306b21bbc45d84fb0aca14e46b988b7097e36dc38685851a262d8c1a3889b04ce0fec58488be8acb05d445188971102115c16c82c7088a07dc45783b303c61e3a0bac0031c8d03c644280551126225c455819b00ae227c2788053006a05c435985850d861c3404988af0182036c744819b09e236dc1da84bf116622dc29c84fb1ae5036e4458893113e113416782d508a622ec14a842307fe09b442540039102225c00080050006) (q (ReplayFast.packedGroup 6 0xe9c67586ad1ad6019c01d8037018e24121d3c043025e04ac05a81ef19de02dc4b9896f0076019c34085850dee0e9c5da43ab845a01d4021812b025e004c00c83b10a2202d41b381ef13010e9e0c481fd144908b603a8061008608b40098019002e0e9c1e083b1025604bc05a81ef125614441f78386874f0184021812b025e0ec405a81ef07561a1a116c22d005a010c1d383b1016e00f40338683199e010c095812f016a075c0f78ceb01de0eae7378980874f02dc021812b025e28441d580c9016a24340eb81ef006e25e403386a919d508b601680b7045a1a0c033803d006e031c486422d999e0f0403080b70086115c095844d088a114c09783b10a2202d41c383ed03ae07bc6758b65132200f427184bf00ce10546db414d825604bc0a64189825604bc05e8900829b004c00c8973017b0ec40f780b480eb010c00080050dbe01d402a80bd029a26944dc83b50ec1053605b800100ea015405e80430dbe05340c4822d002a005c46988db11de231438184bf07ee23ca116c001006a001405b804300ce1a042c28bb5045a080445b8e6f13a508b60008035016e139403386810b0a05cc1338d13059e014c2268a2112ca2954377834715120fec50186090bde27fc3274189800200d44eb88e71362299c00a87e6829b000400284df029a08b450c414d86ba062205ec075019e010c29c800100ea014c02a86df016e05345d880bd143226c44ae86ef020e29b205ec6df00ea05340008035016e02f435a8d6b00ce005400b88c507de238a05ec0b70dbe01d45d880430a72000402980551b3e041c05e89a512ae35c451440bd800201d40298055006a001405e418192a235b44f3414d941a28d41ae8a10817b02dc02180bd002a053411689b112ba1bbc536414d89ba0d7403386811ad6344c38985190a2a12fc0a6894d12b61c2c4b4414d9ada296c1f68a8e817b239c46488cf11ee0d7437740758dbe02f40a680751431025622682cf05aa114c2cc86330c9901d648689cb016e236c02181891c421a042c28d09134a1a0c338801500ea13540008035000a0b5422981810a7213fc69685810afa05e40b0815f03ae02541cb855f074e28b20c4c35f031228420c0c8db121a02dc0218a21110228440c48df11c4a080c02184d5016e388434286c30456075c0af81a913dd053602180bd0dbe000401a8005016e06041ae87670ef6005403386830d0235ac3388d130e261ee448a814d1cde1d520a6c03500b223fc6b6892509c6010c26a80b70ad614e40a68d2d0b1e36da3dcc00100b2010c26a800505aa114c03a83b7077a05344b2853909fe34b42c0857d02f205840af81d7012a0e5c2af896b074f16f43228598829b138c01a834707f6059402184d5058e11146b68e7b10461ee452a8a5b0a720e9c0a64823947a29144f9827b161229223dcc0051cde010a3bdc77b00851d9e000800500861d9c00a877b91860edc46f8e6f11c51d9e030800100be138c1ae8035016e019c34085851a260d1c1fd876718f624123a2c92509f61d14493476786ba138c0008035016e019c3408d13068e0fec2c2806100be00143b38c7b13391d9e05b83b7008634243b0c9a91cde26b20c0c001006a001405b804313ae239c48b8015045a019c34085850302257402c89b109e21bd20c0c91711ce000405e86df00c204140c0805e8e8b14e4322857e8303010c002822d077a299c27f8539006a13540c081d702be1a4e0bc85808303010c29c8075002a02dc163844500ce1a0c34086711a2602546b6839714da0536078855e817b1b7c0008035016e010c16c82cf1a5e250c26f80670d06333c0c0814d03fa08640bc80bd13ae26143b388e6817b000401a80b71286019c34086930e8a2404465807501791d1605b8e18830328644e582bf19d625e20a6c001029a01840e08181016e1d143bd8e190ec11dee6cf80428e8b000403081c10302016401a80b71286010c36f84df00ce1a0468989d7130a239c48b895d1b0a0ef46b684c714ce29b434bc69714d5137e6978001000a222c26f835d045b08b41ad8a3489bf286446d835f14221cc426f422d86ba39bc526414d816e1b7c3a28457089a1114229814d0ec22d920a6c22d1a5e05343b3c1df0ef51d8648083bd131908b64e5822d120d1d1603080d91a5e1cc402146df8002018402b80d900020014021836512f913ae275868d02e2081c48346c586ca05d2308c05701b108ce48888df1352184403a81ff0465163e25f858f124518460338e210c2106261ab8175874e334205bc0430322062405b86df09aa0e14000800507920584129817500b21b140d28cc512751b160c480b702ea064436f83850002016436246df8dbe275c0d189728dbf06940cf8984816f062405b81910006225c45583850342223a362c189032225444eb81a312e613541c28001000a39c408e8930879327ec0d289c6831306441e4818909ea1324295860513ed0f260c48191099220a20c4c189016e06441e483850006000402c805b00a61b7c3b088931c4a066448383bd13951a2e14d8114831306441e48385016e000c0c484f90dbe1a2c4ff88b28d17062427c83c9032213241c28001000a058405b80030dbe095463c8453088a0fe20c4c3c903220e1400080050992058405b80030d8a1a2c3b0852b053622cc16c82cf00aa087c0c446c58322) (ReplayFast.packedGroup 6 0x1f9e2bd84b88f73178425c477d839a150a3bdc67f06491d9e2bc85428ec305540e246f7846a1bda0fcc2d303f1188e0a781c48813188c204475589ca26523a2c4e31b6d145e2dc8516817b12fc05e40b7898e02da391c4cd148114be266852e8e030bac5c446f785f6362236fc1a11a911ab60d18e188d5300ec7094697808236422d9c2ef0b65137e18884de857f0bcc15f46938092363a343c4fd1c4d1a160cd8d088d0730cc2fc8c30831313540c4467180662eea320c3811731184602e87228baf00cc6a945b388c638aa2d4c45f05d612446558e228b1f334428881f08acb03f409d4517846a03fc54244eb85e6119434f872f026632c438344df89022a02254c487063a19321d6c47f09210e9e23d845f09210de647288e308b10dbe2488cf50c810da618d836e866f0b4c161814f03e50cce10d821f00f231aa174c2fb160a097215fc465026908ce02a8d3e845b157431d420d8bae35e20c4c02b03de058a0c0c3a1075a11620a6c03b1769049e096812f045903c620585ee819313f42be40bd89c217e428b40b7848a052a01cc5b30c7100de02980c2800700e401b8003114d00e601c804b024d00e602180031ca2014450a891506f60edc51840038072000c0288e50807302f41b380038006394406b820d0072032405b8043058e0b54027804b01e205344d2890d1a1207fc35986c30456134c1f6851103ae0afc1f7815f02c606d412f414d816e00e406b82cf009e0b640258219089a115c0268043088a114c0a68911120a23fc1ac83b50dde1d1448f414d816e032401c80d701e2013c026803500ea02dc02183591352256c2888d0907de237c3588d3b127103c64e589cf06b201d60348780807300e401b88ab01ae00e450c8037115628d403a8e5081930cdc001407580960edc48b4003806e000c44f80c900ea228a064c03701aa000a03ac3b7018e221201cc37d0086132401b803909f214b429481b30e0100e6021814d006e02dc16c82cf043600e403a80bd00963914034877c817b00dc0218511000501d603a80428073225c4e589df019200e405e40c99396277c02580bd877a241a03ac511000100de02180c900ea02f401b80f106f23982078c04300ea02f41ab8061074e14441f7800101b2014c199835b1a5502f603080bd0002015c1d380d8817b01d41ab8511008501d6021803701920de405e80f1019200dc0218181031208cc26f8979003201d451080b7008604b4095812f0762004405a803500aa075c033890d0d0a080c70f4075808600dc0c0823309f2132429c83b1097201d42af4233817a06240c08043006e08cc4ba83848467062405e89a5007603c40c08043006e02dc4bc801900ce1a042c2868d144214e427980c71c7106260c080371b72010a0c0c0b7019203c405e8001030200d45088cef00ae08cc4f94181800201840c48611000200d405e80f1006e02dc02188db029a005403386810b0a06020c4c001006a02f407880c9006e02dc021836911b6005403386810b0a060427982e900aa014c4d28957145a379c6ca8a28830300d4510868d134a015444440bd806e060400a8017017a250c4628c7911ad02f60218037019206041bc8019017a03bc06383b7031102f602180c9025604bc05e4181819200dc02183790952060419f80c70eaa22241de8a3c89bf06b41c244a98302010c01b84c90a7212a42af80ad0ac112a601b84f3008614e40c084c905b20b3c03a85810757031c696821886e3075c115407589e614e403a41818002010c01b80c903020ba4029805509e614e401e80b700ce1a0468985850b0215f40fe8d8f129a35b44df864513850ba6279853905b20b3c68884c909e614e425c82d508a60ba458d83710b3216a42d28c771a5e15821b8c4c909e614e441684b885d313cc29c8693000106060c080b701e200dc1748457089a11142298371123e0edc51e838314a90dc61da83bd12220e0c48a42e9807a019c34085850002015417483b50d1a26a41c189ac85d300f403386811a26000402a8371068e014c2c289b905d225921b8c4e909e226e20c0c03d016e019c3408585000200dc0308043029a0e9c06c805500a624d41da8d130b0a00f44dc896509e237420a6c4c90a7213cc25c85290afa113416782d508a6174c3268dfd0b3103c60648037016e010c07889cb06e20e9c4e7814d09be277c254800107560602254c0430952144226fc3a701e222da0a6c015029a234a254c03706fa274a0c0c03d00ce1a041db8d13120e014c0c043ab89e6379c4f543a78086032401b837986f225f21b8c35706b6278a078c9d306e20d5c0788057120e00dc27b80430aca277c1dc89cf1cb610a41a6437181e2015c48380c919de267401d8037016e010c4e983710aca277c6f884eb11a61ad40a68d9881e300dc0218db900010326002802d00010256063800080eb0b1c222857d01e2025201bc04300ea00dc1ab8510806f01d401b80c913ad08b60158010819302dc021812d025604bc01683b10a2202d40eb81ef130a006406489b119de004450c803500aa0164033891712ba1a0c3408ccf1a2605241de8d6d098e299c5368e7b0d2d032600c80610076019c3418681199e16140a484a9098e1bd40b88a6b122e07f41f680c9144a0e1a01bc075005a01d402183b1045a33bc1d58075016e04ac09780b503ae))) (q (q (ReplayFast.packedGroup 6 0x1a5e12a89a08d231a5c13586910d652f66133858516c52efe00a8bbe978b00ec5dfc19900cd2ee62788d32976b03bc614824516992ec62428d3c975302b40fa46618cc218e25d2c467084a31fa0fcc2fb029e07e21b1c06506c51bce232848f0de61c1a5ccc47f05ce0c343bd849297230b9c1d6877b8ef61c12479c32511e61b7250cc65f1431168618f85a0971313dc1a645bb886e34144e745438aa6150a2acc5590b7618f25b6c2e106492d2623d8490968f0bac0994b2586260dba2ffc5ff1a851d9e0e8876691bf0c4c46f451785fa145a05bc01f016d0f7e1758e22847f08fc1ef468780b61a1a58fc2d90006151416381f68cef012433b470b80921c2a58dc2e516352c160d0819317d10ba626582e88bbb177420c4a4588fe2c142484a4194822c7c59d8201164929065228a4117b12d1617781349683002c00280b4963724fc09a4b1987da097a194c32908c12c4602c8d4a8d4713ac15f82d30d452c2611c85af0b312ace28284b8955b2acc5fe4aab95562b2c0cd8aac8883113c22083f88e8330ec3a04b059b6a1be257cc4371a0a0ac2219c433070d24d649a825113b222640ce899e95d70c342044a6394c6272255fc2d3046a221211bc009046e03e44be482385fa208a149c3d90525046e1ec811a950308e45404a63913a06944fe49319262298a55bc1e103be2be2559cabd034a30aa555c199034a2fba334c2a30cd12aa618a83170d5d16f617f85bd0c790dbe23f836e926324c4554819b15552aa64988abe954f33441304aa3933a02d2547c0a700210a4e11b8292951304540744a858b820972540c5af1689255e2d7895690ff0bec43f4a7d8582194253bc2cb01d129b661e8c5106ba2b124f1c31d0bc2278a414c2e706490946128882894d7189c11a8b1094cf0b4c162826294c72f54559819d17fd296e02980551249295622e845b0fa5294645182de948b080c0ff8bf09483081c60b4a3d95d607945d14a3996da2ad408e8b4691e71b5421b45b7829e23ca2d3c5a70b6d28d602c841a908f140420d459785e61a7c39782bf108e02142cb498d931a1ef226cc4d90b8528b6150817703f60da2514c4890c9d164e2c98458944b1224702473f8e7e17f244bc301112d28860ce8bdc8acb11c418080af0ac9287602c8cba853f0c5414f49d785f20c544eb4a1985f200e250ac20717b928461738630941b140468d4a0380c2048a116c303045927fe18182de93e70a8414649ef83e214e426a855e93d701fc1ca49d38bb2274a4f3c1450b2f15140fa42418b2e0f7412049e3847a0a324efc17706363292321c30d0c850f7e1ef859893b72b245ab811d16fd26d6642870701d626d249cc93f0e01154649c855093af197c14fc29f065d00e623780388d9b042436649d3885235d24e7c30d064916c623985b08c97070c47e821c8c6f192c09845b18ab216c431b48eb863a23aa4e5c4730c7618e42a985591751271e27b84b892f305dc1b4821d05a625e24dac59b12991a9635289b48d9b0c442e886cd09bd26e626a89b89387060c10c49bf84760b7a4dcc02502c11cde26781f48d4b1a9439b8c94936b119438049ad85e6119434f872f135926c625685c2935b0afc64f863093530c5c19745b78b6e12e24d2c1f703e626860158d82933b00ac014825a8fcf15e43f3488f85fe223c31e499984be00bc12e499585fe16fc237863c93230d241c3498d82121f522f8c4b7096617c24c4c4d10ac105760ae8260930b140c2f848db80b20872321c8db0c8525e632289788cf3060c33c805304392606244865092fb096c4b0815e92f308441464975896615824b9c46d129922063148880831b087c10c84ff031925be2368cd684df1734137496987aa0fe4213851092cb0f7422c495b8b7211c44ad496184b6136412f411780b6045a4adc0ff1299223e12e84d5115d05ae44782de82d305ac0b484aa92af03e412f494d885231fa4a4cc830e0d250e0828120923713cc48d493f99220c9249dc6bd024924d649a8ba517b62ada49ac935033a068c5c849398e321c4248fc04b009e0862126c2fb049a247a49acaa3032e2aa2010c2fb02ae00822bfc4ff0afd24c60d2819917c124ae1798c8491372b4c0d08aa687930f2444d492795622ae40cd8ad2924b08d4145492395722d2408e8b6e91af0bcc23288d6923f07a416f491b89ea194248bc2d303e1245627a85ec92230c4c367490d849e0b7a010c02103e10ba60ac82e8920f373470185a0920b087c10c84ff1203013c0c648ff809e34fa44fc31f113d208e238882291f30c2419248f7839a07ca479c23701c2096a477c2d304c523ae2f4865091cf053c0fa48e58af633ca44fc57b0af2227a471c63304c1237e2418bb891b71dec3a148d78c620ca415f48d38c56073416f48cf8a12070a44bc0b3112d232e0428ce4919304b411b8c86918b1194179813306521c1a07dc059031503d607a80fb0021230e29c81f2917f0bec169824f03e122de084812091670b4c162825c915f097412f802f02bd22ae2ec8d8a914708dc008489f990e08e425c489788ea04ea449c38504c51ee62f387b8910b086c442821e911f0e3c1c881d491170c7c31385e70bc2222658b82de910b01540c6488184720b7a0fcc1f904c521fe16f81cd097120b602c8cbe8b27164c25c4829849a0b7a411c0ff0275) (ReplayFast.packedGroup 6 0x39bc1dd8299054e094c151813b092e27a42898725193e13ec51385f914551c9627282db05a21894313821b13ba080429b885f0ed2217442687090b96167439249e98c560b6c22a82dd08960b442218a79143e327c506821b14ea01dc10085f910b51aa601d84bd097e25144f28a2714f20d7c5df83670a2223d2348c69106be1452348c62b08aa0b7422584431426290c5068cc9148d053601d80c9119e0644348835706be0d74354893d192e054c0aa82a7029e0a8c01d895f128a05324afc9d10d0a1a344af414d807605340fe86271cde125c346858313bb18ac22a82dd0896110c5438a23141a21b42fc8a8a892f1394315845505ba112c22189cd13ca27745068c9f13d227842c585f912aa14dc24b4c97992e32544e84c978d0a1a344af8c9592a6175a4afca3f14262d7c489495380660b6c1648cb0928b12f425f8a7914861b14513493d8c52189412a861509b11aa64ea868d17d11a4606488cf032218ac22a862905ba112c221862509b61a4435488d5141a27a405e89e504aa136430789ec91ab1aa460b89cd121223544f249098c4a189c25f80bd1aaa27a44ea85f709f627b44f08665076a127c4e848d587da2752354cc1709ca00ec0b982670e1a1aa44f084fd09f627344f48d71192e254a354c6a912121c4c6b5803b00ce005406388d48d2300ec06484e5119e06dc0c8868d0d2224f412a8253150e251425f8017082b145420a8bc4927b00ec34686851242136c272817304ce18ac22a82dd0896110c313895f151628345118a6f177e23c40c48a750eaa1c346898bb90212259c029893c94df1a046b58d130e262ee428c83fb0bee17ba4afc03b0d1a1a144908c170c5218942e28d710a0e259c02b893d11e22efc6b58713017a146454385f709b124f601d818900f229d466c875501c21c4c4a28d6b1bbd159e26d862b0c4a09540a78a7911ea0ec42b346918d22032237ac25509b11a460a6816d83fa189c2c140c9919e06dc2bb819113b222b44d98c950d2203246628033182e137427e84fb143629bc377895f127a1ad437a891919aa05b249ec03b127905b601d862b0c4e05b453784ef02e205cc0fe858709fa286c66b86898dce1a245e24cd799ae2ee20b6c62b0c52189c27d8c9d0b0e099c0fe816c998b032434888cf036e15dc4568191136600ec4ec8a690d1a1ad449ecd6b177e23a41dd8a4e81931a4446781b70aee22b44d9803b13b206440648a690d1a1ad43958d6b03ae019c00b893d18f7094c2eb40c9919e06dc51b8691136618ac3138cc5019231ea67ac32d0be531ee60b81b7143613c44ec8577115a00ec0c884fb14de1bbc4af803319aa2f1463d868099af0fec3944cd580a6005400b88e91a8224f2662c62b05b60b4431382191232161c1db84fd1435327e31582db05a2189c27e8b5f0432161a348c357119e06dc2bb88ad136627640c884db182e334426e8397193e331450d835b149e28dc1f783a902ea23a44638a6503c61a440678918998b233c0db89b30aee22b40c8844308a232442eb825504a609a41fc4c9f919e06dc4af81b70aee22b452783ef023a24f264ac8cf036e26cc2bb88ad03220b6c16482a7192a257c64f80330bae324450d835b149e28dc658c3bb1cde07da64fc2a7036e15dc45681910bae324450d86ef193e29ba64ac8cf05420a9c0db8577115a06442eb8c95193f180c5394c959366324450d8c17006600ec4ec82db0592141c64a88e903ee293c7378a3706b62efc3408c979a262ee41fd8114992b324450d8c1709ba00cc06a803b0c4e28dc1ad83b71232014c03c801101c224f400b80670d0216146b181709923305c27e8a6903ae00ec39589d8990718a431385eb0bda0fec1338c82990b17245494c83992e2ee24e3c62b0c52271a63fc0cf1149231e00a8017118d31ee2c28d1316c605c4685834698f313dc0e14c7780b610341b3834e98d717e44fc83ed140d233e60b88cf13fa147c4fc876f141d30ee1008850919f15dc4674bf19356269c36289b697d3285c52b8a0b89fa305a4aac4bd0a25218e527835d11511dbe3128627094619922bbc1b517e230ec2bb89f9004a0b2416b863f09b60fb41f7825f02c627c41ab82db05920d645f489f50a8a31aa2bbcc7717e20d5c0da81ab0aee27e422584510846009416482d709b60cf41f683ef04be058c44b8a0b05920b5c12f82d10516268c4aa89f1126609b41ff886301e61dba2bbcc7717e20d5c22584510aee31dc028802505b6115416b845101a2032c041801107de03a263bcbf106ae31dc63c8269881a09a263cc1b513f121b6421885b044a21b263bcc3b17e206d463c8c77142d31e61f78357004a0b6c16482d709b60cf41f6825f02c602b40fb854513e20d645f44c7786b2035c5194c6b875207da35fc22b0d7e1b0c2c287110d26144c25f89bc987706d40dc89fc986318ac3138c2897e306d40dc89fd019606ac0da8bf1139216144d18685121530a627e858686e70dcc6c94bf18e1a06d40dc819117e227f260bc62b0c52136c25c4bf18c56115416e844b08862fc426d8a0d182d2fc65f8862b0c52136c25c84fb182f27e450583ed017a281a5f8c9f1140a138c28a84bd076a2fa6500837b13e9198617c86609343066c02489a0808301040cd81ff13412b960f08ae497b7135c5d249a189ca348a44fc627113d)) (q (ReplayFast.packedGroup 6 0xc4c46f86c313c21d0c117867f10511a5e26d807701921154221845119a2201c1d98a630d2e1ad628e8dd88d5314741fc437d81920df4338854505b60b240fb80c70bd90b7603082db05ba0b4453181a51269105654683b5145d0df620a836706fa1514064867105b60b240fb86a90d8a069435a46c5819219c40568811085e0f1440c46b594360ed453446a9882a0d9c4e684e5876a278220ac5450782032433884550886334405683b2833b067427284148ce70804307466b8bf222f445480f1113919a60fe820110962252307c199007637145e245ef8bf2291c4fa80f1146517b631582db05a2189c2be858309fe08622e7c51d11b1168e689858516c62ee42e785d10ce620842a388128123024440d457781a207da2b3c3b514e9154631286270cc9140e30d8cf484f718a4313850304f617b229bc6250c4e0cb4252866a8a3b00bc700450d94e617e454843718aea21ca048c51d097101de1ab8cd10a6e1434064802f099e057c1b8807706ae0b6c16483ef0122154450b45378a1a0d5c06485370a611546454835b146514de28680c907d60b2422182d708a216e41fc861d04bd1436286837100ee22b450d835b10c60de451b450d80ee0dc41dd835701920b6c164867119a20246056809087773474452835d14250dc606b837100ee0b4416d804b009e086431385830776284c48783b914450eee16882db0432189c2c183bb12260ed449043bb8c4e160c1de83b7147d0de606489530ce10dc61ab837880ef0d5c03b83710775125e10087f886e303241b8407780ee103606d84db035a26cc064867113b20664648407786ae0d7c206849700ee06940ce84db035a267a24bc0c90bee19c428685f918d6125c521895314b1143622584430c56115416e84db141a03243388a5d12a6291a285c62b08aa0b74225844309b628341f68a8b0bf22a1a03bc33f019218ac22a82dd0896110c33884db07d6305c66881d7035a283412184dd09fa0e5c2858077147e295c54583ed150e162c2d1871f0b0a35c44bf896680ef305c26e8513007633441cb80c90ce2075c387870d0e2e16146de833f12be112c221862b08aa0b7426d8a0d0d8a01dc5298d7112fe258a285cbf1137614dc2a88954881b0cfc06483eb128a09541f689f88777036c06488ad07d60eec28684bf0a1622e42dc881a8777136c0d688950896110c315845505ba283445e80db115a305c26e80c907d6090c45483ed117217e42c585a31a6e1c3c289819b11310de60648d8086ef080c413437180a2360206dc4cf138d032606d80c90352136c4f881ad8c5618a455940db819206a42bb80db1139062627f862b0c4e0edc2c38217110d05d61f78b1881b703240d680db035227f206dc0c90c5618a426d8d2d006606a44e48a05076a27e44fa83bb1cde236406d8a0082df18a431385030bd503c631486270c120622064c57701e22254467899f0192064431582db08aa0b74164844b05a2110c26d8c1702de269c50684fd1382086c01a89ab0d8a383c0fb85d704aa0a9c15189bd0bf221b201ac44b09b6110c315845505ba28344e0835f135e24f41b383ef137a24bc05e80170e2635ac08e8067129e00d4206416f8aee03c444a88cf133e03240c889af029b136c0a689ab06ee0ea40ba88d101b626da0a6c93d137a12fc1ae803d0e8a1c4c6b58067002e0fbc49740f18192233c2bb814d01e20a9c1b8816f1a3a229464a88a882df05342bb80c903220de4386858511320dc445080490d1a22d434981fd0ace13ec45e8d71111a1394342888702de099c6898c711771159e31586270b0d0dc6505814d0aee22d42bb88cf029a22640c88379040203c415387110d860dc42eb440d881a0d3a078c577029a22a40648577029a233c0c884e511320de438685850d0a221c0b785671a2603c445e8d71111a17bc45080490e520fec1a38d1d18fd17be029840d1616226416d82d10c4e086c45a820110c2174442b416f82de2d8c0fe8201114230c445a456786f21c342c28577119e053444c80c9032217dc24b88b90bf222f445480f181e2099c13e8d5b111903c6314862701e232744508d1711690de62bb88cf029a032427281910c56115416e844b0886189431384db06f217dc24b88b9097e17e428a88bd115223045068d1d114a127c3348c94892f18a431286f486f305342bb88cf019213940c88513097e22e449e88a88313140420585ea829b032424b835d029a161438688cf0322305c3078189121227920c4c8cf0192053435a8d6b0b0a1c3424b835d0c1e1b945dc83fb00762efc3aa80c903221154225844308a21aa42b3884d14a606241bc45678bee305c19f80c9119e06dc0c886270532053c2b385ef097e17e4283874500ee1cc4523484d992a21343a284bf11ea062453c484d9476062447046a98192064428c460f8c52189412a84d9127a183c5304497829a161438680c909ca233c0c886290c4a125c354872504aa13642fb8a3317d20d7c676472589b61a4425f8a588d530f0431486250d5212f44a2825509b217dc28c835702ea294a354c4e50c521894354825509b217dc28946a98d521b1450b46a98d520d5c1b28755143d1aa626d82db0592110c22883a907f207dc63d4497829a161438686b51ad61ac406484e5119e06441648443127a00cc26d8c170d521a4464a837712a6) (ReplayFast.packedGroup 6 0x2a0c47d80cd03ca24a40ff86be8ddf2a4c1c28a2f006a266c16d82c908960b4416b845112da108c1ff88ef138a0a54377826d06b2292c1bd89ed03e62a0c0f0882e91df283c0d78615809e372a2b7c035133606844f64385806a266c2b7838514e6065c47743858ade0e140c88a0f09ee359c22184510a5e0fe22b7ca0f14c2185453984f70ade0fbc297896d128e06ec08e88c08c2b298447a8a93141e00d44cd8509098213844848947003e333c38783ed0a1a144a0a5c01f07de251a00fc0351336007c3148625029602dc1218a910c2a353a484c3ef14c123d650780f114c123be6bb89c491b318a4313891491ab133425c438593da064401a899b033e064c46083851389234618d81c9046a3224464812f163e26740088a5b1385233e18c8980918f0b4c162825a86db06840ef836c8147027454740998146026245ec4d51cad00260048d5c892b03ac24a45bb85c216ea44cc2e511f119b633686e8912b117c1d68d0510e51c7e22e871e8ef71dec248488d92da0ffc5494887890e1922439c2e5139d21b618e864e90470c544114863852e3382395c3190e5521865938a15183d217618b8ca490af02a40f8484d8e8229fa414c65715c5208e14b8df690272e4c40981a103262f82410c1e503be303240cc03501de07844e847f785b61fda409cbd5032e2ffa348c2f50d2120465e8819b1735183e30783de8fef00d40f9475585fe35323a1c2ef03c604d2395c2f90cae0cba394c2e111f11c9632d83190e170bd4385429f8cb60a7a368c3010da11c7e24882e70ef51c461e28492877f15ac1df470b854a0cba368c0a919351b26055882288eb11d4055813a8d8b02a464746a9860a04ea349c31f19491a4614b8b948d0302a4411466985ea19a2339c2ff04bd19a611a829704bd198617388f8851708d414b831505150bc61e282f08c1f32ac21b45cf861a0dba2e1c4871549168e23584870caa129a2bbc4850831159e242841a8a7b30145cf81e515cd147618e89788a2b077c57f450b8e2e1b02283c48908b1140e17d814f11de323a194c3290b6513962cd80eb1189137630985c2892f2bdc07781df181109d613a8dea882b14e429e821e881b12b473c4385809e1b42135c03d00321fda00ec1df003a0e645898d0d04d50df60fa883686f3078c39542dd898e077c72c8d9a833b1e1c0c3c50f0fbd05d626081a10e890326235866080cf00cc01a8cef179d00d60648067006a0fac12a89f880cf032401a806709b61474221845107f1019e4fc803581920fac16482d702ea053401a8379149500d606483eb00660b2416b803500ce0dfc1f683ef04be01cc02580510bda053420a416d85e6324c45d407780ee2722033c9f9006a136c064844308a2019a06dc36b1a71024614d8ce280ef066c4d1406799fa1aa201ac4db019202440b6851d01b600d42068c1709ba01dc50d893709e613e400b89cd144619cc4d3403581b6032426d816d0a3a0fac12a80910782305c26e867103ae01dc3158629006a289c49b84bf002e27340d2819d0d22269c3888d2d0d86288c1158e4f023a07f4487895904f2061a01ac4db035a142406d816d01920fac16e8035182e13f406483eb01b6136c0d6850905ba05b412a809106fa0f0426e867103ae01dc01d85a300ce35ac38987250a2a146425f850b0e56279206dc0c907d605b412a80910ce2075c60b84db00ee228445c80db035a13f444c88ad112a22d4335819b0cd234920b6c89d0122305c0b6850513e105b6048837d019228041c289f1182e137403b84fd0aee272450286731345024619f83c1182e03241f584db0886114404884f902da0e1c24b8a6304aa1aa224bc0c900ee201a0b6c0910c5618a426d8d2d02da0ed4502416d8c5618a426d80911a5a05341da8a8c829b128c2814091982e053404889d909e61392048c077182e0534283837d09ba0324313809109e629944d983850aee358c307409182da0df460b84db019201dc315862903320ed453a8a69070a13d424b8a8b002a1c2c04888068a0f22b427986c4829b05343628509067e305c283837d01920fac03b8627007a0b740b685cf00ce005424b83850acd173e3408bd914dd125e1da88f082db0ed44dd414d8a1203241f5849705ba05b44cf89af029a268a0b6c0c907d6142416e803d067e0df403b85a302da1b2446a416d80ee05b45e245a389b6032400b8577070a250428e8a0082db1a042c2816d0d2515de26d80c9002a173c4634497982e13ec06483eb048601dc44c8895117a066c44e82551172162c2fc80bd097e2eaa1becc1709b603241be87290aee125c2d188a0892f226445682db05a206b427e8895116a086c0cd84968b470324338854505b60b240fb8077182e0df43948577115a12f444c84dd0c4a189c19f8743112a1c7c0cd84fb0a2a22f438680ad0b451d0e1be857709b618ac3148d2d0d8915de06486710a8a0b6c16485768d2f1a5c3384729819219c42a282db059207dc1be8c1701b613cc38f80ad0c811c7e45086c5876a22d234bc0ad19a10df61be80610a8a0f04064867103ae305c362840d0e3e0e1c34b471f89e613e452b89af13aa1bd601d81990e551b161be80610a8a0f04064867103ae305c1f584db00ee142425e8697070e06b427e850909ba0b6c16886250c4e0b7410d881f103a14543fc87110aea))))) (q (q (q (ReplayFast.packedGroup 6 0x7843c640758096011c03c80f1009e01d40d081931365010651b89ab09820102025c01f008e01e40a480f100a2013c0a5819305b60b44025821908960134121845100d203140a3841b0fca02dc0ff890e818b01a407882db009e0b440258219009a090c01a862b0592189c16b861b07da03142c384fb052a0fbc13182aa8293007c0238079029a0522062c2db05a2086c06280bc829726cc4d38359135505266e581af01e2009c121862b05b6115416884430c4e034406583b304320cf42568587017a26ba0a3c1e114a502f60a38149104e02f40f083b91239052622a844b088611440ff8e42828f052c51f837712250316062845508860ecc0a3883b104e080453a8a3f073223c2078c027048600d422a844b088611444c3898b097a05245b28051130603c41f68073132e264c0c881af09c217e44b885130e1a16146b883731295052601a80ef06b20edc4818149018a051a0a4c035131603bc22a8443018a0ecc4668399106901e61218047006a052403c8347031203bc4c3816f1121062601a8627045e0eec0d088390fd6070413d870f199e33ac00c88a511420ed40c488b484f7068413d8a1309c6337a13dc1a102ea146466f85f70b8e09ec515422f946e29944568a1b098a067c1ad826a835b00d40d64079848618ac312827d00f106b6077897b076a263a0b8c1df11d2220c35688dc80f300d40a581ad00f2262c53286ad143d01e60d68147005a00d40f0898712f60d7c0d284bd0e8a138c01e8e1b0e1a0ed400b80bd076e24b4481807902e225c43718c81129505c6315862709fe085c2c34149808e007c01a8347029206b40b8898703c229920d6c035112207844584171803e011c1a3814902960d7c0d280351aee0704403414b903228ea0a4c33f006a05240a580ef114a0684260801919d61a9c66785850e1e0dc44d581ad09ae290c2f7851309c205c20a5c149006a090c11788910342052c3f8422f806a0d7c0d287eb029735dc0e0414982960d1c01a862b0c4e261c53288ad098a067c00c81490d561c64361822f04560c840fe837b072e36f46148a6886f700b419e84ad06f6031c48c437b83fa07fc4d9805d0c22212c0c78a4f084a0a842f9414b868e090c22a84430766051c0a58a3714ca1e3c474414b868e051c22184550766090c01a814b06f606841be88b111060e641c287ed09ae06b40e0437d86be0df21c2c147088611541d9803506fa0d7c45888b911520e64335861b10790dee01a898b112223341cc835f1069051e01a837b028e262a1bdc1e103be23b20a5c33f006a03bc51d88a511c213140d08e8506da1a9c66781fd0b0a1c3c1b889ab00ba1414425818f035a0a8426b814b1486138466443718076257a1a3c2430c56189413ec4d30ac1090e01a82db059207c428887f682e3291c301814a82df0d7c41b414b948e09ec4d5414783c62332023c047003d034e42a857510f103361b88850817b00d44c781e114e902de3f583410fdd011e31286270c320cb4333401f808e064400f8a73141e00d44cd8a610a5e13e44e2819313d9011e00f8a73141e034c05e804714c101260dd8530808f283c1c28a2f003e29cc02381b1138a13c40244047803e29cc5078385145e011c266844b0c4e11445d68a93016e25b421183ff102d02f600f8a73070a28bc507844b08a202f427a827b11b203344e2827d09e2106c024852e817b011c00f8a73070a28bc507844b08a22a4c27680bd0296106421189c5009202de6d588c106b637a45254049870a28bc0248047003e29cc50780351336189c0dd88c113da00641ad84cd07de292c1d4894711f6077c05b86a70b0a05c434681fd0b062a3205bc035133618a431280b7028e2a4412184dc817b02f4023801f14e614c400f8a73070a28bc507803513360b6c16482d7037623044f6835b099a298452583ed07de0ea4548894704c623ec0f8824503be20aa05ec01f14e60e145178a0f006a266c1fd80bd138a033454985d114c22d8c3588ccf07da0fbc54880b7128d0336314862709ea17aa05ec3fb0e2a05bc4464047803e29cc5078627008e0fec06980bd138a06c40b7880b190a202205ec01f14e618ac31480bd019a2a32069c61d14c102f62b5816505b60b444f6821b1875011e00f8a73070a28bc50780bd01a62a3427480470dce37cc0a589c500921a344f6414b8896114438a84230836182413d404797720d1c4e280470e2a25b2069c01f14e618ac31480cd89e6235205ec01f14e60e145178a0f006a266c40281b10376271446089ed17720064344401f94c20e1451780351336130450786290c4e15bc00f860904f6271405e88c1019a0d64525837b01a632741338b630d62333c0a540d3806a266c4f68a8303c20b6c16481f3138a0b44546821b0402209a066ca0f003e182413d89c50ade00d44cd84c1070a28bc64184fb151a1c0c4f640bd941e007c304827b138a15bc1c28a2f09c60d7464184fb151a0ed452580bd1b5239ca05ec03513361b943898cde803f007c460856f070a28bc1ae84e3006a266c66f835d006a266c01e80191b41007e549856f141e1bbc00f81af04f2357c6b4401f870a28bc4e28a0f0ade27b4066804d006a266c260850907da2a4428680bd0cee1c3c0708ccf003e251a066c9c50ade0e1451784e30a1200d44cd835914960fb41bd80d30a1a) (q (ReplayFast.packedGroup 6 0xacc13745ff890e196425345f385ea34c2136c5010081006613680188bdf16bc25c45ed932a16fc44945eb846a19ca098c2e101e624fc09845c788d618f2274cab709d1170e23783f083b30c6417c847303b1169e0e780828b0f1964443427189ea180429441ab835609c20afc14d02bd01160228d9484ab00cc12a457f890a0d522b7c3d5084a10722b4c5a708e232dc4a645619b9a380c32445598b921cfc367415782ae228a2abc1c3004a06fa2a1c28504fe0b7a29bc23b1bf1131602e84c48a5f12b419e425584aa360a13cc1eb03ce0a02138c0251add03a613c827101d1127e24f838318f906d667e81b50d6914660968ddd163d0d1e1a383de832b0c6c0e482190306189418181951bba04b44df41958606189418d81c9163e339c0ca450d89121764329831f0c9913b65a7811d157913a64108ae8829b00d40a6414988de0522271c4bd1b79137601a8e0c898b00d466642d788ce0b5a05bc425016d114e18a8862874b11cc2ac40df8cb2037a03cc3a500f111362ab877c88970b2c55f424d806a0932221c23912ad0ba626482e884a300d41284433891206cc32643f189120be418c81d8879308f42cc41d98cae076441443c38ca600e2110c3190cb608821ddc45d103900ee32a803a87570c0c2ae8bf684b7096c5a181ff17f10ea631289fe870b0c7c16f437d861a05b21bdc30110ad0dde2318b1a86e7064c0d08bf486e30b942318132868f1a7c37d83a6867f11a41e684a685a3166c16843378cb2170a015c29900550cae22d84908647252419242db95a22e0c08e8b5885af121421284a685a303ac5d242c9866214a2103c20704062f5a13ec0cb038109ee23b86a884b715ac430820304022c82127c0f3031324ec380412785d624e205cc48913a500ae0bb8ce0805309ec18b82f5065e07f40eb81c9119200a4015845305aa113458f899d04b6097c199814f024e234405c891f049e17fc1e48a09028202b406380d5043201642118189046209f440787ff131a0f0c2e689511a4a257213ec3c50f0506264068815078a08c2015c189015a00ac13e83c50fa109f60e4827b03120c5c464802901a2031c06a8ddd04320164118cb71169a047455d421f843e395c10c402b831200a418b82f5065e00ac11881ef11c508c64ca802b83120c5c13d8c870462322417a88c903920cbc164867d066e05640158333113e0b4413e86630c02185c0638ddd0432093c02c841f10f61f5436687bc85a30724164867d02b2062413d8317119200ac199889f05ea0cbc16881410cca034406a8ddd049e10ca168c1c9059219f40c4827b062e321c19b8696859306240568029031207bc13084d1062e157c0638414831309ec6448317190e072417a8c8f03e2055c0c488a3017e06320c4c2f503920c5c44082c901820622164c72700aa217213ecda71a2a2172014c1c904f60bd418b8029117e2c7c16f424f80ae017410c4029862e0724014867d05ea09ec12782df07de27da014c02904f60c5c46481c906660bd42a285390006220426983aa84f70bd416b803504ba0c5c19786250c4e05042dc8664848b13f41e78350848707442a1422f844a0c8a0ecc0f10c9906ce2f285df097106b618686cf065621ca058c30508ee03f40584189839206220cac1c9196a062610c8c9b117a07c20bac69f0e5e26d20b8c30d05c2119449c416f8d3e1cbc4958c8b0c5d00ee243846b0c9a03c432740198032065401d81d902e505360f481ed05bd052e27a852d0a52181c0de41498b7e25a44ca41478aaa12e2078c4fb1a0632ba06fc5db0951033602b834e817b14e427e84b8816f12141f840798a7601f41ca407786a212cc1ca407580ea2cec1db8c4680eb0ed41dc8b2c8083014433a401f803e01d402080b700ee032c44e835f13e901de067801f808202dc00f82db05a2086401a8509037e01dc4d1890b139207fc3fc4075803e02dc2848041006a06fc02080b701e2007e05b8509008200d403a81c514c6007c3c04075803e02dc6bb807901a2035c03a89e1139a0ed44e84075806a02f4511898f11e228fc03a8174817b00d405e80ef0dbe238205ec03508aa112c2218451017a2d941de80cb120502f636f83b511b901e606f814880eb1c3c6678e84803f010405b80bd003e035c6bb8509006a1154164844b08860b5c228807907da090c12e80d107de01d4066878903be051a0a4c62b0c4e15fa00fc01f008202dc05e8509006a298c0e28149006a0b5c164860d04ba1fec1f780cc8293007c3b780bc828f2d941ac80ee81bf051c0a480df0bd905260a380350592010405b8d770a120b6c168821f0196298c06780c7077607c43f589c902e206b20a3c041016e142401a82db05a2071473386290c5605ec25c8627194103c603b8806819b00d44bb8a07048a24ca05bc0b7003e02f430b876e818b13e40d98900817b01044fc40b793fa01060208537003d010600f8041029a275203cc9d913a20d644e640418c561894121827d008101d647488e106b22372025c4651635011e65c82990ad1010603c802700ea01040d780728083012c023807901e2090c16d82d1008207f410d821916be1e340f08a65143e26dc26089a08083011c03c80f100ea012c12180cb016e010405e80c503fe0edc41281e1143d03161db89a6817b189c1a884fd017a03344dd40b7923a) (ReplayFast.packedGroup 6 0x63c3f286370a6210dc37d872f0d3e056c155815d12620f440658203184d05763f7875d0efd056e3d1848d09aa19941178319091219442f285df031e1f9431b84370df61cbc17a83d102b63564207832d040e0572101cbfb04062ca20aec293003e1b9c0ae829d018e2c7c11882d3100221fc1f1896084632c7c0f8825704610a7606c805f1bb905763f88461103904062e0810102b9063e11783d509aa063c14e832d091a199421b86fd0d360c643908423020a280c3b6429d845e123426a8665031e19141ea829d0e42108c087810d04660bdc6ee87c3095a12cc27f855f03f607da0c7c22f065a0ba424684d50cca08bc18c84890ca21e8c1e8815b081e17943f2818f11fe081e06585ed040e2ca20c7c18f001a00143c142e9891a1354332822f0632122432887a307a2056c20785e50fca0bd4151829305d201a425d82328a530a8c17a83190dde043c39b823502fe16042a08a6b025e2a8c00042e98a52063c06c8b410c460ba413847218f1e01a453d8721119d12ee0a78ddd11ce12ec39647498e5e1a7c23085b30eed08ce3d484368403116c3b2860f1091056e60484890fca194462a85f3040208cc5f341479bba051c0fb81f5039a34d40ad84b88837106c20c45cb8b961e943a487ed0c1e1e74348879a8b972c943ef874f0b96183c3df86910f611ea637d869f0f4f1e4c2d9874e89ab0f1426a87a68d7f10dc37c87390d7d1e9e21b86f90e721afc3d1479f8ed215d43bc477188fa0caa35fc8df0fc517ce62a8c0904062cc22f6cc0f17d607fc59944d58b8608ba17fc2ff0bd9057e26a815e84f300d413c425784ae1afa18ac3150be509fe13f8a1c8e9b07241b444c599de1312015c31b005505d6179817486470b94191471585f62342388c30b061a1ea2249c30b0f4508be3e883c5045e1c443e484930e2a1ea45cc87a689271f24388822f0f3e1ea422d830d08fe124c382867f16da1e6c3a681490e911d3643987a88e2308bc3e4830b0e221dc452a845b08be1d340a485bb0f591dc622d845f08ba21d43b888f302920b8443247118f921c442ba8aea8e231f8c117c7d10f461f2411786c48cc319843cb46c586160ad633087e0845f1f2415a845b08fa1c44382867f045e1e4a15bc7fd0f250ad63e4848906060ad447585e9063a11f4185845b09261c1433f86cf16da1e1c37787b0856b11f4185845b09261c1433f8b6d0d9e1be43df8787071623cc44c82b7056a1d3c21d812b08ee0f4c28388010d8a1ec2400c1cb039a0e52377c299029e33840bf86ee8fff2cd45f681ff18211ff61128af88ff70bec0c5466185ce23ca2b9c6610f7d082e17189ce84130b8c47c40bb82d2082410580bb0ae612aa117c2e3045d1d063a088de8fdb11fc42642418482141a0c5c72f0315008e27b84188043009401188c70041064e60c8bf303262f320d1c1a3174d190e08e8923034a2e1a0cbc19701dd062e6cb864282c30bdc244863711d617a427f80fb03161bbc2c08823000a0582377c7ed0b01163e25c81470ddd13be668858f03e5006627780188fef06940cc8bf48a5706940cf8bd084b7096c430445188a230421a4c3490a55065e58281968fdf1ff41ef875a88670c64219419797ae065c60547ed839a230a38ecc4d1001108e2448645084518d631a85550e391fae12881f08e6f17a422945078c4e141a20fc4c90e6d0d261a484f5083d1f0e6cf87c28fcb1224475475d9bfe183c3ae4783820608c2294c7830a52385a3b5c14f118e323a294c233038613d429447658eca1daa3eac1cb01051f0e37785808f7b01340288d3c8f431e9c3cd8dff0f491db6244882d0386246c29447658eda0bb43b245e385a6073414785e30971106e144841a8f071abc3c1478f9aee1e0a3c6c1f70e32157a29bc10d0a6d063e0c785288f0731e4294c1c30a5206f23bec489197e1abc51a4161895e0582268cbdd1836065c5d344bb89a212ea3b7cdfb08311d163f088bb0e9d1d0e2568b148e7f04b466344bb897607d2396c14f1166323a393cb55158a04745be471983ee13540f8445197da0664564424188a2090416f471588ba116c42947138d36250a0d9c4890aaa156c44f81b319e51c36087810d01411c1e1ea841900b635d2381c30d06121f0a294c4cf0a511bde0138bbc8d5b04b44b240a18d5a028400846ef839a07da1c2c62703920e12373cabb17be06645fd46e5913e0cca371c53f13d51b7e087810d00211b3e11382b08d9b08d414a46ad8d5a004235fc03512190f6e1ed841c8d6b01dc22c444d9c521132356cd351a3102be00783dd0e39027e04f80ae8c6f373470188ce849718dc1254039860600e2106c20d0b4102be05780108d4708ec00845d38ba61f9a08bc0e7022d051e2ad81468b2b0a842da86f685030a042ca89848c871a7c35144838906190a314c62919cd1aae18587a0873b02141ce46a990ce0f7c3b9469d846a13aa346c8231622114a01dc30300751a26232869d0e5a1d0c45d46778bd2208a33ac26d083519ce2dc86688cd70a5c014423d847a1f9a331c2f90cae18e2240c4810c8509ee0e681cb0e3903c632280f0829303fc0a4827a85e311f4178462f87ee101a315c29b0bd518761c784b88c37246c29442d18e5e1a7c49582d10e0d15be242856e8c1b16fc2034609869a0d3c25680050679181e28082648c07))) (q (q (ReplayFast.packedGroup 6 0xbc43ec40818276063c012845b0f2211ec24886fb0d961cbc04082fd07160f1407f820a82770a040b4845b08f6124437d872f031e0c840fd8025091a19bc1e286c505da081c0d985790be21682017ccf3087a072418080a9052202fc09d802f0e7e0042176c6810f410a060c7816903f6009423e830102560c84313848d0cde0bb41bd81c903660e142bc8693050216821bdc8590d561c7a176c30b08fa1c7c3ec428d8612180c47c418f82d20c8458e4107820e160427f845282d31f240fd828d031e0bb4162813d02d10c6632d870a82d3116c23d84910df61cbc18c81690fc10cae18283c286331d1c2308750831f0a34340818f051a2c741768025022a0c6401482a308b611ec24886fd0d3612343df81090242048c3c383c501d601841968b7f1706190c1c183d08633009408a845b05da11ec24886fd0d3607ec18c82fb0f7e04241958b6f065e0a8c09189070f0e06645b3432b85da116c23d84910f7e042401281150dfa1a6c1e2832d06561e1c0918b7316e2018424f86228657048c5b48b7316e2069424f8b7485db00943eb42c58cae1ba2146c28d0f9100e63298038851b04f4012828d08b611ec24886fb0d3e0b12146c13d0519063e3e4813d031e0bb414b81fb0e561d3c22d847b09221bec17d818b0fc10bb60c7829703f604f43958771004a1bec17d8773031621da0c7c18f05d304f43e4418f878a063a162c74f0e021ec2146c7710df61a7c354420b88e20e7409d41fb83f61f8a07ac0a90532053c64788c7039603d4034817d1bb507ee146845b075a1c1433f820b03f61e4a135c2d3058a097a0fdc37b051a00940fd826b08b6173c2e887be84d71a0423f826b06561b72135c86911321dca0fdc2ed0c4a0dec146845b004a0e242e783ad0b921c1433f81fb0256322413587df0b2a1e1a135c6cf0f4507ee22d8389075a1c1433f85cf0b9218940fd845b075a1bec34f832104d6165417484950eb107ee36788950ed207ec3ba43898d020e24439877285db0a3422d82ed0fc10e2622d86dd0daa0eb21bdc28d0f620c3423f845b05c21dea195c6d506550bb61868b9085d316d431542b587322a62155c5d1080101664118453001201646a5897c851b1f2409e87e3004a12340a1847f08b61f5c24886f90e72137c3df874f08b611fc24886fb0d3e1be439c87010d3e1e9c3d882f70cd60a5c3d1818b12221f844eb87de84d71234336424180d60362119c3090f750826184871e8403197c3aa4025804a1f420a9c1530389059e3f6875682b70a8c4d441498f2615343f040818f2a1e5c1768788804b1dc4119808104020094382867f0292056c455850d0af2059c0d9c3010152326c146855e82b71c1433f815a82cf1efc104879282b71c0c5b6895b0f610526382867f0df61b2c37c873904660204100815b08b600941e2816704d606cc3df81490e5223e4171878883670c1423b831f0c4e04ac0e480a9193606cc120854507120e6a135c31f091212343378a250c9a177c210826b051b0c040e480a90e31059e1e28703051a2db40b3428d82920a32148c1c906f50a3638182b484d70f14135830911f20b8c330426b8f160bc43e0416782ce1eda040c77104661c1433f86fb0e5e1be4100812b08b60094135862508ee0a3417182b1064a273c23e838b04520aec15e87e308761e1c24487e507a611642bc86e3072a02041b4428d832a1e4a135c089040f0c6c0958301039202a41bd8c9b0406081c0a6423382b61f2207ec0fd01ee08c605f80c1002108be06081790439065618d812b039206541d482078aca02fc06086a284070c6c0958301039202a436886290e32087a100c15b163907ee14d871483670c0c18f81c9119206cc2228003163e1514052867d0c7a0ccc0ac85ad0fcd06ce18f81c9036635fc33e80a502b21b920adc13d02b5065e3c982f10fc1056e0cb815b14321f820cbc15b004a1d3c0cb87e10b861f8a0cbc45b032e1f7c62687be832f11fc22d81970f5212420cbc66b0b521ec20b3c7ab14fe1eca0adc02502ce056c0b4c3290f25059e17b87710df626b43a7416188fa12420adc2f10ec503ee03681c0811b059c3df40258fa20f143d1822f004a088422d87e3062615d420440898fc211843c94025845e04f407d802509aa08bc23e815b06320f54213877d0fc210dc37d872f031e0bd434f87df0e9e1e9c3a287bf0de60afc495818b0986151c2ce808d011203b4196816917e5056e246866502b503ee26a822f02c204f4117818f0fca17a407d8822831f1ec4307874e82c31234332816081f714a407d40258f4608bc01282210d7d05762758752804b063c012848902ba065c2b0848d0f461e1c1e887ff019611420cbc22f004a1adc0b0415d845e063c244802515c60c6409e864d086e1bec397801f09aa065c19782a30402057462d8a49080a102c3a48c4103f61ffc37183e908b107ee0c881a9036206bc0778c5d159213041ae826a832f0bdc119418f804a08bc0b0c13d02b7116c2e587e2804b08bc09e815b031e1354117815d065a123433283d502c218dc2988787032e1b9c0128d6900e601442114161891a1994322831901f6058419681fa82c3058411941fb852207ec146810f021a0b0c11987871bba07c437389b903ed03ee18c82970e6e37dc27f80fa82bb12341e8415b8f46123426a8665045e) (ReplayFast.packedGroup 6 0x2440bc821702a50616114822f067600420aec339091a1b240a1801705ea0c5c196801b022a0314162816704520cc421a853102ba22bc19d818b08960614451415d822a0a4c00b848d0d92050c18b846d0b5e1e1c55680cb01a2035c177815d0485031614985510cca26542df82910a8a03d44cc825f04ba000c12b81cf002203040c382b2803712343648143065a005c18b82f508da15441ea80f9061e09bc00d80c509620404178809103aa0b540bc8a510722141a062c30f0591006e187831705ea031411c80cb00d20344717801b14a2004422181d484df005c24686c902860bd418b832d01f20ce4187826f15020c0207cc5510cca26542df85450aa6000c14880f51332097c16f80f9039e0044060806902f2192a148c9950a8a000c1d282d3043e02fc0608290812305540df81bd0996032c0484059846a0bd402c4311903e1c7440d423985ea0c7c0628761038605e471783110472228c3f3822886230c3c18f888905be177c10888ce84df0c7c32285df04dd0c3e2bd85e5119d0c063f388ce85db1344176881085df2b5c10e8185162d0bb61b984d0856701a40bc805e854b19c41f7826085470ce43f3415382a6004214fc35b18850a2e21f8dd684df2c5c44242518346086c10782508347068c295889a8347306c0d18ab88437249c3fb8a211835054e051801a818b01b40a94091818a06e4048420796fa0ffc61e41d585a60bc458b41c78a42149425c41879966061c10e41a7933204042f741678fce0f5c0b3418b85a608e43f3821a82cf2e8458487e682b70bd40ad413382ce04cc17787f30fd231343fa41678ebe059c3ad41878432328c65084fd162d057620a8988820f072417d8e7681772cf462483b718b5024645982188037073c68c401786021e8c00d8017012202ec11a802f04020a9417a83fb0ce6145c34680b90b8a2d243f08b2502ba1bea05dc2f5053d024618087a3003602043928017805e123400b80910176183408340bb8122005c01783fb091a02ec083c6650d2102ee14b823508da0bd431289950b7e0e9444785450aa619a44cc825d01f21a3405d828b1a96002c0ea8003062902ee0be817f002238f41c8848b0b25024600b80818f7e02043f14017805e0bd4048845d16921bec00b8235052e13ac364874e802f1f7c1fd811508ba2d2437e867b0d361bec39786f90de21a3c23d87bf01760c3c08485cd04de22dc09184030bfa0acc00b8e1b0c6102ee0848cc081230b143f0408d8d02050a00dc01b0fad00962ba87e280370c043d1801b004a08043f0813d004a02443a7401b86021e8c012813d062202e417a801b0f261f843a780ad01760cc43c387cf030e0bb403286fb0dfe062c2cb86b9052e051404681a681770a8c103401b862200943ef87e1027a1d3c19887cf038e075c05c847d078e0bb437987410df21bec2cf859d0fc61aec34f872f12562d143a280eb01da006c042808703c6152408387bf061e02ea188c02508e60fc409e87e30e9e0c4c22f857514890ade357841a8173117422f87508123117c1ea842908da02440b787e30e7a237a048c4890bb202e419883d508520af438384191972332c0484225878e1f3a087c7c9044a1e4a085c0390df5041e23686270cee1f9429b810f020e0adc0858242860300bc3648b1c840311cc10042fd896a26c2178c1551509041e083854106290bb623e83c7091d05ae22a816a85970f540c042bd8b7225ca104c47b04110a860bb831b0542176c4f18a2d1c1638244f987e7017e030407285230aae004215dc56d0ae21c2215bcd9f095a32a2155c54511950a6e67283390c39063e018833c80df001c0c7406b80de01ac0084229817e3842070c691052e08d417c85bf132a19a44cc8e8701c219e4114821c85230cec528428d83a2329a121c3b306760e4400840f188e603c412187b8841b0c7c32985b1041a272c161828d0fce090c25c428d8ca6169467c420d896615ec10642839b8e0a52140c2cb043f0b4c11c821e82b30c0c0e481f319360c7c31388c902b20ccc2bd8579113e11142de4229817e0042105c46707f105be179816e840f053c647872d09ca231a101c7b9095106560ca834c83f71ee43284197846a098a0cac0cd09fa35dc10e418f800a030a0b4c5d90b0d04ee141888a82430d0c1a284aa810311fc18885d1010210e41b740f588de16fc447402f805e1f42040c4df02120aaa01cc29b0d3900be0fd818f010200bc1958196805f063c040816903f6009407a8039005d03d636e86d50ee100be05483010256116c3eb847b09221bec39780f50f460e140d98291193615e46f18545005e030405f8a1102ae1ed439487c081eb0c2c3678b6d01ea15cc3f040f58f6203d43c3402f8c4e0c742ed8203018200ba044c79304521e1a040c16908b600943eb847b09221be4382868f0cfe1f7c14687bf02d2116c012818f01021f5c23d84910e0a19fc37d86cb0df2022415886fd0d361bb41e282b70f461e4c17182290ef61e1c15d82bd071605dc21d838b060a082c07580fd024208741fe83be81ff0a644924089804a05a404087d708b611ec24886f90e0a19fc34787df01120a343df408982d2063c0ca845b0f4611ec24886f90e0a19fc347830b0d9e1dec5b6878705661ec413780f50f7d0206012813b0102116c07f847b09221bec397808881ff)) (q (ReplayFast.packedGroup 6 0x3c40a0802905f6042c18f80ff0c4e23241188cb5017202140e4808301ee05743e487bf06120dda07bc51901ed041e0838c8d0e5104a6536812902762b020b4c219051a08720b3c2f711a5058623580f082bb0c6c6d8415b86360a0a0acc33d00622e9201dc30700761c420abcc35184a0e645774155970e2b4c08e8b5c82a714fc1d9413b86b22b2a094c35f053d049e3fc8575103d006e00d887082430bec0cb40fd84c608d415640ed863a07ea06fc7c70f9615643e640bf89ae171a045c2d904f5020e0e5809b01060e4c3c6408988ce121c0b485d90bfe1c1c12280b6810f119431682e501e202240b6812716360c8c19285450f6202142cd86d90db61a7c16886d3086210bc49587d70f9e03ac04583410946021c4738787033a01941b0408b810a15143e880fd073207e43c3819d06c502260a987e30c4e18b4078830909261efc06f87df0d4a1ec421787cf01121f441948793017e32240ce8531094629c2044c0f1094600a4043c0f1027e12643a781530fc6021c18383090926317c32787bf0bc20a8a043c0f1027e1d3c3c98089010e022c09d812905ce18840b68323064a152c0f1854903b61b642c4869f05a210bc1f7858d12561f5c0768121180e09a469c892282a703c443986d905a210c43eb81ad0fbd0226232879301e2012c15f88d716361f8c34f8545060e0c2424986d90ece317c3df82b10f7202240f0815505322eba0a4c0f1027e1d3a09dc6d70d120ac2095c7fb0db1043e07987b0821312b44ba40fd82921f4207dc1090f7d03de17d82df14a2055c05282c3122d005e00b87dc81e3005c3ed40bf817e03c407b841f067903de05f89df01721d340bb80f703da09f207bc0bf19a207d2078c9df017e05440fa817719b6132407d40bf818e1d32025c30d009502e60e489ef193502ce2f288e481631964058831f18bd02c62e98e068157133c65e405985822f0a017c02f0d0630da017c59b0dd61a0c61c401b8aea213a00bc01b0f62005c23f85a9005e1d3a00bc01708be0f7c34f86fb02c1005e00b8779005f054c174802f02ba16ec3f1801780361ec409d802f002e01643eb8017016211f4078845d015608245a4810f0e0a19fc3df82b10f460a8404440b1802e0cac3f040ab88ba11ec170802f1692225c059871f0df603ac15c86c70e5e091c4f3863080b31764244812b0c4e0f544b7842908320e3c1c887070ad232dc27e8a7d08e9005e246801702860564182802f08ea03c40ad82e101ee03ac1d280b1015602fc04e80fd002202e402c822481730c1401788f3086e0c243df86fd0e2602e205fc02f002e02fc57c815d866208920adc62f005d03c600b87c8817303c40c18223047a02e20acc7df0fc211746ff87350daa058209dcb1d002f04f400d81590e9600bc09d81d90912056400d87af002e00bc09d82f90cae083431d815908e6198c2a9801b074e1bf433d815b0f6505660ac813a82b7166c32b85fb0b8a16842bd8d0682b300bc0ec8479027a16a43a7413b803604ea0a9c01b0f61005e0a980170f61054e0a98159005e076423c85a882b3005c09dc7b10276054e09e874e8277054c110813b0fad054e3f086a50fbd04ee09e83470e9d04ce0268112807f032c01f410f86161c7a012c0250f45042e313831f01fe23240ac82310a8a156c1408003190d041e17082488203030415940ff814a041a07cc6250c6903d616685e2815f04b405740e189d203ba062c0c5147a078c57240c59796145460a40bf821e1e8a05cc31d0529029e22b816a812b1514001818081230c243e0408d87c20602040c05311b500ae1f682a48053189c18f88c905f602b40148b1f070900a617d81c9015a027408381f70e320244008401b891a005c00d802f011a0bec0e48317005202b458f87ea803700bc364848d0286005c00d809505ea00ac05387e10e9e1f5c1d3810b0101029e00b801b012a00ac05c87e10e9e1f8c23f846d02ea1cca04ac317063100ae01786c90036080458e401b805e005c00d848d0d92050c0ad83310a6207f401584351832319c04a8ad10196034406b8671007e0db45804095983206943c0835d032a3122015c01700361234364814302b60cc429880bf062e1ba401580cb0ce224140e8861505da0254062402b802e006c24686c902860c5c0158a290af2025619c84328057005c198801b091a1b240a1815b0a6202fc18b82f5065e1ba401580c1012a0944062402b802e0cc400d848d0d92050c0ad8531017e0c5c37480a701c203d46568c1915a2319c19c8671189200ac1ae8806814f14c437483c101b2029c07c80c481eb14c421b86fb0d3e03d4002878701f32eec0d140f58a62005c0c680f50ce2068a07ac6e9077604cc07583ed0ce2299a070c21b018b0eec18840bf86360bd414b832e80b30f2c120402b832600ac6d38c66805706840d28bcd040a2b4200dc6c9091a154400b8143003602fc0628235065a0c5c17a805902ee00ac07f851d05e204ec060809480b308d418b82f5013a08dc02c86450bc2179c33c80a3000200440808888818b123400b86c90286006c11a832d062e199407a81770056038407f40bf846a0cb418b82f5013a03e43f28677061e15e40d386de813b073c05f8391013a020a048c0c1043d006e3648017091a050c17a8317065a006c08a8293018a05740c281670202) (ReplayFast.packedGroup 6 0xc200bc413082e0602006c00d006633bc6bb833106ca0d9c03381a909b6005c109820f04ae058c118803501c61cfc0a681eb15da308c3e883991859005e02e8035006633bc04d800d07ce0fdc6bb836700ce06a426280c30a0a01741aa807f08b2104403c861f005e005a006cd7706ce019c0d48505008200c403381a9006a136c0198cef0a0a35dc1b38331018e022c04d836506ae064402e84c504fe2ff405280e7001a0fe40fe820f01e20d5416f8079015e337412c8459096e14ec26c81630bee075c3e88d2502ad0296677805d002233dc03f83d51b49026e01a803319de35dc1b3806703521414020846708e20fd404d82310426083c01880e502860b7c17b82f50bad026e03381a90a0a01046bb836707ea119c1f98471087e00c4357803319de141426d827f01160a240a185990cd212e40b381628117084c14286ae80f3141402e857e80df03c41aa84850d5901b60368069002101ae3098048800703c400181610606158c078800309360f940788003079e0f340b083030c4a022c277403b90aa217c07b884e8007000c03080f10076128c11686e90292043c03740598702061201dc003007615742038ba900b2036c3068cfd01960fdc0a4810f02e9016600180cb01e201ac24e803b075603442ae828b004e016420384d7175233f403c809b009a32e409f860d0f621d3c0798b4e813719d420e407985a61c34147884701e900ee001803b01d603c40a08061024a1af40c3403b81e201ac24e800301960344013803a80df05243e887b108c60622035c0f102c2129c242822d00060504030818d0dd205243e887b108c603cc5a386a10d36062c08f403b81e20c0c05f803b089e0f643ea806a80770584181862507f2022c31981f6806313b45b9400d801e0034061400380060fb40a340038192042c0c680f102c20c0c0eb86250c5a168c01880d9010a026c05680a5017e01bc24e80030b8e26541f285ab07ee022c0f989a500f212cc05e80ab0076086410e82cf1c5100ee08580f1027e160c617801b00761ec4098879e817b14d40c88bfd0252070c677805d196638a466c8c2f0a6e0adc0fe822b0d821c5c616854f097a30941dc8b2a80f30e540e38459025233bc0e140038192042c01880f100de127406c8303014a02b405f833502c2168c31285450aaa01e4001845907b20f5c6ee84b90696037c094406f8192042c01880d9060603c405280ad017e0cd40b085a3195e18e416b855503de16ac683806f01be04a465980bd126208740938c2e81bf13e4279821d004a30ba037c1c7038900c601889950a8a000c07880c90c1a16fc374818d093a01bc2f58ba5022a037a037c62507ce354403f80f8806300c4063830307d601bc064818d03ea07c42ae855b177a07240e580c3006e015c0948b730692062a037c0a500dd00c61818031014a0542018c0c70192063401883310f9e1e3c09d4031819203c418180bf066a00c42d5858f0a4204a40e18991196500c618180f102c203240c6863d0c72127401883f9174a0f6467b80df83162dca064c18d02c203c418180e9019218e40a3814f01b2127406f82af024205460a8806f99a601ba090c0e9028e101c0b083030c7a18e4078814f093a063406c80df00620fe41ec8ba519ee032432a82310b0600940c6818b170100c62a2800301e204fc018810307ce003c07c40df82c20c0c31e85450006101c31280df04a607c44008d5081bf0584181863d0a8a000c07880c90a060ab4090824d174a09dc51c8161060618f42a2800301e218e432a80c90c4a322414c81210b0607a41268275060e05f400d880301be06940cd8aae82fb0524172802509061f8a0a7c0e9028e0584181863d0a8a000c2ad85550c7203c40648407031a189404d80790a22031c24e80f91aa20f641eb8ddd09720d2c09484f9038e0a7415782ad04e60bfa0a3c161060618e4089c4a301e103a61f684d70b36044c05680a507ee0cf41f285bf0b56042c0c682af055205f409480e90352051c6ee805b029d051e5ce823b04ee064a074c3030382385402e80e9028d064e0be81290382016c0f38e3d075105f618181b7038e155447b414f810a03c40c68141018e0abc1548b9d1bba05f414e8e31028a1ec40a482eb01e6092a089c0f1031a0c0c06c8141032607c40fb8255029e0fdc2aa8633036e0aa468382d7025213f402b89df0186003c08982da832703c40a080d902c206340e481cb039a01bc06180570252064c31981f5036e09520c9c303195e08b45de85bf0b56071c157418d8cba03c20bac1751699062e3e480f10fae1f7c07d80f71b921f8a0c3c7d102920dc43e44185837214c205fcbbd017e0cf20c1c1ab04c105e61a087ce82eb2d2c1db8b0682df14f40b78ae103c22bca0b7c1df03c62eda0b5ccd10345019603287ce82530e1c09487ce82bb06045de412b82560c9a09dcc2118460d6c55e413588da1194179869f0e5e05bc09a88bb089e0aaa085c14101e103de0d6814881732f6c19e4083890a03c2014c02902160c7c07f8627119208c465a85790366020c3a7409188ce1162041c0f1028203fc313831f119208c40e4810b00520bec04180f702ba32d405c8085027621bc3e9809106ed04ee078814101fe189c18f88c904620724085802905f6020c07b815d196a02e4042846502761f141198b1a8277)))) (q (q (ReplayFast.packedGroup 6 0x57c1d9838f019e1c6c5f186f5188e026427981cd0af9033e2a28c0315e2078c0fa8792817f013c5e0402f822e06140c38cd1005e0354049c1f5018a1e4a018c68503fe066c35986c3012500be0178731030a00bc00184d319b500be0178185030e33440b380d7019e00c40b58d77043a070412d87f88063061c08b80d701bd00be0858187005e13dc27a84f9022e059c0b080d7019e071c10e80310a3e290401a803a8063087452087f900ca2a6c56783bd158100be0c38119006206240be886d038e18140be802f022a1f5c07d8b828063061c67880d7099a04040c38119030a045c0b080cf0062055405f8d3d1aee33440de40bf830a061c6fd81a107aa02fa0aac187030a045c0678031099a184c0ac4031899a2e2401881b1004a2904623817910a900c60c7833d001200c2080c1c302a902060408100838713340c38185022e035c067821d036205dc0d0c18f067a357c0184155830e33c209ec11909f213cc10e81c70279053603089db00de05520a1c10b043a192409ec25b007503a60d4834e81cb14bc074408b81ca022c2648271016e0394045813d01ca050c5de838d011600240a0414381ca1904045402185f6008403985b7002103960b3811301ca002a081ccf70e4d03960578dd281171bdc0a1401382ce044c09f808b025233445b08041027a004c01681f50fa2038c031806501ca2bdc0778b5518a62c4c08186a681cb03d403d839915e1022e0b3811301a2022c3208027177a1f44072807915e20e64622408b819603440b3811315ee1904045413d815e0462045cb3118123144668802701de0cf474281a109ae1a9c62b858505ba1a140fe85f317ce34a4611407580ea0532005c00b027a332a005c609003e0f54041818b021a1164005833d031e0014045414d82f230f2058c18901620532045c18b0116043400386b4825f057c0978c988047020c08c81310045047e0e7826d035900360e1800d038903c608f80f081d303a407841d3867e03c20e8cb0f01e1024604880f0839f2ec407841cd866e03c20e5c56701e1022e04580f0815b02b407840bf817e03c2059c0b301e1072610180f0817302e4078415982b203c2058c0b101e1071e44380f083730b4407841b38bfe03c20d6c56f01e106a616b80f0816f02dc07841a78b4603c20d2cba501e1068e21280f0833b10c40784197885e03c20c9c42d01e1063621580f08317119c0784189890e03c20c3c3cf01e106161e680f082fb19640784175894e03c20b3c4a501e1058e24e80f082c3126c078415f88d203c2057c0af0819055e24c80f082a703c427f84691cae054c25c4151803e02320a7c0f1090a0b5c3008034829b0c7c09241478aee03c209fc13f01e1050e07884a301bf03c409483c101bd050630b8619006104f60028b6082772b64630807b189d04e6068829a826f30ac03c8c2082631334299410d821a229a092c4cd0c3504860f18a94823f11a46f6411b89e633c208bc4a101e104460f28a96821f063c075cd51001712b4075800b06a103f607e82ae821b28c40378a4c8207079452f876281ff2b3c62a806f00f6319434a8c4681eb03d456640f996f22df403d8a9e81eb01ec62240eb895e0ce41ca40e986ce0fbc05c835281cf0b94171876281cb2bf4631839918a1038e56282b51599037e09484a515a2037c03e8c6681bf31042508c4881930b046e040bf890a10b42ee40bd840e316205acb31165a01e459b40b3974a046c10540af80061d0a055c0ab174502b6242896e81572f1c078403b8076216a054c833108a20fc0d68842814b2dcc61083ff1865027e11a82fb163e072407f8d7f0636057c0f8409b87da04a204cc4cd1a1d019e03387de8123009c05c408b88ce146a044c2fb03ed01fe11885a680cf019c3c3406380c61f3a03ec35d0f9d01ee1ad87ce80f30d643e7406f86be1f3a033c50f0f9d00fe06b803e80bb12240594041899a063a017c02f01e100d66ba83d50edd00be2168088801f17541ed400d806600d402e850519de019c6bb804103520d94006800f0d5e036401781e704f202a40f58ddd0a8608ec1478aa9028615bc1aa402f80de00bc01a803319de35dc1b2800d0a0a010406c800f0d5e175c03c813d062a074c05a4079801e175c019800d006a35dc1b28cef0a0a010406c86af00ba32cc1ea807b0022026403e80790122050a03dc10d052501be01a8d7706ca0034282804101b2017405183af00dd00be0198cef1aee0d9400684db0a0a010406c800f0d5e0d9c03384b9035201fc2eb8a8100f60a24143802f006101fe1eb803503ce09e40f583c90a860fdc018407980f2050a017c03309b600d412b813702c6040c0f5873e801f35dc00683650a0a010406c800f006a136c01984c519de35dc0338191035200340bb802f042a08441b3850500820174018825702c607ac39f809f0205003e01a8033098a33bc6bb8067032206a40068177005e1a1c007807f1b66104c08b407f9aee00341b2850500820362007c035006613146778d7700ce06440d4800d02ee00bc10a821106ca1414020805d006a036465d811105be003c0f58138805f0d941b3835719de1414020805d01e2119c03c84a7027e03640a0802f00fe01be1d1806e80ff003c06c81fd016a075c6f180031846199c2fb8c2b1a4a2c8c1dc8c00805f0044088807d1aa2) (q (ReplayFast.packedGroup 6 0x34e4009803d008f005426d81b48083000400c8e51004e01cc00f80d1019600bc1d0818107b201b4050807f1a8e069c2c1403d8216000406881f5018a20ca01ac0c5004100962408798804320c424188408033000402781d30196057c005802f003206cc2c180210bea0c6c0b440218002013c0268013005e002c69c80cb016a056c01080238002002c69c802f017a03ec1db8b788043002c3eb40198002013c02680690196042c0058d3900262e8400c85830cce056c00182ad0ce2029440987848033002c5d08001009e0134034810b1a72004c0178647002a0abc36682ac802b04dc61140138002004c2798641005e057c04c81b31986328c09c40138002032c00080150262002c0098b0d009207740528001004e02fc00bc21d1482002c42a4015800219040058013161a057c0ee8027017e00bc0d98015002e087401080d3003231ba010c0010016005c0ee802f00e9006630086190031005e0658000802b000406580168027000432080150892057c0178d450002190400a84471bb201ac01080230312002c0ee802f076200940658075002500963058dfd0c6614c4084876b05f9008e0008027017e032c10e402189e600043208015031211240af802f1986351200ac4cd0002190401780d1002a0f5c1458021011e1f9c39d40218002009c06580bf043a2904000864103a6008430c80488043000432081d3002a1334138800b07b204cc0ee8019814a215200bc001004e02fc52040158002190400f8095000219046ec81d30c160164000864103a6376430580d1018a07d429880010c82376400a84b303a6182c04c801f025e1334005806d002e03b4092811514ed005e09f87630216002c0544015800219046fe81d280170004041800b0c821ef41ea8e51003e02b400b803508820e3c00a400b8046002c000802701061ef403981bf07aa006404881d3003e39440c08025025e0ce408f86df1976057c22c838f034a166c065810b027e010401082bd0b5e096433384b900ba029c1838647007a1d3c19187e080830004011800b004e020c3de8073037e0f5400c8091003e39440c08025028a04bc08f86df034a166c085813f0e9e1ec407988c510de041c4354025800626542eb40238106000401187bd1839008e04180010032024400f80d10f7a0f547288181012500660058083027e000401383d50f7a01cc00f801719a206fc02381cb0002009c04183d50f7a007c00b833d1ca203aa00bc0830f7a009c097811f0dbe32e2005c3d50002009c0278073001605dc00b8cb902f6374c0e540178002009c0278073001605dc0bd80830122057c04e8011003e0f74356838f1ba6051c0e58d730165002e0008027009e01cc04183d5056e106c0bf8dd28003005c0118b89005e000406c802d00160ce4012818b003206cc02084f30236328c2c18b1706d2045407d80f8808300940178001002e008c5c48074804700bc0008017025235dc5cb81950045002e0058b61025100f6520884e8067042c3e44025802e1f5a00cc017005e00640948d77172e0654000802394821e8a00cc017005e2e2400c8c5b15a201ec6244019802e2e24017800101b200b45b084cd02c6026400f80190146008c0408e5d0439008e0118099005e058c266811901fe12cc0768024804700bc00080d9005a2d840b1801f0032028c00b8b89022a017c27c8118803304b41ec8db2802f00bc00080d901060f5400b814f0045005e00f80df021a36cc005401589ea35ca009c0d318dd0006000802f002a04a426680b704e206a2000c02f002a04a400b8041099a0cf4004801300022b42009c1410025005e0178015025200040638017158200bc56283b5159d005e279815f099a00bc08c80d703660ecc1c7857c802b015c1a78001156a00bc5af8acf00ae031c54c8015072e005c0788acd1aee332c06181e315562b2c0fe84e30a1608aa00bc083005e031c00080151152229c16540158fa2038c04581a8800300540318065003201bc01980cd018e015c5af8001005e35dc0058ccb1826319457e8bef149e0de400b8c62806700540668607035900660328063018e005402b800116be00bc5198c0915ee31546bb8be706f2314c26980190e4e063c1d080ad019900660178c531466031c02b8001019a06a400b808a802b00bc09484cd006601ec00a8be709f2033c2964015818e00bc019807b0162125c07781291812015457b8015007a13340b284f10296316400c805301822d5405b8009022a2d84133839702e6025c35840c1816e352a00cc0f90e4e00641fb84c718ad02c60178129006601ec6048055018e2bdc01e8cd10e36057c5f380d518a60ecc0588379071e03046ce8c5481ab00bc019807b19a228c451983a1015a03540c08d5107b2040a06ac02f02c6316a058c02f0e362f9c668815f15ee30242668c53076603c41bc838f0186315405888fc80ab28c40cf819901de2f9c02a84dc819f06c46114033805e30f406780f5018e2bc46018129099a01940198bb303be035406b8c471a3e2f8c27c852d0362308206bc02f09e614e439d84b9031205f40d381d306e9035604c8119188e13e468f8be2806701940178c3d019e03d4094871b17c600cc06a8530806700cc601802f0252073439d8c471a3e075c6d780d5836e3082067c0c715e2300c0178c3d025215141cc81e30fa2) (ReplayFast.packedGroup 5 0x7606881130196003c00e8b57166a304457d80f300621ec45f681af030500760688113001e064403c8b2f180e2bd400e8031007e06ac5f2403d98c2313c03c8c72800f001c070807b007a0784088403d824202aa01ac113000100ae1c0802a805b0644007402b801e0002012c0511af9008e0988099038d008627b8118803700bc0d4401989c2144c6908044802f03ec3eb4013810606340ba400b802e002c009807b15a5005e62e8c4100fa2b22009c0790015003e0ce81970a62044c0ce810b001e005c15782ad06720f8400981570346065c0c5806700322c7c226809f0392160c63a8c1b0076006c11381268033065c0d1819d001e044c00980170216019c00f82ad06720fbc1f083ed02ae062c33880fd058e023422c8021071e07245818c1b0292078c05440138346065c0098611018e044c0ab819d17a62e5c0a140138026065c068802f001e1a5c0858157033a026c1f083ef002e007c6d982c701f9003e00c8033001e052200cc19d0226042c37482af003100862988c728033065c668802f07de0fb40ce8aa70a6205243e887b108c603cc5da824f00de2d4200bc197002606740ab814900ce0fbc1f083ed032e2d444fe89fb02a236cc07987b1005609ac0444013833a065c298400f810e1f82003c019001e004c03d8c53000e005a00cc007001e30fc07a8017822604ea00ac02d16c20f846d94013800e003c56380f502262b62007c11702ce31b2003c013002a001c0008269170a0fbc08e8b5a800f001c0098017008613dc5c48dfb04ca068c056839f001e1c8c59c8c690772314a007c1930106003c1c788d4800f004c00b8043000b1824041810f0172001c002835100ee12b46748158802f299426689c68027004c00ac0010346045c56380cd153a2e5c1dc8ad480270004037811702263182008c051004e0392005cc4b00de2b0a000c0010016034437b8cd10125002e000801102c6032c0178001001634e405d4011802200040138017009e01cc0d78001001634e4009802f0029005e00080cb001634e40178075002d00460e98013005e00040058d39004e032c05a80d1027e042c0af856b003201cc7288041051603c47148011007a00840d98ca11946160c2be815309f603245168c9b022a008c07382930bae00d2010c02f00020344145804703ea03140058001027e1d8c0738ba10ad6042c030802f067201240d7805304760154012802080ab069c3238295020a048c34c81350f2d014e08a82930551012600080d10196004c005802f037e054c65180dd047e164428e83f71511011e005802f0002034414580131a72011a01ec02f00020344020828b0016))) (q (q (ReplayFast.packedGroup 4 0x4540a48e0913be02a40db800702dd006e04a80ae8023044c002400b818e00bc10e825b000a002c02d80e88017003c017800b0352008c01d400f805e003c62d800f000200441b5801c8023003c0658b3c801f0dfc0028021001e006c0084021833a032c00d84cd021614cc09e400f809a003a00ec3b71891003e01780e8800b00bc0d48005003a00040ce810b0196003c098813c803b006c06d4019835200460078000800b000408b801d000a142400581a90699001600e8509000200140088509001614042828ab115be0fb456e84bf0bf200b400c401d803a2b24569802109e613dc56d83b51585008600e8ad30042000200ec001003a0fbc4ed4021833a1b8200ec01d00f6001400083ef033a04740108b52803b0004008c3ef02990016002802f16fd001600281971705001600e8005170e01bc03c8aa116f600445c14005803a25ac4b68641000a2a8403d8b7a803b0cc400e802516f601ec550802b03762dda012c01d06620f040d48b88803b0cc45c3806f00f22a845bd8b8307da18fc012819d179200745c68b8f03222e2c25f85f909ce162c289870f057621f200ec1890c7e2f24324400d833a00040388527005e0034094400f803e0fbc1f683e1001e045c0ab81130016032c01380691ca205740a4803d003a317462583b7167d) (ReplayFast.packedGroup 3 0x1b3c11386d9025606e401c868b002e2daa005c0010fc600cc0c5810b005e199c3ef801301ee1f5a004c0330002065c0c58007005e06cc3e887e10fbe0ca435287930f6200a424987a306ee05b404285450732239c3c382271811001e1988000800b0a9c0064001800e0014000802f02260062003c00118ee0042002c10b0002068c0038b610226002400240078002067408c815707c2007c00d83ed000e044c0e840078002067408c815707c2007c00d84f9013200bc00382cf08ae049467286670015001e000819d02ae1a5400f83e1025e046400d8015006a00040ce8099034614c4098802f001e008c00280d9006e)) (q (ReplayFast.packedGroup 1 0x60008197005e00140d387e2800b002401980070fa21f843f1832902e21e4c3d8800b000a1e1c1be804b0a8a0e64042800d1afe1e8a006c2fb005e) (ReplayFast.packedGroup 0 0x27e1d3c00280030066001c00088730db21a7c3e885b30f25))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25327 : (runProg 6 (evenMask 217) (s25327,get4 s25327 0) p25327).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h28 h44 h56 h64 h72 h76 h79 h80 h88 h98 h103 h106 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4237 u15 15) u56 56) u79 79) u120 120)
  have u81 := (R (R (R (R Z4238 u15 15) u56 56) u79 79) u120 120)
  have u33 := (R (R (R (R Z4239 u15 15) u56 56) u79 79) u120 120)
  have u97 := (R (R (R (R Z4240 u15 15) u56 56) u79 79) u120 120)
  have u39 := (R (R (R (R (R Z5288 u15 15) u56 56) u79 79) u103 103) u120 120)
  have good : Claims4 f s25327 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5359 u56 56) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1155,(R Z6516 u28 28),Z1155,Z1155⟩,⟨(R Z2212 u44 44),(R (R Z7639 u28 28) u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3083⟩,⟨⟨(R u65 Z239 65),Z5954,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1401,Z6684,Z1401,Z1401⟩,(R u45 Z2394 45),Z3351⟩,⟨⟨(R u106 Z505 106),Z6114,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1534 93),(R (R Z7021 u44 44) u64 64),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2615 113),Z3762⟩,⟨⟨Z972,(R Z6374 u44 44),Z972,Z972⟩,⟨(R u98 Z1860 98),(R Z7379 u44 44),(R u98 Z1860 98),(R u98 Z1860 98)⟩,(R (R Z2836 u103 103) u120 120),(R (R Z5198 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5417,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1199 u88 88),Z6586,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2240,(R (R Z7698 u28 28) u44 44),Z2240,Z2240⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z283,Z5996,Z283,Z283⟩,⟨Z1448,(R Z6778 u64 64),Z1448,Z1448⟩,(R u80 Z2479 80),Z3454⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z6156,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨Z1606,(R Z7106 u64 64),Z1606,Z1606⟩,Z2664,Z3843⟩,⟨⟨Z1002,(R Z6406 u28 28),Z1002,Z1002⟩,⟨(R u98 Z1956 98),(R Z7504 u88 88),(R u98 Z1956 98),(R u98 Z1956 98)⟩,Z2959,(R (R Z5229 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5498,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1304 u81 81),Z6618,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u109 Z2315 109),(R Z7775 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u72 Z332 72),(R Z6028 u64 64),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1484 93),(R Z6849 u44 44),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2526 49),Z3546⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z6216,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u39 Z1770 39),Z7165,(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u113 Z2720 113),Z3885⟩,⟨⟨(R Z1038 u88 88),Z6444,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2030,Z7541,Z2030,Z2030⟩,(R u106 Z2992 106),(R (R Z5256 u15 15) u79 79)⟩⟩,⟨⟨⟨Z141,Z5585,Z141,Z141⟩,⟨Z1357,(R (R Z6652 u44 44) u64 64),Z1357,Z1357⟩,⟨(R u45 Z2337 45),(R Z7811 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3306⟩,⟨⟨(R u65 Z434 65),Z6072,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1501 29),Z6950,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2577 49),Z3620⟩,⟨⟨(R Z933 u81 81),Z6274,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R Z1842 u34 34) u44 44),Z7311,(R (R Z1842 u34 34) u44 44),(R (R Z1842 u34 34) u44 44)⟩,(R Z2782 u120 120),Z5089⟩,⟨⟨Z1108,(R Z6480 u88 88),Z1108,Z1108⟩,⟨(R u106 (R u98 Z2164 98) 106),(R Z7582 u28 28),(R u106 (R u98 Z2164 98) 106),(R u106 (R u98 Z2164 98) 106)⟩,Z3038,(R (R (R (R Z5308 u15 15) u56 56) u79 79) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5379,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1169,(R Z6526 u28 28),Z1169,Z1169⟩,⟨Z2222,(R (R Z7660 u44 44) u88 88),Z2222,Z2222⟩,Z3088⟩,⟨⟨Z256,Z5962,Z256,Z256⟩,⟨Z1406,Z6694,Z1406,Z1406⟩,(R u109 Z2420 109),Z3359⟩,⟨⟨(R u12 Z522 12),(R Z6124 u88 88),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1554 29),Z7054,(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2628,Z3767⟩,⟨⟨(R Z984 u81 81),Z6382,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1871,Z7390,Z1871,Z1871⟩,Z2893,(R (R Z5209 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5434,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1212,Z6594,Z1212,Z1212⟩,⟨(R u106 Z2271 106),(R Z7709 u28 28),(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u72 Z287 72),(R Z6004 u44 44),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1462 u76 76),(R Z6806 u88 88),(R Z1462 u76 76),(R Z1462 u76 76)⟩,(R u49 Z2490 49),Z3489⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z6168 u64 64),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z7120 u28 28),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,(R Z2675 u120 120),Z3866⟩,⟨⟨Z1017,Z6418,Z1017,Z1017⟩,⟨(R u98 Z1963 98),(R Z7513 u28 28),(R u98 Z1963 98),(R u98 Z1963 98)⟩,Z2976,(R (R Z5234 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5517 u56 56) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1329 u28 28),(R Z6626 u64 64),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u109 Z2319 109),(R (R Z7781 u44 44) u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3258⟩,⟨⟨(R u72 Z383 72),Z6038,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u93 Z1488 93),(R Z6862 u64 64),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2549 113),Z3566⟩,⟨⟨(R Z906 u17 17),Z6238,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1799,(R (R Z7237 u64 64) u88 88),Z1799,Z1799⟩,Z2743,(R (R Z5059 u15 15) u79 79)⟩,⟨⟨(R u93 Z1070 93),(R (R Z6452 u28 28) u88 88),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z7545 u64 64),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,Z3005,(R (R (R (R Z5264 u15 15) u56 56) u79 79) u120 120)⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z5694 u56 56) u120 120),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1374,Z6660,Z1374,Z1374⟩,⟨(R u109 Z2357 109),(R Z7823 u44 44),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3313⟩,⟨⟨Z455,Z6080,Z455,Z455⟩,⟨(R u29 Z1505 29),(R Z6974 u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2587 49),Z3656⟩,⟨⟨Z953,Z6286,Z953,Z953⟩,⟨(R u98 Z1847 98),(R (R Z7332 u28 28) u88 88),(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R Z2786 u120 120),(R (R Z5111 u56 56) u120 120)⟩,⟨⟨Z1128,(R Z6488 u88 88),Z1128,Z1128⟩,⟨(R u106 (R u98 Z2173 98) 106),Z7606,(R u106 (R u98 Z2173 98) 106),(R u106 (R u98 Z2173 98) 106)⟩,Z3044,Z5315⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5386 u56 56) u120 120),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1187,Z6570,Z1187,Z1187⟩,⟨Z2229,(R (R Z7666 u64 64) u88 88),Z2229,Z2229⟩,Z3092⟩,⟨⟨(R Z268 u8 8),Z5976,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1410,(R Z6708 u64 64),Z1410,Z1410⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3375⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z6138,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1566 29),Z7086,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R Z2649 u56 56),Z3795⟩,⟨⟨Z989,Z6390,Z989,Z989⟩,⟨(R u109 Z1906 109),(R Z7489 u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2928 113),(R (R Z5216 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z5458,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1254,(R Z6602 u44 44),Z1254,Z1254⟩,⟨(R u106 Z2280 106),(R (R Z7715 u28 28) u44 44),(R u106 Z2280 106),(R u106 Z2280 106)⟩,(R Z3182 u64 64)⟩,⟨⟨Z291,Z6012,Z291,Z291⟩,⟨(R u29 Z1468 29),(R Z6817 u64 64),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2508 113),Z3500⟩,⟨⟨(R Z692 u16 16),(R Z6186 u88 88),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u106 (R u98 Z1749 98) 106),(R Z7145 u44 44),(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,(R Z2679 u120 120),Z3875⟩,⟨⟨Z1024,Z6426,Z1024,Z1024⟩,⟨(R u98 Z1969 98),Z7531,(R u98 Z1969 98),(R u98 Z1969 98)⟩,Z2983,(R (R (R (R Z5243 u15 15) u56 56) u79 79) u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5547 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1344,(R Z6634 u44 44),Z1344,Z1344⟩,⟨(R u109 Z2323 109),(R Z7797 u44 44),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3263⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z6052,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1492 93),(R (R Z6868 u44 44) u64 64),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2553 113),Z3589⟩,⟨⟨Z921,(R Z6246 u88 88),Z921,Z921⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z7242 u28 28),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R Z2757 u56 56),(R (R Z5071 u15 15) u79 79)⟩,⟨⟨(R u93 Z1083 93),(R Z6464 u88 88),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z7556 u64 64),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z3018,(R (R (R (R Z5281 u15 15) u56 56) u79 79) u120 120)⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (R Z5749 u56 56) u120 120),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1388,(R Z6670 u64 64),Z1388,Z1388⟩,⟨(R u109 (R u106 Z2362 106) 109),Z7835,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3317⟩,⟨⟨Z465,Z6088,Z465,Z465⟩,⟨(R u29 Z1509 29),(R Z7002 u44 44),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2591 49),Z3716⟩,⟨⟨(R Z959 u17 17),Z6352,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1852,(R Z7345 u28 28),Z1852,Z1852⟩,(R u39 Z2804 39),Z5164⟩,⟨⟨(R Z1142 u88 88),(R Z6500 u28 28),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u106 Z2178 106),(R Z7614 u44 44),(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3049,(R (R Z5323 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5408 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1195 u88 88),Z6578,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2236,(R (R (R Z7672 u44 44) u64 64) u88 88),Z2236,Z2236⟩,Z3096⟩,⟨⟨(R u72 Z275 72),(R Z5984 u88 88),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1441,(R Z6724 u44 44),Z1441,Z1441⟩,(R u80 Z2468 80),Z3433⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z6148,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1583 93),Z7092,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R Z2653 u56 56),Z3813⟩,⟨⟨Z995,(R Z6398 u64 64),Z995,Z995⟩,⟨Z1940,Z7495,Z1940,Z1940⟩,Z2942,(R (R Z5221 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5472,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1287 93),Z6610,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2298 45),(R Z7721 u28 28),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3207⟩,⟨⟨(R u39 Z316 39),Z6020,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R u29 Z1473 29),(R (R Z6828 u64 64) u88 88),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3512⟩,⟨⟨(R u80 Z711 80),Z6202,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u106 (R u98 Z1755 98) 106),(R Z7153 u44 44),(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,(R u113 Z2708 113),Z3880⟩,⟨⟨Z1031,Z6434,Z1031,Z1031⟩,⟨(R u39 Z1987 39),Z7536,(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u106 Z2988 106),(R (R Z5248 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5575,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1351,(R Z6644 u44 44),Z1351,Z1351⟩,⟨(R u109 Z2328 109),(R Z7801 u44 44),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3296⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z6060 u28 28),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1496 93),(R Z6877 u64 64),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2557 113),Z3615⟩,⟨⟨Z927,Z6260,Z927,Z927⟩,⟨Z1824,(R (R Z7277 u44 44) u64 64),Z1824,Z1824⟩,Z2777,(R (R Z5084 u56 56) u120 120)⟩,⟨⟨Z1096,(R Z6472 u88 88),Z1096,Z1096⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z7571 u44 44) u88 88),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,Z3031,(R (R Z5301 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5859 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1394,Z6680,Z1394,Z1394⟩,⟨Z2382,Z7846,Z2382,Z2382⟩,Z3325⟩,⟨⟨(R u106 Z495 106),(R Z6098 u64 64),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1530 93),Z7011,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2605 113),Z3758⟩,⟨⟨Z968,Z6366,Z968,Z968⟩,⟨(R u98 Z1856 98),(R Z7363 u44 44),(R u98 Z1856 98),(R u98 Z1856 98)⟩,Z2828,(R (R Z5189 u56 56) u120 120)⟩,⟨⟨Z1146,(R (R Z6508 u28 28) u44 44),Z1146,Z1146⟩,⟨(R u106 Z2185 106),(R Z7629 u64 64),(R u106 Z2185 106),(R u106 Z2185 106)⟩,Z3054,(R (R Z5336 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5369 u56 56) u120 120),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1158,(R Z6518 u28 28),Z1158,Z1158⟩,⟨(R Z2214 u44 44),(R (R Z7653 u44 44) u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3085⟩,⟨⟨Z244,Z5956,Z244,Z244⟩,⟨Z1402,(R Z6688 u64 64),Z1402,Z1402⟩,(R u45 (R u39 Z2396 39) 45),Z3352⟩,⟨⟨(R Z506 u76 76),Z6116,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1535 93),(R Z7026 u64 64),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2616 113),Z3763⟩,⟨⟨Z979,(R Z6376 u44 44),Z979,Z979⟩,⟨Z1861,(R (R Z7382 u44 44) u64 64),Z1861,Z1861⟩,(R (R Z2837 u103 103) u120 120),(R (R Z5199 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5418,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1200,Z6588,Z1200,Z1200⟩,⟨Z2241,(R (R Z7705 u28 28) u44 44),Z2241,Z2241⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u72 Z284 72),Z5998,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1450,(R Z6794 u88 88),Z1450,Z1450⟩,(R u80 Z2480 80),Z3456⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z6158,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z7107 u28 28) u88 88),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,Z2669,Z3854⟩,⟨⟨Z1005,(R Z6408 u28 28),Z1005,Z1005⟩,⟨(R u98 Z1957 98),(R (R Z7505 u44 44) u88 88),(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R Z2970 u42 42),(R (R (R (R Z5231 u15 15) u56 56) u79 79) u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5503 u56 56) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1307,Z6620,Z1307,Z1307⟩,⟨(R u109 Z2316 109),(R Z7776 u44 44),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z6030,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1485 93),(R Z6855 u64 64),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2527 49),Z3547⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z6218,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u39 Z1782 39),(R Z7169 u64 64),(R u39 Z1782 39),(R u39 Z1782 39)⟩,Z2731,Z3886⟩,⟨⟨(R Z1040 u88 88),(R Z6446 u64 64),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u39 Z2031 39),Z7542,(R u39 Z2031 39),(R u39 Z2031 39)⟩,Z2994,(R (R Z5257 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u12 Z150 12),Z5592,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1358,Z6654,Z1358,Z1358⟩,⟨(R u45 Z2338 45),(R Z7818 u44 44),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3309⟩,⟨⟨(R u65 Z440 65),(R Z6074 u44 44),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1502 29),Z6951,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2578 49),Z3642⟩,⟨⟨(R Z934 u81 81),Z6276,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1844 u34 34) u44 44),Z7312,(R (R Z1844 u34 34) u44 44),(R (R Z1844 u34 34) u44 44)⟩,(R Z2783 u120 120),(R (R Z5098 u56 56) u120 120)⟩,⟨⟨Z1111,(R Z6482 u88 88),Z1111,Z1111⟩,⟨(R u106 Z2166 106),(R Z7598 u44 44),(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3041,(R (R (R (R Z5309 u15 15) u56 56) u79 79) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5381,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1170,(R Z6528 u28 28),Z1170,Z1170⟩,⟨Z2223,(R Z7661 u88 88),Z2223,Z2223⟩,Z3089⟩,⟨⟨Z264,Z5966,Z264,Z264⟩,⟨Z1407,Z6696,Z1407,Z1407⟩,(R (R Z2433 u79 79) u103 103),Z3366⟩,⟨⟨Z528,(R Z6128 u28 28),Z528,Z528⟩,⟨(R u29 Z1555 29),Z7082,(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2642,Z3773⟩,⟨⟨(R Z985 u81 81),Z6384,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z7394 u64 64),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u49 Z2895 49),(R (R Z5210 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5437,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1224 u8 8) u56 56),Z6596,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2273,(R (R Z7712 u28 28) u44 44),Z2273,Z2273⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u72 Z288 72),Z6006,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R Z1463 u76 76),(R Z6807 u28 28),(R Z1463 u76 76),(R Z1463 u76 76)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3491⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6178,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z7122 u28 28),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,(R Z2676 u120 120),Z3868⟩,⟨⟨Z1018,Z6420,Z1018,Z1018⟩,⟨Z1966,(R Z7514 u28 28),Z1966,Z1966⟩,(R u106 Z2978 106),(R (R Z5235 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5526,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1333 u28 28),(R Z6628 u64 64),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u109 Z2320 109),(R Z7786 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3259⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z6046,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1489 93),(R Z6863 u44 44),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2550 113),Z3572⟩,⟨⟨(R Z907 u17 17),Z6240,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1801,(R Z7239 u28 28),Z1801,Z1801⟩,Z2752,(R (R Z5060 u15 15) u79 79)⟩,⟨⟨(R u93 Z1076 93),(R Z6458 u88 88),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u72 Z2069 72),(R Z7547 u44 44),(R u72 Z2069 72),(R u72 Z2069 72)⟩,Z3006,(R (R Z5265 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z5703 u56 56) u120 120),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1377,Z6662,Z1377,Z1377⟩,⟨(R u109 Z2358 109),(R Z7825 u44 44),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3314 u120 120)⟩,⟨⟨Z459,Z6082,Z459,Z459⟩,⟨(R u29 Z1506 29),(R (R Z6975 u44 44) u88 88),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2588 49),Z3672⟩,⟨⟨Z954,(R Z6290 u64 64),Z954,Z954⟩,⟨(R u98 Z1848 98),(R Z7335 u88 88),(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z2787,Z5112⟩,⟨⟨Z1138,(R (R Z6490 u64 64) u88 88),Z1138,Z1138⟩,⟨(R u106 Z2175 106),Z7608,(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z3046,Z5317⟩⟩⟩,⟨⟨⟨⟨Z35,Z5389,Z35,Z35⟩,⟨Z1191,Z6572,Z1191,Z1191⟩,⟨Z2230,(R (R Z7667 u44 44) u88 88),Z2230,Z2230⟩,Z3093⟩,⟨⟨(R Z269 u8 8),Z5978,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1411,(R Z6712 u64 64),Z1411,Z1411⟩,(R (R Z2459 u16 16) u64 64),Z3382⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z6140,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1568 29),Z7087,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R Z2650 u56 56),Z3799⟩,⟨⟨Z990,Z6392,Z990,Z990⟩,⟨(R u109 Z1917 109),(R Z7490 u28 28),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u113 Z2933 113),(R (R (R (R Z5218 u15 15) u56 56) u79 79) u120 120)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z5460 u56 56) u120 120),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u29 Z1255 29),(R Z6604 u44 44),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 Z2282 106),(R (R Z7716 u28 28) u44 44),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3195⟩,⟨⟨Z293,Z6014,Z293,Z293⟩,⟨(R u29 Z1469 29),(R (R Z6818 u28 28) u88 88),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u113 Z2511 113),Z3501⟩,⟨⟨(R Z694 u16 16),(R Z6192 u28 28),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u98 Z1751 98),Z7148,(R u98 Z1751 98),(R u98 Z1751 98)⟩,(R Z2680 u120 120),Z3876⟩,⟨⟨Z1025,Z6428,Z1025,Z1025⟩,⟨Z1974,(R Z7532 u44 44),Z1974,Z1974⟩,(R u106 Z2984 106),(R (R Z5244 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5557,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1347,(R Z6636 u44 44),Z1347,Z1347⟩,⟨(R u109 Z2324 109),(R Z7798 u44 44),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3291⟩,⟨⟨(R u72 Z392 72),(R Z6054 u88 88),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u93 Z1493 93),(R Z6873 u64 64),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 (R u98 Z2554 98) 113),Z3594⟩,⟨⟨Z923,(R Z6248 u88 88),Z923,Z923⟩,⟨(R Z1815 u97 97),(R Z7264 u64 64),(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2768,(R (R Z5072 u15 15) u79 79)⟩,⟨⟨(R u93 Z1088 93),(R (R Z6466 u44 44) u88 88),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2083,Z7559,Z2083,Z2083⟩,Z3026,(R (R Z5283 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z5785 u56 56) u120 120),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1389,(R Z6672 u64 64),Z1389,Z1389⟩,⟨(R u109 Z2363 109),(R Z7836 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3318⟩,⟨⟨(R u12 Z471 12),Z6090,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1510 29),Z7004,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2602 113),Z3722⟩,⟨⟨(R Z960 u17 17),(R Z6354 u88 88),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1853,(R (R Z7346 u28 28) u44 44),Z1853,Z1853⟩,(R u39 Z2806 39),(R (R Z5179 u56 56) u120 120)⟩,⟨⟨(R Z1143 u88 88),(R Z6502 u28 28),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u106 (R u98 Z2179 98) 106),(R (R Z7617 u44 44) u64 64),(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,Z3050,Z5324⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5412 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1196 u88 88),Z6580,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2237,(R (R Z7677 u64 64) u88 88),Z2237,Z2237⟩,Z3097⟩,⟨⟨(R u72 Z276 72),(R Z5986 u28 28),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1443,(R Z6741 u44 44),Z1443,Z1443⟩,(R u80 Z2470 80),Z3434⟩,⟨⟨(R Z564 u79 79),Z6150,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1590 93),Z7093,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R Z2654 u56 56),Z3825⟩,⟨⟨Z996,(R Z6400 u64 64),Z996,Z996⟩,⟨(R Z1945 u34 34),(R Z7500 u64 64),(R Z1945 u34 34),(R Z1945 u34 34)⟩,Z2946,(R (R Z5222 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5477 u56 56) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1292 93),Z6612,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2312 45),(R Z7725 u28 28),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3208⟩,⟨⟨(R u39 Z319 39),Z6022,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨(R u29 Z1475 29),(R Z6831 u28 28),(R u29 Z1475 29),(R u29 Z1475 29)⟩,Z2522,Z3536⟩,⟨⟨Z722,Z6210,Z722,Z722⟩,⟨(R u106 (R u98 Z1756 98) 106),(R Z7154 u44 44),(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,(R u113 Z2713 113),Z3881⟩,⟨⟨Z1035,Z6436,Z1035,Z1035⟩,⟨(R u39 Z1995 39),(R Z7538 u64 64),(R u39 Z1995 39),(R u39 Z1995 39)⟩,(R u106 Z2989 106),(R (R Z5249 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5581 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1354,(R Z6646 u44 44),Z1354,Z1354⟩,⟨(R u45 Z2331 45),(R (R Z7802 u44 44) u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3297⟩,⟨⟨(R u1 Z408 1),Z6066,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1497 93),(R Z6880 u64 64),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 (R u98 Z2558 98) 113),Z3617⟩,⟨⟨Z928,Z6262,Z928,Z928⟩,⟨Z1825,Z7278,Z1825,Z1825⟩,Z2778,Z5085⟩,⟨⟨Z1105,(R Z6474 u88 88),Z1105,Z1105⟩,⟨(R u109 Z2121 109),(R Z7572 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3032,(R (R (R (R Z5303 u15 15) u56 56) u79 79) u120 120)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5865 u56 56) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1395,Z6681,Z1395,Z1395⟩,⟨(R u45 Z2383 45),(R Z7848 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3333⟩,⟨⟨Z502,(R Z6100 u64 64),Z502,Z502⟩,⟨(R u93 Z1531 93),(R Z7015 u64 64),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2612 113),Z3759⟩,⟨⟨Z969,Z6368,Z969,Z969⟩,⟨(R u98 Z1857 98),(R Z7369 u64 64),(R u98 Z1857 98),(R u98 Z1857 98)⟩,Z2831,(R (R Z5193 u15 15) u79 79)⟩,⟨⟨(R Z1147 u88 88),(R Z6510 u28 28),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2189,(R (R Z7635 u28 28) u88 88),Z2189,Z2189⟩,(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R Z5348 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5376,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1165,(R Z6520 u28 28),Z1165,Z1165⟩,⟨Z2218,(R Z7655 u88 88),Z2218,Z2218⟩,Z3086⟩,⟨⟨Z247,Z5958,Z247,Z247⟩,⟨Z1403,Z6690,Z1403,Z1403⟩,(R u109 Z2409 109),Z3353⟩,⟨⟨Z512,Z6118,Z512,Z512⟩,⟨(R u93 Z1536 93),Z7029,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2617 113),Z3764⟩,⟨⟨Z981,Z6378,Z981,Z981⟩,⟨Z1864,Z7383,Z1864,Z1864⟩,(R (R Z2838 u103 103) u120 120),(R (R Z5202 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5421,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1203,Z6590,Z1203,Z1203⟩,⟨(R u106 Z2269 106),(R Z7706 u28 28),(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u72 Z285 72),Z6000,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1452,Z6798,Z1452,Z1452⟩,(R u80 Z2481 80),Z3458⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z6162,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z7111 u44 44) u88 88),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,Z2670,Z3860⟩,⟨⟨Z1008,Z6414,Z1008,Z1008⟩,⟨Z1960,(R Z7506 u88 88),Z1960,Z1960⟩,Z2973,(R (R Z5232 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5505 u56 56) u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1327,Z6622,Z1327,Z1327⟩,⟨(R u109 Z2317 109),(R Z7777 u44 44),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3242⟩,⟨⟨(R u72 Z380 72),Z6034,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1486 93),(R Z6856 u44 44),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2529 49),Z3550⟩,⟨⟨Z883,Z6220,Z883,Z883⟩,⟨(R u39 Z1783 39),Z7207,(R u39 Z1783 39),(R u39 Z1783 39)⟩,Z2734,(R (R Z5057 u15 15) u79 79)⟩,⟨⟨(R Z1041 u88 88),(R Z6448 u64 64),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u39 Z2032 39),Z7543,(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z2999,(R (R Z5259 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z5624,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1359,Z6656,Z1359,Z1359⟩,⟨(R u45 Z2339 45),(R Z7819 u44 44),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R Z3311 u120 120)⟩,⟨⟨(R u65 Z446 65),(R Z6076 u44 44),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1503 29),(R Z6952 u44 44),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2579 49),Z3649⟩,⟨⟨Z936,Z6278,Z936,Z936⟩,⟨(R u98 Z1845 98),Z7314,(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R Z2784 u120 120),Z5102⟩,⟨⟨Z1114,(R Z6484 u88 88),Z1114,Z1114⟩,⟨(R u106 (R u98 Z2170 98) 106),(R Z7604 u64 64),(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,Z3042,Z5313⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5384,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1172,(R (R Z6530 u28 28) u64 64),Z1172,Z1172⟩,⟨Z2224,(R Z7662 u88 88),Z2224,Z2224⟩,Z3090⟩,⟨⟨Z265,Z5968,Z265,Z265⟩,⟨Z1408,(R Z6700 u64 64),Z1408,Z1408⟩,Z2435,Z3372⟩,⟨⟨Z554,Z6134,Z554,Z554⟩,⟨(R u29 Z1557 29),(R Z7083 u88 88),(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2644,Z3793⟩,⟨⟨(R Z986 u81 81),Z6386,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z7396 u64 64),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,(R u49 Z2902 49),(R (R Z5212 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z5439 u56 56) u120 120),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z6598 u64 64),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2274,(R (R Z7713 u28 28) u44 44),Z2274,Z2274⟩,Z3158⟩,⟨⟨(R u72 Z289 72),Z6008,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R Z1464 u76 76),(R Z6811 u44 44),(R Z1464 u76 76),(R Z1464 u76 76)⟩,(R u113 Z2506 113),Z3495⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6180,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u80 Z1651 80),(R Z7138 u44 44),(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R Z2677 u120 120),Z3873⟩,⟨⟨Z1019,(R Z6422 u44 44),Z1019,Z1019⟩,⟨(R u98 Z1967 98),(R Z7516 u28 28),(R u98 Z1967 98),(R u98 Z1967 98)⟩,Z2979,(R (R Z5238 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5528 u56 56) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1335,(R Z6630 u44 44),Z1335,Z1335⟩,⟨(R u109 Z2321 109),Z7789,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3260⟩,⟨⟨(R u72 Z386 72),Z6048,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u93 Z1490 93),(R Z6864 u44 44),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 (R u98 Z2551 98) 113),Z3575⟩,⟨⟨(R Z908 u17 17),Z6242,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z7240 u28 28),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,Z2754,(R (R Z5064 u15 15) u79 79)⟩,⟨⟨(R u93 Z1077 93),(R Z6460 u88 88),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u72 Z2071 72),(R (R Z7551 u44 44) u64 64),(R u72 Z2071 72),(R u72 Z2071 72)⟩,Z3009,(R (R Z5267 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R Z5747 u56 56) u120 120),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1380,Z6666,Z1380,Z1380⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R Z7826 u44 44) u64 64),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,(R Z3315 u120 120)⟩,⟨⟨(R u12 Z460 12),Z6084,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u29 Z1507 29),(R (R Z6985 u28 28) u44 44),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2589 49),Z3680⟩,⟨⟨(R Z957 u17 17),(R Z6292 u64 64),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1849,(R (R Z7336 u44 44) u88 88),Z1849,Z1849⟩,(R u39 Z2801 39),Z5113⟩,⟨⟨Z1139,(R (R Z6492 u64 64) u88 88),Z1139,Z1139⟩,⟨(R u106 (R u98 Z2176 98) 106),(R Z7611 u64 64),(R u106 (R u98 Z2176 98) 106),(R u106 (R u98 Z2176 98) 106)⟩,Z3047,Z5318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5403,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1192,(R Z6574 u44 44),Z1192,Z1192⟩,⟨Z2232,(R (R Z7668 u44 44) u88 88),Z2232,Z2232⟩,Z3094⟩,⟨⟨(R Z270 u8 8),Z5980,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1412,Z6717,Z1412,Z1412⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3384⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z6142 u44 44),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 Z1580 93),(R Z7088 u44 44),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R Z2651 u56 56),Z3800⟩,⟨⟨Z992,Z6394,Z992,Z992⟩,⟨(R (R Z1920 u97 97) u103 103),Z7492,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R u113 Z2934 113),(R (R Z5219 u15 15) u79 79)⟩⟩,⟨⟨⟨Z88,Z5464,Z88,Z88⟩,⟨(R u93 Z1281 93),Z6606,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2293 u76 76),(R Z7718 u28 28),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3198⟩,⟨⟨Z298,Z6016,Z298,Z298⟩,⟨(R u29 Z1471 29),(R (R Z6822 u44 44) u88 88),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u113 Z2512 113),Z3505⟩,⟨⟨(R Z695 u16 16),Z6198,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u106 (R u98 Z1752 98) 106),(R Z7151 u64 64),(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,Z2681,Z3878⟩,⟨⟨Z1029,Z6430,Z1029,Z1029⟩,⟨(R u39 Z1983 39),Z7533,(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z2985,(R (R Z5245 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5573 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1348,(R Z6638 u44 44),Z1348,Z1348⟩,⟨(R u109 Z2325 109),(R Z7799 u44 44),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3293⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z6056 u88 88),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1494 93),Z6874,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2555 113),Z3613⟩,⟨⟨Z924,(R Z6252 u28 28),Z924,Z924⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z7265 u44 44),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z2769,Z5074⟩,⟨⟨(R Z1091 u81 81),(R (R Z6468 u44 44) u88 88),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z7567 u28 28) u88 88),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,Z3028,(R (R Z5298 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5816,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1391,Z6676,Z1391,Z1391⟩,⟨(R u109 Z2364 109),(R Z7839 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3319⟩,⟨⟨Z491,Z6092,Z491,Z491⟩,⟨(R u93 Z1527 93),(R Z7008 u64 64),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2603 113),Z3733⟩,⟨⟨(R Z962 u17 17),(R Z6358 u28 28),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1854,(R Z7347 u28 28),Z1854,Z1854⟩,(R u39 Z2807 39),(R (R Z5187 u56 56) u120 120)⟩,⟨⟨(R Z1144 u88 88),(R Z6504 u28 28),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u106 (R u98 Z2180 98) 106),(R Z7622 u64 64),(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,Z3051,Z5326⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5413 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1197 u88 88),Z6582,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2238,(R Z7680 u88 88),Z2238,Z2238⟩,Z3098⟩,⟨⟨(R u72 Z277 72),(R Z5988 u28 28),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1444,Z6743,Z1444,Z1444⟩,(R u80 Z2471 80),Z3451⟩,⟨⟨(R u12 Z567 12),Z6152,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1592 93),(R Z7094 u64 64),(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2662,Z3830⟩,⟨⟨Z999,(R Z6402 u88 88),Z999,Z999⟩,⟨(R Z1946 u34 34),(R (R Z7501 u28 28) u88 88),(R Z1946 u34 34),(R Z1946 u34 34)⟩,Z2947,(R (R Z5223 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5478,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1293 93),Z6614,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2313 109),(R Z7769 u44 44),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3209⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z6024,(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨(R u29 Z1476 29),(R (R Z6832 u28 28) u44 44),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u49 Z2523 49),Z3540⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z6212,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R (R Z7157 u44 44) u64 64),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,(R u113 Z2714 113),Z3882⟩,⟨⟨(R Z1036 u88 88),Z6440,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u39 Z1996 39),(R Z7539 u44 44),(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z2990,(R (R Z5253 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5582 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1355,(R Z6648 u44 44),Z1355,Z1355⟩,⟨(R u45 Z2332 45),(R Z7807 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3302⟩,⟨⟨(R u1 Z414 1),Z6068,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1498 93),(R Z6882 u64 64),(R u93 Z1498 93),(R u93 Z1498 93)⟩,Z2575,Z3618⟩,⟨⟨Z929,Z6270,Z929,Z929⟩,⟨Z1828,(R Z7282 u64 64),Z1828,Z1828⟩,Z2780,Z5086⟩,⟨⟨Z1106,(R Z6476 u88 88),Z1106,Z1106⟩,⟨(R u109 Z2122 109),(R (R Z7577 u64 64) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3035,(R (R Z5304 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5870 u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1396,Z6682,Z1396,Z1396⟩,(R u45 (R u39 Z2384 39) 45),Z3337⟩,⟨⟨(R u106 Z503 106),Z6102,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u93 Z1532 93),(R Z7016 u44 44),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2613 113),Z3760⟩,⟨⟨Z970,Z6370,Z970,Z970⟩,⟨(R u98 Z1858 98),(R Z7370 u44 44),(R u98 Z1858 98),(R u98 Z1858 98)⟩,(R (R Z2834 u103 103) u120 120),(R (R Z5194 u15 15) u79 79)⟩,⟨⟨Z1148,(R Z6512 u28 28),Z1148,Z1148⟩,⟨Z2204,(R (R (R Z7636 u28 28) u44 44) u88 88),Z2204,Z2204⟩,(R (R (R Z3077 u28 28) u44 44) u64 64),Z5349⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5378 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1167,(R Z6524 u28 28),Z1167,Z1167⟩,⟨Z2219,(R (R Z7659 u64 64) u88 88),Z2219,Z2219⟩,Z3087⟩,⟨⟨Z255,Z5960,Z255,Z255⟩,⟨Z1404,Z6692,Z1404,Z1404⟩,(R u109 Z2411 109),Z3357⟩,⟨⟨(R u12 Z515 12),(R Z6122 u88 88),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1553,(R Z7042 u28 28),Z1553,Z1553⟩,Z2626,Z3765⟩,⟨⟨(R Z983 u81 81),Z6380,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1869,(R Z7387 u64 64),Z1869,Z1869⟩,(R Z2839 u103 103),(R (R (R (R Z5204 u15 15) u56 56) u79 79) u120 120)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z5427 u56 56) u120 120),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1206,Z6592,Z1206,Z1206⟩,⟨(R u106 Z2270 106),(R Z7708 u28 28),(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u72 Z286 72),(R Z6002 u44 44),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1454,(R Z6805 u64 64),Z1454,Z1454⟩,Z2482,Z3488⟩,⟨⟨Z618,(R Z6166 u64 64),Z618,Z618⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z7117 u64 64) u88 88),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,Z2674,Z3861⟩,⟨⟨(R Z1013 u28 28),Z6416,(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R u98 Z1962 98),(R (R Z7511 u64 64) u88 88),(R u98 Z1962 98),(R u98 Z1962 98)⟩,(R u106 Z2975 106),(R (R Z5233 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5512,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1328 u28 28),Z6624,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 Z2318 109),(R Z7778 u44 44),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3246⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z6036,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1487 93),Z6858,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2531 49),Z3564⟩,⟨⟨(R Z904 u17 17),(R Z6232 u64 64),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R Z1789 u33 33),(R (R Z7231 u44 44) u88 88),(R Z1789 u33 33),(R Z1789 u33 33)⟩,Z2742,(R (R Z5058 u15 15) u79 79)⟩,⟨⟨(R u29 Z1044 29),(R (R Z6450 u28 28) u88 88),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z2035 39),Z7544,(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z3004,(R (R Z5262 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z5639 u56 56) u120 120),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1360,Z6658,Z1360,Z1360⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R Z7822 u44 44) u64 64),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,(R Z3312 u120 120)⟩,⟨⟨(R u65 Z447 65),Z6078,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1504 29),(R Z6973 u88 88),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2586 49),Z3651⟩,⟨⟨Z941,Z6280,Z941,Z941⟩,⟨(R u98 Z1846 98),(R Z7331 u64 64),(R u98 Z1846 98),(R u98 Z1846 98)⟩,Z2785,Z5105⟩,⟨⟨Z1127,(R Z6486 u88 88),Z1127,Z1127⟩,⟨(R u106 (R u98 Z2171 98) 106),(R Z7605 u44 44),(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,Z3043,Z5314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5385,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1186,(R (R Z6532 u28 28) u64 64),Z1186,Z1186⟩,⟨Z2225,(R Z7663 u88 88),Z2225,Z2225⟩,Z3091⟩,⟨⟨Z267,Z5974,Z267,Z267⟩,⟨Z1409,Z6702,Z1409,Z1409⟩,(R (R Z2456 u44 44) u64 64),Z3373⟩,⟨⟨Z558,Z6136,Z558,Z558⟩,⟨(R u29 Z1564 29),(R Z7084 u28 28),(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2648,Z3794⟩,⟨⟨(R Z988 u81 81),Z6388,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u109 Z1905 109),(R Z7397 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2921 113),(R (R Z5213 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5448,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z6600 u64 64),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u106 Z2279 106),(R (R Z7714 u28 28) u44 44),(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R Z3181 u64 64)⟩,⟨⟨Z290,Z6010,Z290,Z290⟩,⟨(R Z1465 u76 76),Z6814,(R Z1465 u76 76),(R Z1465 u76 76)⟩,(R u113 Z2507 113),Z3498⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6184,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1654 u88 88),(R Z7144 u64 64),(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2678,Z3874⟩,⟨⟨Z1023,(R Z6424 u44 44),Z1023,Z1023⟩,⟨(R u98 Z1968 98),(R (R Z7521 u28 28) u64 64),(R u98 Z1968 98),(R u98 Z1968 98)⟩,(R u106 Z2982 106),(R (R Z5241 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5538 u56 56) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1341,(R Z6632 u44 44),Z1341,Z1341⟩,⟨(R u109 Z2322 109),(R Z7790 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3261⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z6050,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u93 Z1491 93),(R Z6865 u44 44),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2552 113),Z3578⟩,⟨⟨Z920,Z6244,Z920,Z920⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z7241 u28 28) u44 44),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R Z2756 u56 56),(R (R (R (R Z5069 u15 15) u56 56) u79 79) u120 120)⟩,⟨⟨(R u93 Z1082 93),(R Z6462 u88 88),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u72 Z2074 72),Z7554,(R u72 Z2074 72),(R u72 Z2074 72)⟩,Z3015,(R (R (R (R Z5273 u15 15) u56 56) u79 79) u120 120)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R Z5748 u56 56) u120 120),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1383 u28 28),Z6668,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R Z7829 u44 44) u64 64),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,(R Z3316 u120 120)⟩,⟨⟨(R u12 Z462 12),Z6086,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u29 Z1508 29),(R Z6986 u28 28),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2590 49),Z3691⟩,⟨⟨(R Z958 u17 17),Z6350,(R Z958 u17 17),(R Z958 u17 17)⟩,⟨Z1850,(R (R Z7342 u64 64) u88 88),Z1850,Z1850⟩,(R u39 Z2803 39),Z5132⟩,⟨⟨Z1140,(R Z6498 u28 28),Z1140,Z1140⟩,⟨(R u106 (R u98 Z2177 98) 106),(R Z7612 u44 44),(R u106 (R u98 Z2177 98) 106),(R u106 (R u98 Z2177 98) 106)⟩,Z3048,Z5321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5407,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1193,(R Z6576 u44 44),Z1193,Z1193⟩,⟨Z2233,(R (R Z7669 u44 44) u88 88),Z2233,Z2233⟩,Z3095⟩,⟨⟨(R Z273 u8 8),(R Z5982 u88 88),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1440,(R Z6719 u88 88),Z1440,Z1440⟩,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3385⟩,⟨⟨(R Z562 u76 76),Z6146,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1581 93),Z7089,(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2652,Z3811⟩,⟨⟨Z993,Z6396,Z993,Z993⟩,⟨Z1924,Z7493,Z1924,Z1924⟩,(R u113 Z2939 113),(R (R Z5220 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5469 u56 56) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1286 93),Z6608,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2297 45),(R Z7720 u28 28),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3205⟩,⟨⟨Z300,Z6018,Z300,Z300⟩,⟨(R u29 Z1472 29),(R Z6823 u88 88),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u113 Z2515 113),Z3506⟩,⟨⟨(R u80 Z708 80),Z6200,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u106 (R u98 Z1753 98) 106),(R Z7152 u44 44),(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,(R u49 Z2682 49),Z3879⟩,⟨⟨Z1030,Z6432,Z1030,Z1030⟩,⟨(R u39 Z1984 39),Z7534,(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u106 Z2986 106),(R (R Z5246 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5574,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1350,(R Z6640 u44 44),Z1350,Z1350⟩,⟨(R u109 Z2326 109),(R Z7800 u44 44),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3294⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z6058 u28 28),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1495 93),Z6876,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 (R u98 Z2556 98) 113),Z3614⟩,⟨⟨Z926,Z6258,Z926,Z926⟩,⟨Z1818,(R Z7271 u64 64),Z1818,Z1818⟩,Z2770,Z5076⟩,⟨⟨Z1095,(R Z6470 u88 88),Z1095,Z1095⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z7570 u88 88),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,Z3030,(R (R (R (R Z5299 u15 15) u56 56) u79 79) u120 120)⟩⟩,⟨⟨⟨Z218,(R (R Z5858 u56 56) u120 120),Z218,Z218⟩,⟨Z1392,Z6678,Z1392,Z1392⟩,⟨(R u109 Z2365 109),Z7844,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3320⟩,⟨⟨(R u106 Z492 106),Z6094,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u93 Z1528 93),(R Z7009 u44 44),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2604 113),Z3756⟩,⟨⟨Z967,(R Z6360 u28 28),Z967,Z967⟩,⟨(R u98 Z1855 98),(R (R Z7352 u28 28) u64 64),(R u98 Z1855 98),(R u98 Z1855 98)⟩,(R Z2809 u56 56),(R (R Z5188 u56 56) u120 120)⟩,⟨⟨(R Z1145 u88 88),(R (R Z6506 u28 28) u44 44),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u106 (R u98 Z2182 98) 106),Z7625,(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,Z3052,Z5330⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z5414 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1198 u88 88),Z6584,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2239,(R (R Z7684 u64 64) u88 88),Z2239,Z2239⟩,Z3102⟩,⟨⟨Z281,Z5994,Z281,Z281⟩,⟨Z1446,(R Z6772 u44 44),Z1446,Z1446⟩,Z2478,Z3452⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z6154,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1594 93),(R Z7100 u44 44),(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2663,Z3842⟩,⟨⟨Z1001,(R Z6404 u88 88),Z1001,Z1001⟩,⟨(R u98 Z1951 98),(R Z7503 u88 88),(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z2957,(R (R Z5226 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5495 u56 56) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1299 93),Z6616,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2314 109),Z7771,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3211⟩,⟨⟨(R u72 Z329 72),(R Z6026 u64 64),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1483 29),(R Z6833 u28 28),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u49 Z2524 49),Z3545⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z6214,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1765,(R Z7162 u64 64),Z1765,Z1765⟩,(R u113 Z2719 113),Z3883⟩,⟨⟨(R Z1037 u88 88),Z6442,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u39 Z1998 39),Z7540,(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R u106 Z2991 106),(R (R (R (R Z5254 u15 15) u56 56) u79 79) u120 120)⟩⟩,⟨⟨⟨Z139,(R (R Z5583 u56 56) u120 120),Z139,Z139⟩,⟨Z1356,(R (R Z6650 u44 44) u64 64),Z1356,Z1356⟩,⟨(R u45 Z2333 45),Z7810,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3303⟩,⟨⟨(R u1 Z415 1),Z6070,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1499 93),(R Z6883 u64 64),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2576 49),Z3619⟩,⟨⟨(R Z932 u81 81),Z6272,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1837,Z7285,Z1837,Z1837⟩,(R Z2781 u120 120),Z5087⟩,⟨⟨Z1107,(R Z6478 u88 88),Z1107,Z1107⟩,⟨(R u109 Z2128 109),(R Z7580 u28 28),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3037,(R (R (R (R Z5307 u15 15) u56 56) u79 79) u120 120)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5935,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1400,Z6683,Z1400,Z1400⟩,(R u45 Z2385 45),Z3339⟩,⟨⟨(R u106 Z504 106),Z6106,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u93 Z1533 93),(R Z7017 u44 44),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2614 113),Z3761⟩,⟨⟨Z971,Z6372,Z971,Z971⟩,⟨(R u98 Z1859 98),(R Z7376 u64 64),(R u98 Z1859 98),(R u98 Z1859 98)⟩,(R Z2835 u120 120),(R (R Z5195 u15 15) u79 79)⟩,⟨⟨Z1154,(R Z6514 u28 28),Z1154,Z1154⟩,⟨Z2209,(R (R Z7637 u28 28) u88 88),Z2209,Z2209⟩,Z3079,Z5358⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25327 ok25327)
