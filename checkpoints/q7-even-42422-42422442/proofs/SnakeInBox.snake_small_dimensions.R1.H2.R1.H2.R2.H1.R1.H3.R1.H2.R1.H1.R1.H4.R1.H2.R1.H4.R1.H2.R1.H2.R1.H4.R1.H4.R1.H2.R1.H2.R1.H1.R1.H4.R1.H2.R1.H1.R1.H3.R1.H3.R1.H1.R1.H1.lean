import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s38069 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162371) (lf 8781478931584518651940) (lf 57349)) (node (lf 127005875364007) (lf 109964249595944) (lf 127005875364007) (lf 127005875364007)) (node (lf 16980091061) (lf 1008901980485435432) (lf 16980091061) (lf 16980091061)) (node (lf 16980353181) (lf 891820488761327684) (lf 16980353181) (lf 16980353181))) (node (node (lf 40133852209159) (lf 3473717) (lf 1153030368069730352) (lf 40133852209159)) (node (lf 6936768500368374268044) (lf 1008923977362178134) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 117111747289221) (lf 8265060184905422045248) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986798631) (lf 8707493781512778776584) (lf 7986798631) (lf 7986798631))) (node (node (lf 15944596496403) (lf 3342691) (lf 8781695123058330501190) (lf 15944596496403)) (node (lf 8929043885775664726162) (lf 109962840309806) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100344827885064449117683724) (lf 698140415144149006) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449976913) (lf 6493920523659648335884) (lf 7449976913) (lf 7449976913))) (node (node (lf 101715094462601) (lf 14228414548) (lf 101715094462601) (lf 101715094462601)) (node (lf 1515577) (lf 954846689523728408) (lf 1515577) (lf 1515577)) (node (lf 134704470204565) (lf 891802896575283236) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204310192311) (lf 107762072190996) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1335435) (lf 3260681) (lf 9003074047650059616292) (lf 1335435)) (node (lf 57727112241161) (lf 1135001675037114412) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953575607) (lf 1135012667535654952) (lf 12953575607) (lf 12953575607)) (node (lf 827427) (lf 13288824902) (lf 827427) (lf 827427))) (node (node (lf 109961364447364) (lf 3350935) (lf 7305793459875714990136) (lf 109961364447364)) (node (lf 91276186993368266130636814) (lf 100065759117336) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 963880284776317062) (lf 738675560167014408) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257865) (lf 6493992579054663139336) (lf 15638257865) (lf 15638257865))) (node (node (lf 117110136283283) (lf 3187075) (lf 17181769832) (lf 117110136283283)) (node (lf 99517816152213) (lf 105565330604086) (lf 99517816152213) (lf 99517816152213)) (node (lf 8117504253868195217548) (lf 16845488142) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7852679251) (lf 1153051256375050252) (lf 7852679251) (lf 7852679251))) (node (node (lf 990878240020267148) (lf 17047249022) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12416639157) (lf 9371756720948718764056) (lf 12416639157) (lf 12416639157)) (node (lf 135804116164759) (lf 1130504672680280102) (lf 135804116164759) (lf 135804116164759)) (node (lf 140753999036600) (lf 91269531746326) (lf 140753999036600) (lf 140753999036600)))) (node (node (node (lf 10000343173) (lf 3359007) (lf 8707691956389057855526) (lf 10000343173)) (node (lf 11745468587) (lf 864791194952532022) (lf 11745468587) (lf 11745468587)) (node (lf 141300197728433) (lf 8265006130714777223212) (lf 141300197728433) (lf 141300197728433)) (node (lf 1990819) (lf 1044949473161969744) (lf 1990819) (lf 1990819))) (node (node (lf 95118293049483) (lf 3391821) (lf 1153049060304551992) (lf 95118293049483)) (node (lf 131404458746023) (lf 112160655638556) (lf 131404458746023) (lf 131404458746023)) (node (lf 128106595147973) (lf 1044920334828765192) (lf 128106595147973) (lf 128106595147973)) (node (lf 8389501005) (lf 6789194527430081380360) (lf 8389501005) (lf 8389501005))) (node (node (lf 1237015) (lf 117660831105059) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 116561655005256) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510223437) (lf 1130504671472320532) (lf 6510223437) (lf 6510223437)) (node (lf 16443662549) (lf 7305739393590442262542) (lf 16443662549) (lf 16443662549))) (node (node (lf 1297089473536032792) (lf 1008895936929988632) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1548467) (lf 810733698323644444) (lf 1548467) (lf 1548467)) (node (lf 2056413) (lf 140748629696550) (lf 2056413) (lf 2056413)) (node (lf 114852565098911132447113276) (lf 7674737329858134196246) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4764852231) (lf 3309863) (lf 1153051258119880742) (lf 4764852231)) (node (lf 90673421238059478307651596) (lf 918844288233209928) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1728707) (lf 7527136372163099492404) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 16846340214) (lf 16443613413) (lf 16443613413))) (node (node (lf 9597698182) (lf 3490135) (lf 134153572876356) (lf 9597698182)) (node (lf 35737416605737) (lf 16912449576) (lf 35737416605737) (lf 35737416605737)) (node (lf 630859) (lf 828747552983023628) (lf 630859) (lf 630859)) (node (lf 1135037413527748780) (lf 8781532959386884407304) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 963870386017198226) (lf 12080930868) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 105015777091751) (lf 139652339056726) (lf 105015777091751) (lf 105015777091751)) (node (lf 16309199059) (lf 1130512368188047382) (lf 16309199059) (lf 16309199059)) (node (lf 69826975031351) (lf 8707538824106122330132) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 99517413499013) (lf 918841536836894748) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362575925) (lf 8265006121918684200988) (lf 4362575925) (lf 4362575925)) (node (lf 6510321693) (lf 1071953478740197424) (lf 6510321693) (lf 6510321693)) (node (lf 9445881521099734106334) (lf 7305658340891777351716) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 155659) (lf 3227907) (lf 108862657576996) (lf 155659)) (node (lf 1035923583015338118) (lf 139648916504616) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 9298023808193998979228) (lf 864790088797028392) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1843297) (lf 13154607172) (lf 1843297) (lf 1843297))) (node (node (lf 9740205143286557491204) (lf 3424567) (lf 129754184122416) (lf 9740205143286557491204)) (node (lf 8707709974640019669132) (lf 1144031966183538774) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8412670170696942895236) (lf 9371900858127027437632) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257863) (lf 78074452492296) (lf 15638257863) (lf 15638257863))) (node (node (lf 46731190542357) (lf 3309929) (lf 1153052359779008582) (lf 46731190542357)) (node (lf 64324987412517) (lf 123156980039726) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912724082829) (lf 1130494775464869902) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449747505) (lf 8707655913298387664908) (lf 7449747505) (lf 7449747505))) (node (node (lf 101165338640532) (lf 14362001475) (lf 101165338640532) (lf 101165338640532)) (node (lf 35737953558569) (lf 6641602569237720039448) (lf 35737953558569) (lf 35737953558569)) (node (lf 1098995421161226388) (lf 1044925283906158628) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577896633) (lf 129752305074196) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 7158066364012550996100) (lf 3195149) (lf 7231916401692590342182) (lf 7158066364012550996100)) (node (lf 31338833158153) (lf 819750800632234030) (lf 31338833158153) (lf 31338833158153)) (node (lf 17114325175) (lf 1135017065582231592) (lf 17114325175) (lf 17114325175)) (node (lf 1925349) (lf 1062958374113345606) (lf 1925349) (lf 1925349))) (node (node (lf 11476770955) (lf 3522881) (lf 8560181064089500958776) (lf 11476770955)) (node (lf 91277957943850287122137102) (lf 116558433779736) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1646665) (lf 792718755695558664) (lf 1646665) (lf 1646665)) (node (lf 7315742795) (lf 8560027915313891016712) (lf 7315742795) (lf 7315742795))) (node (node (lf 99516071190661) (lf 3416479) (lf 17181802604) (lf 99516071190661)) (node (lf 103916265447573) (lf 117659958689846) (lf 103916265447573) (lf 103916265447573)) (node (lf 8707854109071898083468) (lf 1130533258372415502) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577880275) (lf 7305649321597894688782) (lf 16577880275) (lf 16577880275))) (node (node (lf 188431) (lf 774708756306296856) (lf 188431) (lf 188431)) (node (lf 106115288703129) (lf 7527136356769936703512) (lf 106115288703129) (lf 106115288703129)) (node (lf 999917328870719638) (lf 936839992360697894) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1040507) (lf 6789194535126662774806) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11074117765) (lf 3522847) (lf 8707745999584586399782) (lf 11074117765)) (node (lf 15772016811) (lf 900825483422752832) (lf 15772016811) (lf 15772016811)) (node (lf 1153027620231151800) (lf 7822338316140471222316) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852597349) (lf 1130534362313244752) (lf 7852597349) (lf 7852597349))) (node (node (lf 112710479093893) (lf 3539277) (lf 1153052358839484472) (lf 112710479093893)) (node (lf 8781505959783715651750) (lf 138548935098396) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128106595147913) (lf 1130534357481406472) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127639757) (lf 8560081958509419560968) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 47832447000599) (lf 13087473688) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772698647) (lf 139651399532616) (lf 31339772698647) (lf 31339772698647)) (node (lf 5436448841) (lf 10403086356) (lf 5436448841) (lf 5436448841)) (node (lf 16980549845) (lf 114358739402766) (lf 16980549845) (lf 16980549845))) (node (node (lf 417827) (lf 1143997876692082712) (lf 417827) (lf 417827)) (node (lf 1564851) (lf 918820090991149084) (lf 1564851) (lf 1564851)) (node (lf 2056415) (lf 882802294390292528) (lf 2056415) (lf 2056415)) (node (lf 9445872513900345131196) (lf 8781587010278994346006) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 9597689991) (lf 3440941) (lf 7305739412282139934768) (lf 9597689991)) (node (lf 130304007577771) (lf 1008918477656555596) (lf 130304007577771) (lf 130304007577771)) (node (lf 55531042086981) (lf 7822338320538517733428) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443547813) (lf 1130533264412213352) (lf 16443547813) (lf 16443547813))) (node (node (lf 95667109314694) (lf 3473755) (lf 8781695121958818873412) (lf 95667109314694)) (node (lf 106114751783085) (lf 100067101294636) (lf 106114751783085) (lf 106114751783085)) (node (lf 15772262603) (lf 936833944040112140) (lf 15772262603) (lf 15772262603)) (node (lf 1040495) (lf 8560226073697495678984) (lf 1040495) (lf 1040495))) (node (node (lf 1253401) (lf 12215148598) (lf 1253401) (lf 1253401)) (node (lf 100617327796375) (lf 702645107438092312) (lf 100617327796375) (lf 100617327796375)) (node (lf 8929188018558074372242) (lf 1044920335768289302) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17114783987) (lf 90169885884436) (lf 17114783987) (lf 17114783987))) (node (node (lf 1026915284114751620) (lf 1134996726765027356) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4094074925) (lf 9298059818845317169180) (lf 4094074925) (lf 4094074925)) (node (lf 8389369933) (lf 882806692436803640) (lf 8389369933) (lf 8389369933)) (node (lf 9408965512754617893054) (lf 1153012775078117412) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 127554355527716) (lf 1204357)) (node (lf 31338833174565) (lf 819749701120606252) (lf 31338833174565) (lf 31338833174565)) (node (lf 532543) (lf 1135006070465789992) (lf 532543) (lf 532543)) (node (lf 1153045214564942032) (lf 1062957274601717828) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 9740205152083657170948) (lf 3211577) (lf 17181311024) (lf 9740205152083657170948)) (node (lf 61026184060971) (lf 1144052854756982908) (lf 61026184060971) (lf 61026184060971)) (node (lf 6912811079) (lf 9372081008709192351820) (lf 6912811079) (lf 6912811079)) (node (lf 16040911015) (lf 8707529810309797806088) (lf 16040911015) (lf 16040911015))) (node (node (lf 83417800140907063963435012) (lf 3457393) (lf 135253889826896) (lf 83417800140907063963435012)) (node (lf 64325255864341) (lf 105565196386356) (lf 64325255864341) (lf 64325255864341)) (node (lf 130306155323589) (lf 1130504671069667342) (lf 130306155323589) (lf 130306155323589)) (node (lf 7047094321) (lf 108861046964236) (lf 7047094321) (lf 7047094321))) (node (node (lf 1286299) (lf 15033172035) (lf 1286299) (lf 1286299)) (node (lf 35737953542169) (lf 9297933715856727310360) (lf 35737953542169) (lf 35737953542169)) (node (lf 65426781003847) (lf 1071946881670430756) (lf 65426781003847) (lf 65426781003847)) (node (lf 17248985321) (lf 9076843000750429503508) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 2483101701) (lf 3391763) (lf 8707655927592038826022) (lf 2483101701)) (node (lf 57728186064937) (lf 954870335063883822) (lf 57728186064937) (lf 57728186064937)) (node (lf 4362575929) (lf 7084360466799689891884) (lf 4362575929) (lf 4362575929)) (node (lf 1925351) (lf 1098987171132375110) (lf 1925351) (lf 1925351))) (node (node (lf 1155085) (lf 3227973) (lf 8781587028970692018232) (lf 1155085)) (node (lf 131403519221931) (lf 139648178307096) (lf 131403519221931) (lf 131403519221931)) (node (lf 57729796874311) (lf 882790748243132424) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943819) (lf 6494001586253917896712) (lf 16040943819) (lf 16040943819))) (node (node (lf 117110136348821) (lf 3539325) (lf 17181868148) (lf 117110136348821)) (node (lf 103915996881045) (lf 109964048269376) (lf 103915996881045) (lf 103915996881045)) (node (lf 7449698375) (lf 1130538755930636302) (lf 7449698375) (lf 7449698375)) (node (lf 2007157) (lf 6494001589552452780046) (lf 2007157) (lf 2007157))) (node (node (lf 794653) (lf 864780748853870616) (lf 794653) (lf 794653)) (node (lf 864792845495992472) (lf 9298023787849274884120) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 9076798001593970114710) (lf 1130531060959739942) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089211) (lf 7305739397988488773654) (lf 2089211) (lf 2089211)))) (node (node (node (lf 13221798021) (lf 3195173) (lf 127554489745446) (lf 13221798021)) (node (lf 24741897609229) (lf 963875879145463872) (lf 24741897609229) (lf 24741897609229)) (node (lf 1597507) (lf 9371765740242601426990) (lf 1597507) (lf 1597507)) (node (lf 7315693605) (lf 16846225512) (lf 7315693605) (lf 7315693605))) (node (node (lf 918820095354028164) (lf 3539279) (lf 9002902928456405270596) (lf 918820095354028164)) (node (lf 8781505959233624260750) (lf 12080021544) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128107132035209) (lf 698139315498287116) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104127590573) (lf 7674674271766769500168) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 84023517546404981246148614) (lf 13087506460) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424633159703) (lf 138552156323916) (lf 65424633159703) (lf 65424633159703)) (node (lf 123159329734856) (lf 1130537656821645332) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443416757) (lf 130851414065166) (lf 16443416757) (lf 16443416757))) (node (node (lf 1466531) (lf 878296495806578716) (lf 1466531) (lf 1466531)) (node (lf 1466539) (lf 7822194192156302082076) (lf 1466539) (lf 1466539)) (node (lf 1728667) (lf 936845489918836784) (lf 1728667) (lf 1728667)) (node (lf 2089087) (lf 130851950936086) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10134610055) (lf 3408175) (lf 8707691961886615994416) (lf 10134610055)) (node (lf 103915728511141) (lf 1144026463994478659) (lf 103915728511141) (lf 103915728511141)) (node (lf 97926681115941660810297348) (lf 9371900851529957670964) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 1130537662458789992) (lf 7449944167) (lf 7449944167))) (node (node (lf 10134659219) (lf 3375457) (lf 8707800060372300988486) (lf 10134659219)) (node (lf 12886352044) (lf 116559775957036) (lf 12886352044) (lf 12886352044)) (node (lf 1679437) (lf 1130531059214909452) (lf 1679437) (lf 1679437)) (node (lf 140203773485231) (lf 130851011411976) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3825410071) (lf 13087801408) (lf 3825410071) (lf 3825410071)) (node (lf 135802505322663) (lf 7895909108658213191704) (lf 135802505322663) (lf 135802505322663)) (node (lf 12544308438262509879364) (lf 140747891458070) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 17114783959) (lf 8560036929110215540756) (lf 17114783959) (lf 17114783959))) (node (node (lf 30239724216359) (lf 107213926793256) (lf 30239724216359) (lf 30239724216359)) (node (lf 8389107757) (lf 864785690750451752) (lf 8389107757) (lf 8389107757)) (node (lf 15101305037) (lf 12349300792) (lf 15101305037) (lf 15101305037)) (node (lf 17249067233) (lf 8560081973902582349860) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 17181212708) (lf 1204359)) (node (lf 26940786663433) (lf 918828892922937388) (lf 26940786663433) (lf 26940786663433)) (node (lf 8523341879) (lf 963870381587218472) (lf 8523341879) (lf 8523341879)) (node (lf 140752589668560) (lf 1130537660042870852) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 900803497552822404) (lf 3391803) (lf 9003074054247129382960) (lf 900803497552822404)) (node (lf 25841409253391) (lf 10200875032) (lf 25841409253391) (lf 25841409253391)) (node (lf 118210990497927) (lf 130852286586990) (lf 118210990497927) (lf 118210990497927)) (node (lf 9076870068535266164902) (lf 82472499068936) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 99516071190675) (lf 3211639) (lf 1153051260938453072) (lf 99516071190675)) (node (lf 93091568025198314593337364) (lf 117659824472116) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130306960629957) (lf 1130512367651176462) (lf 130306960629957) (lf 130306960629957)) (node (lf 1657385143260282928) (lf 129751768203276) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1946329101) (lf 16913031292) (lf 1946329101) (lf 1946329101)) (node (lf 11511056563710617518104) (lf 9297942723055982067736) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1540295949585891350) (lf 140754334023716) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 140753999134952) (lf 7305649325995941199894) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 2483200005) (lf 3391773) (lf 7305739406784581795878) (lf 2483200005)) (node (lf 3154485291) (lf 819754099167117364) (lf 3154485291) (lf 3154485291)) (node (lf 141300197744825) (lf 9371756731943835041836) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990891) (lf 140750777180230) (lf 1990891) (lf 1990891))) (node (node (lf 9887652997285959254020) (lf 3211591) (lf 135252279214136) (lf 9887652997285959254020)) (node (lf 105015240155279) (lf 98966515908636) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535120437257) (lf 1130517864806744072) (lf 44535120437257) (lf 44535120437257)) (node (lf 8389501035) (lf 91268592222216) (lf 8389501035) (lf 8389501035))) (node (node (lf 7822230220957885309074) (lf 3441023) (lf 1153052362329145452) (lf 7822230220957885309074)) (node (lf 6936804533563976614036) (lf 123158187999296) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1504262754050588686) (lf 1130493676355878932) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 13724936101522781667380) (lf 8560081961807954444302) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 4362313753) (lf 918841536568459288) (lf 4362313753) (lf 4362313753)) (node (lf 516139) (lf 9371846792941266337816) (lf 516139) (lf 516139)) (node (lf 1558312547454173258) (lf 1130534359494672422) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 14020088513050675347548) (lf 8781478923887937257494) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 2617319431) (lf 3326245) (lf 8707908129171172032550) (lf 2617319431)) (node (lf 59926403915789) (lf 1008913531800387648) (lf 59926403915789) (lf 59926403915789)) (node (lf 680003) (lf 9371954891426951331886) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 16846274670) (lf 15906709733) (lf 15906709733))) (node (node (lf 918828892453707908) (lf 3473749) (lf 1153035866970128452) (lf 918828892453707908)) (node (lf 3288719405) (lf 13690830888) (lf 3288719405) (lf 3288719405)) (node (lf 1044945627757707400) (lf 747682759690207244) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1135037413930598572) (lf 8781478916191355863048) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 118207768879239) (lf 11543273516) (lf 118207768879239) (lf 118207768879239)) (node (lf 93696104730988573316399126) (lf 138552693194836) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123159329734856) (lf 792718756635082774) (lf 123159329734856) (lf 123159329734856)) (node (lf 2023543) (lf 1153051256509267982) (lf 2023543) (lf 2023543))) (node (node (lf 55528894341157) (lf 864776894858919964) (lf 55528894341157) (lf 55528894341157)) (node (lf 2056363) (lf 7379562406379015110684) (lf 2056363) (lf 2056363)) (node (lf 1810525) (lf 1044931880975925296) (lf 1810525) (lf 1810525)) (node (lf 14093884496544902529086) (lf 1153052356557783062) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 13355901063) (lf 3522863) (lf 107763951239216) (lf 13355901063)) (node (lf 130304812916909) (lf 1008922875703066708) (lf 130304812916909) (lf 130304812916909)) (node (lf 112713432342661) (lf 9298023804341949300790) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986864231) (lf 1130537662727225452) (lf 7986864231) (lf 7986864231))) (node (node (lf 14161207443) (lf 3162467) (lf 130855172161606) (lf 14161207443)) (node (lf 12148170899) (lf 139649520484396) (lf 12148170899) (lf 12148170899)) (node (lf 59928820162573) (lf 1107970729880502284) (lf 59928820162573) (lf 59928820162573)) (node (lf 131407344877742) (lf 8707908112678497615880) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 31337759285257) (lf 13690830883) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653869361651925142) (lf 819738698689347608) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 117112149942421) (lf 1130500274499485732) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577650871) (lf 101165002326036) (lf 16577650871) (lf 16577650871))) (node (node (lf 88859811084653856798556166) (lf 98960543219752) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953559197) (lf 810743593928343592) (lf 12953559197) (lf 12953559197)) (node (lf 16980353237) (lf 1130533261190987832) (lf 16980353237) (lf 16980353237)) (node (lf 17249050817) (lf 1153018272636338212) (lf 17249050817) (lf 17249050817)))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 1153022670682914852) (lf 155653)) (node (lf 127005875298439) (lf 112163272884264) (lf 127005875298439) (lf 127005875298439)) (node (lf 12684992669) (lf 1135002771930857512) (lf 12684992669) (lf 12684992669)) (node (lf 15101321431) (lf 1130512371275055172) (lf 15101321431) (lf 15101321431))) (node (node (lf 40133852209157) (lf 3522869) (lf 114361021104176) (lf 40133852209157)) (node (lf 8707709976289488486564) (lf 1135024762163740739) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8412670172896167502018) (lf 9298077853035035983936) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6912794663) (lf 6051171642093026263048) (lf 6912794663) (lf 6912794663))) (node (node (lf 29139004465171) (lf 3178857) (lf 9003056051943247773766) (lf 29139004465171)) (node (lf 1482805) (lf 112161863598126) (lf 1482805) (lf 1482805)) (node (lf 100344827939109294114947084) (lf 1130485979371716622) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976881) (lf 90169349013516) (lf 7449976881) (lf 7449976881))) (node (node (lf 101715094446217) (lf 14227767363) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953558581) (lf 963853888912687128) (lf 35737953558581) (lf 35737953558581)) (node (lf 1098999269653364932) (lf 1130512369127571492) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9372058511608756486326) (lf 108861583835156) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1597579) (lf 3293449) (lf 1153051257985663012) (lf 1597579)) (node (lf 31339370061861) (lf 1135014320024813612) (lf 31339370061861) (lf 31339370061861)) (node (lf 12953575599) (lf 1144019866924613672) (lf 12953575599) (lf 12953575599)) (node (lf 843843) (lf 16845946950) (lf 843843) (lf 843843))) (node (node (lf 1006739467) (lf 3375425) (lf 107764488110136) (lf 1006739467)) (node (lf 91277957943850287122169894) (lf 105563317338136) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1035937878814244998) (lf 1130493675550572552) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638241481) (lf 6789140484234552836104) (lf 15638241481) (lf 15638241481))) (node (node (lf 86321931657349) (lf 3219847) (lf 130857722298476) (lf 86321931657349)) (node (lf 134702322573477) (lf 109963377180726) (lf 134702322573477) (lf 134702322573477)) (node (lf 8707800064226900869260) (lf 1044920335231418382) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577896691) (lf 6789077437138304417806) (lf 16577896691) (lf 16577896691))) (node (node (lf 990895282651873428) (lf 734172511369134104) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115288719513) (lf 7084369463003828371480) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804653068487) (lf 882796796832153638) (lf 135804653068487) (lf 135804653068487)) (node (lf 140753864818872) (lf 8560036930209727168534) (lf 140753864818872) (lf 140753864818872)))) (node (node (node (lf 11074084997) (lf 3408159) (lf 8781478932684030279718) (lf 11074084997)) (node (lf 11611234443) (lf 1008906383028650038) (lf 11611234443) (lf 11611234443)) (node (lf 141300197695665) (lf 9298023798844391161900) (lf 141300197695665) (lf 141300197695665)) (node (lf 8929278100447367282850) (lf 1130531063778312272) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112710479093899) (lf 3440973) (lf 8781713129760258621496) (lf 112710479093899)) (node (lf 131403384938639) (lf 116558702215196) (lf 131403384938639) (lf 131403384938639)) (node (lf 110514274869385) (lf 1130531058946473992) (lf 110514274869385) (lf 110514274869385)) (node (lf 8389500973) (lf 7231916385199915925512) (lf 8389500973) (lf 8389500973))) (node (node (lf 1677910035) (lf 139651063988259) (lf 1677910035) (lf 1677910035)) (node (lf 9002857885867424645268) (lf 117661166649416) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 663629) (lf 891797948303196180) (lf 663629) (lf 663629)) (node (lf 16443662517) (lf 107761669537806) (lf 16443662517) (lf 16443662517))) (node (node (lf 303139) (lf 1134996726496591896) (lf 303139) (lf 303139)) (node (lf 1548459) (lf 819740897712603164) (lf 1548459) (lf 1548459)) (node (lf 1810587) (lf 140754334040102) (lf 1810587) (lf 1810587)) (node (lf 141304224719085) (lf 108861718052886) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2617434119) (lf 3326247) (lf 1153052357631524902) (lf 2617434119)) (node (lf 90673421238059478307602444) (lf 1144024264971190339) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1613893) (lf 7822284277342989189172) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 2097307) (lf 15906676933) (lf 15906676933))) (node (node (lf 95667109314694) (lf 3359067) (lf 135253084520516) (lf 95667109314694)) (node (lf 3288703017) (lf 17046683688) (lf 3288703017) (lf 3288703017)) (node (lf 7181279307) (lf 882790748511567884) (lf 7181279307) (lf 7181279307)) (node (lf 1957999) (lf 108860778528776) (lf 1957999) (lf 1957999))) (node (node (lf 7896026202252887867526) (lf 12080144436) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802505339063) (lf 138553498501216) (lf 135802505339063) (lf 135802505339063)) (node (lf 14295916691) (lf 936833944711200790) (lf 14295916691) (lf 14295916691)) (node (lf 65427854778423) (lf 9002686729286012026900) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 125906229502117) (lf 954870333855924252) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362575917) (lf 9298023790048298139676) (lf 4362575917) (lf 4362575917)) (node (lf 6241820749) (lf 1130534360165761072) (lf 6241820749) (lf 6241820749)) (node (lf 9445881521099734106302) (lf 91270471270436) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293443) (lf 8560181053094384680996) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 783720904101576748) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1564735) (lf 900818886352863272) (lf 1564735) (lf 1564735)) (node (lf 193520556802128) (lf 16845930564) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 9740205152082650513412) (lf 3473719) (lf 130853695766576) (lf 9740205152082650513412)) (node (lf 8707709976289488437388) (lf 1135030262339436640) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8412670172895966150788) (lf 9298167925027583557696) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257831) (lf 8559928836122088685576) (lf 15638257831) (lf 15638257831))) (node (node (lf 46732801155093) (lf 3285391) (lf 127557308317776) (lf 46732801155093)) (node (lf 64324987412501) (lf 138550143057966) (lf 64324987412501) (lf 64324987412501)) (node (lf 130305886871749) (lf 792718756098211854) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315726417) (lf 101164465455116) (lf 7315726417) (lf 7315726417))) (node (node (lf 828746454143238280) (lf 14362894422) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35737953558553) (lf 7084324427007554584600) (lf 35737953558553) (lf 35737953558553)) (node (lf 9003002017000365523092) (lf 1130531060825522212) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249001705) (lf 130851816718356) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 1089541) (lf 3244301) (lf 7674638259462424887334) (lf 1089541)) (node (lf 57728185999397) (lf 900815593925050414) (lf 57728185999397) (lf 57728185999397)) (node (lf 17114325167) (lf 1144024264971190312) (lf 17114325167) (lf 17114325167)) (node (lf 1990885) (lf 1130533262130511942) (lf 1990885) (lf 1990885))) (node (node (lf 13624254603) (lf 3547567) (lf 8707755016679445807160) (lf 13624254603)) (node (lf 91277957943849737030778894) (lf 117657945423896) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535120453701) (lf 1130500272620437512) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040960235) (lf 8707601867903835865096) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108257235077) (lf 3441021) (lf 135255903092846) (lf 117108257235077)) (node (lf 101716973625493) (lf 123157516910646) (lf 101716973625493) (lf 101716973625493)) (node (lf 7449747527) (lf 1071941932995690510) (lf 7449747527) (lf 7449747527)) (node (lf 16577880243) (lf 90169483231246) (lf 16577880243) (lf 16577880243))) (node (node (lf 157234323701774) (lf 783715955561054232) (lf 157234323701774) (lf 157234323701774)) (node (lf 12953526453) (lf 7822284261949826400280) (lf 12953526453) (lf 12953526453)) (node (lf 1108007568553951382) (lf 11141341222) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1007731) (lf 96767089967126) (lf 1007731) (lf 1007731)))) (node (node (node (lf 13221601413) (lf 3211553) (lf 108862791794726) (lf 13221601413)) (node (lf 15771984011) (lf 918839882200670272) (lf 15771984011) (lf 15771984011)) (node (lf 1153027620231151792) (lf 8265096202707324796972) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047258181) (lf 1098992668690514000) (lf 7047258181) (lf 7047258181))) (node (node (lf 112711552835717) (lf 3359055) (lf 108864805060676) (lf 112711552835717)) (node (lf 8781442908838841073806) (lf 139648446742556) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128107132035269) (lf 140747891343368) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104127639725) (lf 8707655911099364409352) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3691175955) (lf 10469269532) (lf 3691175955) (lf 3691175955)) (node (lf 65424767508519) (lf 116561923440716) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510223437) (lf 16845537300) (lf 6510223437) (lf 6510223437)) (node (lf 16980549813) (lf 8781587005880947834894) (lf 16980549813) (lf 16980549813))) (node (node (lf 1351843) (lf 89620666974236) (lf 1351843) (lf 1351843)) (node (lf 1564843) (lf 954848888546983964) (lf 1564843) (lf 1564843)) (node (lf 1826971) (lf 1130511270421233712) (lf 1826971) (lf 1826971)) (node (lf 9445872513900345000124) (lf 9076734915458884042774) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 10134560903) (lf 3457325) (lf 7674674293757002055728) (lf 10134560903)) (node (lf 95119232770189) (lf 1008918473160097859) (lf 95119232770189) (lf 95119232770189)) (node (lf 46734412128261) (lf 8265060178308352278580) (lf 46734412128261) (lf 46734412128261)) (node (lf 15369543845) (lf 1071984265065775208) (lf 15369543845) (lf 15369543845))) (node (node (lf 1543675923) (lf 3490139) (lf 9003074065242245660740) (lf 1543675923)) (node (lf 11879694508) (lf 105564659515436) (lf 11879694508) (lf 11879694508)) (node (lf 13758980235) (lf 10403020812) (lf 13758980235) (lf 13758980235)) (node (lf 8523735087) (lf 8707800026287440527368) (lf 8523735087) (lf 8523735087))) (node (node (lf 1677910037) (lf 12214362166) (lf 1677910037) (lf 1677910037)) (node (lf 135801968418983) (lf 6346382606463792283672) (lf 135801968418983) (lf 135801968418983)) (node (lf 1744981) (lf 1130531059885998102) (lf 1744981) (lf 1744981)) (node (lf 16577880279) (lf 8707601874500905631764) (lf 16577880279) (lf 16577880279))) (node (node (lf 1026919682161262724) (lf 1134992876326379548) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4094074909) (lf 9298113862040845713436) (lf 4094074909) (lf 4094074909)) (node (lf 6241755165) (lf 891813891691561016) (lf 6241755165) (lf 6241755165)) (node (lf 17249067261) (lf 6789194542823244169252) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 129753378816036) (lf 1335429)) (node (lf 22542605918217) (lf 864785697394393132) (lf 22542605918217) (lf 22542605918217)) (node (lf 8523358271) (lf 1144013269854748712) (lf 8523358271) (lf 8523358271)) (node (lf 123709958095056) (lf 1130533261996294212) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 110511187370119) (lf 3277113) (lf 8707908134668730171440) (lf 110511187370119)) (node (lf 26941189316623) (lf 1144052852273938499) (lf 26941189316623) (lf 26941189316623)) (node (lf 56630687899719) (lf 9372081013107238862932) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577781959) (lf 9002677715489687502856) (lf 16577781959) (lf 16577781959))) (node (node (lf 83418980840616371656237074) (lf 3482023) (lf 17181573200) (lf 83418980840616371656237074)) (node (lf 64324987297813) (lf 109963242962996) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912724033677) (lf 882790748645785614) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657385143260479568) (lf 114358605185036) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1269907) (lf 15033983072) (lf 1269907) (lf 1269907)) (node (lf 31339638497305) (lf 9371720692151699734552) (lf 31339638497305) (lf 31339638497305)) (node (lf 65426780905495) (lf 1130534359360454692) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248985273) (lf 9003074038853966594068) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 4630585349) (lf 3277077) (lf 9076590809066900946982) (lf 4630585349)) (node (lf 57727649128457) (lf 1008901984982138926) (lf 57727649128457) (lf 57727649128457)) (node (lf 4362543153) (lf 7527082324569524437036) (lf 4362543153) (lf 4362543153)) (node (lf 1990887) (lf 1130537660177088582) (lf 1990887) (lf 1990887))) (node (node (lf 24740957888523) (lf 3293509) (lf 127555697705016) (lf 24740957888523)) (node (lf 105015240155303) (lf 10469310492) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535120453641) (lf 1130511267736879112) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943787) (lf 6789149491433807593480) (lf 16040943787) (lf 16040943787))) (node (node (lf 117110136283269) (lf 3359103) (lf 17181884534) (lf 117110136283269)) (node (lf 134702859460773) (lf 112163071557696) (lf 134702859460773) (lf 134702859460773)) (node (lf 5033746447) (lf 140747891392526) (lf 5033746447) (lf 5033746447)) (node (lf 68727329415253) (lf 8560036925811680657422) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 532505) (lf 864774695835664408) (lf 532505) (lf 532505)) (node (lf 516157) (lf 9371810764144247308312) (lf 516157) (lf 516157)) (node (lf 761939) (lf 1062940781927301158) (lf 761939) (lf 761939)) (node (lf 2056435) (lf 101165136543766) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1105927) (lf 3227941) (lf 129753513033766) (lf 1105927)) (node (lf 26941055082509) (lf 963877535526600768) (lf 26941055082509) (lf 26941055082509)) (node (lf 565315) (lf 8265006131814288850990) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 15838961772) (lf 7852564549) (lf 7852564549))) (node (node (lf 918828891447050372) (lf 3375445) (lf 1153030369411907652) (lf 918828891447050372)) (node (lf 1450033) (lf 12214255656) (lf 1450033) (lf 1450033)) (node (lf 1044949476249747652) (lf 1130484879725854732) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 130307497500845) (lf 101164197019656) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 100615582834835) (lf 1335336) (lf 100615582834835) (lf 100615582834835)) (node (lf 93694038668630720082395158) (lf 139651667968076) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14027423944) (lf 1107970730417373204) (lf 14027423944) (lf 14027423944)) (node (lf 139104664461493) (lf 135249460641806) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1351717) (lf 783715955829489692) (lf 1351717) (lf 1351717)) (node (lf 1466523) (lf 8264916049926136627228) (lf 1466523) (lf 1466523)) (node (lf 2056395) (lf 1130517867491098672) (lf 2056395) (lf 2056395)) (node (lf 1720444884832141422) (lf 134150485868566) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 11208351879) (lf 3440943) (lf 8781478938181588418608) (lf 11208351879)) (node (lf 97318390243469) (lf 1144026468625399884) (lf 97318390243469) (lf 97318390243469)) (node (lf 97926681115943859833552900) (lf 7379562420672666271798) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986815079) (lf 1108013062084804712) (lf 7986815079) (lf 7986815079))) (node (node (lf 12013707411) (lf 3408225) (lf 8781587036667273412678) (lf 12013707411)) (node (lf 1466419) (lf 117659287601196) (lf 1466419) (lf 1466419)) (node (lf 44535388921925) (lf 1062934733606715404) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203773452463) (lf 134149546344456) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 31337759301641) (lf 13423108168) (lf 31337759301641) (lf 31337759301641)) (node (lf 135801968320663) (lf 8264843990133075312664) (lf 135801968320663) (lf 135801968320663)) (node (lf 12544200348022960848916) (lf 747687708499165220) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 17114783927) (lf 9002758786880050085908) (lf 17114783927) (lf 17114783927))) (node (node (lf 25841275035655) (lf 95668450738216) (lf 25841275035655) (lf 25841275035655)) (node (lf 8389107741) (lf 900814488306286632) (lf 8389107741) (lf 8389107741)) (node (lf 16980386013) (lf 16845832248) (lf 16980386013) (lf 16980386013)) (node (lf 17249067201) (lf 8707655926492527198244) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 8707908128071660404772) (lf 1335431)) (node (lf 57727649128487) (lf 918841537910636588) (lf 57727649128487) (lf 57727649128487)) (node (lf 516143) (lf 900825483422728232) (lf 516143) (lf 516143)) (node (lf 140752589652176) (lf 140750642962500) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 109960357789828) (lf 3473723) (lf 1153051258790969392) (lf 109960357789828)) (node (lf 61026049810447) (lf 94568200896536) (lf 61026049810447) (lf 61026049810447)) (node (lf 127007083520135) (lf 698134917183275016) (lf 127007083520135) (lf 127007083520135)) (node (lf 1908841) (lf 8781325793804024987656) (lf 1908841) (lf 1908841))) (node (node (lf 117108257235091) (lf 3252619) (lf 129757942218856) (lf 117108257235091)) (node (lf 93091568025196665124454420) (lf 123157382692916) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 121509793800333) (lf 936833944174329870) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657385142991847472) (lf 135249326424076) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 10478164998020038557708) (lf 17046683683) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 11511056563710483300376) (lf 6715425574329711493144) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 12618104419007622332438) (lf 792724804284579878) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1153056760913526968) (lf 90170020102166) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 4630683653) (lf 3440925) (lf 7674674288259443916838) (lf 4630683653)) (node (lf 7181017131) (lf 1008905283517022260) (lf 7181017131) (lf 7181017131)) (node (lf 141300197744817) (lf 9297978762848117375020) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925315) (lf 140754334302278) (lf 1925315) (lf 1925315))) (node (node (lf 9887797121270128132100) (lf 3293511) (lf 17181376568) (lf 9887797121270128132100)) (node (lf 131404458762415) (lf 100066027552796) (lf 131404458762415) (lf 131404458762415)) (node (lf 57729259970569) (lf 10402988040) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742797) (lf 8560036922513145774088) (lf 7315742797) (lf 7315742797))) (node (node (lf 7822230218758660702340) (lf 3473791) (lf 1153055660864077932) (lf 7822230218758660702340)) (node (lf 9002857885867424759972) (lf 138551351017536) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1504262754050555918) (lf 747682760227078164) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 13724904574675183108148) (lf 8707655914397899292686) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 6509797401) (lf 954852741401444376) (lf 6509797401) (lf 6509797401)) (node (lf 417835) (lf 7896161310237346398232) (lf 417835) (lf 417835)) (node (lf 1827037) (lf 1098969578946330662) (lf 1827037) (lf 1827037)) (node (lf 14020088513050675347516) (lf 107762206408726) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 4764803079) (lf 3162407) (lf 8781695105466144456742) (lf 4764803079)) (node (lf 90671650296583557193433100) (lf 1135012667535679552) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1614019) (lf 9372080992216517935150) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 16375832692) (lf 16443580645) (lf 16443580645))) (node (node (lf 1171471) (lf 3359063) (lf 127556503011396) (lf 1171471)) (node (lf 35737416622121) (lf 14227767336) (lf 35737416622121) (lf 35737416622121)) (node (lf 1044949476249747592) (lf 1130494775330652172) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1067481769849749676) (lf 1153022668803866632) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 118209782161559) (lf 13087637548) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107957927) (lf 139652204838996) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728595) (lf 828747553654112278) (lf 1728595) (lf 1728595)) (node (lf 69826975260759) (lf 1153052356020912142) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 88255274378863047984037892) (lf 878307490923020316) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 2056347) (lf 7527136358968959959068) (lf 2056347) (lf 2056347)) (node (lf 6510321749) (lf 1130531061630828592) (lf 6510321749) (lf 6510321749)) (node (lf 141304358953199) (lf 6494001601647080685604) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 13356032135) (lf 3375413) (lf 8707746005082144538672) (lf 13356032135)) (node (lf 130304007577741) (lf 1008922871206674499) (lf 130304007577741) (lf 130304007577741)) (node (lf 125908377215173) (lf 9371810780636921724982) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927751) (lf 1099009161364930670) (lf 7449927751) (lf 7449927751))) (node (node (lf 14161436819) (lf 3195235) (lf 134153707094086) (lf 14161436819)) (node (lf 16308936883) (lf 98967723868206) (lf 16308936883) (lf 16308936883)) (node (lf 59928551661581) (lf 140747891376140) (lf 59928551661581) (lf 59928551661581)) (node (lf 139654017663150) (lf 8781695088973470040072) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 3825410057) (lf 13691543628) (lf 3825410057) (lf 3825410057)) (node (lf 9076626847213796245654) (lf 864774695634141208) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470319253) (lf 828752501791981604) (lf 134704470319253) (lf 134704470319253)) (node (lf 140204310421719) (lf 8707691946493453205524) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 88859811120682653817520134) (lf 100059182333987) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16980123837) (lf 900815587817930792) (lf 16980123837) (lf 16980123837)) (node (lf 14832803997) (lf 1071957876786708536) (lf 14832803997) (lf 14832803997)) (node (lf 141304224555201) (lf 101166076067876) (lf 141304224555201) (lf 141304224555201)))))) (node (node (node (node (node (lf 90119) (lf 3195139) (lf 107763145932836) (lf 90119)) (node (lf 819750800901554310) (lf 123156241842216) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16980091053) (lf 1144009971319816232) (lf 16980091053) (lf 16980091053)) (node (lf 17114603743) (lf 936856485035114564) (lf 17114603743) (lf 17114603743))) (node (node (lf 40134926082057) (lf 3359031) (lf 8560226095687728234544) (lf 40134926082057)) (node (lf 8707655931444491223180) (lf 1135024766928781398) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7822338331541218279556) (lf 9371864829330008408128) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040927463) (lf 6124958618387998687240) (lf 16040927463) (lf 16040927463))) (node (node (lf 46731190509587) (lf 3211625) (lf 8781713137456840015942) (lf 46731190509587)) (node (lf 31339638579237) (lf 116559910174766) (lf 31339638579237) (lf 31339638579237)) (node (lf 100344827939109294114897932) (lf 738675560569667598) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449944145) (lf 8707601870102859120652) (lf 7449944145) (lf 7449944145))) (node (node (lf 828746454143238280) (lf 14228676692) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 31339772813353) (lf 1134990677302902808) (lf 31339772813353) (lf 31339772813353)) (node (lf 990909030104334484) (lf 11007123492) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17249001717) (lf 114359142055956) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 1335443) (lf 3326217) (lf 1153052357497307172) (lf 1335443)) (node (lf 26940786647049) (lf 1144008874291871788) (lf 26940786647049) (lf 26940786647049)) (node (lf 17114341567) (lf 918844280247222312) (lf 17114341567) (lf 17114341567)) (node (lf 106994141370981130044981282) (lf 1044943975603830854) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5033517067) (lf 3408193) (lf 7674737348549831868472) (lf 5033517067)) (node (lf 91277957880799342247591950) (lf 109961363914776) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8486466154191170060422) (lf 747682759421771784) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108541542600) (lf 7305649318299359805448) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 99516339658901) (lf 3375485) (lf 134156257230956) (lf 99516339658901)) (node (lf 134702322573461) (lf 112162400469046) (lf 134702322573461) (lf 134702322573461)) (node (lf 8707854109071898132620) (lf 1130531059349127182) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443662547) (lf 82472901722126) (lf 16443662547) (lf 16443662547))) (node (node (lf 990895282651873420) (lf 89620398538776) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953526455) (lf 7822239225953552613400) (lf 12953526455) (lf 12953526455)) (node (lf 135804116066455) (lf 891803996086911014) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056315) (lf 8781397859094644441110) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13221568645) (lf 3473695) (lf 1153022670817132582) (lf 13221568645)) (node (lf 15772000427) (lf 1135007172595253302) (lf 15772000427) (lf 15772000427)) (node (lf 869299194305118384) (lf 9371810775139363586092) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876069) (lf 1062963871671484496) (lf 1876069) (lf 1876069))) (node (node (lf 112711552835723) (lf 3457357) (lf 9003074058645175894072) (lf 112711552835723)) (node (lf 131404458745999) (lf 117658213859356) (lf 131404458745999) (lf 131404458745999)) (node (lf 128107132035271) (lf 1062934733338279944) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315497005) (lf 7674638242969750470664) (lf 7315497005) (lf 7315497005))) (node (node (lf 3691192343) (lf 10939990040) (lf 3691192343) (lf 3691192343)) (node (lf 1499191) (lf 123158724870216) (lf 1499191) (lf 1499191)) (node (lf 663625) (lf 1130512368053829652) (lf 663625) (lf 663625)) (node (lf 139104664576181) (lf 108861181181966) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 319523) (lf 1134990677303123992) (lf 319523) (lf 319523)) (node (lf 1548443) (lf 864776894657396764) (lf 1548443) (lf 1548443)) (node (lf 1827027) (lf 828759098861748272) (lf 1827027) (lf 1827027)) (node (lf 139104664527037) (lf 8560181045397803286550) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4764917767) (lf 3375405) (lf 1153056755678101542) (lf 4764917767)) (node (lf 97318390292645) (lf 954875276826345539) (lf 97318390292645) (lf 97318390292645)) (node (lf 46734412161093) (lf 9298023803242437673012) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 2097403) (lf 15906676901) (lf 15906676901))) (node (node (lf 11678113930) (lf 3391835) (lf 17181474884) (lf 11678113930)) (node (lf 4362477613) (lf 95669054717996) (lf 4362477613) (lf 4362477613)) (node (lf 5167996939) (lf 891797947766325260) (lf 5167996939) (lf 5167996939)) (node (lf 909419) (lf 8781541966586139164680) (lf 909419) (lf 909419))) (node (node (lf 963870386017198214) (lf 13087703092) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 101717107859607) (lf 139653010145376) (lf 101717107859607) (lf 101717107859607)) (node (lf 16309215443) (lf 10403102742) (lf 16309215443) (lf 16309215443)) (node (lf 13798732086116386390102) (lf 1153003977911222292) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 810742502000967812) (lf 1008895937198424092) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4362575901) (lf 9371810766343270563868) (lf 4362575901) (lf 4362575901)) (node (lf 8389369941) (lf 1107982275759226928) (lf 8389369941) (lf 8389369941)) (node (lf 9445881521099733975230) (lf 8560036937906308562980) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 8707755005684329529380) (lf 1106053)) (node (lf 8486322024707295297670) (lf 878297596391964716) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4362592311) (lf 918833285130780712) (lf 4362592311) (lf 4362592311)) (node (lf 141302345490641) (lf 1044942876092203076) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 79791760605869319544422404) (lf 3506487) (lf 134152230699056) (lf 79791760605869319544422404)) (node (lf 1433647) (lf 1144037461594194016) (lf 1433647) (lf 1433647)) (node (lf 1630279) (lf 9372081002112122585152) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 6789068426640514777096) (lf 16577847527) (lf 16577847527))) (node (node (lf 29139004465157) (lf 3375473) (lf 129756331606096) (lf 29139004465157)) (node (lf 31339638464533) (lf 139649654702126) (lf 31339638464533) (lf 31339638464533)) (node (lf 112713566560397) (lf 1130500273023090702) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315726385) (lf 8707691942095406694412) (lf 7315726385) (lf 7315726385))) (node (node (lf 101165338640520) (lf 15033172003) (lf 101165338640520) (lf 101165338640520)) (node (lf 31339772715033) (lf 7379472332187444281368) (lf 31339772715033) (lf 31339772715033)) (node (lf 1098999269653250196) (lf 1062939682415673380) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17249001657) (lf 135249863294996) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 872488965) (lf 3293453) (lf 96768163708966) (lf 872488965)) (node (lf 57727112224777) (lf 918829992434565166) (lf 57727112224777) (lf 57727112224777)) (node (lf 1144019871287656622) (lf 1135019264605519912) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1876163) (lf 1071965573368102982) (lf 1876163) (lf 1876163))) (node (node (lf 13624270987) (lf 3178821) (lf 8560226100085774745656) (lf 13624270987)) (node (lf 97318524510375) (lf 123155503644696) (lf 97318524510375) (lf 97318524510375)) (node (lf 57729259987013) (lf 828747552714588168) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726091) (lf 8781388844198808289288) (lf 15906726091) (lf 15906726091))) (node (node (lf 117110136316053) (lf 3473789) (lf 17181818990) (lf 117110136316053)) (node (lf 134702591025317) (lf 138550679928886) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436399631) (lf 1071934784895041550) (lf 5436399631) (lf 5436399631)) (node (lf 16309182643) (lf 8560027918612425900046) (lf 16309182643) (lf 16309182643))) (node (node (lf 237593) (lf 810737553325326360) (lf 237593) (lf 237593)) (node (lf 12416622745) (lf 7896071238244798824472) (lf 12416622745) (lf 12416622745)) (node (lf 1108003719927611542) (lf 16845684774) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1007723) (lf 8707655918795945803798) (lf 1007723) (lf 1007723)))) (node (node (node (lf 11074183301) (lf 3293473) (lf 1153030367398641702) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 918841539252813888) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1153027620231119024) (lf 7084369475098456277038) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047258149) (lf 1107999867945271376) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552966797) (lf 3408207) (lf 8560181070686570725444) (lf 112711552966797)) (node (lf 8781505959783715651726) (lf 11543085096) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912455598217) (lf 140754333794312) (lf 114912455598217) (lf 114912455598217)) (node (lf 130307900154029) (lf 1153018270757289992) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5838659603) (lf 10940022812) (lf 5838659603) (lf 5838659603)) (node (lf 65424767508503) (lf 117661435084876) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510223433) (lf 1044920335634071572) (lf 6510223433) (lf 6510223433)) (node (lf 16443547861) (lf 127552879132686) (lf 16443547861) (lf 16443547861))) (node (node (lf 1368227) (lf 107212853018652) (lf 1368227) (lf 1368227)) (node (lf 1564827) (lf 6641602571436743295004) (lf 1564827) (lf 1564827)) (node (lf 1728715) (lf 891809493645049904) (lf 1728715) (lf 1728715)) (node (lf 9445872513899808129212) (lf 127553416003606) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11208302727) (lf 3506477) (lf 101166881374256) (lf 11208302727)) (node (lf 130303739125925) (lf 1135019264605519939) (lf 130303739125925) (lf 130303739125925)) (node (lf 97926090784102505085681668) (lf 9298077846437966217268) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074085041038983332) (lf 1130534363923857512) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5570224147) (lf 3539291) (lf 114362497499206) (lf 5570224147)) (node (lf 105564995961004) (lf 109962706092076) (lf 105564995961004) (lf 105564995961004)) (node (lf 15772246155) (lf 16845471756) (lf 15772246155) (lf 15772246155)) (node (lf 909359) (lf 127552476479496) (lf 909359) (lf 909359))) (node (node (lf 13745439023113) (lf 12886237248) (lf 13745439023113) (lf 13745439023113)) (node (lf 135801968418967) (lf 6420169582758764707864) (lf 135801968418967) (lf 135801968418967)) (node (lf 64327135158341) (lf 1071941933532561430) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880247) (lf 9002749779680795328532) (lf 16577880247) (lf 16577880247))) (node (node (lf 8412526040113556504708) (lf 1144000075715338268) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8389107765) (lf 783720896249823272) (lf 8389107765) (lf 8389107765)) (node (lf 8389369885) (lf 1130512370469748792) (lf 8389369885) (lf 8389369885)) (node (lf 141304359002337) (lf 7231916400593078714404) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 130852890460196) (lf 1597573)) (node (lf 57727112241189) (lf 864785690951942188) (lf 57727112241189) (lf 57727112241189)) (node (lf 4228309039) (lf 864791188308672552) (lf 4228309039) (lf 4228309039)) (node (lf 140752589668572) (lf 1071964473856475204) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 110511187370117) (lf 3309881) (lf 1153049059767681072) (lf 110511187370117)) (node (lf 61026184060967) (lf 1144052856904466556) (lf 61026184060967) (lf 61026184060967)) (node (lf 98531217821732469624815622) (lf 85221547401228) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 1153002877594271752) (lf 16577781927) (lf 16577781927))) (node (node (lf 83418980840616371656237060) (lf 3277173) (lf 8781695128555888640080) (lf 83418980840616371656237060)) (node (lf 93089501971846011145191444) (lf 112162266251316) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 130306960662733) (lf 1130511268139532302) (lf 130306960662733) (lf 130306960662733)) (node (lf 1657385143260479536) (lf 1153035863212032012) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1269899) (lf 16912769148) (lf 1269899) (lf 1269899)) (node (lf 35737953443865) (lf 7822203197156533583896) (lf 35737953443865) (lf 35737953443865)) (node (lf 1540295949585891398) (lf 1130537657895387172) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 16443580601) (lf 1153051256911921172) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 2483134469) (lf 3277079) (lf 1153018272770555942) (lf 2483134469)) (node (lf 57728185999369) (lf 1135002774548742190) (lf 57728185999369) (lf 57728185999369)) (node (lf 11806208975238779568176) (lf 7822230229749414133804) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892547) (lf 1107994370387132486) (lf 1892547) (lf 1892547))) (node (node (lf 42333143932939) (lf 3342661) (lf 129754720993336) (lf 42333143932939)) (node (lf 97318524477583) (lf 94568469331996) (lf 97318524477583) (lf 97318524477583)) (node (lf 57729259986953) (lf 891797947497889800) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224444023324234301610) (lf 7231871349203642138632) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 6641530511650192507012) (lf 3383707) (lf 1153051262549065832) (lf 6641530511650192507012)) (node (lf 134702859460757) (lf 116561118134336) (lf 134702859460757) (lf 134702859460757)) (node (lf 7449665551) (lf 1130485979774369812) (lf 7449665551) (lf 7449665551)) (node (lf 68727329415221) (lf 8781397854696597929998) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 794649) (lf 918823944382414872) (lf 794649) (lf 794649)) (node (lf 499763) (lf 8265042148516679974936) (lf 499763) (lf 499763)) (node (lf 761931) (lf 1130533259983028262) (lf 761931) (lf 761931)) (node (lf 2056427) (lf 8560117995003019984918) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1006706695) (lf 3260709) (lf 135251071254566) (lf 1006706695)) (node (lf 59926672416805) (lf 1008911880586788928) (lf 59926672416805) (lf 59926672416805)) (node (lf 581699) (lf 9371810776238875213870) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 16846258284) (lf 7852564517) (lf 7852564517))) (node (node (lf 918828892453707914) (lf 3391829) (lf 114362363281476) (lf 918828892453707914)) (node (lf 26941189365801) (lf 12885426216) (lf 26941189365801) (lf 26941189365801)) (node (lf 936859236700815496) (lf 698140415009931276) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 139104127393965) (lf 8560117987306438590472) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118207768879251) (lf 1597480) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104730989123407855654) (lf 117661971955796) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15034097868) (lf 738675561106538518) (lf 15034097868) (lf 15034097868)) (node (lf 139104664330421) (lf 17181032462) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 29140078370853) (lf 878297595318222876) (lf 29140078370853) (lf 29140078370853)) (node (lf 2056371) (lf 7379508363183486566428) (lf 2056371) (lf 2056371)) (node (lf 1663131) (lf 11812429872) (lf 1663131) (lf 1663131)) (node (lf 1720444884832141374) (lf 135249997512726) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 13355835527) (lf 3457327) (lf 9076626843361478115376) (lf 13355835527)) (node (lf 130304007577765) (lf 963886874261880899) (lf 130304007577765) (lf 130304007577765)) (node (lf 117111747322053) (lf 7527136373262611120182) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274567) (lf 1071986464089030764) (lf 7047274567) (lf 7047274567))) (node (node (lf 14161191059) (lf 3490145) (lf 127556637229126) (lf 14161191059)) (node (lf 3691421747) (lf 123156845821996) (lf 3691421747) (lf 3691421747)) (node (lf 59928820162629) (lf 1071941932861472780) (lf 59928820162629) (lf 59928820162629)) (node (lf 139654017663206) (lf 135249057988616) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1677893641) (lf 13422362691) (lf 1677893641) (lf 1677893641)) (node (lf 7010591510958326464662) (lf 9297861658262689251352) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12544308438262509879316) (lf 1130494776941264932) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577781975) (lf 8707655917696434176020) (lf 16577781975) (lf 16577781975))) (node (node (lf 56628003282983) (lf 107214061027368) (lf 56628003282983) (lf 56628003282983)) (node (lf 12953559221) (lf 918828887084204072) (lf 12953559221) (lf 12953559221)) (node (lf 15101304989) (lf 1044936279022436408) (lf 15101304989) (lf 15101304989)) (node (lf 141304358772929) (lf 8781442902787499622436) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1597575) (lf 3178761) (lf 8781695104366632828964) (lf 1597575)) (node (lf 31338833174537) (lf 1008900885470511148) (lf 31338833174537) (lf 31338833174537)) (node (lf 8523341871) (lf 918839882200645672) (lf 8523341871) (lf 8523341871)) (node (lf 843877) (lf 936857584546742342) (lf 843877) (lf 843877))) (node (node (lf 900803497552822404) (lf 3506491) (lf 9003083061446384140336) (lf 900803497552822404)) (node (lf 34637770711055) (lf 95667712540696) (lf 34637770711055) (lf 34637770711055)) (node (lf 127008023044231) (lf 698136016694919176) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047028777) (lf 1153003977105915912) (lf 7047028777) (lf 7047028777))) (node (node (lf 99516339626131) (lf 3342711) (lf 130857453863016) (lf 99516339626131)) (node (lf 101716973740197) (lf 138550545711156) (lf 101716973740197) (lf 101716973740197)) (node (lf 130305886822541) (lf 1130517865209397262) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657384043480219696) (lf 17181016076) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 103914386137229) (lf 17046986878) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115288719541) (lf 7084360455804573614104) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116164807) (lf 1130500274633703462) (lf 135804116164807) (lf 135804116164807)) (node (lf 140753999134904) (lf 6494001593950499291158) (lf 140753999134904) (lf 140753999134904)))) (node (node (node (lf 4630814725) (lf 3490077) (lf 101166210285606) (lf 4630814725)) (node (lf 3154468875) (lf 1135006073083625524) (lf 3154468875) (lf 3154468875)) (node (lf 106115557171377) (lf 7527136367765052981292) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925283) (lf 13959913552) (lf 1925283) (lf 1925283))) (node (node (lf 81000834017453136196747268) (lf 3342663) (lf 8707908139066776682552) (lf 81000834017453136196747268)) (node (lf 131403519221903) (lf 105563585773596) (lf 131403519221903) (lf 131403519221903)) (node (lf 57729796874249) (lf 9127813128) (lf 57729796874249) (lf 57729796874249)) (node (lf 8389501029) (lf 8707610875103090622472) (lf 8389501029) (lf 8389501029))) (node (node (lf 7822230220957683957892) (lf 3506559) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424759956) (lf 139650862661696) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1712209) (lf 792718756500865044) (lf 1712209) (lf 1712209)) (node (lf 13724936101521842143284) (lf 8781442890692871716878) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 6510092317) (lf 954846689523949592) (lf 6510092317) (lf 6510092317)) (node (lf 11585104751533025017898) (lf 774704900767809564) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1810643) (lf 1107976778201088038) (lf 1810643) (lf 1810643)) (node (lf 14020088513050675216444) (lf 8560172038198548529174) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1543626759) (lf 3211559) (lf 1153049059096592422) (lf 1543626759)) (node (lf 90673421238059478307651620) (lf 1144019866924638272) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1630403) (lf 7084369478396991160372) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 16846323828) (lf 15638241477) (lf 15638241477))) (node (node (lf 385039) (lf 3424599) (lf 129755526299716) (lf 385039)) (node (lf 3288719401) (lf 14362001448) (lf 3288719401) (lf 3288719401)) (node (lf 1044949476249731208) (lf 792718755963994124) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1135037413930401964) (lf 107761266884616) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 819738705199775878) (lf 11678277678) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 101717107957911) (lf 123159664394326) (lf 101717107957911) (lf 101717107957911)) (node (lf 5839167571) (lf 882790749182656534) (lf 5839167571) (lf 5839167571)) (node (lf 69826975260727) (lf 6789077440436839301140) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 88255274414891845003001860) (lf 900805692213452828) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 9224227824150015983770) (lf 7822284264148849655836) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321741) (lf 1062946279485440048) (lf 6510321741) (lf 6510321741)) (node (lf 141304358887615) (lf 6789149506826970382372) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 7305658333200028598407) (lf 3391797) (lf 1153029268558086192) (lf 7305658333200028598407)) (node (lf 130304812884133) (lf 1144030862041055299) (lf 130304812884133) (lf 130304812884133)) (node (lf 117111478853765) (lf 9298059838636526469184) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449927719) (lf 1108016360619688046) (lf 7449927719) (lf 7449927719))) (node (node (lf 7748434236364146507923) (lf 3260771) (lf 135253218738246) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 100067235512366) (lf 12282388627) (lf 12282388627)) (node (lf 100344827939109294114947140) (lf 698139315632504846) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139654017630382) (lf 1153049057083326472) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 84122774184073) (lf 13690830915) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651826838) (lf 900803493189976088) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134705007206597) (lf 1130504672546062372) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204310421687) (lf 8781478922788425629716) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 88859811120685952352403462) (lf 100066497314856) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12685058221) (lf 918829986595848232) (lf 12685058221) (lf 12685058221)) (node (lf 16980353229) (lf 1130534360702631992) (lf 16980353229) (lf 16980353229)) (node (lf 17248821441) (lf 8560118002699601379364) (lf 17248821441) (lf 17248821441)))))) (node (node (node (node (node (lf 155655) (lf 3219847) (lf 8707745998485074772004) (lf 155655)) (node (lf 1035927981531652258) (lf 138549404860456) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16980091037) (lf 819754091852234792) (lf 16980091037) (lf 16980091037)) (node (lf 17114587351) (lf 1130517868833275972) (lf 17114587351) (lf 17114587351))) (node (node (lf 9740061028098481635332) (lf 3408183) (lf 127555160834096) (lf 9740061028098481635332)) (node (lf 8707709976289488486540) (lf 1144031961552699459) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8412634141899923931268) (lf 9298113881832055013440) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577798375) (lf 6493893499862860808200) (lf 16577798375) (lf 16577798375))) (node (node (lf 29139004497941) (lf 3260777) (lf 1153051260267364422) (lf 29139004497941)) (node (lf 64325255864371) (lf 117659421818926) (lf 64325255864371) (lf 64325255864371)) (node (lf 114912724082885) (lf 747682759824424974) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449944113) (lf 96766418878476) (lf 7449944113) (lf 7449944113))) (node (node (lf 84122707067016) (lf 14362001443) (lf 84122707067016) (lf 84122707067016)) (node (lf 31339772813337) (lf 1143997876691861528) (lf 31339772813337) (lf 31339772813337)) (node (lf 1098999269653364884) (lf 16845668388) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577896681) (lf 127553281785876) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 1597587) (lf 3178765) (lf 6789194543922755797030) (lf 1597587)) (node (lf 57727649128485) (lf 810743601377476654) (lf 57727649128485) (lf 57727649128485)) (node (lf 12819292335) (lf 954873077803057192) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 1130531063107223622) (lf 1892581) (lf 1892581))) (node (node (lf 9597722763) (lf 3473729) (lf 108863999754296) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 112160387203096) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1035945575395639430) (lf 1130494775062216712) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925227) (lf 90169080578056) (lf 1925227) (lf 1925227))) (node (node (lf 117108525703317) (lf 3391869) (lf 135255768875116) (lf 117108525703317)) (node (lf 103916265447589) (lf 116560447045686) (lf 103916265447589) (lf 103916265447589)) (node (lf 8707854107422429315212) (lf 1062934733740933134) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443662515) (lf 6125057700878335901710) (lf 16443662515) (lf 16443662515))) (node (node (lf 8117414155484147122316) (lf 107212584583192) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12416639129) (lf 7379562404179991855128) (lf 12416639129) (lf 12416639129)) (node (lf 1108007568553951430) (lf 1130512369261789222) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1024123) (lf 1153012774138593302) (lf 1024123) (lf 1024123)))) (node (node (node (lf 10000375941) (lf 3490079) (lf 107763280150566) (lf 10000375941)) (node (lf 11745452171) (lf 1144014371850010678) (lf 11745452171) (lf 11745452171)) (node (lf 9445602264933595545776) (lf 7527172396562072010796) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7315726437) (lf 1071971070926241872) (lf 7315726437) (lf 7315726437))) (node (node (lf 95118293049477) (lf 3490125) (lf 1153051259327840312) (lf 95118293049477)) (node (lf 7010555477762724118670) (lf 123155772080156) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912455614601) (lf 1130533257969762312) (lf 114912455614601) (lf 114912455614601)) (node (lf 68726792233005) (lf 96766150443016) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5838675991) (lf 10201096216) (lf 5838675991) (lf 5838675991)) (node (lf 31339772796967) (lf 138551887888456) (lf 31339772796967) (lf 31339772796967)) (node (lf 794705) (lf 936833944576983060) (lf 794705) (lf 794705)) (node (lf 16980549861) (lf 8781541969884674048014) (lf 16980549861) (lf 16980549861))) (node (node (lf 352291) (lf 1144003925751349272) (lf 352291) (lf 352291)) (node (lf 2056381) (lf 900805692213231644) (lf 2056381) (lf 2056381)) (node (lf 1827019) (lf 1130504673351368752) (lf 1827019) (lf 1827019)) (node (lf 9445872513900345131228) (lf 114359276273686) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4765048839) (lf 3391789) (lf 7231952435987167510576) (lf 4765048839)) (node (lf 97318390292621) (lf 963882483530252364) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336097181701) (lf 7527172400960118521908) (lf 42336097181701) (lf 42336097181701)) (node (lf 16443547845) (lf 1062977065811017832) (lf 16443547845) (lf 16443547845))) (node (node (lf 11678113926) (lf 3440987) (lf 8707908145663846449220) (lf 11678113926)) (node (lf 4362477609) (lf 98967589650476) (lf 4362477609) (lf 4362477609)) (node (lf 876619) (lf 1130512367516958732) (lf 876619) (lf 876619)) (node (lf 8523735143) (lf 114358336749576) (lf 8523735143) (lf 8523735143))) (node (node (lf 963870385950048390) (lf 12214255651) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135802102669479) (lf 139654889193596) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134419) (lf 16845553686) (lf 14430134419) (lf 14430134419)) (node (lf 13798700558169410289718) (lf 6493992585651732906004) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1026919682631049378) (lf 1008913529384468508) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8389140541) (lf 7527172387765978988572) (lf 8389140541) (lf 8389140541)) (node (lf 6241820701) (lf 140749300785200) (lf 6241820701) (lf 6241820701)) (node (lf 9445881521099197104318) (lf 8707610890496253411364) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1138821) (lf 3326211) (lf 114360215797796) (lf 1138821)) (node (lf 26940786663461) (lf 810742501865848876) (lf 26940786663461) (lf 26940786663461)) (node (lf 4362592303) (lf 954862082686615592) (lf 4362592303) (lf 4362592303)) (node (lf 141302345474257) (lf 1130531062973005892) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 9740205152083657170950) (lf 3178809) (lf 135251742343216) (lf 9740205152083657170950)) (node (lf 26941189349391) (lf 1144037459110920259) (lf 26941189349391) (lf 26941189349391)) (node (lf 5839069255) (lf 9298113888429124780108) (lf 5839069255) (lf 5839069255)) (node (lf 16040911047) (lf 81372987424776) (lf 16040911047) (lf 16040911047))) (node (node (lf 46732801187861) (lf 3408241) (lf 130855843250256) (lf 46732801187861)) (node (lf 64325255864357) (lf 100067638165556) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510062301381) (lf 828747553117241358) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315529777) (lf 107761535320076) (lf 7315529777) (lf 7315529777))) (node (node (lf 101165338624136) (lf 15033720928) (lf 101165338624136) (lf 101165338624136)) (node (lf 35737953542185) (lf 7895981166252251250712) (lf 35737953542185) (lf 35737953542185)) (node (lf 1761367) (lf 1130533259848810532) (lf 1761367) (lf 1761367)) (node (lf 16577798329) (lf 17181081620) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1409359877) (lf 3358995) (lf 8560081975002093977638) (lf 1409359877)) (node (lf 31339370061833) (lf 918841538044854318) (lf 31339370061833) (lf 31339370061833)) (node (lf 1581121) (lf 9371729710346070769708) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 1130534361642156102) (lf 1876131) (lf 1876131))) (node (node (lf 7453250302387237781643) (lf 3195205) (lf 8707800052675719594040) (lf 7453250302387237781643)) (node (lf 97318524510351) (lf 138548666662936) (lf 97318524510351) (lf 97318524510351)) (node (lf 40136939708425) (lf 1130504670667014152) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726059) (lf 1153011673687425032) (lf 15906726059) (lf 15906726059))) (node (node (lf 99516339626117) (lf 3506557) (lf 135256305746036) (lf 99516339626117)) (node (lf 134702591025301) (lf 139650191573046) (lf 134702591025301) (lf 134702591025301)) (node (lf 7449747471) (lf 1130534357884059662) (lf 7449747471) (lf 7449747471)) (node (lf 9224480056519836713138) (lf 8781388847497343172622) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 532509) (lf 819744752580083736) (lf 532509) (lf 532509)) (node (lf 12953526425) (lf 8265006119719660945432) (lf 12953526425) (lf 12953526425)) (node (lf 1108007568553853078) (lf 1044926383417786406) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2072827) (lf 9076590800270807924758) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13221666949) (lf 3178789) (lf 8560226090190170095654) (lf 13221666949)) (node (lf 1417261) (lf 954868679756505152) (lf 1417261) (lf 1417261)) (node (lf 1153027620096901296) (lf 7896026214343152943150) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7315693637) (lf 15570526312) (lf 7315693637) (lf 7315693637))) (node (node (lf 774704907278172292) (lf 3457359) (lf 8781541999571487998020) (lf 774704907278172292)) (node (lf 8781505959783715618958) (lf 11677319208) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128106595131529) (lf 698136016963354636) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127590605) (lf 7231952413996934955016) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5838921751) (lf 10469531676) (lf 5838921751) (lf 5838921751)) (node (lf 30239992635415) (lf 123158993305676) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709085556937) (lf 1071941933398343700) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443547829) (lf 129751902421006) (lf 16443547829) (lf 16443547829))) (node (node (lf 1400995) (lf 774708756574732316) (lf 1400995) (lf 1400995)) (node (lf 2056383) (lf 7084324429206577840156) (lf 2056383) (lf 2056383)) (node (lf 2056403) (lf 1130512369932877872) (lf 2056403) (lf 2056403)) (node (lf 9335178535360133824700) (lf 129752439291926) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13355786375) (lf 3359023) (lf 8560118009296671146032) (lf 13355786375)) (node (lf 130303739125901) (lf 1135019269370642508) (lf 130303739125901) (lf 130303739125901)) (node (lf 97926681079912863791333380) (lf 9371864822732938641460) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 1099005862830047336) (lf 1892455) (lf 1892455))) (node (node (lf 10109185075051545919507) (lf 3318163) (lf 8560226107782356140102) (lf 10109185075051545919507)) (node (lf 12886352046) (lf 112161729380396) (lf 12886352046) (lf 12886352046)) (node (lf 1053954476615417994) (lf 1044920335097200652) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8523735087) (lf 129751499767816) (lf 8523735087) (lf 8523735087))) (node (node (lf 1677910025) (lf 12885450816) (lf 1677910025) (lf 1677910025)) (node (lf 105015642742935) (lf 7379400274593406222360) (lf 105015642742935) (lf 105015642742935)) (node (lf 64327135043605) (lf 1130534358420930582) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783975) (lf 91269397528596) (lf 17114783975) (lf 17114783975))) (node (node (lf 1368103) (lf 94568939094056) (lf 1368103) (lf 1368103)) (node (lf 4094009373) (lf 810742494416699432) (lf 4094009373) (lf 4094009373)) (node (lf 15101305045) (lf 936849887965347896) (lf 15101305045) (lf 15101305045)) (node (lf 141304359002305) (lf 96768029491236) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 135250937036836) (lf 1138823)) (node (lf 31339370061863) (lf 878307491996762156) (lf 31339370061863) (lf 31339370061863)) (node (lf 516151) (lf 900819985864507432) (lf 516151) (lf 516151)) (node (lf 1153045214564942032) (lf 1130534361507938372) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 83572078723204) (lf 3359035) (lf 8781713125362212110384) (lf 83572078723204)) (node (lf 61026184060943) (lf 85772107743256) (lf 61026184060943) (lf 61026184060943)) (node (lf 127008023060679) (lf 90170356359204) (lf 127008023060679) (lf 127008023060679)) (node (lf 15503777959) (lf 6789077433839769534472) (lf 15503777959) (lf 15503777959))) (node (node (lf 86321931657363) (lf 3309941) (lf 8781713142954398154832) (lf 86321931657363)) (node (lf 93091568025198314593337380) (lf 116560312827956) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 130306155323533) (lf 891797947900542990) (lf 130306155323533) (lf 130306155323533)) (node (lf 13577299093589848621104) (lf 127552744914956) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 1286173) (lf 16912449603) (lf 1286173) (lf 1286173)) (node (lf 11511025036863824265240) (lf 7895990173451506008088) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1540278906820018198) (lf 140748495478820) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 17248886969) (lf 6493992586751244533782) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 4630618117) (lf 3375389) (lf 7231952430489609371686) (lf 4630618117)) (node (lf 1400875) (lf 1144009973803499566) (lf 1400875) (lf 1400875)) (node (lf 106115691389105) (lf 9297969755648862617644) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892515) (lf 1130538759688732742) (lf 1892515) (lf 1892515))) (node (node (lf 42334217805837) (lf 3162439) (lf 130854232637496) (lf 42334217805837)) (node (lf 131403519221927) (lf 95667980976156) (lf 131403519221927) (lf 131403519221927)) (node (lf 57729796874309) (lf 1130512367248523272) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 7674593206973476683784) (lf 1941613) (lf 1941613))) (node (node (lf 7822122132367603810436) (lf 3408255) (lf 1153052362060709992) (lf 7822122132367603810436)) (node (lf 134702322458773) (lf 117660629778496) (lf 134702322458773) (lf 134702322458773)) (node (lf 1504262754050588742) (lf 738675560972320788) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 68727329169461) (lf 6789194530728616263694) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 794689) (lf 918817891968114712) (lf 794689) (lf 794689)) (node (lf 499755) (lf 9298059816646293913624) (lf 499755) (lf 499755)) (node (lf 680011) (lf 1071947981182058534) (lf 680011) (lf 680011)) (node (lf 2072701) (lf 8707691947592964833302) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1543577607) (lf 3309861) (lf 17181229094) (lf 1543577607)) (node (lf 59926672416781) (lf 1008911876090257472) (lf 59926672416781) (lf 59926672416781)) (node (lf 614467) (lf 9371909855430677545006) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 15973179502) (lf 6778560549) (lf 6778560549))) (node (node (lf 7527046286980775231620) (lf 3424597) (lf 8707800059272789360708) (lf 7527046286980775231620)) (node (lf 35737416622125) (lf 13422362664) (lf 35737416622125) (lf 35737416622125)) (node (lf 8560226109437932765320) (lf 738675560435449868) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1135037413930598604) (lf 8707691939896383438856) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 100615582834823) (lf 11544059948) (lf 100615582834823) (lf 100615582834823)) (node (lf 93696104730989123407855638) (lf 123159530176596) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15034097864) (lf 747682760361295894) (lf 15034097864) (lf 15034097864)) (node (lf 9298262528114529304756) (lf 8781713106670514438158) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 29139809902597) (lf 810737553593761820) (lf 29139809902597) (lf 29139809902597)) (node (lf 1400987) (lf 7084369465202851627036) (lf 1400987) (lf 1400987)) (node (lf 9224371956932425629850) (lf 16845766704) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1720444884832075838) (lf 17181098006) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 11208417415) (lf 3506479) (lf 1153022671488221232) (lf 11208417415)) (node (lf 103915728511117) (lf 963886881576763476) (lf 103915728511117) (lf 103915728511117)) (node (lf 125907840344261) (lf 7822284278442500816950) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274535) (lf 1130534364192292972) (lf 7047274535) (lf 7047274535))) (node (node (lf 12013723795) (lf 3514795) (lf 129755660517446) (lf 12013723795)) (node (lf 12282405043) (lf 138550008840236) (lf 12282405043) (lf 12282405043)) (node (lf 44535388872717) (lf 1098963530625744908) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144045712696983726) (lf 17180983304) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3825410069) (lf 13423370312) (lf 3825410069) (lf 3825410069)) (node (lf 9076653869361651925158) (lf 810731499300388888) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704470319301) (lf 792723704772952100) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577781943) (lf 8781442893991406600212) (lf 16577781943) (lf 16577781943))) (node (node (lf 88858040197222780681601030) (lf 98966985670696) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953559213) (lf 1135001672419213352) (lf 12953559213) (lf 12953559213)) (node (lf 14832804045) (lf 1130531062167699512) (lf 14832804045) (lf 14832804045)) (node (lf 17249050849) (lf 9002803831672416895012) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1204363) (lf 3211529) (lf 1153049058962374692) (lf 1204363)) (node (lf 57728185999399) (lf 1008913530458210348) (lf 57728185999399) (lf 57728185999399)) (node (lf 1040447) (lf 1008911876090232872) (lf 1040447) (lf 1040447)) (node (lf 942181) (lf 1130517868967493702) (lf 942181) (lf 942181))) (node (node (lf 109961364447366) (lf 3522875) (lf 1153052358302613552) (lf 109961364447366)) (node (lf 61026049777679) (lf 98966247473176) (lf 61026049777679) (lf 61026049777679)) (node (lf 1035945575462789314) (lf 698140414741495816) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 13282128667113555558440) (lf 6125057697579801018376) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 117108525670547) (lf 3449251) (lf 135255500439656) (lf 117108525670547)) (node (lf 101716973740181) (lf 139650057355316) (lf 101716973740181) (lf 101716973740181)) (node (lf 8707854109071898132676) (lf 10403037198) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7986913395) (lf 8781713105571002810380) (lf 7986913395) (lf 7986913395))) (node (node (lf 846763051944411276) (lf 17046683715) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 101717107974297) (lf 7896017195049270280216) (lf 101717107974297) (lf 101717107974297)) (node (lf 118211661586583) (lf 828753601303609382) (lf 118211661586583) (lf 118211661586583)) (node (lf 135256306679992) (lf 6789149499130388987926) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 9463472261) (lf 3522845) (lf 8560118003799113007142) (lf 9463472261)) (node (lf 7181033515) (lf 1144013272338382900) (lf 7181033515) (lf 7181033515)) (node (lf 141300197728441) (lf 7822284272944942678060) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990851) (lf 16846028880) (lf 1990851) (lf 1990851))) (node (node (lf 9887797121271134789636) (lf 3375437) (lf 8781695115361749106744) (lf 9887797121271134789636)) (node (lf 131403384971431) (lf 109961632350236) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912455614661) (lf 16845438984) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315693613) (lf 1153012773199069192) (lf 7315693613) (lf 7315693613))) (node (node (lf 7822230220957885309060) (lf 3539327) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002839869819446395028) (lf 112163608428616) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5436448841) (lf 828747553519894548) (lf 5436448841) (lf 5436448841)) (node (lf 16980549875) (lf 1153018271159943182) (lf 16980549875) (lf 16980549875))) (node (node (lf 6510092313) (lf 963853888912908312) (lf 6510092313) (lf 6510092313)) (node (lf 1564861) (lf 783712100156768284) (lf 1564861) (lf 1564861)) (node (lf 1810635) (lf 1130538757541249062) (lf 1810635) (lf 1810635)) (node (lf 14020088513050138345532) (lf 8707745990788493377558) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 2617368583) (lf 3260711) (lf 9003074048749571244070) (lf 2617368583)) (node (lf 90673421184014633310388236) (lf 918844280247222307) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1663171) (lf 9371765743541136310324) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 16510050422) (lf 15638241445) (lf 15638241445))) (node (node (lf 95667109314694) (lf 3473751) (lf 130855037943876) (lf 95667109314694)) (node (lf 4362477615) (lf 15033172008) (lf 4362477615) (lf 4362477615)) (node (lf 1663051) (lf 1130500272888872972) (lf 1663051) (lf 1663051)) (node (lf 9298226494919463764140) (lf 8707745983091911983112) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 963853893275631750) (lf 13087653934) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 135802102669491) (lf 138552827412566) (lf 135802102669491) (lf 135802102669491)) (node (lf 14430150867) (lf 891797948437413910) (lf 14430150867) (lf 14430150867)) (node (lf 69826975162455) (lf 82473304375316) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 88255274414894044026257412) (lf 918820090991370268) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1548349) (lf 7896071240443822080028) (lf 1548349) (lf 1548349)) (node (lf 8389402717) (lf 1130533260654116912) (lf 8389402717) (lf 8389402717)) (node (lf 140204310388927) (lf 7231871364596804927524) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1122313) (lf 3424565) (lf 108863462883376) (lf 1122313)) (node (lf 130303739076749) (lf 1008923970718318659) (lf 130303739076749) (lf 130303739076749)) (node (lf 125908377247941) (lf 7822338327135587500096) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986798663) (lf 1130538762373087342) (lf 7986798663) (lf 7986798663))) (node (node (lf 1220629) (lf 3309923) (lf 17181491270) (lf 1220629)) (node (lf 16308953267) (lf 105564793733166) (lf 16308953267) (lf 16308953267)) (node (lf 100344237589254090412032012) (lf 1130484879860072462) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449976937) (lf 9003074032256896827400) (lf 7449976937) (lf 7449976937))) (node (node (lf 101715094462613) (lf 13691805772) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653868811560468630) (lf 918817891967893528) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510330671253) (lf 882795697320525860) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204310323415) (lf 1153022669609173012) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 100617059360903) (lf 107215269134376) (lf 100617059360903) (lf 100617059360903)) (node (lf 12685058205) (lf 954858784151683112) (lf 12685058205) (lf 12685058205)) (node (lf 14832738461) (lf 1130537659237564472) (lf 14832738461) (lf 14832738461)) (node (lf 1157564759124213952) (lf 8707691955289546227748) (lf 1157564759124213952) (lf 1157564759124213952)))))))
set_option maxRecDepth 524288 in
private def p38069 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4aec63283f118614aee1f383e107c630da0b2c5c10b7610a43f2416182ca00640b052198ee6486295cc1cb0092079295bc393070a0e3c5d152b581e204d2370c5ef0c251b7637086290db94ace2a785f10a514ac6496886b922621aa957c6750d3d4ab63c28586a55708e415352a98cd607b2953c5790bad0d8e3d486e924610d7e1b1835f07b94a962138374a54703c40af52a18c4e18a437b529fa15a42c437f90aea527443c88586ff2219458615387a922c1219e9498866a53b198c8d741db838600d412c81daa53703c409d529982620cf294bc0a701bd4a5605380d2a4bf0ef492f8924a52724a449b5289823e4a22948c7fd0c3114162118504a51f038c12180a70511186e22d85ef0be2122a30cc61b0b761862946c93f113f0ef4455889ea51724e4444c91f11114a262fd9140834b06440d247dd8fba4a1e21186f6a50b06540c880d0a50715843975281814e038293fc7db0de949f60e78243005149ee54b81b1155949e61a581faa4ef108c222527588aa019c24a527390aa24564858914a4e30bdc1ee526f878a0f5c140526d809e04da935c1cd0d22190a934c6fb1039499e045885190a24996491881ea4c71bec4814dff84820b1a6a8cdff061a354246bc91f11ad454e3d39152a4c32acc0d78ad4a4bf24d444b525d881e10d292dc3e70f7549662ef87b888df114c2375257924222da92ac5c30baa1482929c34b182d2f660e181da96df2f640d98b6e8f771e9c3dd525180d60262927c19915653d760ba816f02f63d72926c1af1545492e16386f88f731e9c3dc52499556053c55052479a9a05d40b58cc100d635a2922c7a707da1eea920c7b32481490e229864b096e11ba134c26907b9490639285d6a47f0c34326803903b948f60e28063069207e4447c39710b62484447523b81e204da06cc4e10bba13fa06ac0d5001e036291cc5f708ea148291bc4250f621da43f987e4a46b0fc436387bea45f1814917450584820ba416645018a0216d428252338bb6182a918c5e90d82454a917c7b10fea1f3621287e6889f17f43e6413f8f5e1f2c3e687230cc2190a09cc139002204fa226c1cb008619a419681ea8143113c1df844c813f0284006809ea45b013c2424807803e006407048058016201c402522b8d6213ba914c0ab0a12034a912c0792449489e8a588f0a3230ba48c8522588ba169434984a6a44710ac3f452218cba120a90fc65f0d49487632681daa43707341b2820aa43310a43f152178aee15f42eb52158d16082a909c1cd0d160822908c2ff07b9483e2fb8524a41b1d443cf520b85ee0dda904c04f027522468f98890a40f248448147e98f621fa2449c90b1125481622d81cb00a200a2901c55f0bad480626091eca3ff198c28c848aa3fb14442a94917a3f21a7a406c80d122d47ee6978d2b0bad47e68f98904a3ef19ac0288486a3eb23bc45951f3924621428f8c38316ed47be26291ed8d12479a42cc0f307b920464088858815f065405751eb85660ab41ee51e9815a0382250c45d0941479e22e84a2a3cb1a3c34b82c8a3c311748f0515f864619a43938756908b205442248cfa2be233a8f1c6ab0de9478634b84a2a3bf1a54105420d839a08328eec0f102b9476e2a78612a28717d48a151d98806068a8ebc11b025600a20d1c5fb034547562fb8584a3a71a4c8e8c45d094d473e22e8697094d46ee0c891baa39b073434b820ca39717c42a78520923722c4415c91b105547261fd844aa38f17ec093858ca37306448dc48cb926a232a419c90b106522562f88520910722541cd48199032220a8e2c7af0f99470e49188aea3831a5c10548db926a236a40ac815119d46fe494886691c323dc4704813902623728dec8e111ee22328d8c191236146ee2ff91b987f206928dbc8b311de215a8dac3f7230d45162ff9144a36318048d847e38f621f8a8d9c19501c146c620381a4a35f1aac36c51ad92661c628d5c87f123e24aa8d4c68d0de9469e12082c8a34b18cc31c86f4a347189c31486f4a343205c497519f8dd2464c8cec71b126724cc49a890ca3371ea43749199a2ea1b0c49691978e32244640a8910a2eb0fbc8ba5195a29624928c9c7a90dd21f4a8c8c3f70889463e1d49148a31b0dfc8c5c3d105a146260e781d107b9461e1208286915b216c49088aca30b0f0c168518389d6175a8c0c7af080a1b543e751678f4e459a8bfc0690136003c070517d80e203828b4c40d22d120e64948838a2f745bc21a487d925221f28bcc45f08c2175a8a8c55d0b311c768a8871ca2ef1b0c13051758bda1b0c3df517385ee45c612083fd07b945be49388a4a2db0ffc0929140a2d706940d083ff027545a617a8356a2cf17b43de5165825a063a8b1c66709111bf642786fb9242216a073c6fb0c621bf2072c0e5002e039a47cc93f086a22a640c88a890f3206443c47d78f521f5a401c80311f218928b0d15b0fad457e489893aa2bb055c0c6515b927621d64898874a2b304b40c4486f926a21ba8abc0f1005145562af8586a2a71c643df9151921e249e4948926a29f01a40704841926a21028a6c93d108f23dc423514b926a24ca40dc9331276206c40a8925119e1efc2da8538a2930fd4222514787fa0a0a8a2c191019a450e20181a4902f205c41e41a38322049c0d151418322068a89fc4e90a3d44f635a83d70bad) (ReplayFast.packedGroup 6 0x26a9a7d1a326214cae3fe80a0a6471a148f1530d8fe21862806c70b20194c0e804852d1e554b762fa81a0a59714b42958f2ea5934b247f882171fc94b2610f82311fb548d615b92318d2208225d7c64b255d2dce5d781af16e548763c880a0a3331a5c25251778d121292134c66104d1206e3d3881aa2eb45e49954823896a208a8b5c7a7246145a60c8916aa27b1e9c8cc40918cee024249ac059261924a63da913c92470fc48bb492188b64d3a48fc03f012d244e03480969203015499148ff80b24b7247ec45b259522ee03388ba91ef115496448f580ce4c0a477c1c3243923b63d3923481b3150406c47c18f4e1f020efc1c303bd07760e181dc88db114c236447388a611ca475c38322d107f60e281fc83ef07140fb449588aa12520fcc1c503f11f663d487d88fab1ea43ea47d38f521f4a455c7a722e91ef63d387bc8f7f1e9c3df48499156212241fc8ab107d226647b8898918f23dc47a48a191ee231a407c8a1101d20964508824901723bc405484d91de2132416c8ef1059231648988c490ff247c43f4831925220c2417c929105d20264948808918324a4460489b926a226a077c93501dd221649a88849053248c414480192422002312c9010c4923a647f862491cf23f431245b991da16e2472c8e70b71238e47485b89137238c2dc489991d616e2418c8e50b710ef644d83bc905f22641de40ef905e03ba404c83101dd002e404800a90032004005480b9016002a407c80f00154d5631c86d8a5f7064497d53538d1e127a970c06725c14afe22e92bea553072c95452838f664a0a0edc65103b548ae22f922a889f1ebc227523f845648fa916c45b2459464621191908f9b1ec43e651ff88b647fa910c45b2441486e03b921aa6a31a2c90f51438322450a07ec19301f91cbe3d9872e849b073c12647e18f621f823f2c7b10fc91f9e3d887e6841307341044207839a081a277c45f09dd067e0c8819e834306440d041a78322069a0f6c1cb03d907ae0e581ea83cf072c0f341e9839607a2102c1cd0409121622d84848917116c24546b58f6a1ad23e5c7af0f951f263d787c88f8f1ebc3e344a588ba1292180c1d1060115a6230856883cb072c0f247cf8f5e1f3a8b3c3f322cd121e22d84868907116c24151df80ee477a98bc693262d4b7e03b92dea39b01ec8e651f788b647da8c0c5fd23014d3e2898486a69b0f441e58376a69700a431a8208a693157c2d3534780d601040be8096a4c701ac04b41fb8cee071493181faa68b0c941ee428b80da073415a8208850b0a141e1828aa687130c8f3534180de474299fc06f01354cf634991e6894f1174253533b80de481e34791e6a2e71aac36b485b8cea216c90392ae8653198c194489d884e45ca41ec83d077a23dc44e53398d221bd299bc06d25d14bc610f92f0916f16f42d3485b838a115442d88b703f612541a2858f02c54cd6275852486b70d6c1ee53338c0e488a998c68d0d56190a997c06d012d23762dc88dd0b31024610f809124c7498c34f532d812e003c07151df839a0dcc8ef4367839a0d9c34a820684170734105820906b647aa974c1cd25d1235649488d4a65749042eb80f90ad14ca613d82f0a64f01ec8e752a781ea175a2bfc57f254d11c62298470a64b07140fd52f1838a19dc97851c1839a47022d7c1c50b5d237646e891f11cd47061b291c0a64719dc96e532180ea474298fc8f30c154c7632492aea5d31a54974527f8d5649fa356c6ad0bad4c6e93480868b3b168c2ce53198d1212a48f3531788ba01e42d284a4a62b17dc2c353138d12128e22e806f09454c4634286a4a61f194c2b7873aa61b08741a5888f0121225e49a889707794c2e15883dca5bb071410c92dca613033409b53078cb2023a982c6390df14c0e1a492e091f7117434484c90945218e0e691c08ecf1d9c47d8862a6031de41bd521582fa02722c6c1cd242916262c485bd0b194bfe0208096a5fb1de42d6448988b6122297dc5fb03414be631486f8a5ef0f4416352f587860b1a978c34903f50ca622d804b25e10c7e194831f07b902460e2809082a303ac0a852d58c6a18dc01448bb88aa0d4496492e125aa22ea979c45d0cb2012c26092f18a3a121a28dc51b0a1a175a2cec59d0bad4bbe0ad818ca5db1aac975c6f506e31da4321436b86d60dc41ee491d89821a9247dc8a112391f1649188fb0c4909a636b86db0f8a09a2459c1cd0415203640688b2894f1de42535279915e0222048c68124f1023e35586da8003023c0008090a5d30d9c10552e788a600cc23852e58d561be21ccc4330731499612483dc915f499445752e3838a1a041a881faa5c3071434181faa5bf1a2c90d52dd852607e296dc28d01d14b6615e80e4a5af242434f426784ee099c1ee52d591de2182969c5c70a3d4b46323869e8b5f0a540fc45ad8b5a17142d752cf80f64782966c55f0b554b2e39186670c85458e22d916292170d4448552c98cfe164c24a4823a55e016c484808d06fb23bc411437b86f60f241be52c7807e4a5291fc1c3247d242e0e2890aa58b0a3407352c3802200340ae52c1801a057a485c67700c607ea24fc45d093d20d64858834a57f01d425143438ee21dcc0b0433f86860f0419f52bd8bde4aee3018612a38301ec8e04919824e17ec2c346e18a9e1b823b2c6250eca23ec491891898cb)) (q (ReplayFast.packedGroup 6 0x4de429254d1825a0cf2a67c6eb235953361d780a0a9971ff4a64c5530c31531e5b78aa49037206c3eb54c5925e530e463860aa97f52fc4464bc785ba2f1aa5fc84727b303740d551dd884a3f2e3f9844a9f9301e48ee4b6f82d22dbc0da81ad03662afc5a28b31228a17d48a18fc9167e3f2c169827b05d22c049ec8b490fea18529ecc41b0bea1bac3fe8617238a14f45a386c1235b46b43eb4fcb835a2afc0da8b45228605a45b785f5016245140d98b311f9252bc5a4841f167e154c27086e90a86185c3fd87d7168e24dc2f486c11182140a7e4c6050c064f64a5f94c102c22d0c5a48b230ec22cfc2a986e90a863f2c7e493ab8d1a4eaaa60c421074a1112a5fcb49167e0ba407385530dd20394580854301ba3d2aa5ec1b315492dbe1fb840316de06bc0d68ba6a97710841d28448a9731a4c24f48cf919e14daa5bc7fd089521164228538a96b46ac18c54b38fae233c29c54b18abe160aa57c4250fea112aa55c7fd295552b60989140a9570eac05054a9a32a1ef2450c8a11279529e3a587caa94b226449e54a391ae15c2a50c7490f95527e211844aa93b17d49c2549b8ec21f52a4cc7fd2921525e3018614a92b0fa42f180b72927043c0cd54918bde1852422c8450355523e43c88d0a91b238449e548b8d26128aa44c8a1125d521e7a681a91f99521649688c50a05520e027935aa29310841ce9148a90301340f24f05874a4caa740ce811e0a08a4786547f8cbe079aa3ec5f5237151ee2fa81a4a8f301e4250547788420e8c22454758cae5002a39c17d254551c632f946f808607a29b7c4c926dd2246a0e830f112143ae32d865d21d551b602a808690a305e49ff88510001455e0389156a8d71a0c0fc5469a4ce5002a33c0f30601519601892672885518e16180e8877b0a9c43a83bca8c3011c069545f8c0a1f92a2ec075240d516e342921ea72315bc9c85459902a238a47ac8f50692223a918c0732461515e33b869ea8ab037454e54538296201214ec64d006219dc02a881f103a47cc37d88ef03ba2404294932505ea0fa414c829d28a3225c4328260a60b18cc982544f809207a2a26c66903cd512e21d83dc923b197448e54378cd650daa14c04d2851512600681ea8e4f1c9c1804399845e05a41cc53dd8cd601449ee5447809a19a419b81eaa88b012c24254438c9a5002a20c66b00a2122aa1fc0ab24550236019808ca87b19c434f543b805a01540455439865a07aaa1bc05109114b5e1be92d6a86b0a7c2945433897e2482a18c44305e150be32e84cb12414dce02793729243012c490542d88e211bc2f1855d2857140c46288e28b5f19f42d754298cbe509e19581eaa84b19f447f541d861e5072a11c07923d95086278941f8cae11baa07c689281d504e33e802d2825507632a81dca6cb195c9b2541b89961a92a0cc4e90d69505e17b8378912322441cb53e189524f82105c07b0415505633e805928270a7c0459411a4d207e2a07c4c5257d038e15a80e2a81b1a24352540b80ee4f7aa04c4c50d49501e2608486a80b1a5c104540387fe067aa00c03504a62f629ffc03b061a07729fec8d711c94fee33481eaa7d300f425693e903b94fe62dd85aaa7ef189c8f353f58c4e07a29f9c3fd230d4fc60aa80fca7df01ac9f6c18101394fae32f81e8a7d347cc48292aea7cf171430953e5861a48fc448839aa7c7010c14253e18cae2f648db8470a7bf1a2c32f93dd916608240f5889d03d14f6e33581eaa7b32d0c0a38aa4a7af0fdc22283cb050d4f5694687d8801720ac00553d3808a133404d53d18cd607a29e7c27303d14f360358181012d4f2e02181e4922f48fc3268916a79301bc264809a91f701bc47d53c7808a133c04d4c1987020dec1a48c18a78b04941ff85ff22814f0e03492808a5319dc11081f88a47148c2df8528a7331bec9e092e1003e4e629e0c68300ce1bec96d81f8a4630b0c9185383a7063e6a9dfc73f0c8509be1d18444849b0f7413786af04994ef627886d6a777108422353b985ee0ce29dbc69504114ed61248642a76719843d153b18ea21d3c24553af8b02122a9d6c6310dad0936054824ca7271e2c30c53038ea2160a48dc68525c9193e32780a3006e095c05d891b08dd3cbe2e285849e573cac9c993031e5e13248044f2f9e5e3caa9bac42907b93cbe7979375201d4eae8d28782a75317cc3e34f2f80de403c9d48f2d0e0a4e9479752f180c64bc29d4c06f201e14bc8e8868f20294e9e2118448a74b1a3c8e853a38bde16129d0c5ef0bad4e7e0a68804a73b192c34f539b8be2147a9ccc34502c54e5e09080fca72b192434f535f806e4d7a9c9c52d201d4e463298470a71f0a4c0fc538d877e0dfa9c5c045271319742435387836206dc55f8b31270b0fe48a05303a6063caa9c1c593202d4e06036809aa6ff073434888b300524df617e80fca5934b247fe8fdd04363faa9bdc5ff03414de62e38612a6ef01b491a53758a5a4022981d3712606403c2968f9983523e629b9c58122c54dc603784a0a6df01bc8bb536d8d161a929b5c4eb015d4da66c08d830bad4636213918ca6cf202c430536589ee11ba9b1c6590d494d86035815ea6074d84981900ea6c301ac250405f80be0a4c33b81f8a03b1c44384901ca6bf13dc921535d8f461c8c3d0535b8cc6121a9acc6850d4a1fc48d1535780d6) (q (ReplayFast.packedGroup 6 0x3fc8d880b107f22b5c171957916461fe4a3b50afa9ca0fe43d387b7075e2d1457685df0d860fc43df8925125a21acade8b0108360b6411c955d112e0974058819f237604942ac86dd167e2c4c2a58305215d56f65a285df15da0fc436187bf124a452c1d794e507f2108c22487f32a4a2d22ab6d56d0fea555430c85f10aa5531e3fa83fb0be6531c3e5556daada2d22adbc4212b6955b6150956d084256dc150956d2b7a25cc5768abf2a5622aaadecb472b770fec3fd9476aadb2c8c374956cab73108cadbc3f92b6b0ebc3fe8448ab630ebcab1556d92e60a84ad8956cab170fec8e2556d95da56d4ad08937237e21f44938b012ada2afc1fc85f528fa4504058958b01fe0494589957915ad55b621183ef11562d1c1fd85f30ff647143e584492b4e1adc3988381162655b456b55b585a64caaad9c7fd0c2956c64b98aed2b6203745dc8b42ab630b6420f86032b621fecad08b47126e1b0c1f88927235a1efc29e85d90c2556c630a86190bea17cc29e8abf227a2d1aad7c41f22c156b62de85aa9773107c3b08bb8ab5717d4ad4c7f52b3d569e1fa83a90891569611c80dd054d54dea9b892aab471bacad0c41f0fad567e3028614ab3b10943f7844890371ba440d559b824a067aaccc6c10a9646b2acac6c52b29565e33281e8ab2b152cac1484588361bb427080dd1089564e20d82390dda138406e948f854e523c29c559187de525439b883f1262556aac7c0dd1e7956363fd91c4ab1717d41fc8aed0d8655f43fd8b46ab1317a43df558784725142ac2c7290ad1560e16c94ceab031caca33556b87ea11228a6d28b0fb12ee60a787d9171b45340d542a192e60a843fc87fd0fe62e340da8b44976f02c4ab54bb5912e219412e4b8d971a2edc5da8bb92af70fc42ef95738d862a9620f953e85432b5c4b98aed05c62a94ab983f9297655ec1508b22aaff106c06e86ed09c2150c42242a187f20694abe914101fe02c41c681452af20a845808b13084621ce1d584488543105c11c81f110e60a82abec6b70d8647145a342a181ba0a82439c87110e646fc444955d076a0d4aabdc1b50bea2d12abcc3e905ea0e140ea831510d2098aabbc66503cd55d63b987e4aae72a940d68abeaae3211c43b51aba3560c5a8d0d55b2342066aab7c5ef292d55b617181d504ba0eec18b556b81fe067aab4c8ab2acf24948a59565883253b2ab1c3f9089155861dc94ec90db21b440b819aaabf19a433287ceaabb08e416c8260aab71b1c2f487c0aab3101c8e255578d865502aaac6050fe21852aa9c5e911d9554620381a290d321fc434554f8aa2403aaa6c5470c15552e07f8572aa93138428155478c06185aaa2c7f7294d550e330808eaa83104ca8e553f8f7e54f6a8f8924aa7703fca8255398c0a1fa2a9bc8d70ae94a960ff92a48fab104c3ea5535871e4972a99c6ab0cc21b5a137c42104dd4cae1d7932aaa6324f446385410c1554be1f687370f7954b61fb94e329992f1e1fb87f929c525ce5e38973166154ae4929529a2965492a93c4e11135549620f94ec92e706bc4b98abeaa370e3ca8d5523886a228ca8fd14b29d9545e3a49510aa2b171c29244f389e615c2a7dc5250a425366331848896df22644974973835e100ca8985f5297a4504a8f81252a2a25cc59182f50706545ca6c8b4692e706bc5b79513297a547c20185f5228204948ec8b412a2a45144b9897729f603fc208952305e652f40ab8b3f0bc60f840c6806d15ae4a941c78b0105b653645a3917b0f79548ea8a952315ad545639895152a222d1aa91c38f07c20c6443e88a52a370b9c21a5513836e2d125b7d513036e2dbc5a24bd585ea54125b7d513297a544c0d78b6f2a360bd4a8f83ad17a9548640f8088aa3f100c2fa9141024a2c4aa8dc3ad2a3545be21a916f0f7d546ea8981af2a362afc5a3840329b1547637491acaa370e04a8a9516aa331b043dd5517957e2c4c201914523b217d48a08b3f168203fc2f194b4aa2b2afc58991d90e6e2d02a89cbc71661544620287f70be61f2aa87c7bf2a1b522427e550b8ec20d5ca84d28b0fa953663fb94d8aa0f138427e55058e6e52d2a81c12d0b0d24ce4998712aa0317d4a7d54ff8c0a1fb430a54fd8d8213f2a7dd1432282011c0608117005152d61f694b50f7953e63338486a9ef1a4410354f5924a232c29c54eb8bea45025d3c07305992dbe5e38b6f174e52f41d38b22974f53ac5d354f3a2961f5aa78c56301f953be109902ea9db1ba43eb54eb874e31caa63c4250c0a11243c487e4978f531c5e38b4929d310943f994dea9cf1c743dc54df87ee536e1d78448a32f10941fb87ef29c6112a5e3d4c707ee536ca6f9191178e0b4c8cb87f929c653965a281b1157d538e8d8860104f647128cbcb45083e06c45808b47157e1bac8a287d7167e24ec2a586c1232d2f1e8c88b0101421fe420f86eb0fae24dc4938b450362538c5e394e5168e1b0459f54e581421fe45a28b4707ee11141e485df24b21efc39883ed29c22c4a5f4c66503d52f1e3758be917ce152c3608bc72359538e0d89145157d5386092833ca9bf0ebca63549f87ee0ba4a4f54dd8abe16a21aac1f106a9536ea6387fd083e0ebc1fb9477014246441698b0115ae2c8c37581f10fae24ec43a80dd055153662f991c50daa5322a6bc5f3292d53562708538a9a7) (ReplayFast.packedGroup 6 0x582c05a804f100204046a34005800a015405d84f91b75581611286512802215c1be88531056095ca34943b000a02ec27c960b1a363874260945cabfb286411286512802215c1be8e7513a200ac0ca91ef2bfa51a4a1d805b00b2518e68b94631b4957f611286512802215c1be802b1c42016c25780871c12013c6a48e6302f21e5c6f8534b8f22398a70dce21096638f26ddcd1b28ba3872624c7971b2d28669a5825700fe0f141eb8287143257fc5664a1984ae27441e283d7050e17540c985c30ba20654902804d0cbe51fc2938e1b143257e43e7858b2bfa08646d18d3b1b7613ec2b78c48abfb2fd43608bf69433095c6cf8de90432286270dc257078a0f4c1c0822f1c354d2e12b89d1078a0f5c14385d50326170c1e9819526960e041178d85240a0134a3f85271c370cf45fa879109f6386aa0dc19528c54d2e73a8685078a0f5c1438193032a48c44598d85240a51fc9a883a10952343c6f4864f89f6193a61ac56f062630d273ac7031cad36ce1b292c29b1b064c0b4817902da35ec6aa836502b9349e02c85ae82a3015c0b68150943313ec5fa4a0d81d247ea4e8c3c507ae0a1c50b89d1078a0f5c1438193079a065450c8d27141a0b240e6802919e6256a506ccf3032606545068d8d1cea0a546d981cd26953636506819501d2064c0ca924b039a00a422d960499e73634afe8cf29a4f28644e883c507ae0a1c2ea8193079a170c0ca852708b600a40e682c91bba492c5068d8d1a4e33ca6c6c25304ae3632925d24b052e0a4c6db524b8baa172c2e185d11a0e0a548fd4ddd832a03a250cc9d1078a0f5c14385d503260f342e181951bba33746f08d7714320964293845b005207341648d9b141a0a7c0748d0a93a30f141eb82870baa064c2e1819513a2377466e924b1aee096450c85250a4e116c01481cd1b3618dc31789ef042a506c6ec4a199aee09640c98195143213e427d8dd11b92116c01481cd0c5e366c24384cd1952084c4f7524b878a0f5c1438a169c53368c1498d129a4f33646678cd7052609545064a178326065450b49d19a4e0f141eb8287032606544e8825504ae285c66b4cc587ae0f349254a1fa4d2022a50bc1e9039618b401449d1878a0f5c1438d27198a170c2ea85271432064c1e281910b86065471480290c6a18ec4e886f50d82288c8e287ef0fda285c0de8a1e9c530f140c885c30c6e18f44e786f50d8228848e287ef0fda38a45094a198326065450c8a1b0051582eb0584f909ea338ab05cce909f63812b04c193032a581e4f789f10051581650d80dd1a2613ec6675601a5b6133caffd5ff041e089465255ff9ae6086465052dba5b6089c10d8d72a5b736241078dae998b0f141eb8287198a4b6a9c7c1b114394b6e0ca819308b600a431e863707ae0f3437c8e67a3660b1a714c1bd1439349e1e283d7050e33140c9819519e636cc693802903963634129820f13dd38463c887e49a4f0f141eb8287198a36cc679819508b611747088e29006e1a0c0338e671b1a094c32b820f17b2349c4274e678c5a07a2693c6fb271e07e496d8d26998b17540c985c3032a0734014845b0c5a149caff8cf3198a07a46c64e4580b619d432592d70115331622d8e110c5a1a441298a1b09ee3914b008e672c0a089435284d11989581612989f0ac03089c4f855ff8b86175422d85272c02095450d96072bfe170c2ea845b0a4e095450d9607078a1b04b028cfaac0f095422d83c50b8613ec3868e0d0d82386cb02ca230f221f3ab00c62d08b6580412b8a1b09f607a46bf56038e1a3832b00c1e919ad57fe3868cee941b064c0ca8a0d141600a2afec25519ad57ee34b807b27b957e619681e6abef198c3308582abeb1ed435885d6abe746c402395c8abe306f40df8a96866f0cdcaef55ef848e0b32af6c45b08be147a3a9c5dd2a911d163a287530c85237e40a88dea2c310748b055eb8cce4dcc24480c9034d098e2e685c70b55097e13183b704bd52f60d88abc92e717ecaf542a192e652f415055eb8fee1d24af34aed8f4e2bb2150c2a1166157a62fa8614abcf101c3e55529aa5222faa89c2d9212f1bac84b4b8d883e2e324b9c2a112e6544c59855598c025562ae4c6012b912d1e1f182d7168d5796755901b04423f9aaf1c6610db2578631c8756abbf19a40f655cd8c025732aeec42b059f1dc430387e485970b3c1e582caab8f049c97d559b87fe566a476c5dd298a23b25a3c23904c125ce150897316612d062ae84e111312afe2ae889a92e70a8455f89730bea55545a445038bc6140a576cb6f0f7d25ce150897315da2d1c5a05557824e16125a3c53d05ca555cae38b46968325cc57695cf162610442fa86130c3217143fb8b470d8653b449b8927248a1cc439b89191681576e36182e52a8157660ac818cabaf0b9436295d58a865502ae9c6050fe2574621587e6ab9f17d48b655cd824a5722ae5c7f70c31185e2f986050fda185aae4c4072281571e3fb8abf2992571620391b10a2e113aae1c8a10a050a9e37782a6957f2afc0d78b30ab8310943fa95a6ab1b17ccac655bf884a56d2ab6c695040d42be058819e86331cdc18c40fd8ace03f2150c2a112e655b485751618dd64582adec0a12afb108c17554e5875e4e1e3fc8448a15f42bca7283f915da2d1c30093870ff255f29c3d4e5168a18049c381251626)))) (q (q (ReplayFast.packedGroup 6 0x383427b93651b1201346a68199158151d639f87caa6cb12e49b2947480170014355877b123a33bc0ca819308ba48040e680291baa0f5c1e28663240a0a046c481c304a61b6c0278d4d198233bc015819109e211e4240945d1a462bc455a895900aa028c05c8105001524769008399000a590c32c845d0d5649ac34b85d50b860f4c2e88863123a1db4290872f0e7e1b5ab23c1cd2c6d591670484b91c79590e1cc8e3d1baa1c2472b56418f1e16aa900d201197558de32c83d30ba21aac32187950f1e1cba900cdd5240208646d55213811649a42d7520199d6484c98c9200ac431c24702531b80b24c6c2d752019baa0e649098689000a196422e85d507ae0f142e183d30ba2480429096210d561b6c36b82810396190c39f872f0f161f2ab10c02d1b560164045881d0df616bc72b5365a36e4d92a07cda91b4635cc27b8253188d48069009212a8131a2448e521387321dec6ea83d703260f140ca8cef198239046d782192426383490282811b12094c566521380b2086401684f70972022c40f881d23861bec237861d11fe07e4b108d2287331dec1cc8e4e97ff08bc6fa4bf99b6635a21ccccbb1baa0e641eb92eb079a0b340ca8193078a484c14092052c7e17542e585c30ba22fe4337868b0d121a1c92596410fd20864b1b8c050dd247ea5fcd40f1baa0e641eb92eb079a0b340ca8193078a484c14092052c7e072c00286590322170c2e894090412492cb21802903c201342c29641043201645df8bf901162ffc40e810f0df6353ca128cfcac87492c4fa82192c8336dc6d2963d8a6a341aa07c19503260f141eb9213050248140028659095250346584399878a0f5c909828125d60f341cc84a926a220861648ddc8733503c0ca8193078a0f5c9098281240a58fc9758dd5079a3774164868b11660d14b20839900b638821ccc5d10b86160c704868b2c7a2084449881f2386396cb1d94292c1e0e646f856418d1622cc0c985cb079a0f4c2e887950f0e511c1bc85a7031e057ab1fc02d0066338ab1ec08b011208bc0b78d65243637c2909d2eb2425310662081b1179d484e8d98dd507ae0f34166963d2426492ab1ecae505c62b3ab1dd3911a9158e6112822f1af558de02a88ff10c20df48f78cb1011558d68d99633859a0822b16c3c507a61a2ca3f8a1711661d2c026962b87420cf2975c0050d564bacb16962aac6300c40168cd6aaeb1bd43f59574ac5b1964b1686d8ac5f1fac37a562d8d0a0f142e583cd0b861bd43f587cb0f0e1f92a3ac22528e958ae3bd8e4e866f013419b52eb8ef64bac72756298d0a1bd2975c685000a1aac2e583cd25d658642e88685078a0f5c14080050cca072c35583d30f221cbc32186f51baa1fcc4aa82e712e14bae34280050d560f141eb82810cca06540c992050b860f4c2e8878f0f0e160c97581eb067a583c37a818d0ee21dcc0b352eb8d0a072c00a92eaac4f32ec658ce09095e38823bdc00507ae064c1e281950ef64b5cb138cb1240a0a04b094cb18952481c6588cb589763822658ccb5095a32c2b13ccbb0ef6589625e8e3cac3b02dc57256038e0e38523bdc77b25af37543838e569c8b1c1c716477b800a375465d961d1c8a1dec0ca8193240a382432581cb04661a6c710845d0d1e481c014927f2c06013472f8df11a9219cc0bc92d700011dee35586650396172c1e68e2108ba1a3c32191d10dea1dec3f24e45ac3a06540c992051c1232ec6ea8ceb046600b4722561dac3a33aab11cce32c27198cb09561d99763754b0e8d84ac430a346ee561f8e221c1c723561d84665194383805900aa395c6d5941b1a3d586e346927eac331f9437a5443844e510ab0bc4790051580e002866503961aac1e985d12c061364347864324fe1e4c3975615809e4ad2b09c511011d39f673e86910d1a36f273ece7d0d2a36dab08c05b0929583e0c98191009a04dab06c6ab24d5581610a8d76ac07116c22e84d8abfb0d940b391c10b4d50063318e10a69718c436d52d58c9619346e480511aed39d6339869e9c2314442434dbb8a421b6a67bc193032a4b5264dc7691c221cba61acd0b0a6a37825e6c5351a1527464e88dcc9433134435249d19ba214b468546518696301a002c0051ba9193e93c846e816b13dc57740059ca627441e283d7050e17542e18005016a095c32780450a4e28645e6865109a2580a5e6c25709f62bba50cc5c3008a175429380b5008a095c2a98651ac162bba327c005197502e605180ba816b326c0228043008233cc3868cef016a1e4467d40b599a2335c67183c50b860f4c2e88cf70682162c61a400599d639d44e88005016a194405c8a18820346cc69140b980b6115412b802b01461c343278e0d00a2013c6c48d4d038608940ed884f10a6215c400882b06fa02e408080868c9f12bc32746518ca21c3471246518d1e479c25484bf0ca228668d9870d1a4519463279602816b001405a84f90e1a390205ac5d50b86149412b83c507ae0a1c577400584ae39d44e8802b078a0f5c14385d50322170c1e98a1903a6070c32882252802213c42b837d269657f4292800508aa016ca348087095e12cc7028e4b009e0d046a38313179a30cc05a8101100100162ea85c30a4a0894328940110ae0df4429882b109e070c12b802b078a0f5c143960509520014043802b03222bbc55a895909f2) (q (ReplayFast.packedGroup 6 0x2d434888b31c9e26e634886ab0b960f3432c95750dad04163838cf4816b28b46ea80b51c8e1c1c72040b5801611b40e68a5f000a064c0ca80b50cca010c0f58cf7005222cc22e91491372278427b810493c3117453049b98baa170c290819113c206bc52640b59baa002c2368a2d179217542e181cd14be14841eb83c5050226e405a96211c2929865308e009793093c50b8be71791285e0218a1697e733bc1298d8897cf26e4129901c979333a4129900e917b22f46714a598d164d8a517c3a702b61de41bc4a2d87ae0f34236868b2c6927c60d88a58904b01040c4446da36611b23bdc5d50b96170c2e88ce504a64da2236c3c507ae1dec140846d0016375400283cd058e27c4412924b12364b6c4e9825313fe510c42b91f5145a4d7c7144a2d808a58224ffcd23052636ba4e9cd7305263412412cdd513e20f341eb82c7104a0f143bd8281001606444ff86371416274c12980b71b0228b49a1925493ff11b46ea89f1079a0f5c1638825078a1dec140800b14be28bc25489ff25b62fb41298d7f096e36224ffc5d50b96170c2e88acf23da27fa52fc193032a116c0228028945f37544f883d7104a0f143bd8281001617540c885cb0b86174429089e325b628bc26489ff93fe3692517d2db0baa172c2e185d123da503c4ffc20f26d127c61e683d7058e1dec6ea8cd9199e335c1078293159d24763f587ca904b11b48d9882507ae46cc2ea891d078a1dec140846d001637542e189f10a4222e45158253016927c61e683d7058e27c40c98195008a33dc014863d13fe1be49254a2b8a5a34124ffca2b2c0227ca4f8c193032a12ac45c804519ee00a431e86f92496282c12992ca93c72acc56c80b7159920861eb83cd104126e63888cee923b0f141eb877b050200142ea85c308b618b431d8dba917b094c6bf477b88da002c6ea80050baa0f5c0c983cd0b8606540e592050086148467b80290ef646cc1638825117a4b9492548bd945e13dc45cc52d1a2520962968cce8ef7117400583c503220f346728e0109ee27840cc81ad035e350c4dc8a4d03061112310c1cb008600a2236cda919d2002c6ea81930322170c2e8819508da086c10782171c82403c6f781cb240a010ca14844d005238146a38e4b0b1615bc0cc89e288db002c002819303220f340ca846d03961994021802903d627340d681af134e463c4ff446d99d2002c6ea83d703260f140ca8281201e094cb0381910082351c1ccc1991779040625682a081671bd43cb87e480170f5c1e681950732002c0598e1d25d6391c08082c901d214d468d41019baa0e643bd800b02021a2c97583d7079a58d2059c543016504160828ce4817f085c65640b399760e640058e1b001602cc05f8ce4820b14ac67a40bf8a5a46cc66740b3873202cc6ea80bf044a0f141eb81d30502064c0ca89ef17ea27c45f9961724a902fe00585d50b96170c2e881051baa0e643bd800b020217540c985c3032a481429080bf032a064c9028be7032a064c902821914be369205fc399032a064c90280b3005a37543bd800b0202016c31088b9117a470c4148825017202fc0458089043208bc0b4852b179211b42b581092c1e24725e4ce151792344a48ec91d1a7648c467e46218baa0e642e181950326481429080b31baa1dec0058101000a188411785d50732170c290800b17cf13546124bc9a462368a310c6211792172c1e6852b0a5a283435586850f2e1e3cb0c4a0d8baa0f5c2e583cd0b8617440ca82c914192f260ca8193240a297a530c52b1c29297e26a93508c43016c01686210432367c530881f01122f24458882b14bd2f260b48195032648146f4846f08da18742b596112c1e163c69f815f02da356a530c82914bf02e468792310a5637ea310c195032648146f481cb0322022c5fa8bc91406207c01491c3009a07842368d3f021e3032059c02d1baa0e64002877b0016040432c85d50326170c0ca824f04a6297c40f91c3016618849028521260e06540c99205142e0134530852b1bd638046a195f9272238c2530ce15123a37ec9c895f91cf518862ea85cb0b861744082c62126d102ce52f881f1baa094c0168399000a1dec0058101045e298408280b30c4314b48d98d04816714ac22a91c3049e00b42ea81930322170c0ca92050a424c1c70a846f0c42194c73d83370166353a082d1c304a6093c2ea81930322170c0ca8d81240a1484700845308de18843298e31066e350c059cbc901660412530cdd5045e0e6400585d50326170c0ca805b1b0248142908ad894bf3754129824f07321dec005810114be016c02c80571b4a36046af8a1725be01346f58d43045e05e40004a5f805a022c1718dd4923b36446fd94291a9d04062ea81930322170c0ca8cef19823904712802d0966115402d85430202094c6c481cb240a148426b8e0d17ce297c53080b3005201346a68105103e022c0448219045e05a40b68daf17f237d2082d1c3100a0414236410199de33047208e250a86016c259802d0baa064c0c885c3032a04046c481cb240a148426b8e0d17ce311c5308029009a07846a68c67020e043c04488af08d904062a1805b096600b4112808b103e20a405c810080170e643bd8dd5123a390400587091cd5002e6ea83990ef624746608e4119de06540c9845d24020734014802b0baa06442e1800b0a42) (ReplayFast.packedGroup 6 0x1bcb0b800d0306170c2e88d3f134e28aca6c844d0b0d585e50089d193a238842e585d50b86174462381a923f5311e29a8d1e93a334046238d5e81bf274406f962100d201b4037806b1aae35646808d5f0436585ab10c0df123e001250bc27f142d037eb0c8d8501be2744034806d00de01ac6808d571abe0854b0bcd691402311e29a8d6c81bf2744b0b80df2c42311c1b28d3a988f172c2e88d69042a311c6ab56218326172c2e8815d1ad208546ab92e910c616c206fc19302be35a410a8d5726ee35b48e78d5f01be081415a962081bf4ddc6b68d5f01be0a2cb1040df9abe35b40ca820101be588629a8d00ac2f064c3c7961702be1e5c6b8561980865802b0bc5cb0ba2585cb0485a6ac2f172c2e884c90b4d583e2218614ac131964a0649d193a2003401f80050082172c2e1960f08861854b04927aac1f01040c89609249b493454b560982d6352293dc19124f527464e880968733064c0ca8398ac0f0f142e186dd0db619843e54bf98326065431d863d005127462e589132c1201bc03689d102820f5c1e685d11456280416885a91b56581c68d8bf91c8d581e1eb83cd00da0b4403796070a5a30bab03cd171c5a2fe614f960e945728ac5fc96050a5a581c6d256059a4608546834a2b8b9617542e185d1201e28ac9b452db89620a8269dce4f042a36aa5fccda9042a3902516d2db1bb258146cd49d1ac120f5c1e68665089a07acb0081e9065609fc002806900da0b1c4e88a2d17f2515469d816b1a79583ea2a8147160d2fe65fc8d0aa48f1a3437c4a2d8b861744267858729b1274613f800500d201bc1e683d700da0b1c195844d0322170c2e8858b13a2491c500924b156e2c1454e8ce31459491e4e8800500d20f341eb806d058e2fe4a2a8d3ba48e05ac10d8d3a93a30014034806f13a1582604f809709a201b46d596092c02393c10d8dd4ac13361410a8e4eac0f389410a8d80ac0309d4acb53cd830236cc9e654398cd250e2a36c28d28d955d602d80330116207c40e85332386495ca169610a8db1bec0fc540f805a50ec051814b829620720fbc219052605cc1a4946d24d207daa02c4bb05411bf637e8bd8a6cb0f5c1e28191032a034406a804905054d7e25782a0a6870b4417552eb807e026a965c193032a073403d8028a4cf195c01e926717b148061418e7b8baa06442e1819501aa033c025851e81d30ad40744621832606543104e6fa87207ac311c32b0b0d052e0e286fb03f207dc311814b10012f9e1498b0281d3065403980e8939b06445f38191139938c60d68ac69c53374472385af1b5138462f683f30f7d37766f382191b8136ee6f082191b6d350e6ec84b51b9934fe005806f134d338e64f8c2e99a301eca0248a790d6229a64fc52f18cf14b47164c47a5d216aa617c5d50b96170c2e88d1b23f614ac68b4bf99a46086c6834be7835e06dc5634bc99792366c1198dae979308641108dd8977b17541eb85cb079a170c2e882cd159e03746858d1b23f6492c295807b1a2d29861178d9e949b49fc09f4a31835e2aea500c01b003a1a14b1b49f58d1e4b924f1c1a9193d27863558691079a0f4c32c964724d61db41bc49d5832225440d78970939b52f459c49b98542269e7048e4f095a38821ccc62d0c5e00a205acd910a6a3412005c663008a13347084005816a375400281cb039a4b6c4a94005801606444d38043008200141cc8cd7249e34da1ccc00b134e0f141eb80430502001456680411baa0e641298cd0873300141e283d70016269c02182811baa064467582530731001600589a70082010c0028dd5044e335c69b819913c1269e05a800b1baa064c0ca802912aa025c0c889510c5a06bc4b88cf7078a0f348c7826f03d622cc96d40058016269c52f8004934f02d46778dd507ae0f140e58013039a0a046c492db04a65822002c0b519de002c6ea8005137246cc69189a7139a278c1eb819303220f340ca8665008607ac67b802905ba0b9c4ea89db058e452445949e3a5b636243488223035237d490d8d6893c3002c6ea83d703260f140c8819512a20b8c0148ab500860a024e6c193078a0f340ca81991a9a0104014809705ce060c2228970934f02d4677800b2366348c00283d703260f340ca89cd033235340208cf700524b9416381a9035a22cc6b489a702b651ca4e6c0b519de002c6ea83d703260f140c88195139a00a402182811b12094c5de49b9816a33bc0058dd5000a26e48d983d7079a0b3405a8e6b1bba501469185351c4926e67358e0d07ae064c1e685c30ba206546d782c9052a26e496d82170cca010c0f58df5005211341958e6f0b1635342b78a309373064c0c88195177e27d401480410332353205ac0b50016375400283d7078a172c1e6865909a21a94342868b0d0e33dc16487e900863774140924b137230145f686e919ea094c6c849b987ae0f3416482e3185e1ba46c8820f1b6d11b63fc844a816b002c00285d50b8611b40e68a5f0a4202d434889e113c639044dc88b293c7002c23681cd14be278470280b50d2237540028193032a1a6c45989e30cca010c0f5802908ba38742568a0104620e846f74a0188ba134c5004a2d8ad60424b078d4693c727846748dd508da002c0e68a5f0baa170c29083d7078a0644140900f044e278a4f0cdd50e22001423685d50b86002c0e68a5f0a42))) (q (ReplayFast.packedGroup 6 0x144f38a2d2c4a393a516c07500f201ec0298089145a33bc6b48d231b5e27fca074a2d8112014c03d807900ea1c440a5cd1b1ac633a46d48a01005a028c149814a94030004a1d8c9e93cf0f34002807507ae01ec16380790112394c6cd8d0b1bb233746ac8dd1005a12f4a0a943b1bc22074355868f0df6242c6f286f70fb6379a4dcc51123ed02ce6d482931a35022672980b31372356c5e48a0113c2001403d89b91ab6280433289e1000a00340f4824f13ce07ac196832b179201cc03b8053003a02241198d4d19de35a4691802f02da028c7128665078a170c1e985d10a6a14b47358e410d561a44935872f24fe1f2c36b84f10a2202ec65888292a4102264dc8d5b179228044f0800500e6199400681e9049e279c0f5832d065601dc029801d078a170c1e985d11a8637346858d3d19ba35640518535005e05b46f080890d561a44935881f0e5e49fc41487cb277a02ea500ca011bb208b46bb4a01846608946c449e793ce08d41198dc493cf2ffc6ec49b98cb226e40e589e1000a00744f3868725da037c65d8a01145a37841178dfa945b037c4dc89e11976280400289e300f629840398535145929866e6822f1bd528b6687822f1a1528063c789e793ce037c4dc89e11976001403b807900e2278c5008dbb145a14d46e682191b4928b668582191a0d279e4f380df19761a2c4f187971bb9279e4dc89e1000a003432c81eb01be32ec4f3879714020e846ee83d7079a01cc166820693cf19644dc89e1000a00340f5801d01be32ec0e583d7079a0f4c2e8837913c601cc10382cd0d56190c3a1872e93c7278c5308d9a93c7086410e8dc493c301244f349b981be26e46548ca101be088c6658cac937326e46bb8c492c7126e611482251b8a1e5c6f344a787ae0f341b38ba725d103a6aff8d9b1aee084c65440b39ca626e46ad80e90166037c52f8797145902ce25380b30dc603a413a9601001a0f5c1e691b32685129e07480df0f1e297c3c39601009a278a059c0e901be172c1e68e570d561a1425380b314bd129e34286ab0cb20f141e981cb2c0209d4026801503ce1b64b1b8745067903a60748e570d1648d415b801d00ee278410340e994b203a42539601009232740068d3f24aa131468f85351c41129e34580e91ab634cc3c78d7b00f6129c4314d7b8baa172c2e185d11be934ce52c80e90baa172c2e185d11a6634146cb8d05098a14bc8074d338b961a2c52c80e91ab617441148d3308ba01ec43184c523a24b2c2d5815b1b66343c2978dee9a67356c11480e91af61e5c71c8d5b01d208a46bd87970a6a34ca6facd7b045234146cbc53526d135ee68785351bd5356e06f8cba99971e5c6654c9d80a258024f1c0df078a0f4c52f833d04ea51fa4dcce5301be26e465d8e4f044236aa4dcce531372199413a8d5b2bf25804028804d0056037c6cb80e91976359468f80551c9e38246a48e5b196a05b493c963a9373356c06f89b91af603a464e8d9713c535ee6bd8e4e9b3f09ec28b80d49b2f064c2e585d100ee477cafe4d7b845a36126adc0df1976393c11a8df081c7038c6608ca5043e32b269fc2752c5a1b7252fca5f194232941088cac945b365c1098dc0937328b44dc8cc0901b20349874c9f82de3352515c69d0541038e0718a2a94bf297c114821d1ae5297e6cf82131af528b65168daf04263622516c221045a35ca515cdf50442367a4dccca5042a3282071c235043a36ba06fc0df0542038c52c81cd00da297c8f089a68733056c0c440e39b560e644dc82d3042228aa06fc9b90732586406f8dab0422361206fc9b90b96170c06f845d098e4b2c3098041012a49ec0bb8d4881bf0e649bb806d1372586406f80e30b96170c4e68c9f09a2184a06fc0df073258644dc937700da07341e283cd0892038c64f84d10ffa28b2071c19501c5327e64f822b1a46389429a8e6a993f17542e585c30ba202d605a9368945b064c0ca8a2d0052010404a927b02ee338c6a34a2d8322285e4a881b1132526e606f8df08733037c69f839900d226e46ad81a91a1d26e61cc806900da26e468382171a1526e61cc806d1a7e06a44dc49e78cca09fc0f44399800a00fc1cc8cf7142e0f3406f83c5088a064c0ca89e700520734b0b8a2c93e330bc64f85351c8d279e1e680df078a11144ea49db93b606bc0db89e693b727c44ed4d3f832606540358005007e285cb108a2d039a297c014845d1a7e5814269562180d6001401f839919ee0f3406f83c5088a585e35285cb0b86134430989cc94573754b0c8d849373355c10b82111ab258646aa462189a6026a06fc5cb0ba2037c0c08a2b0c4207349748a5f0b5634ecb0b91991371585e0e68193032a025467b802911660e8c4ea56058a2e4a1269dc68b13a30e9c459462181be06042e585d113a21884b20936e8c4328ac4e8845d0c4234ec6c24d3f81360a8402289a693a328ac8d98a2b01be06041eb85cb079a34fcb02809519ee2fe44e8878f0f2e0ebc3f282ef0dea0b424e8cbf919ee0f5c1e682c70df22742b02c65907ae0f3404d803f000a4c4416883af05dd34fe51580df030234fc04a96052c02285c0025605ac0a35540d48d04ac0b5814b0b81a91aad585e10a81a91ad134fe06f81810b9617442d48a2b0326065415089a70016481469d8f2a9457037c04982a101be0604049806900da) (q (ReplayFast.packedGroup 6 0x23bc330824f011d20a60ba80008f5717542e585c30ba246cc8fd477b801a241448491c323e60df423880011a92363408581dc892b125403e804b0a7a01fc33ec4dd0541125603e84950cfa02d422e92cb01121eac3bd808a8f57394c40f91c30e2227ea3bdc059105119f6942807c892b01f472987110cf90a764f08d7e816b01f403f8e53016a1dec14e802b006600c424a853d117a14743d548bd8322065406b827f1afe136c1944495917a394a14ec0891ca606440ca84950e220344b0280cf0f5a093c13f88b5053a403a3d6c4f1100a22ea3d5c4d7054112567298089001a12543d584f10f5a470c402871111751256024804b001a02c404485d50b96170c2e8824f0f5a470c8f988ef26d212546bf47ad8f5a207c04547ad832a016c02c805528c51eae0c880d4892b192c229808900b619d4045881d24ae12544f387ab0f5a325c0e188028ef702247298191032a373402d867d0116207c1be91c323e624243bd89fb01ae4b5495749fb89e2145c28e8dd1248637223bdc0891ca6093c13f88ef1aed19f60c881950cf90a7640888ee816b01f405a877b1c8a02c40448e530322065402d86750116207c40e91c323e6495c24a8707193227ec4f38e15053a1474477824f01ad279e325871113ce11ba4fdcc990162012c0248e151b22192ca0f871113cf1384a1648bda50a22ee28b851d1c091dee729802b006600c4383829d8322065470a829d1b2102d605a877b13cd19f6015867c8ef701cc8d940b587ae0f3416480b51b9a378429a80e51a1519f601980311b9235dc14ec51d020b09fc06b40b5816a016403e80b101121c1c64c8105001a00ac024808b1b220a7450641059ca65814b0f40b5993e366a03ec00500fa01cc05a81051942366a082c089000a01f403980b51ca619f43bd88bb117a00b40828cdc917b001402980890116207437d85290dda395a45dc00500a637646778daf1cd600b490940b58cfa394c05a877b917a28043bd8e24816b01f472986ab000a01c4039867d00a6022445d80b519ca36946af802d0116207437d852912160a349238e34816b022400280530cfa01f403980711ca61aac45d89fb016a1a3493f8cfa93f70224016808b103a1bec92b8d651ca61aac47b89fb0a520a349238e5e93f71b8c7298e7d1b7a49fc6e048bb9c4a33bc6d78d69005a1a0c45d808b1ce62074a36924690531c446cd40b599de335466c8cf9096a22ea03ec67d016a01f44148e2491ff23f44fd813e91fb172c1e683d30ba21cbc3e187e49053345c6e6808919ca394c3bd943b103a1bec02f8da5103e20a401680a30cca001400d800d003a0f4c2e88e450d561a4493586f503d607a412780bb09e21b5c47e8e388ef712f470e84a9097626e4700407d816a0014029808900fa12d447f8ceb005a022c40f881d06fa20a492b890914c2342c3bd87071a551dee03b8d011a161b8c388877a94c3001403b8e530cca006c006801d07a61744051852d0a6a1dec6b686ab0d2249ac37a81eb03d2093c05d84f10dae35c447ec7450fb61cba3bdc05303de394c332801b003a0f142e188f71cfa298447e8e571c12397c35585110ef523f60f78e7d0112394c7028e471c9a1aac47e931d1c9529860448bae91ff23fc0168cea91ff347c25a800500a60224045881d0df63754044805f1b552016325846e80fb001402980891bb233bc691802d1402022c40e86fb00fa35a403b8daf0d0623fa03ecd2319de001405a867d00fe0504402807c93f71aac3ed86f6900b394c0068a010a6a39ac34880530cca006c00e8805049e07a2402ce530d56028c0168089078a170c045881f103a20a492b80bb11ee13c4739877b949a1b5a05ac67d000a014c0448e5307ae0f34b1888bd0116207c40e91f324ae1dec22a80b5058e07fc166807713f637646c48cef1a4635a40e194690146201430e814d092927ee22a800500a60224b18808b103a495c9378675092a29846828cd71aaa028c0a6814f13f62002530c00500a60224045881d24ae19d424a8455103e070c5308d0b19ba3564051939e94c3193404486751ca651943888c95199e55d4b118ce88ef738946e6877b11de360245ed26f1a86280471284bd0976387470096131c8902d6937867d011222f44f380b514021dec68b80dd17d9280625a8e4e816b022433e88bd0baa172c2e185d1159e02d400280532c62022c40f91f313ce1bb416c88ef1cd5279e61a8dcc917b19f44f3963124de001402980891ca61aacb0988bd1a8637646e4808b0c96207c8e1846f0df213c4313808e917b0224567926f1179279e0448acf01ba342c69187111a3519f6002808907ae0f3403d8075058e2804937867d13ce2b3c45ec2d9159919f6002807b14020f3403a83d7058e014c00680891ca627d4516867d1b5e35cc6cd8cd9117a368a516c4bf280119f600280530cfa37847358d9119ea385445ec4bb28c919f6b18926f000a014c33e886106fa022c530829f17da28b445e84bb17e528b66ec84bb1b9119f633e85af03f20a7c6854a01879a001403a83d700f60b1c03c80530112394c51689f5189228046f08dc91b36342c6ec8cdd0976504a500c08917fe280469587071a452806500881d0df6328448094251cd532866d78c9f8e0e36da624c4bf13712ffe72984a913722e9e65a8e4e94c3348c25d8d12945b) (ReplayFast.packedGroup 6 0xb1c56780b500de394c4ff80b315ad0ca66ab82931a0102ce4d3800b016612c471040b5829600140448e5310a20ca403780b48653001403483cd00da0f5c163924b159d052e3d68e530b961744b02861d0652207c67b806f00da01a403585a91e5614a44d38685029514a60ca8191019e093c94284f101121254294481f8f5a207c04d44958cae125240fc7ad250a394c0ca8191019e1b34b02806f00da01a440f482182ce062240fccc502951eb6006803f000918760c8819504fe033a294c8b91c01129e3888e04892b00f43d641f79aee372401e8820816702cc6e8414b829617542e585c30ba2391c716852d23f5052e1eb83cd059207da082c03d0cae2f6205acdcd1bc201a45e6407d9ca602d4082814b00fa32c42538e1a83ef03946718c2f0a6a38720a5c1050952394cb04807c820b01f40a58105098a0a820a5c14b020b0414710414b892a46cc22e80b52596052c02c80551a0d052e1e6845d016a4b2c1eb82c71baa06540c984950052072c5fc814b00fa394c979868901121be40fb4495829601f472992f308ba02d49658dd501120f5c1e6805300ea0b1c24a89e103ed125634492e483ef07dc3848e051c5200cc50f41f7832206546c88e150062499c045824f103e035c8e19420829707dc04480b51baa0414002814b092a014c00d801d1ca601f432c8ce5005a022c40e86fb0c3a01cc6d285af1c5a1aac34285288c3b22f467141f7811202d46ea8105000a052c24a8053003a394c03e865907ae0f3434492cb00f201d4a0382c72c7e022c40f88ef0c3a336466a8ccf03ee338230ec3d3079a0dd430e8da31aae341c22984f7014625e4a298b248c3b22ec30e8d5d10523402477c005003600740448e532c6e2ef245dcde91a1e20a627b8be68c3b0f341e98381069207dc1ba8d1309ee2c920a5c053003a3874965807900ea052a24ac005003600746ea80b51ca601f432c83d7079a187424a8689259601d41638b0124961aac37b88290c8512560028053020a375403e80891ca63394428802d0116207437d84948c3b49540028053020a375405a807d0112394c2608ce5005a022c40e86fb117a12560298e2d0b5e36940398ce2820b12540168ceb092a00c40828d848a531bd436b85290c850416729807d016a1254082848d00fe06440ca827f01ae147430e4105806200cc0c88195094e58fc6bf85170209125605a8e5311765814477848d1baa02d4044849513e201cc0ca8193039a00a422d848d00fe187224ac3d7079a0b24072848d185e338c24a8da891df22ec729807d0cb20224355868511de1b5c36c8517049e09fc47e8e530a3a145c34286ab00b6022437c828d11fe0b0c93388b99172381247fce530a3a022402d808b24ce20746d186fb28d523f602d900f0116207437d852d0df2341414682c328d635ca477ce53117602d40c8819501a21b5406745298d560f142e185289177394c03e80b5117622f6002801b0cb21a1400e86ab0c860f4c2e888bd0e5e1d0c39f81eb24de1b6245ec01b0cb21a1400e92ec917702246ea88bb188e395a45dc05b0116207437d800500e6395c2d78daa90a3006c00e86590d561a1432186f51053172c1e683d30ba2326a410c0891ca606440ca80d1019e13c4127827f1aee195c3d6c46f236e2f62253c4cb280102d66ea800d00fa0f5c1e680b50d16129cb19800d2502001230ec4d50541129e03e80b50d16003400280151ca6196435584a724d502d63d680b5001a001400980151ca601f432c861d001a36946db88212c791eb605a800d000a012c03e80891ca607bc02c8cb10f5a20849258829103a1bec2d781f90d0638b2414c02b01151eb600680050026005432c861d8d561a1432184a7894e1aac0098015078a170c37a8529949a23f224ac05903de022c40e86fb0b5e319c71440b5801a001403e8e53016a1254344804b1c12012cb228059009200ac0448e530116207c40e91c30df616bc294846f1b0a395c2789267049e4c1a294c0490112394c30e865703f236441468013002a19641e285c30d56190c37b88ff094f1b5c06586d8816b01f40068005009202d46d5804b011214a42538e091b0a37c432b88508f57195c9ff477b8ef62a7c0848ab88ef7043c0858a96894f17440068689002a394c2e584a68a53003400280471a91129e96f9647094e16ac8e744958d1213149b140b5801a4c6403ece5300fa02d42548329174d0a760e58049005102d6727807d1ca606440ca80b5092a14a40158033006222ec14e80d7117a09fc8074529892a02d403e877b0f5614a4414845d2596012c704452980fa02d43bd845d0a524b2c02596031b9114a603e80b5092a1dec3d580891ca614a445e8e470e0e3742294cdc91b461eb402c8529011522f633194328a53372492585288f57394c45d800d25091dee24a80b500fa0224729877b0f56003402980752c0a374445e8da88f571dec05a88290f5522f668d8a1f120120a672983d7079a399c4fa47ab8ef602246ea87ad24961eac02a808b0a53207437d852919411eb606d87ab8e0e1eaa3bdc07d016a11749658049008e1a5c03d864b092a0224729877b0f5a34f469b8d470e0e145c6a786ab283633f402a8e7524ce354c127927f2c0d1eb604480b508ba4b2c03e8049092a394c414881f238647cc3d6939125ae02247298d851cb6))))) (q (q (q (ReplayFast.packedGroup 6 0x4d060208134a66701449ed483b907621fc18a533188460ba4223532d8022006404b531d8e9a190a98dc38520894c661438283261f01249fd5309898e16a297cc5c70a414bce230845b0b054bb620094a6a5971d2c2fe92ca9c8b012402383388e7b100472284488e7310041d593868c3f1cf430f8738a5cb108c65052d7882653b267bc6f119ed135e940807500d2135a96ac00d026d4b2e2008e5b0f9d4abe16682c900e64a02954c017001a034a952c023002a033a94cc4010eaa17e43e75297807e4e02942c3ff1d0f0494743959aa4ff1404a449552a4f71794a9f4497892e136a93cc24701864daa937c65f0cb60cfa933c55f23ab11d48ea52658cc21b62931c0770595492e95887baa48b199436c52438ec21f623a1c2f70e9e1d0c66a52238f6a4992909c5f708ea160a901c6310db147ee8a595a0a3c3473c03b82c6a39f0b3416391c78d2222ca8ccc5fd123b10043a5891ca1d717dc9014ff1801e025a722ce4514c13ce648f803f002e033a77ec74b0fd6298275ac5670bad399e3a885fb1ccd3a1e73e944f067139f619c8669067939ee39887a29ceb0fc41308e73a5621f02735c0ff2b91399e09891549cb70cec3328d3e9caf19948d742a7883a0a9a726c5f70a3d392e115902e9c8f3acc74f822b1d75391619795c89c5b38b47f894ef1d9138b67168221045a3f6a720c06900da0b1a71cc157254938d6766903504263fe2716cea1042a3ac2714c6350c761bd26e8c3fd03c23742712c6910ded38762f287b89c3708bc1198219207d385610b8eb485f715943b5874305f5383677e82271d5d381623290d4825f0ff409780c7033d380604b891f0082067a6fac9251be3452c64a4def9b8e32bc1188cc29b8f32ac6e382351bb537ae035815c9bc3371c6ce821d19550d1e1a38de09bd300fc04c4da99b523afa671c5fb19c5379e96192629bcb0c841ee4de1882a0d2c14c93d49bbb01a49964dd9a08a3afc1148fe89bab42ec7eb81731ded374601f82809b9b10942244dc980da4eda6e0c2cd058e1a446dec06d116536ee84590870dfe42226d7c4a90d3d33ee2fd8cfa9b5755b48e6820500ee16b26d4ceaf042a3bf26cdc2f71aee22743d98d9a9b4b0f9c3de47818f021fa26d1c7592325366e17b889d084e1ed466a4d978ea204b419f4d8d8d1a1e0a6c4c6f3244505963f5877302ca1f2a6c2c3cb051104560ac84990b59044e23285008007045400181129b0316f42e685269aff07446994d7b8b765452122c7b5048a0f726bbc3fd03c61d3c19d4d7380d2026a695c0cd1a5535c60c78d6da6ae06226b4c55f123135960c982f922e1358e0f08129067d357e94b800d2529357603b82089ab70474097802899fb17dc67e4d5987fe4a626abc02301c1355645982d0968f02c45a34d538c4e4be26a7c047261135261e883c307ae346a6a3c3d107860cea6a1c5e50f810bee17d872e901b20345f94d3f86760cf402681e89a6f1dc49994d3385f200a2695c5ff034d348e2e185d51cf6149268fd14128c2069268dd189276a0f7268bc04927d5344e0d29141008e4a52687c3dd231209143214d0b8096122a394c7290c85341e28b85549a0b13749a084d29a0301b41024cfd88ea147a18ec31d07b933ee09881a699f30f9c6704cf78de6190a67ac475238d33be122941899d7091435a4ce980924f3a5e6c3ff179933962e6851e99c70ff409880cd034d3386360958899bb04b42c44cd98482451a66bc4750b1133563218ccb04020dda667c285051209041774ccb8eda1ddc3214cc5883a560a65ac4d126d932c610c931a84171a5c1054cad8cae4fa24fac75113e9279e33389e693a717ec4e94ca187f6539264fc55f2aad1d4e2a0875299370ffca704c99880a538a64bc0592869325620c949a91df100447749cd8c122732633c03d283d311e033946a986b19a4afc4c2f8cb243aa5ffc5e52a5d2fe61fd959c97e700ec9c84bed80d651ca5f3c3f12ab52f362fd94ac91ef17cca7f405f8436017a032c06511ed2ef68bd924490a30fe40d145198cca1462192c32510a120a63338828975f11749654ba780a24f4256bc3fb2b19298630095e6949b133c9c54a1f80f64662506c0512551280621287cd26621f924ffc5472a3927ee0d295f301a527d617b81312c5527c630284290fc9279e24185ff2bd5274e09889a78ea2161a4bcc4032a0124066768ceb0bad23fe20986eb05be46b247ec5bb0b8a1d44a8148ef8e961f2245ec7710f3922ee36a844e86e31dbc1b84519809209fc0f6450b8a1614642eb48b980621934411485181e61c9a414c04f275d207e03580f102fa058a3d6c06d0d2a4f7230ec61d0f5a08cc1108f308f5b3ce410c8f328c3b3a14743821b1d150a760c98195053914a603a91b289931aac253c68f0de90ca60d681b5158d07de00691e6829711d426e40b58a221b72059c5110dad01f603e8cbb0f5a02240c98195016a02cc0e68955005102ce05a8005250202d400287ad1ca6187405984a9250a14740fb819507ae064c1e682c70296274c4ae895f0051052e04480b30952394c3d680b5000a581430e928509e214740ca8191019e093c0fb8529092a13242538e0c816b02cc04485cb0ba201bc036809300d201ac2d483cd07ae0b1c5678a9915ba051c1948d5881673754044814b000a0f3403683d700d2) (ReplayFast.packedGroup 6 0x1fec22554d185ee0e7ca68558b8ff2562ab56c2e508693b26a5e85e10bb62b0ca908ec8ad570e0c21a55218ff25482b54c42b0fc55a9e0ea900ead4b1a2424f528d8f5208e494695a2ad472ffc39b9536ad43107c0d55449840e08143139448ad3f07940f3800d0c4e22caaabc5fb2aad22e611688b8a51710149455641882e59024fac3ff13e959961eb807d0d6e0f14143485b80ce216a9ccc07127312bb61f38aec9833050460c4c4d8832313276ad6651da9594e3bc85a698a3104c207840d18a14fc676e84b71dd9419e1f887bca06f06dcb29502982b64bf26cbc3ad1b2d3b3e08c93f09c2b385481b82191d9d38561178e149d873b0c814821d20cd5a76333848aad3701dc9515699aaa62baab4bc07909495a5600b800d019d5a4e34b8642ad23012c2434d0b8a3a342ab47d1df0b4d5a361168213209d092e12586b4ad171d3c0f1866cad13229421a567bacf23b74b3d8eecacdf59bc776821b1d715a1e1e483bf06755a1600f801101a55a0e07a8136acff072cb3f56818c021f3a6f7ce2d063a376c65582211b39371e6f78dc6a4ef0fd493b4ec98bbe17845644cfb87fe33ea194c60906510be62b182f89bef12ec86a4def9bde08bc1198df69c37386c7645679acf2436c25790f4acff073c141567dacf23b74b3dc4ad1dc559e625a84bb219559de2ee85db18fd59d635b807ca7e3159c9f856738bba176c5a5502b8c0246c405389fa9d8b3b1410e902aace3196c32f833aacdf08641199050acdb19742445509883254241ac566ba8820cea194c32903622a5ab34c1b515611d1620087450f9d599e0da8a989dab3fbc81682131d8d386e70d8ed5043608c47594ed59c363aec10b8ed49ab70ffc6bf833d0676072c6ad5665acca3ae41078ea6accb089410c8fe2a72f17fc28f42f985f24e5ab31c66528dd4fc617c93f0acc3177c2ee8b50acbf0cfc19e83fd03d1343e1fe8d0e978b06dc5e2565d8bbe17842ed8beaacb743b488584b51dcd59660db81b117b52f160d88bc4acaf198c2414d0b8cc6342a3bec4290efa518ab23c06f26eb010c04d4327808635ca18ec32706393ff63d882f726e9391e7fe964f2c8e08541168e46ac9f3ff411a821f1c8d591e75182211fb93ff67fe9647042208a47235647a07e084c76a4ffd9ffa3f9410e8ea8abe357c4b238215045a3ae2b23cea704423f8aaf8d0111dda084c828502fabe22af40dd8aa29d933b24813902f046a3ac2764d6471d92087c76056478442087483756458c6615a2a5ec1b729792fc6b238bf09a67462469983dc97e32bfcb22964f17e1595603880690315594e0da89b09e0f3c1c12c8feeaca306dc56a564f85aa2b52647c5df0bba176c647564d836a06dc551564b872a0e2c5695647ac8e2b941708aceac930f8c1f38af6ac8f0b5c16d8accac8b0b5457556438032003409e5641829e06aa98ec7412639219eaae88672b454fa62fc93e8aa872984aa19558ac7f198436d563d83aa0b8c7b3563ba3ae063aa00c5c328020222b1cc1d505c63fe2b1bc6c5016e097ab1ad5a32c6746546705631a32a1efab16c6612bc3578436b562b85ea53bab12c15703fe0deab11d2b92902067a434c8690629588632c91ae993f17ec64f561f8bf60692b0bc3f91b99584e038815e841b01dc1064a0d941a07b4332851eac0f031c091819e9d271cdc0878e929fe301a47f880e0ac0b003c00680e0ac07010c04b4729a2f21ca42eb528b8da21d1c3e45243a89a55dc3e3472b8e560c021aac4190ec2490c94583548407055c1d394751996190c101837aa9270fac2f39492abff0fa417a9450abfb19843ab551d8bfe048ca8e55f991f232528add15b054957ae3a894d0abcf24dcad1559d829e0432ac6c15900d20632695c4031a55562694091ceab070854774557d8832490a9dad57d089109461f48251061e0c149da5575a89a55dc3e4555b816246c2440c881046e21ac12e553f8ef2057aa97c51d0b11111e1fd8421088d54861fd941eaa3b03240d0551584f60bb2a85c8a32a0b452c96b550387ce1efaa80d1b12be627ec94a95eea9ff1dac2b285a6a9df08e41f4882ea9cb0fb43e054e3ab9257cc09d4309a37e20bc184825ca9c31de43ce54b5a34645caa56d2410ead22ee20288baa8eb1014a3a54a7880a0f72a50c2810d56526e33286d6a8e71dcc3f4546d870e0d5aa35c15706e951a639685670601519620286d526324602a31c2ff06ed0c5e17a8316a8c3109c8d35453898e02628a6c419229a0d62a27c5850b0e1d3424354358c6e18f437a542d8e6e179408594b4a84b0e1c18a4e7b9cf6459aa10c3ed19c1111e3fc83a5088d507e2fc94a098b31ba43768c58a83715ec09c5415807e0342a09c1490219503e17e837891d71d84475536788aa4d9a9dfc5fd277d501e3a4879ca8031adcac553bf8d9e1d1c3e3478188521e02227c5fd089e1f2c36486cf277d4ffe3448642a7d31d243e353d5a296568a9b3c06726ce311a9e8c4290ee61fcc3f253cf83de036c16353bd8472248a086c4192a15040e081810d101d4ed644f89310f750aa633282a8a75f0da4163539f8482461c1418049269b197c0f5528385fe1d0494143b9855a4d32154c04303d50a9615483b905494e463bc815b260233442d64319821e0c629c5c74d0e8233da9abc74d0f454d0e2f6810f2a09)) (q (ReplayFast.packedGroup 6 0x378c29a8d0c98330f3c1ea837f183235bc29a8d029833313c6848d11183234c2627d18f1b4236fc6dc8593069a0a5c627518f8a6a37f473f8c19842e164c60c4d6b9a4a06a46b541e3879e0f649b3806900da0b1c00e87b50f66072c321865f03c6376c8c78bf09c87383c2558e42a6cf12a49ba4dd3838a4d9a659ce231ca212c40054c49895232ccb238c489b9702349ff8ba69973174c2e08c9d18961492659d6f12dea12f4659939d0d1e396433586ff0e0e374c64e8e5499675b9c70b86ff0e0e384c9228dca98935bd4659939d0d1e3324254808d19861c1465c939d0d1e33245d3866b011a330c1ec83c718922484b708286adeb5bc425d84a92c8e32fab79c7071bad5bc6728808d8396197c669405780ae05cc04656ef8e22373ab49c7b50f661174b4952d18f621bd2059c7b50f5e4b44b678dd30e0e39240598e769ba71ed43d78ddf0166374ab67c7110e0a378a5f9c4ad17e550ee3da87af0e221c3465c80b3198d4ffe9ce8ddb0d1e39b49ff8cf104fe5b3a9ffd39d0d1e39b46ed83d9078e02c41438c490e12390a49ac17b1269334e3da87b308ba4ffa411c17b1045216e01684b528ae208c484816906fa216ca1d80711a4105e60bc8d4a8c8f191c41142bd857a039a017c02d005e334ab76d6e119915b8e23196e30dfe3952b75c7b11c515ba637f8dfca48b1ed43d79244adcf1ed4b72c7b1094d5b8e7118e0b1cb21a3c9ce56e18f6a1ebc37f8cc7248b09d4922408d89760232b6fc4b505415b7672884b5197d40be65f8e23095e382a5f0d4bd167206bc5634b73a05e2dcc0d981ad17c15b06b608dcaadb71c1c72c56d981ca02bab6bd6d7096212dc70156d79c3e12b470356d59c4612b470556cf8e0639a2b61c4c705414e763da87b30396116c33586429cf311743da87b3039639e4321866f0d1e4e74b60c7071c2d5ace3838e769cf319943348e790cee1c346da4e798e1a4e5473c56518e0e38ba005ce55001638faaa7cdad1bae017c6905545a86e153ca2053af87f65aca12ac2551e054c4e0369374a61f199c8aa4137826e569c09e52d58d8a1b0c5a8527587f2067a939c32128cd48561e893ae8d074b5434151b7880217ccaa2508daca22b7a83dc32d261d401603580412429320664090fe8b47168ca5c488f911e4b827c7c4a9037a1a0a6eccef702f23e3a68bcdd9043a08447574cb1805a32c2640cef7095e4392635c4e90a4931a6034809898c705a404f4c4b84e62e9a61fc0590432022a618c2731a2d1a0e34386a48cf7108cab5439b8d0649d20eec1bd0d0e28620dec473186206f43c590fe837b1e2c3c790bb0f161e1c898878b0cbe07740de84730d0e1e1c3c786a30cba439433d884f0df62154449839b203200f404f82ef02d20a344488c47068a36f482b4c3d851a311a1cdd13121764064848830f007a027c0b4889107360d1416f8dbd188e415a33dc78b0f0e1e3c32f86590cba06f4872867b187a404c85a9125007a507261ed019007a041412a9077283a423233dc78b0cbe19740ee81bd21ca0bc41278105203111ce32e878b21ca1e2c77b878b0f1e1a8c96a90bb037a197c3c38033095e4064b61913111220d14b6741bd8cbe1e3c3c591b70f161e1c32c865d037a4394229861f0cbe19143439019226244a40e18223042200f418786c10d721b0c848905703be4ddc6de884f10ae44b43bc91f526de11cc87f87330cf6200a3e3c48f1dc5187e3c7878b217506f630f81bd03ba2cea30fc78b0f1e1a8c32f861f236e42ec80c82110f8e01049c090568f8f19743c3878b21ca44c42b78f8e8c3f1e2c3c3878f0f8e197432f86450c3d30c6351931297a300f40ef461fa032439489890bb007a0c3c30f927303bd1f1e17381dd0f16424412782f0837b4b540ee865d0cb2197c351878f0f0e1e2caac88ef27d24a2c9df87c70be630c417381bd17a25b0461e838f2da930f663584650d8a0bc483d4bd185ce2f4463486c505e2426a5e8c38f03aa400a0decc3d17a206f46254c3d987a30cc1c790ba987b11948724c3198c630c461f8c3d08ca4384851830f2009318e6408c6318fe0754362902299035b5c3628c61190207542a6954eadaf43742328c6103aa404ab6ac1d51ff51b9e3738802ada717c4a4b56d18be25552b67d0ff262e218c7eb834920ad5b368ca87d4ad970fe4b0f56c98c065372b63c5c50c215b16b4a92eaad7b5af47558ed704223af2b5ed6bd045208747f356bd9ffe084c82056b9845e08a47f952d58d460a8259fc54d167d41860368208904b431c811821120c107760ee865f0d461e3c3c58825013e46de85d91b7203120960ee878b0cbe1e3c85d90190422415c41291b784523bda412c6a30f1e477c412938098cf006496a41dd8f161e1c3c786a30cbe196432e96b92d7a191427890e5226246dc872873721764064278842f007a077442a8857112647d4633839b02d25b0c04f8ef6ad8712bc0b990ff262e3f5a8dbd019226242ec01e941d236e11cab60c54d0ab2444ab5fc3f52d0e1122b5ecad92d771b0489454b18bde52c2b5bc5ef2d6d2fde3628bf6ad731e2c32c87870f922b82b5bc5830b8a18523e4c3fb0f912ef61f082e50d862ef2b5ac7f714c15ace3fd87caad6317d40d351558bde4552b1dc00f001a0254b1d46adabee1b5c3da86aca8270bd4a0956af87f6) (q (ReplayFast.packedGroup 6 0x15c40f8e2701221e5c71d409180ae22bc35080571bda197c04887b50f661ec40e586431162262c6e787030dea38ba4c5c65f00ae380c68e8ce9140613ec67348b183961ecc3da865f0c86015c701822f1b9e34746748ce709f625fa457c1e3243e37b41e783d50d0e1a2c71b8a731b4d207eb788805900a015c7114805900a5b9c72c48059c7e1bfc04840b980861b8c0f183d9079e4c4c6b98da71a320b4414f8b008123015c0488e031c5627849228ce71b9e00dc40f8e272ca222bc65b9663049e27846738037103e389c32592451b9e078c33a84f1100a22c48e1882b120a02e468c92311b4e086ca2b48af93c2339c01b881f1c4e49146e781e30f6a1ec43838e2f0cea4ce42788da7100a22bc61f481fa48a373c33281e30f6a1ecc3d881cb103e32dc4c58da70d16190c71489a10dd238ba4c5c7b50f62086402c8c3f103a1bec2d788ddac5238ba40fcdcf03c60f641e787b109a232d49888da71c5e0b245fd82171c761e5c6f6409183c61ed43d981cb08ba02340488e0f1cd22784332924519e25a4c3218ddb006e36c4337868f1cda0a541cd82bd857a330a1cdc21900b2504461f40918f6a1ec42538091248a395215ec4c72c8d02460e582bd07365a4c33292cf098e02421cdc1e30736367411096c31a610e6e0f1821b04665b0c65342bdad82078c0e582bd07365acc33296931cf10e6e32581e3287a378a15ec1e3120a470cb6d8ddf13c2337c01b880509e219d202bc057103d0a2e3da868525a1015e3da87b117e658a45f980571a2a19d41458e69057a1c3c6ed42bd8f620af4612428b97e623746b580571a2a19d4145848d0e1636d41108cc713160e6a46ec0571a2a19d45f9828b07b20f1c3d88c2711ba02c41438c290086468c0f44c298e160242613c7b507b20f3c3d886f501ce1a4416348dd8516015c2469231184e01246148d9d046623746534c2980920a2c02b848d0442086c46e8caa984f337c10d8cda984b14b46924bf38a56396236fc7b50f5e199413a86de9317010c46ec0690c410a2e02b828b1a2a1ed43d788dd2936384a46ec0570516381c46e870b1c1d237632f80570516381c3da87b303961c0470b86852dd6190a145c28b103f015c71f46758f6a1ebca4d428b80ae34543da87af051613d433a865f0dae39523d2c52b1ced19d66888057091a134a1cdc52d1a510a2e02b8d151406078c612848d0f6a1ecc0e584d30cbe31220fdc7071991024666382331bbd015e0f18091184e30a44c58e0b1be6398402b8235043e08c465f8dad1bae1a549bb828b1cb214d469040579be6398432486750f4a4e5448289031212470c37d925706fa2fcc02b8d4b197e07ec6d6806d0d2a4edc3da87b10dea396429a8d21056a5bca0fdc06725e207ec1cd8d67068a163c40f446f846a05ec5be40578cea00cc97380572c2211bc2ae84e10bc62372614c0911cc239743c28e64984f0244730878d1cc9302e6148c270e6e302a6b7d32d027502460488d109317262c7284a7386ee0874929409194e6262c24681e30f6239447058e5909b2010c048844d1cba1c7c8d18c1903d6352c181880c8123192c0f187b50f6237cc04893391b59024603380909ad71ed43d882b71c4934c6663924519553066026942694e7262c72886ff1caa4914b79498b9a2230645398d310cbe1ed43d981cb0d42190c6eb85c9091a173c3ac85a71316164c6b38955043208bc6d692df1be534c65398d111832197c3da87b303961a843218e610f1e37cc6eb822f12a929ce68e924505a6344432f869b0a7a1ed43d981cb0d42190c5398d2f8dd230ae38d91fb12192a564cc86c112fd29ce3d787b114e62a543608e5497f730ac3758bfa9a23078c1504c19997e010c268934d064e027c04d806b0b92123432f931103c60f641e785cf0d064d4416883ad0aa616c468e8c1898931a8432141e39a2231249ce86870d164ccc18184a9286e078c4d394291cc232fc49acdf3126a36b2624c1e3189240ba68ec5d30b82491461885269a2b174c2e0852113c2147a4d3c5c10b9e269a688cd1103c63124b6e8e269a2331240f18cbf1a1312d47114d03865238c45564623ac9a2ab40d98b3883c7312402181e3269a4ccc31196d51c4d188e62481e32666010c9a6936700d201ac31184ad1ad5188eb6a8e0e83c74d9c0348c490952078c3118d031a1a342432f93111a2212ac68e85351c91344668a85351c2d343665c91f69a135b5c7214d0383c63124681865f0cd65b5c7134d039892188cb0c8e2b03c6387c02184a90ba617040f482730a4a47dcb6b8e2726221c04717462398924d9c0f183cf07b201a403682c70f62039c3118e1f1a3214bc7174623879e0f6416387b101ce188c68e8c4f8a5634ba311c7b101ce14d42968e4883c712a404f83cf26ce01a4035806d003a31243da83d90f660f540e581e31a32369c6b086231c4e197c6278643058e373c343829306fe38dc1a88afc8c474d9c0358c491ac201b46d383cf07aa188c1c0821f06920dd456941e3a6ce05a4181806b00da078c3118dad1ace0d2410f888e8c47312425485c10b9e5b546f99437089a188a0f1d36700d201ac0f18d6b189f4d9c036806909520f641e383cf0cbe4c4416885572b6a0bba0f1d367079e01a42e4806b00da31241ec85cf058e078c6b586870d0a16c41d68c199832) (ReplayFast.packedGroup 6 0x1aa426c8765875e025a372c227041e414215ec2bd20fd1b7e30185a88d53114415045158c7618b428a87a48cff0ea493b4675884637fa323c1a91f8917e60d789508adb06a47e14451802a0074254809b08a1094e1298f1888a312a431a862d08ba116c22886a52cf111be30385d688a3117422d84512cfa207c776445188ba1f1c411845d1dc63bcc329846f0bf229dc2b6867f09221f443238a810bb6250433a853d08b61174b3e8eed197a11446408f8f24661fcc3f58ef511e223cc5298a850e3e1d9444d892707ce1aa43df467f951218ec31a86de8bf318d422e8ef31dc6208c31d84610bf23bd42d386070dea3bc438f867f0ca6114437489430dca1d922fcc45b08ba59f47c78eec88df18b422d845d2cfa3bb431d846108de160c2dd85f90dae3bbc40e8f8f0b4d208e22d8edc903f1e44640481d94ce1b04542480593321b0c4ad464788b6117481786470cea072464047a58be61b5a36fc6f50dd23bc233ac45d08b619d476e8ee309563b9a33ac45d08b619d425984b9219519d622e845b21aa12bc876464788ba116cb1345af803a355a2bec5f12bd9072622f84610c1a183c2eb41c7838e072441745778bda5434708455192221c4a237c5f725e5113646284fc87370fd422543618f6218148bc435b9c2a3b0a001c19902ee000a15ed08f0b263eaa14ac36106b507ee313934a8217042c0838bca8213303c5e0810916ed078e6858829034d05e61f886c30bbe1efa05cc2270171048609081791f8606a47a241798962521a090cfc703523d2205cc0b3045641aa059d0ad04464212048c4cf0cba4c42046c5110cc2120c2be85770f861ab4306855081170b74a67405b8be64eba02bc051005e2ebcafd402f811638fc02b933300b61d4402b933300b60cb46f99447286e510426684cb097e144c2888cbf1ca2388c72a802f02f208d4323405b80ae4ccc5d3805b0cd630642e085cf0b0e5514a208d2b07560eb45b9405b80ae016ca1b84cb1ca2015c5d3805b2882144c1ec83c70a220a1c1699437099613349ce808d1a621e7c3468294811b015c02d94410a261444a1b84bf09964e7404682351cba388c6768649005a208a046cdf901221e7a02dcdf300ae023423a84bf099613341e3933307aa0cf4090812d1ab24e7405c805b1896394465f82350d2a1ebc3d880b302e639747118dad19da359c324885a81672dfc5c38b69170a1ddc3ba83f316f22e0cb198c9480b7015c04684cb1ca2015c04684cd0996371c9ce80b90d2a1a3425f866f0cd6078c0fd80b312061bec02d8da71c5e349c6e7405b9bae240c02d86fb1cb216bc6d641fb83f632aa05cc057011a132c46e408d80ae4ccc1e383d5067a04b49ce89b9011a394405c920d013e078c2378057273a1a345d389b907b20f1c33589212dda0a1a14ac6ff199102e67288df9241a024634696e8811b015c99983c707aa0cf40968ba713720f643358921050e027c9ce81e31be60f541e786870d160ddc3d88cbf1162023460b8b7d17f60e2c1748c1a811b1a2c10e8dac8117023402b808b273a1a3434980b901223274b6740918f4a38aa045c08b0122023434d88dd00ad022e048808b00ae19ac2e085cf089a201204ec6130ffd024629e8057288232e404687111bad02360458057011a133c728408d8116269c29e8057273a4ccc02894371a1a023414a8091025a02740348c27140502461e383d50ea20cf2046c057286e47dc045866b0b9e1134457408b811a022c02b939d0122372c14ace271b9e1a143848e2e8123023404596ef00ae4e7434796ce811b022c05c8057193a38ac04696e31cd1022e05c853d00ae4e74246808b1a1a32743d2868509b5022e3da805708b61ecc335808b24d64e7434596cf0529022e02b939d0cd6022c655943b0e12330c3428cc8811702e404587110e12396402b939d0cde078c3d886851cd236c44f08cf1005a0af2045c05b0172015c9ce933303c61ec46ef8d9d13c2337c01680911bb65b3c36f808b103a1bec61e80e681231a1404842bda58a0e6a05cc67513160af402b8ba70d6e0f641e3881f050e02e49e18c268173015c5d386b707b20f1c40f828701724f0c50140b9934e02e471749a780ae130cb2340b9903e1adc02b8ba707b20f1c14380570172130c29793c31a3102e6b2380b89317015c33a939d26660234342898b099e50dc04f812d134d280e2968c4e931732dc2958cc8903f14f42e485c10c26015c9998c4b0a7a32e4a208cfb078e0f5440f95eb1a05237690693328ceb015c9ce870b0cea1c3c3808ddb0d0a378a33ac07f0a7a015c9ce8d0d0e0222c426d868f0ce922c63428e58915f306498a481f80ae19ac02885c10b9e39ba402cc190b0d1b7e03f83d907b60f3c6e382331bdd19d638587011cd90a562958e6c812314ac6f1405780ae0a5404686df1b9e024429e8d150e1e19d471546df852a015c04680910a7a34543da87b10dbe38ac38088dc852b024402b82951c4e22bc3858e2a852b201414a881f115e1ed4b728e76915f024429e8d150ce9207e3828090852b201422e80910a7a34543da83d90f660f3c0e58e691c1e278433286df19e25a4c3218ddb09ee36c43478e6d05920a5458148059ca21c2c04842bd8e16330a048c0571c7e2014048881f057a389a40fc65f011a32dc2689311017238ba048c8051c7e)))) (q (q (ReplayFast.packedGroup 6 0x39943c9878d170e3984032805f197d01960178227043635d202fc5cf0b92169c017869f120a240c8f986fb00ca360c6d3944300be242c6738d191ac200fc03493ec80cb495c37d82d300ca36b4aa78d6703024e6205ac09d016a32fc9678b019a120a82542c2010de900e601c8dd6816b02d40c08db327dd02d605a8b7d054102d603693d28073399404e8b3f150a110c3c68b010cee085415080b5007232fa05ac2150cee00bc1e38059096a00c425d8e611c46382cb738e59016a325c0fc890b1a420a346b3807105da47f494740b58f5e21748f98bd90dfe093c05a8e54807317242e7809f0302060c17782f10b560a341278bc110ba47cc5ec802b007235cc69a81a919fd2f0662381f900c64dc46b04b019cca02743c68a67054217242e78dad17825b745808e22978301b404f818127a62df65be96d4950b1e4c5c3409d9cca2a1404e8dd6970f00bc32686491b291a7ea2b869f0ce636fa5c2ccbf097a38fa25bc4b7054102762e485c10f5e1ec404e4b01a3822c0204ec44301392dfe113820f1b612df62e485cf266e2c062d58a1e950b299c72887111c7d299e3cb8e649437083c1128ca6942f00bc6ce8d79042632aa4eac6ed0dd2315a4ccc3f3016e46824c9c3d107860ce24c2c051174e4fcc9ed44738d0e11cc352497192e231040d78bd28efb075412f410b9eba3a340b58e968213042c084429d802a0a7400244fb80224b0227cc0150efa33da27ac98509f23c4c27a8f0e89f313e427d90d4930b443478c84f721b925c60d881b7179d25961f0951a92bf552cae4402791ae230a00ac015004e25c44c9495b8a9a25561b095a2929318143f04451aa3e23c2011c6e9225900763fc94cc802b0054013899308a20074011854701c214144af8b010dda3d2c2aa89490bfe03345bf49518ff222ea4a4c027142d18fe210863e90470e74905480588460ba48d347cd8fde1f32354c7f911dd18fe1ce94168c7718ec7f98fff045e3aaa31dc63b1dae0894838463bad72088c765462d9b52084c116905c802b005435440d7a592035c1118227041e40fa06bca850422392a00ac0271326254441180271326254406b88511332256c316863f0eae00540f4863b12aa26144b281d50e6e1b6440290209047005401189d48fc74ed405040d781ae005401191b10c02034c28b958a88bf1074946445b884a1f8a06bc63b0c5a117c06b845b14ce4e5c36c86a9103b32841d787f92b791aa60138949132511761fc826e81af1aa422d845d09a618ec31686db16fa035c40e910c81af2df422d845d09aa51c4807863b0c5a1b6c3fc801508b6008caac911901ae208c50d8f1496ff009c4c991b912a12df6013854713252cfe0178d869437096450d48af915e1b5a580c0dd12bd2a56112820f044e3aea544cfdd1fd608647514a85a04e0854837494387ea250a540c3f114df58c4ad04a238fde472240ec81d14461b145374a7785d207a21d9c3b30f7d18d601783d9078e0ba414144518c7618d422886f492e306dc4b8467585d219d2539c7f92975299e31d862d08be116c95285210a4617f436c495183622542501c3f90889114601384511325276e360910c88a311444a4c1b5129111460db845112e217e62128a0288a31f4430485f913b61fcc2284a538a962cfa501c7f32b6111460d88971075e114205cc0b10ea502ce05c80b28b1717dc2c549d5a78a034cacd49b98a861384a4249a78e961fe453049a18ea23372170c1d505c23faa4c5c0b112ff150caa449778d6e149a0d3c407034d250e1ce93ba8f8f0fd43e3494199c21b0449688c50a012376200833c91630fb48bd8bfe90b7164c7e94823a1b213ec78a47c785ee0e7419e457d85ee0e742a8c42106e911862a088ec88a32544b0b89a086c3489c30541c98b961852013c0270f5e15f41b087fb13aa07221b0c0270be60d841e291c50d6e02244aa436188a215f43e38023003a009c070853d0be6118434d863b0c6a0d8437a89a10dd2208c4b885f925ae556449d86b70aa1208e4d086e90c7618b456b86db0a0a257c40fc0dd1ea115f6ae580278afa4c342be96d10afa207c31d862d0dae0054230855309a22a543d88e53039225441b085ef0c0a009c2fc81ad12e2252421281370fca1e3c0c7481f832217d41b045af85d246d22bec9a10c7618d437a857d0b5e18b436b885b0dd2208c3068a95103e394c8bc485b8c1e26843748823952a44e240fc6e91cb116be40f857d933218ec31a86f50c5a208c2d7857d0dae117442d8a95222e44142968f568afb18ec316857d115f451436c4823904615f435b89511c2224948a595251341216e37489a090474a444aa897105ce25fc4d08a952ba9145630185a688c3114415085150c7618b422e845b09a6153c23086d712e225fc4cc8a9507ce3384729892522964b5c4d083610bea17e2230c8f713421ba431d845b08ba134c31a88f70dea17cc3d784d90a2a007422f8461004627542eb81c90c0603847ad89710bf257245f681a91fb11e963ab87a28a2b1ff430c88af0a2a17d42f988230f4a0284169853d08ba007401180e112fe26644a8885b07e6441c8b585351eb122be41187a50ffa028416986190a7a185430289a1083e1ba48d6885b8d6e2b5c54a48238ffa186440fc54f0d51207636086c314351f1e2a789768f4b117400e801508b6) (q (ReplayFast.packedGroup 6 0xe3c1738d330bea06bc4f44d33aaaa548c5484d318bde17d409e4c41988225841c789529a531514aed4c41885e258468d85f52aaa267420883e7039a004c0e781d10042254c173951b1162228c4c0914b0346571cad095a3077e0f1c62086e30592257268ec5ef2aa9337e0e6801b004a07442108cdf0aa307340e8855099ab1d8466a49fb8bde184247fc7f70be6347420395591a52555430c81a50a7a145c20385f30fee556435b81cd0036008407089fb286a326416594cd12da267447f895c9a5334744b9802529c5347668e894d035a2512693c54f0c21347668e95bb1a3534763fb85f3292e555468e83af1a35349624782a09a434e0c8044d1d8c6e004c00d80250c82059c3c18189280e04f268dc96d1a3306bc4a64d1582b64c02688c5e31a1f1384a154d0d927a53b2684c7f729ad33fe0e681cb1c8e272a67bc4c30b4d33c62a7861899db06443d784072311339e3618a3c99b7064466d4cdfaa7e0dda66ec3bf06e9336e21083f92311335617a946c9997150ca6a4cc9a5aa2bbc3608af69987035c4f740d1802e00340684cbd8bde11d48e585cd0b0932e617b839f067932de3d385e5106132d6247853a996703c48a04caf85ae4972656c7f100b132ae3018ca78fee185264bc1a91e8531b62ae952689e713cc44d47e580ce2ffa09fc13f0fc9305e00f8019182d315e18494e4989f0eb40c44c4b891e165a624c6050fea10943f24c3f8b0e58542c14c378c0255645308c332c7d286635b958a8dfb18142f987e5027e1f9a02cc5f52b3d00c6018821300b21bf499244f58c0a039a1a6c34d069240ca145cfaf06963e72048c09d01221a1401081d1002618bc31e8a19187e0a2c61b8c410a4613d2623c54322d531061e2826705e20fe40674c37839e074401083dd0b8606442ea8e530a3e5054b05897a89eb13d44bd409d81221a1432c8a19013a30da61fc2bb05de109437b409d8d0a1aacb1786850d561bd432c86ab0dae02743f987f1228a2f8261ec095012600a261bc6ab0d0a1bd448d842b0516196461e8c37187e1e1c39f87e517de172c8c44c3f8f9616ec2e187e523120dc261ec6d70db209e413d925523120dc43f285bb25f130de13c83fb05e100560538047002930ce2029475251647143658642827f1a348e286ab027d27c63b989f0985301d425040878d561a3c3214055a482485c3ab402d80aa00b4043452188f203242904c278c064d22236c3fb08d930960258d0b0916199c3e74015802a455a60dc0152c75305e00a8d5a981f00546874745802a1d12605c0151afd2fee00a8d3297e7005498e4203802a080a227c015089d1d0e00a874297df005467b4bd9802a4e2a5e9c0151a352f2e00a8d48978300546cd4371802a0dc25c2c0152c1925e600a897896fb005466a4a59802a332a500c015140127e600a91d6926b00549bf4921802a49f2485c01524d504fe00a813e8c8700543214029802a00a2480d1e70c6213ba373c6070ee21f82297c52f1ea214b487c452f8a5614bc7a246518aba12562f296a2816b0114242408d8ce619c473f4067a7aa2492005c2a1001602d403380b500164b3c34d8e232dba32cc37f870d1cb235ac6eb4067a59e5b52005c0b500163994373806705422e146d68df3092a32fc01783d90ba60f6c1e385c90b820f542e784bb1b0e3974705866726e6023449083391a9639541448901061a09645f74495997e00bc1ea83c70e620cec37384b51b0e388c0188495283a194442793170df64bc46b346e7805e242c3738d7c921700bc115821f1ae923d66b6809e8d3f522c2d44067816a002c7328067167e1a7c01783d5078e401419c86e71be636b46a5923f061a213c37d88f506961e1473048f59b5a0f3c1ea92e11c464c5c1bb8b0e8d3f2cfc37387b50ba617242e087af0b9e37cc6d68d6725e221748f9923f1a964dcc7058105049e499472a81db12020a84b6a81a900de4a046904067805e361c00580b50d3e1b9c34d85c10f62173c6f98dad092a19dc3cf93171c46019c6568e0b008a49440be85871a96536491f8e55109e1bec0fc86ff051a039c72c469f801602d434f806f0d364cf43cf469f80161a7c05a46e7845608546d0469f9be608ac24a8dad1c46359c0b888f4816b002c7328e510f22242c05a44958d3e37ca05ace511cca12543c5800b0f2202d41ea802f078e0cec59f865187aa0f3c1bb8df31b5a194473040b5805e0f541e3833b07b2174c1e785c10f5e1a2c94b8dbd14b21a9414483790cba401429380b51caa1b9c36186c118651b9e63686c5186d125624a8cbe8ca3084432844959ca23994005802f1b0e1e4423984950cba1a943458df31cba39841878934892b00bc1ea83c70f220cec3da85c10f5e173c2c189f90dce1964b0486d70db240bc278824f1816125470c49f9845237ca373c5cf0f2217042c1802f07aa0f1c19d8df31cba00c40e187af0f620c3c32a941d1816304c4fc8c11181e213c81787332dce395472c86b90dcd299e0178a67195e088c6514a67805e08941178d7c921700bc6f98d870d3f0c3c72e40b5805e02d46be8d95062234e205acd51061e0c4c6a0409d8cb21b6202fc68b1b79002e0058a671ca100e6127828d05d9002e01c800b0542017c684400b8072002c02fd6e72db5002e01c809d00be32fc29e870d00165b5202fc039016a) (ReplayFast.packedGroup 6 0x1faca0f42cf884a1fcc16749b59b2e2e9c4d046fd8fda1bf24d2c8ff138e26d41698c411a3626944ae49c7936a271c16f896c938f0fdc169967f0d6e01f44e388ff188226544a68e11124a452cad1899c938f073c0e887b1084a0f724e1c7af294d26960e68805134a1ec4a1a49c188560f724dac2d3004a284c17389ee935b18f431b8425250d26ae17a959c93532a2410782251d652096412802491ff26a44a688ff0362263a4d4c9ab135223fc4c749a9935a26d4676842312ba10944ce95a3126e1bac3d487af19b625a420586012b9a258417a94ef12ae45144bd854b135126d6169801d135b06d44a249ab91fe20f24d4ca192359269621182e910491f9e30287e69347109c1bf48ffa36e008a41ec98f036e25b23eec0dd0dda150c7a5445f8dd2150c8d6443f874e4e4221cd5ad0c210d363f882ce8393170c0e4429185ea50b2145c1b31381069e7b38f0104b23dd2032c601034d009614883ab0142009403283bf052207440e583ab0676108c0e6879101ae27a416c89f2804b01942108291077e07440e583ab06760ce40128439039a0a2c3c280a0804b0eac0e6801b004a072c0ae843f26560494a66879101ae270c67f428b88be0d341458fa8869b0d441a6902688bf41d41a68fae887f006c012817d02b910e60328291084227f41df81cd03a2072c1d5833b243a035a148c45f0f4e10fc0328423084a102c01189a50fba28945078a0b143a27bc1f682f50bbe07c43de8439124a452c44b82910fad1f764d280650846109441e87dd147d20f622f83f1134a008c21f8065084620f451389f314660bd40ea8385235623fa41ec9a5134607c416a843980ca073481a84391079268e4d289a313ed20f64d2845f087e01942118425081618f431b86f71079269621f8065084610840e681cb142228e451489fd05aa07547fc8ff708721e4406b483d8c7a18bc3db86d9134a20f46739096907b0bd441e49a593d21bac84f8791213920f63d3883c9347117c4d1806491ff177c833445f80ca108c210842508be28fc5128a470fbb28dc50481cd03960b540f881d51fb5117e032842308be28d400e8423135606d447f8a3288bf579c3d4845e8c831bbc06e8bb888bf0194210840b00461f7422f94cd0ff22884b158a4488bf117cb1586408fbb008c51e8a3b0ff226b2320c9a51439117e52181b5135d10fe03284230842109421f864114422a4451e8a45146a0fa422f46418c82019421287dd135253340da89c693531f7432080651352533421181b5135526a6ad187dd0c8226a44d6d4cd036a26b24d4c7a700ca10844b4893700ca102c17a94ef299a26960da89a88fbb255c31e862f087e1b6431b80650fba19042118425134a28fc5138ce72a25269603284230842109420589a51369117e17a845e936b0fc43d38a47146e0bd40bc823924bd269631e862f0db218dc03287dd084610844d289d72a2628a24d2d56702f1268e17a87a7081620f6a7795e68c8310fc0118065084610842128a1d151a290c5198a3b15160bd41f6845e887f008c398806508461084212840b077e1fe4a9087cb14c217f421f8a1d151a290c5198a3b13ca29e453487a905ea08e41f4883d292910fe39887f914c206c4a6681b51345019621f83c7089626d41d78641004610fc3cb8065140a06d44d249b5887e0f1c2224065839a072c0328ddb1af208546ce4065839a072c0328b7f1b15190621f83c70756111221fc1cf03a210fc1fd83dd0b86286403e443f939626d41fa83f9087e19044e589b5087e53324dac1cf03a226d41ee4641804619024e5c44507f2272c05089cf0ffa4e3a4f4c1cd0396330a4e5c44513960fe405086c313d21ff40d88a8a93af1b0c52249cb80fa46241fc83f51a7210fc01194cd0c83272c32089d69397355c0128013026a072c4e589c1140a2794083963c939735640dd8a07139535660e596391349355e4e78a1d037626a26a8cfe304364042320c641147534e60e681d1039602844b089531a72035c1c289690f160dda69ccd390c7a18bc0e681cb0db23ffc820820f20e134e64e58023138706c450249bb95123b041099026861f3dec7c9830f1ed526d6009801b004206440678004904b073c0e883f72cfe59d41ee4641837626b2085c38305ea0432011c8251a7218bc32088ff00461d5c6a88013004a04ec08589ad137626944e18737039a072c4da85f1270a268c749810f1eda084c7b949b5938618f431781cd03961b5c4da86c120be40841098efe9aa3004c00d80968217209469c80230026009409d80130036025c0854d4b9a963b4c0bb8e8e9a9705ec0ba8f788217337c00d8025021635261d2815c99bf337c0b781751ebd337e747816b1d31042e00d802519be05747ae810b02e23a62011cd390ffa17bcaaa9435004626726a0c17b02de3eca69ccd35036625b24a0c465128134d64128944990332041504d33875e0fe43f14a078c7a18bc36c81cb13ae281c4e781d5204534c62f894d2988318f4317914508061b5cb3f4a0793d21b0c4e7482592a623fc50389950c7a18bc0e680130036072c4b687fd075e4a44620809b0a9e25ec36b86c110493106503896d252214f499582d3075e23fc4ca896107da18dc31781cd0396063c7238c410d4a55542a7899d06c625ea620c013004a34c2503cc4111fe28f41f08411140e))) (q (ReplayFast.packedGroup 6 0x238a4dbc45508ae25bc4db8bef919e4b5a5ecc45508ae150c534d525119f1ba446748e3932e238c29e854f17b225f2471c6190ffa238c0d9896e94b317d430949b38be2349a471c99714b2238c2a79291132e29644718bd10c0a13c43d3845908ae26cc52e841f29da24dc65b8a05149e17b453448e391c626de2a1897c91c7116422b8bd9149626dc4718a91130632dc4664bd98f4e114c22c84570bd22bb644d88bf29f929664cb8a5919e2116422b897d0bd21b045764bd18be2476a52cc7f1133e251c0d7899707ce116422b92d7126e249c65b8ce114b12f2e3f88cf097831b8c69b4b7f8692412a471c85111c62df62f685e913bd238e3d3845908ae238c40a8a9188aa115c29b86e3245e1ba44cf4a8d8d823842545c41f11323432534ca6913be21445254a698a9e1b8423a92910b8a555c4ec4a59929e260c4be81270dc217148ea46fd88521bf2472d4a311c9295629e86189483265ca908982946f0fd4938416588021d2c0b246e58dca3542069c26b01a5237617b88dc9453141c9539208940b115c22c88309403101c300950093f31444b2b49f387c65ab24f7c407205504fe21283fb0bfa04fa4d8c16327dd26be1739076935b091c05749a5934a3b4c1098ffa934b084410e8ea6933b009409a813b0182587a4cac04d2699263e20181a493030904168497b8792462a4bcc7f1129125b6a79890c92d3150c96b86e91265254e35082a08027004c534413f802604fa00ac013002925360098c3c810f004c0434945802630ca41ec013186d1bf600986fc89f3004c27c48258026306a3f3c01319a51d1600987448e53004c394476580262fca227c013089d1d0e00987428c87004c5f7463d80262f6221dc01313dd0dc600983708517004c4f941d1802629620e6c0131401072e00989f880c7004c4bc40298026190a012c0130051008e03192e280432ccc00dc1af1581004e4a280230f2e18f4009801b12a6072c0e68021129a025c71640238eca18f44a98021039a004c00d81d100460ddc4a687e70876209404b8a28804700840e689530396035c4a287910c7a5a1c011828b004207344a981cb01ae25143c89687004618f40128a371a051f9e010906c8ecb00840e689530396035c3c589448c7b1d9431e883c8ecb1d943f3896c8ecb008468d932b0ec920f6217883c92c3089475f495d84323aba4abc21704463a7a4a2c945129b254c17189a48877254c21d8a41071a26c24a2c021212123fe2fa92ba8fcf008451b80248ecb2a2c4c7462fabca18bc82c82131df118be11682151d790a2e317903705151bde36185470bbe454a31ec0232b9e346221ac38908690a9e06e8239054d18de3e585fd0db518be81b8a548c5b345c822900304263b6a30fd0572032084c77b45518c5a36a47f48221203d116e361915288770e241ca89ae8613177ca628bfe839f153c948409188561f9a010c021012225b421b843d0886254c0e791890b86172c0c8894d036218544c741cf839a004c00d8dc30612084c3b28ccc812300841c088ff05a610444ca83e7085e10d445289271a3626541f38ce112f645144ab86c302f2540c4c785e513022f3401140218042251468d402191fe0244220843b004225844a981cf05d2257422d87f31339116e31e8637039a072c3e886f70dd6116c8c48dfb1b6e08446c8445b940a37f41088db8839f265431e862f0db2255c36181d51ca6281c8c440218876110447f89950c7a18bc0e68013039e006c010845b0db2255c3618e5317f6281c6fc8db50422254a22dc43b088218f431b8013039e006c01082e912ba1fcc4ce86f70dd6116c6fd8dfd17f5116e4ae895303a2072c19c863d0c6e1f4437586f708b607c4108821d12d23ab49a3855088b7073400981cf003600846db8db917f502460e6809107ea11244d68421084a108c4b4899d12ba1bac83181f112a502464a98961039a072c011898f151a41148018215042607548608edb12ae024430f82e92192116c4ae86eb13392a360e680130036072c68b8385012e25a4a3b83f9151706c44a6494592da20f40d98d352b9e2512544cba7009a162253cc8632d1d29a63fc83fb089d23e62fe87ce900353dcab687e086df104ca7682e711f10da63fb93a884130dbc1b483dc81d7072c014824712424fd4104405d81d601744004519865a1462512c07b1449299e03d9206948f19ac60c49178456245a17fc76d05fe0de2522c1bd26ad16e62f484e10b711426363927e815702ac284922a94871e747c787a2947f153c7264a3d880e5a020b1c011001a058a49ac153126928ee2f486c113721efa51cd1a3121502ce059900e8e870e843a14a3791fe3102290c5ff0a4126662f58998946b0f2490a4a33870e504a514ca671bc11eb601787ac944f00bca054a25805e4f7a510c5ef2a8d28761d38d1494330fdc9984a138022305a411c4211045284632b8bd0939f0f2c4e749f18fe227c2507c6cd19dd282e263933a941300bc6ba4a07805e363a502c02f1b2527f60178ca293ef00bc6bc4309805e366212cc3e90611080e00d820284a309641284347853e0d1a4f9c42716f91d0e213874286330fcc18c49ef87422f024f4d39d27b90c76017831c93cb0e04b2749d7875a57aa4e7c3d917951f3617f872e827f1fbc09f87cc9397101c8c086d5019a34aca238cce938f) (q (ReplayFast.packedGroup 6 0x2aac0dd83f90ffa53042258b2902c2108c0a28add2c462c1c0ea82d51f2d257e4ac8b1916c206ec471841f07f21ff4a6080a1293e2ca41c08b07028a0bd456e81f1297e0d4a4acd4ab0375238e0dd932b11b32b140d68aaa83772d7447188d9084a06ec56283f91f95253e2128a22837723645ae81bb15561fcca6648d996ba236447149478e6e2ef2472c6c72aa652243a948d991b22c1c5b08b5d129e2bcc4a38b5f11ca0fe4a608add16521b0c171841913fd251e46c8947160d253e5b0894716be23948a28b4d0bba108c5019145169a0fe41d594c116322ca436083ed2c6255924a3c42308d923960d88ac491b32d7446c88e3836e2cda46ccb61083a2d740d88ac52b4624dc49388d916be05e45799145169a1b042a5808b15b923665ae87f9299a06d455548cf87f252ba461c9f1165120f63fe949e8f9f126c26c457783ca5134544411f823e47522b8c2e9075649da27fc9f116c113f63fe94ba804f009c0d88a4888b31d443e344578eea1dac01444558da21f3a229c6ed08365692226c15701910e8ea8589f283c71fac37395590d1e101c3f586e7089e1aac41e413f82b204fa0dfc093027f46c4064c0c30192009206cc0b12b8d021e4a6818e804f253c0138a49010e06d44a385df0f52116422b81b7113625bc47888e50c164e142ff854112f9021e04380271492253c06c813f0f52572407f81b5119e54844de413f810e29240da89c481b3021c524896f037e251a043c13f004e29244a78087024e03fc3d4896a810f1ea4229845908ae572452d938524ea17642ff80b114da226c45f80d8804f253c01384fd010e267c09f81e3074629fc1678a5687470e8c52885f9036a26fa1d1c2cf0bbe1e9c22c8457113623c4492860b02f2152c50a91451495078e54182cf14b504fe27e81b71321021e04387eb133d021e4cf84fd027e15dc5309559080e507c0438d0b236104fe203941f03c613f422683a30bb6238c53f813f14ad0e8e203941f089a298439884fd08a611642b888d31196262437382cf0dc60e8c52b444d94ca29d4527813f8c0e04fa0f1c4070c0213f4229845908ae13c427f88c32ab22984a0f86b70e62078c4718455010e29fc2268a7491871fe43f58a5c89ff13f446c87eb151e2a1c2a584ff14fa157c3a48919037e272227fc5dd08a6115c461955b09fd230e22984591186235c4af48d989e2101c30084fd2ab22984a0f86b70e62078c22a80870aef06dc53f445589e2238c27e845308b2115c5478a7d089b15c42a5844d11b1021e39f866108a61154373808721950e8e22a84570a8e14da013c94f09fa26442bb83a312b225f42a095c901fe049c4c1955b004d25664cb8963140a29244be854108a6115c30588ed11e625644608403215e13fa52ac8c1263d28164cb88e5824a049c472496389fa177c2f48a6a91c713f44718a7b0bc629aa471c5db0bba29921d1c577074629244b1885111c5258e4cb93c511cb260c4b187a708a6116422b85e50e6e23921d1c577140a214452483a30f52572407f896b9306233e229845908ae176c46743a390a2572407f8a4908a6116422a89830bb615cc46988db0b2e053c4cf896b07462fe2524c4fd1321281627e899111c706dc4b745778aee251a46fc4070c023094032804f1052122c3318a3c91bb0e8446e457789fa06d44c844fd8aee238c27e899e804f114c22c8457004d13f652488df09f915de2bb84fd11c62a1ca638a83245e1b8c5248a0508b2115422b8cb7119a14da46fd22f11be3122524c4fd0ffa295246fc6e30eb2237a27ec4fd12dd281650284fd11c6297468e8a4e940b238c4c1899f13db1814a4c48df88b2115422b853711be1652471ca0509fa238c4f68a48940b1ff430c853d08aa115c53440278bc613fc013857293db115422b854514d127663fe95e88fdb13a401445778fda180c2bb85f50c26238c2a945778c061fb44ec84fd11c6114c22c8457140a15dc5248a4b14ba152447b8a5b0f4e2bb22bbc6030fda28141678a7113da15dc61b8a928aef238c2bb8a62940b180c3f68a04986f17cc3fd8614940b27644718a0493b317644ec8614940b1ba43d4845508ae28144668b7d8a6e27ae2a282a093b313f44f587fb13b217ac52549eb96fa27ac2f58a6c8fdb180c2f8861509fa1ff44b746178c2e1fb4ae24c338c064b320e5c1cb004a12042c24bef8016175a4bac7f7117513f6471897509fa115422b897d0be255544cf854517dd306e24f84a10c4e00342434bd9890e52c2520c07923cd279e242848313bb00349fb48cfa7fa15ca27ec411119e150c52084fd152632b44ee44fd93ba101c2a188e308a611543fb89732d6a1cfcaac89e70e62198435b90d3010e13f44a486e7297113f653e845308b2115c2f184fd004e15c2520c45308ae29024eec4f113b9233e22a84570a86233ca7649df8a8614da2bbc6c10aed27764ee89df035e27ac5ec88f713d9277e0d789de93bb2df41f388e308a6115c0d789dd13be338436085492a1915de22984570a9215da60bcce117f754144924bf385be0f9c2a186ed22d529061f385e914812a462fa8403228600548a04a418d82543a4dbc5432965238e47189b711ee267a4dbc8e30fee26dc30c854f12f926de5f9861911c613c43db845308ae14f44db8ad71522290435b88cd0bc6230427e4bf38fee) (ReplayFast.packedGroup 6 0x4543c68a6894a701bc2d64a2382aa009228cca2314a629d428c914514da0b3c4d39669083a06d4557854b0d82022cb33451994a629d4532914514da288c20182cf2cd2296c3fc95210c0257248d894bb0f963264aac80a1140a1e5428c8e01040a1544b334a5b836a296c5574a75836a2a72536c1b5154d29960da8a9e94a7288c4528a6514a529762a08b5294a7288c4289145059e29ac5298b5b160a29745ac4a53944629ac8a28a5316062c2c52b8afa94a7288c1d78a71059e29ac452914514f629d45368a5294f724f449795a316ce2ffc58f4a75918e48ca536ca6d018229a2538c155022e0622536c8a524ea263c08b85bf14d2090cb6c412f825e2992535c7f92a5929a6012894d2bb1288eb26892314ca288a531cb3314ae2cea511d64d1446298c0db8a6894c7248c5314a69a28a100cb2681a315fe1bb45344a23836e593449184030346451457f8b3516222cf451195a3166224dc4938bff167657248d888df022e0304012894d02b2045424c818d0f1e1362534caff16662cec59a8b1117fe03742a084e129e929960928ecf2b3603040128159189d298eae491b1022e0304012815903c71dc40f185ac94bb2d2c58b8a5b87da58d252bc54b0611295606080af0b7e263a148c387052129461c18ad2949f54c4ad14a4b94aa1d4a524c8110c49288e57f8b3d166a568c2a69227246525864b08fe8942b2adc5598abb159607c416e95a30dd6456a502c019001a04ea4e4c0411add113e300844e8f9f1a843e749a38402268a4e2d5c50c3126fe2a7847509a91dbe0638024889f26fc215840703221ebc77e87eb089e2984aac873f0e8e07ec3218bd324320c94180968500c9113e20387eb14c24efc227873f0edd26fe3f5928b128a51d43b7c6430ede5aa23b4c7690c85047e2b1811e937b1b443658028933f1bb466549978d2a1e0a4c8c3f52b6926263159354930f17c4306854f17dd260e035816692fb1e743d181dd08e51a0e3ce8a430d061e8a4b5c2f52685258e2eb872d0ad1257e37482a69247100cb034915875e4642474d2b11245239e8ca8bfe8cff0ba433f484b8f8a212a471d3330a4d09c6132827107b9230e0928188914b048c0639274913f1794a81480b8dc6574a39dc73b122a202a02ec7b32421009e013805c8207009c081480f804e203a425c02711d1189601386249017009c4734803804e200a3e2c02710151d762f2873729c91bde26986931a0919e639887b889ff511491692dc84b3249c3d3825924b50a9e1f886f683b31fcca4f41bb884a1fcc43940d983b206ec59b81b716ba06bc56280d905a61fdcaac80590c321adc5b095c52baa2d320ddc1d901b20a9c0dd8b5d03622f1c56241bb81b20a9c1748b0715ba06ec0ec95bb165207c4a638b610dd61fec45d85f3075e46dc4a28b19186e5324350838509ea1e84ab69042854f2bcc0ec83fb0376036416987f9075e3284a5d8bf90816108c5948b61160e0a9c3d4823916ba06c456295cd2362556458c80b10d6e57fa153c1d903760ebc5fc8b610f5232842118b07082e036416991b716320bd4a778871054d07660dd80d905a62d7c0ec8b610cf21d7459b81b7035e10445ae8ac52b9e476458c8b5509fe22c23aec67916be07645b081bb07ee56fc5ae81b10eb919e65af81d916c219e459b81b7035e2d746568ac48cf32d7c57981d916c210940dd85f90fe62b14ad381b10cf22c623aec5f9158919e65ae8605293255545aa85f12b222d320ecc1bb01b20b4c20f88a503b22cdc0db8b5d2b9e2c6433c91d916aa25ac458467983b20bc406c423ba4f200920ecc8a5037603644288b5511c62d74ae78b1917fe24948a581d915e60ba446141d9804e06ec452885116aa238c5ae95cf16322ffc492914b2b42464c33c892b10fe24c439b83ed293a03fc0cb8169085e070442583f9083e1e9c4c395b716520bd43ae889f063608ec0ec87c491c7229420f80d905a6238c1749145160e2d34375959891c72bcc20f80d905a61b0c4ff48cf83aa0e1480148c3ab462c1a452c1bb158a06bc59b81b116ba0fcc06c82d325220ebc29e88a523222b7458386eb185645ac34e8b4d0a9e2d0a452cac5035e2cdc0d88b5d252214f406c82d323362bca31fc63f2d36208a0ddcaab03662cdc0d68ac507f206d45ae87fd29762ca40b081450ffa3f5a06cc0d9119e2cdc0d78ac5236202c4471955116aa10440dd87f72ab2016430c86b716c214f428b8b4d29da178c27095c281b3233c59b81bb11c6257cae78b1912c62d8406c84ff8706230a06ccb5f11c606ec4af95cf163217d427f8b2905ea22944678b370822036227fc1bb12c613fa4b7d14b1b45258e47181bb12be573c58c88cf166e258c4b5c38f15b9258e4678b3708262d7c47181bb12be573c58c85f512c62ca417a80d9114b451420191d9169a45045aa85e92a7503665af88e30376257cae78b19119e2cdc57982e50d8627cc45888a515ba2d548df80d90ef9258e5af88e30376257cae78b19119e2cdc1d3896323b22d5445882e715b9258e5af88e30376257cae78b19119e2cdc57982e50d862ef445890710e622d5436e95c7024e54ba4afc8cf166e06bc5624959aa7a3382471c8cf166e06cc55548d988260e8a433c6c310cd233e0dd932b0376238c46788d891c706ec99588e3155625644af8af31632)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c447b8ab10a86138496b893711821fdc4b9955915521adc28148a7914e5572405caad1b6e2a9c55187b70dba38941f38a9b15022a742a195db22d6202c5584a818f6e2e441468a8105da2ac43f8909a9c631bac5374a818bd21edc5c886eb1c622a045c54e3187ce58d26dbcaad155e369c9264db589c2150c6da4caf8dde36da453c8a7195d38be1859450869f0d3cb504e2b85ba043c7bb4db581ba52ca5cdc5431b692de65bc838923e12de65bc838f173538a62f785869c4f21242dc4d1f8786091c68f4e1f9c3e127a6d3c7f71b4d38961728a9a9c3f30a470c4a83900e2a0a4e1c241084e270a48bd015216e3e2c48b911c9c331a3c96782ca9c2f2a7416f8aa29c2b2a5c05b8a9a9c1f197c1a04e0b8fe25772703c77112f138163b791429b433684a924e03816237fe361817925621df26fec3f5297537ee17a88ca9bdf46f48a84b7796ee1aa2465c415119537b63cb95f09bcb0fdc8ee4dbf848e36fa52bc859027523763a588dc91970e3452b480987f629ca234c80908d11df6171877c8b23152c30588f111e6452c46587a909c21ba48c985370b2220c26f0d5f3253657226edc395072230326eccdcf14d9375e3fc92ec9b9f59341678dce9ba3119486e4dcf9b9e06d40978a9b065259a48d886c501621d4a6e7c1b5025e2a6cb34957b155d372e17181d51fe5369e2038601236257ccae4941f1b4d370eb4c8b3a9b7f109c9384da38dda368a6dcc2390dd60b646dbc0dd2b5d22865af80248ea7549445087529b6b0b64ac94db38bba530a61dc3f32c692e4636086c517212e0636086c518752dde1e48e5a96d32da45c0810f16ed360eb0e8ab699b72b2c05b8af8999b100c66d420d999a083252ac92114a926c60c089b08b731e9c2dc4add8806360a198c33115b9230e1d488c2827f055409f4a37884228da51fc475147d335620c8cd483770fd40dd4baf80d2247a512cbaf1449363e8c8824108460ba4b3283f71b1d0156333805484074a2c10142518f4e09421a3c7a9068d022e20e808a99ab052466a410982d20422448c22b112136c611593e488d704bc57742458ef20912234c46b08d2212a6d4c7eb0dcd2e6605b8aea951b2db45468b98995f0f8c6574da7a5da5a1409d4da385b20a9a6d0c3f32c6515062a08b3289db0bec3a78028849713b412541ed83da01340248064950f00fc5434d9d8f1a16b2668c78d0b5511be668846e9b2301f46c896649b3703745864993808601044c98dd09b3308b47fc4d95ab462cba119c045091508961198225203d336e69580cd19b5364e0f88f349b231adc9b24d8f863a0a02237c7b108dd362e2dd92d29b0f16f42dd85a88f03181c3c04d83a5121dba6bfc243015d35f602280410b0935e6035806f29b935d628982848dcb1b947f7902d042a421a6b7cd510b552d56763906d043a40b210bcb551d8a08bc10b4d6da0da421c10f902c9ad7063c41484d89a17134c6ad84da934b26946858229043a3f8a4d2c9a5207935863ba81bd0d49356e022969c9ab3403c6ac822b0422413a6acd0ad042a40ea6abcdd921753546a1185a69a7316ec2e385269a6b189c9d64d278ba2334268dc79f1a3318ac31986a49a2f50342d64d159b02169a686d2a1262121660c988588f4b4d743d24217842e3ada685c9a51d7133fe7c28ee702da3f1a677c47b09b133b675c82171da5339e22b87a099cb16f458c8fc90b4d336e1408c1919a70a1c332828099a3173ca3483dc94ab00943b780ae8e57090c52a424588ae1cac1224265805e0fdc132944a999b33443458d5d25f908368e6878b0d1608342d64cc38abe4c0a651c89d164131de1f9916a98e731dc63a846518e53266269804509b531fe2de8ce498c30b7c5674c4da58648ea620c6930d0e136a61ec55f0b4e01e496647458bfa1d122f0c5e10bb62f72612c5ab0b4e05649034bc7ac86062a5b0c04526b50f961f383e515912d7e0c98eb48e8f0114027818688ab10143a384548e5f1cbc06280248ef71dec5618aa9020e2c5a5aed43729b20a224e0c7b104822702528cb5d14a22b425aec38f07122c3a5aaced1207608648354b4d8eae1e7a5a1c15902aa1dbc8d84a938c021dd45498944966f0c0431988b2966340a49678a1c96532cd459d8bff16211b4e3698c9e963316f49fc46d3a9f235a2366c6d30d9a00a2397c72f00492c1e2ef85db16b1238e5f488e295e74d3499984d895db1e143c6833c865f1e6419787a095bb00bc6f24ac5882610746264aab8d421a8c0144a938ed61e144de45658aca16aa547d33327f6160a544c9010bad1cbe490936a8da328f436886cb08ae1cbc0144a8780820192541c13b004a030403249bd937a28f2397c5650e5d29fe0608a2382b2288a3b7c0c10edd29f60ac85a900de061a4e1c2fd138529ee0379452942b320c63f8bff18c104be304812f17c20b3c304812f17c2340c48a8a1494cb0ea439c874b0d52007413a9686942b04bc0d88ab70c12340c21f80dd1429295e0f8835292b3137c05880ae8a3307c498d412fa28a04bc53685192c9a0ba421182cf0ae211b4b348a65036a107c55783ed12b104be28c8915025d1f2e2a38308825f100c0d19145124604bc0db8b3516662c442a58a5716761804ae491b111be045c0608a7b14d2296c01287cb0f12045253dc609054215647024a5b804a) (ReplayFast.packedGroup 6 0x8947064d99a12a36647664e4b9f8e164c8764db9a64e36e41654aa78a962a9a6ddcdbb1c961c0c383911a9c97448c386911c9c4f2b4c64a8ae29b9f438c2c98fba9b730b1c8d291a30d1e273a662c24726d52f6e53a964d037606d41949669134e2f345578b070652568c49b893d124e231c0bc860b1536152c8a28a6c94e7389c6a1495b8c56189c3c1408b81b22f6c53a895b0362106c6e7812f059e29ccae6959b016204bc2788cc90a96331416c8af901162b32662caf7198a2d9a539cab52b2a2b2a4adcbdb14ea256c0d882cf1b722b04ae68a729b734f140d8812f159636e455a4a7396a22b042358a7305b139263618a6e92b72f6c53a812f059e06d454d8db9156123a64ad82a085b308e416c88e902f10aaead18937127624f443a884705552f6e06c81b717b629d271dd64d278a52f25edc12f2c9a52f45f895cd17b538c636183f11c612eb60da8bac94eb2bec3a9c75314e9299664a8761029e38ea3a9ce490376034c58693c516061d4c0978e370a9603647258afc8ea73924069812524ea02c49e28b0303762c345328cc90ea5392e64a8db3127929967248a650e7139260db8afe92a7254c3cf4e458bbe05e42a694c49c6f45b42e0812503220ea41fa842105ee117413893b881a706c455b40a99c8a02a40694da3992a2bf2396c72d06012dd606b93cb1c352dae5b58da316e90a9e56482a715692f6e59d8e3715d52f3e20e8bcf2b2a2f6a620cc410f05390e5648179156938fe1f3916a8487090c9b54e3ba91a454271bc6ed054d38ae3b692829c333ee4a7b8f9e9c2b3dd418683111fe6577c84c430587d2106c1824def829e1d84a844d4388364f620e5c5f70395229e739825c90e31bb436182392556229c438477384423c9a214c4290ee60e9c62bc153281d2ed61f687370bca2ed42ae9536914f0fb43d3892718ad0c1e2f28aa4860b08e436187a7060e0c1412888a6976b1cdc6a143078f4e2ed4183924b04b91fb6291920f08fe1fb2256cee51df612b47704dd787824e326dbc011001a059a6daced702ea3dea11ac2351aab3554115821120b1355680d821f1fcd08d685e8fff042a410210ecd55043a087c11a8ebc843b416410e8ef89b4f369c6da822904563be26daced7045a42f26d3cfff203608d47554d55a17a3b5c110904099bb4fc47734cd5809e121a665ceef22360884829415f80f2057a65ad3051aa61d5a629c627093d30ee79185351f61307e87c8f510a5a443a393c5fd2b151bbe346802889571c9c62982dd183d058e0b192b4869f12ac150432580ee0632155c41f0f5208e437780dd105e0d3c155424d864a0932600ce1923cd2dde1e08cdc85fb0bf408d94f0957f33543b081491bdd1ce61d583fb0e721d2c5bb48d391a605ec0b88e9a91a73b640b78fb8877b03741de48d1874e4bba466c3a70319229e16c95868e430b8c39048798abe30fa41dc5fd1bad20de12491a88e8b151465a46cf81ba1bb4b20957125550afe1ee82bf06fd15ce367874487c70f8c45341ed880e1804aaf81ec8a735254087883a89ef13843d485eb021e157455f8831106e234c46694930a7213dc2b9484b873e2dc212cc3e707060964b4448498d822a92390c1d51fe90ede3d4855d294a55f211fc4132bf106ae17a83832b3903b637582df213d00de06e82dd0dda150c27086c10bd21e9c20d8ccb291e233446883b7047a08fc46089271062212443c897f2a0e54640d582a5006e194c39080ed03e607d44254bbb885251ca5d2d50305ce0e248bd443585ce10d25cac5432a0d2dc617b9284951b52049e5818e94e702c4acd4a3b81ba267a089c549022527b608c81290049245e90c8773074e18f43ce472785ce0b7c6004503955a140c0e6caa70e4e073448b8b83155e1b042f48a9707e62a9248bc1cd059e2ac2393c1cd086f180c4ec42698dd22ee20e6caa7039a09a43938917155e1b043fe8437293e2a3248bc269039a1c9c5e68aaf0bd21b0454f83ed15491c9e4f68ab0839b09a40e687fd0e4e2abc3608437293e2a5c61d8a9c8e4f09a406c81cd0f5251f40588aaf0bd21b042a18ca71551073613487fd0db62ac45548aaf0c0a31249e8923703761b041a1813924921dec39381cd1ec11c9e09c9249153e1dec7b087370cc23d8a36dd5ab156110de36e80d51c2a3c82134caa72a422b5c35b87fb00b6531c1fd8b9515621d2c53981390db6527c5548a3b0a86039407386e904d25abc05083cb0f2a2a645b88bbb01620a04154944928aa1872134c5cb0be61fec4a28ad70d96527c1fd8a7300b6531c55887af04ea2a6413487fb0e4e5322134c381086e09a417980d915420d5454e47278d4212a433789168db70fec539805b0e962b5c33087fb03f61b6c35786ab1476172c3f1957515321e5439382eb040e1b92393c42324461c9c00c88071aa92e5656b86b70ff6531c1fd947d01b202c46d38a73293e186429e8ab117762e543208ba4977715742f187a91a1d2e7e1f98a6e972f0fcc1f88b6a9707180c61b4b7196e22e5c5cf8b831c562eea546c6e9083e568449b89271b6a2a32657c5e91549329e2ae8d0e937317a44dc41e183c200925c8c23905ae4582540c23905ae32ba405cdf52aa5140e5568503101528ee2f98ca6936f138437489b68a072a8c553924d228602c42818aaf07ce28ea281d24d2286)) (q (ReplayFast.packedGroup 6 0x2f520e6c4f1039915d61f0857484e300bc1384559954e140a287c193138510061818bda854f03ec3964243818a090a11dc50f145102e62dd8ce480670a9c01980b910a208ea153c1b1006610043f994cd05a600cc20087f3017221440458ab9075e548415386e324322aec5598577119d100605c80332a422144200454d929a45740124461acf60a8212bd1a3059102e605c8af104ae02e423080330bf2153457c845d15ed095e12b84608a9b022c5734461817208ea22ed52b17fd08ee0d88ab48173177405c80330476022c58b8b59160e17e45ad83e92ae508ee05c81b1158502e62ac85dd017208ec22e8033075e153406c8a710c9e1b7423045db96a6568c581446180660ebc22e854d01b229c432783f90116588c36184612026075456c454d8ca2118407f938524ea17fc0588dff15b111761f880330bf2176c0459573163d08ee2ac80b90bba1afc01985f9075e2d9c20f823b01b229c43278cc916a25654585842314060b4c4ff423b806617e4045854d08ba0bac1fc962315c2075411d86dd1992404a11dc3f9297611742ff951d2376450406181170e7a253411d878b2be11afe0458b1c8c9f54748dd80c314d115662ee80330116193c2ac87f303622b2439b86c30d7d156604585dd0c9e0fa42ed825503621b0c5528aca8a9b2d9c5328b2c817302e412b808b05421d4c2ed87cb006617e4150808b0ea60fe41d7860916ce1534474860b161623c48a5962315c2464c0ea8759201e3fec2ac83852a3a46ec061873d16591d4e7228b1c84af00cc3fc8d3284ab06c456440b98bba06c405c8ac884a7094c783825704a9094e809825321111d361808bd28d7f44c4af191288c9f06c455c45dd903a00ca284c0731d3d13ce1d7818c817339141504033836e2bac35f864f036e00cca5e8b3b017213cc59a8127193e4bec23180b10a821422279c033036e1afc0458a63162102e632781b70d7e2cecaa9892d118a1b1ca5e808b09e602e459a44f381b2554c49588d7124a1e9c2ee855d11da2c4439b84f28d7f52f48d880b10c9e1774362854b1495193e0db803316650c5e1f481d5062d1786093855f0bc24bea05cc12701724bea2bac40d2d5511a67358574806700cc2344317870a0c5a0dfc5130b0900ce0db8033167605e42a385df298900ce0db854701162c44a5e860903da46c4ae481170192014c278816905e2423417181d5201e155c6838513095206fc7f98fed1d421afc019864e85fb054c17e45f7832a17da170c38f05c11d2e09e8193254d1cf61d39625084e315c01247339c2a41c22fbc5f70bae13ac0e545e1824e17ec48c85850e9a5a42272ccdb16a5138e09584810b110d561c28354847f0f841c1823e8117022c2ed84e309ca2f34280c1b51551139619484e3836e26d404585d922da597439c85e088b74f14acd92a92d0a04941d68b7109da2082094c129012a063a0b2c3f108b5022e0da81b702ca022c2718b8b176238ec2308ba889c71d2c39e808b036e138cacd80b11c76239459944e3811611a60db8aea80c3053c2ae87a70a961b043058db3285623c4479892f09ca138c42088db1182338492c964122a2165c0898501076a1ccc406876300c211a23a5c08b02ca06dc59d473d836e06c4045816517c618244b88179125e1146463954c811706ec0b281b7036a022c71d845117162ea42308bb088a3114404581652b3602c471d81b716762ccc4728aea811705940da83030756022c5ed9277155e59a454d82d312bd11ae553860a81171144181846b011615ce2c788c288d711440929275278a059466480b10dba45b42dd85bd07560fd4211927716e2230c74387e305a6063c62783d1258e29e416886e30ae6107cad08937237e249c235825f03a60cfc398879120ce08d4570446b95ee5664235457396ce2be452e8b5307e245aa228c16503621006565952b1c8505962288efd08a215cc20081b7036218245b9874b123a271c3f5919902ca39841d685bb17ba22f4b2c8bd717be152c0a7860b11e2236c8a887590f364c1c3f04573884a2fe43f783a90e7a0ca2228c1b7036a1ce42288e3b2b9a2f345d98dd9175628f45d68a6517451146304873912e22dcc0db81b117ca26d45ee845114ca2f5c1d682f7259606dc0d887390c122dcc4da897117ca1144b2c8bcf0a961d4c305895311e237c45eb4451836e06c45ee841f0c122dcc1d68bdf178a15cc2a6845124652f1620f96590d8a2f1417189fe9d5b053c55d4eab883226da5b8c12507fe064417b84271b3232e2461c3ad024a49d49e292a92d0a2dc40b388c292a70eb420087af1d362372364caab0f3d15ce17d874b080215cc47c86c90052115c4a946f38a66165a276c3ad05f61dc469b86f30de2190c276926f0f3d3a8e02594f89d3f218c459868b09b53a6e17b8e391b7e27b2749c07124c536fe0ca8dbe9d1f22cc1654e8dab364f14b4292a902cd39fe17891ce866b0cd49a2495b8f3e256c2454c75990a325463a4e7989d22aaa51ec74b147a100417b83a1067619941d082f70e96100469f4e7790c636f434a85ac8ae7189c31485729ce744fc37a4e6f900e584a736c2e705c62baa11dc2b503fe08ea732c6c112fd39863f588ee9cbb47949904e5b8916135272cc4b321e939364ad87989c1b3bd474c85931dc536669118742999b090466642259b32) (q (ReplayFast.packedGroup 6 0x4aa479d81a91f5a059c1d3818f007e1cca14dc3a705350a4e01982df23b2571c57a80b1060a1b0c1f141ed81da0a4c0f68b0d08ba2c120f6c3290526022c07683ed06122d6c0f6914515022bc2184c0ed17fe24948a5808b082210bc1848bf11162568c1828af8861315742fa840306124502194c033052603b45ab8b090fca2d92149c033011603b46568b57161200cc6568bff052624c214dc2fd089a0622045c29b01da022c57f83f910a256ac5828b0d17fe1ff449294772296368a045c29b01da0fb420d808b07f251f4ad580b126561ff41d782d328ee0ca40db886703690ca61fc9477293a045cad5947d10a2451406081ed299215744a6818d02820ca453988bc865329cc5a941ed96b658d45a5408b853603b41f6808b2c6a07b4599430981fe125214dc03301da0fb459c8b0910a217e45ab8b650e6e04be2f294a92b4503b60768b0b025e03b41268cad16ce1bacad0893f11520a6c570424d80662d8a076c0ed04990a3e29e8d10849b080c6568b0d0f52101ca3d80b12aa22c142ae87f7138a1864aac8b030a7a1adc688420380662c22076c12f051e101ca3d842f04061fdcaac95152bd213d40764203ab92101ca3d87af085e064410187f714c25564656824c8407101ca3d80b107c21bf416f87f72ab21adc1018af92aba219443784528407556430080630d96080a147c12f051e00ccad1893f052722a414d8ade851f04bc01982df16ca10bc8d887eb2ab2545407280dd1e7d06d63208ae8825f04bc0da828f03b20fe458586eb0ffa51dc596835515c10a3e01981b5025e2d8c1fc803316121fe4a3b8641165506d609781b503db45145f882ed01ca1f440738aff0dd2563a0dac12f03622cec8d895510fee556435b80b10f522cd4599855d0bc6186429e8d0e825f06d409785f9010e05e43fd95c5252106de57c8b0d0d9e2cba097c033025e06d459e8617036106d60db81b5036e0766535881c836b214407285f918b632440da8c92836f00cc097955101ca06c447b8c55191232140dacd9b01ce1bb42ae85e309c2267c6969458836300cc59c417980662d92097cc8b195a3232045ccad1679021e0198b672b562d8a019c1b7006501862708536806706c401983290066022c0438061036a599c0bc812f228a46ec701828e82f31fbc2b88a9e825f29b436085590bbe5084184892d0a0223144c596ca810f00cc045808700c1034e1c289aa810f06d420087b7153a05e48a28a6d03b258d41f68a9e80c35934019c08b03da0184019891501a6151c0438acb0bbe2552030c1ed08d201840f6808b006645148ec812f01b2021c52e854b0bb62d2c5328937164a249c71b8bff1629018601991450116177c043806106c2176a030c03323b207b4045812f01b2021c2288a7500c22d6c58b86c12c6a1bac20e8e37299e0ed45938def05262ee2030c08b006647642288a750bbe182c478914b2b46022c019812f01b207b42ef808713362c7c71b959b00c216ba228c08707da0c245ad8255ac6a2c120f6c08b157a00cc8a291d9139a04bc06c85df010e2cf459a8b330a960c243058b1111e245b48a585c12b4632546518afe8117193c0458ac90c9e022c0f68ec910122aecab28451127907b63278abd0117022c0f68255036a2aba12ac80d08d259845a88a4f161507b659d808b8b2218243dc80d9025e022c0f68255036a2a7c3fc95c50ec6599a3dcc609101206d45508a652a4214022c8d64d006647648a2812f2ce62ccc2c880d88c9f021c5b38acb167a59a4304ca6b006516be0438b2e8a8303344e586d50b5d11a648a803283b306d40438ab08227100c3b79186810f11a40ec81b70c122f84045964d2b36030405895cd228a0ff42a08c8f024a2cec59a8b330d82152c3058db3075a23cc49788c10f72044c39882a11426021a234c46903b206dc588439f965a33e459241e187fa0e7c6df864f05ee4ee471c81e088d311a40ec94bc88d306dc234454183465932234c1d908d204bc019964c88d3076406c964d006645148ec96770a822cd42ae83090c162cec47987eb08d120368a2803288d70b9457842559bb204bc01941d984aa076423581b50fdf00cc0458a9e88d7095423587ef293e00cc22783288ec70a3c2a396a688d706d418182550c121fcca4f803306522abc2a383f92cce588c1478dff03aa02c480791bb0aa90a3e0198a9a84ab0a3c4a787b7084a203412a428f836a11ac54e8763118e04bc06c846b08020fdc55791450ab229b436087a7153e0fb4a108925125a1fcc48894bb051e2a82463c46b06510186058806088d753a43b142d9884a1fcca6d417980662abc2ef8a9b02f20b6449780b1118e46ec23547638fe610943b183f905d6112a3b1c03303621d8a46ac0dd156d11a653088d50e6211a2467cb3707b9230e8f08bc6917b1904592482181ba2c2a406d19705d509561948ca104a91f8657881d515b50dc63d087a30cd20dc23e5c0dd15fd068695c9481034114e61f481d50a710936216824c8f3724943ae476396d62db229cc2f5070a14e23a9c15326f91cb62db85368dcf249c41c83f31c22066c35b80b127ad1afe1fe89d6882b2b1462a841518f50b6e3b88c250dcd0a6e1f082db2a690a3e420841b05ea590444b828f05361c62328c6c1070645ba1aac2f506a917de2fb81ca8c9f0e7c74d45dd8bca) (ReplayFast.packedGroup 6 0x24e4493888911d60e7a14dcb490a7e2d4a0d5c1ab165909661f08b4916a62d9c4a08b5a833b019449191d900c602a4656858f0126063403c829b06a61a8c72d858f00ca32b405491d91246018c049818d00f2022c3fb840300ee2bcc0ce82d300e217d48a080ff2286006412081910c1a09642058361083b0f8c207c23f08032cb45938a5111610f8e5978a5116ce17745ad436184962cf21a9c95b09b10a6e3c88d6a84b30b449d591a5287e468c18094ad24461b22125cb2101a62b520cec241050652d474940a980ca17d41d380a92bd218642e2819d024e0a6c8ec95c70b0a063c95493d2833b019405495e90b8e18641d385f5011606748a2951d2b8a33c4178824b1ae6063c0c680150d064dccaf18526833b019405483a7195a17d4a64840f024206840ce82f108a20962170cc45190a1b046e541218116109caa182f1140102a604580650fee02a409095c7074e049c0c7803f03460f7c14d85f523b2347c213857705e24abc371819d08261f5c49f88a908260bc436e8cc905c21ccc53784330bd227cc577419d8dba332420e412180ca1fdc1d385f50116163c0c88121228a54740ce82f10496201c6b9818f031a055c00a91e929f6002c200424b874e32b41b0824b07c60f0ca3d419d80ca0484a8e914501521fdc1d385f517a2153c1a985c7141a030c8e58d7b253a0bc40ce845188260b8496b844d926e24fc49388a917fe259456d42e195ee0b84570419d85e22bac56a86e90e41048605480650fee0e9c65685f50116067409086dd1a3e0684178824b2c0a35cc664841d0c762b34aeb8ad884970e9c2138361058e0b348d291a3269e1d5c3cf837303120634091809a824306742a98065074e022c2c7806302ae58940c6878b297201a409082a0833b02a403283a70116109c65685f50b1e06442078d1f033a4b74a3d8123022e0f041ef83c70a9a0684178844d1cba0e9c71c91e901b60bc42a687f70dba109c664841d0826114430985c508a61174234824b0d461e7c3ac87d5126e249c5ff87bf0bd22d2a125c3a7084e0a2c245824b09aa0b0c0be837488d31db43e6445d8f22342a229c9b716a1114629e860d0bae56141bc8bed0c76206c570444d884e02bc16382cd0d622a120cec0650bea022c1d3840f1a3e1fdc0548427195a163c0c8968525524a040d082f1255e0b1c6dc86e3234a50fc8d1890b0ad21d5c3da85d70c1a0672187cc430d8a320a0cec08b084e0bc416386dd0b1e0644664841d08261f5c49b8927061e06741b582091a421f845ff910d0a862d42187c18f061e3cac189830d218910761788ad51b962baa207c0632286248c06080190a991006306898722ea561468d856887c75474064809b022e063a1b0c42703fe4bdc71c4353aa3a2f442a685c5022e1d4a054c065015217d41d38cad03420bc412ccb3d15f20b8457140a9874e022c656858f00c6450c8a28923018200640ab96250a9a06346b9878b2972154c0908b4880cb00cc58d808b00ca108c4288259075e56c40548a02851f1b0cabc42598116245403240a985a600cc1fc8b5715be2bd40ea83e90ff22d8c39b85e517fe1b0c453892b125a0eec43f886b06362edc12f4065851e06c40328033165610341c182f507da022c1aa8b4f0bfe02a40a78b650856451457a82e50d862ef44f988b104b21cc44518b57046e210444281272c820d4c2c4858701b607bc23f85610c860b421aac033081a022c2f486c119f245bc49282d305ca21048a5888515ea32541208b650856053c194d641279e0d4a147c1b100ca0a3c01983a701161edc8a28af506521cc439b8b57024e335c2c49315168a11fc2e2856114861ffc3218bba865300cc2088bbd06130e3c56f428f836201940198b4f19f21044147893085273a946b98f28815300cc0d58b2a80cb02a414981b0809307ac024812300c90a4e019841325ae24fc147c8a912ca2b7a054c03316c6022c019844f16c9022e04580a92b9e2bec05495cf01160c241fc95b508420a4c054830926560b4c1fc95b5084251f40588851051e32b4ae7808b18e2317c6cd855d029e5904539884318de46fc8a293bd18710c26184828f0152573c0458b1107ce03745c88ae7051e02a4ae7808b228a58d458a4309815232b404595cf163d0c163fb8944851f02a465695cf01162c7458f95510fee46c43d48b172ab2271430c80b10aba1adc1478b148527190458740a9806602a458441c190261662054c08b01520a4c2fc842f032e05a40f689a7278a09340198b2b16ca2d3c0a787612c6a1bac1da914d038256740f8884d11050b5e6fa87bc852700cc04580a903da0a4c2c78b391656053c1828af505ae00cc57a87b705da1b0c9e28e8d0dba3eb2182c033029e0ffc8a28b4f03462d5c2ae8a728527573412640a9811602a40f6812f9c6e212a054c08b03da0ffc09289f519722374398824d015200cc59c8b6516ae0f9c09740a987fe04941d382f7277206447fe959b278a02a20f6c033163506de1df8d12836b2ffc5ab40ed8066103c1f68b4f16560b7c2f486508117022c21781ed036e47641768bf1024e4b7465681b501da1edc2c78b0d047e2bf414d8304836f00cc58481b583da03b4045829323b210bc1768bf1024e4b7465684110f6e163c182829b036e2a040da429b824e0a6c96e430586061b7466496851abe)))) (q (q (ReplayFast.packedGroup 6 0x44c2fa92bb0a7a32b407e80d3163a2d9c17284130c0655041d18cc907062f445988b2c822700cc07e8b6300ca03640898b4f01862d5c2f2951d01a62bd458d82e50d86540c4928931229622a496b857516ca2cac1d38a1d08522cc43c0854d246249e421f4113806603f45b180d315ea019406c80330bd20b94aeb8bf30a8605945b28bc1161103f6019806501b2034c300812319562d9458d8af50066104c03280d90c0232ac18483a28187049c6b4855f0346571c93381170782030c089818101fa072c3c48a5280ab034c03280d9032235a40d195c7193e11f41e3922900a9048e6d481e30fd604fcaa14121824e35a4ae38c9f1d46045ea8e818726f6030c51141138bf6049c2af95c71afa1b4c538818902b20322085c513288903b666e80ed221612e486d40ed897a37da069c06501b2012421b8049122a019406c82cf228a02a607280d28093019406c91451246042c03280d90806068c02487590ee22a4c0198b1b16c62d945ab88e72325012603280d9009203b420181a3022602a408b811f9246100c8a0819f14fe2c6208bc0ff00662c6c59c8b2b07060482054c0ed168657248d885ad04c6045c3b7811f0151044e03280d9009203b412089230806113c303842b1a6e349c61285ab022a288c089872a81db248c201877902b61cf458c80c10349012603280d900921de45498923228a03b4085c5f52576018c00b80190c06185452d85528093039403280d91246100c3958a230b5a098c58c91410216045424e807b00de0122090c03316362d8c59585dd16ad012603280d9166245142a992bb01da00cc25582ef08aa01243528e2d2119044e120840300ca03640c8842b1a6e201c94091e90de24b64161811319a6287436b85ff08dd047e0ac80750b5903b60198b1b16122ce40768b62821b00cc58d81b516c5034e073855501a5042e091811714a902a630084550032127403d8945021625ec05486d08217180412084550f5e100c0c891a523c626f43a682bb2631034e0198b090fba2d3a054c73f0f8633ac014408b891a16a2032c08b00ca02a433f8572815300cc06980a900ca022c5b895cf15ea2cac0858b6510164f145a7410b80ca022c22d80d3806601940928d2b011602a41d68b712b9e2ce45a78b2b07ce17a40a780d316ca0b5c3988c9b15be0bcc1c4810c81a700cc03295cf01162ce45b88b2b015204946958b4f07ce0ffc0c889c105e62b7c1c48354815302a403295cf049902a6ae6806581160194adc80a900ca034c8a2810b18ca32b45888b1d163e2b9c0ce86c30a8a54943748b13126e29bc49385e524b62c5c3988cf482171fdc4e240d3821606ac05480d300ca32b458f8b152bae2b9a069c0650152450c0588b1d162a1b04069410b80ca1fdc0858121023d042e3fb955100c65324049810a835702a4588419d963a2c7caed8ae681a72c7458a89b919f102a6032808b2b72019465680a901a657a430c85c5033a4514ae281ab036e096420e41ab8bea049c0df95c6833b01942fa80a9011606ac68f819d00ca02a406981ab023e0d84656823f083906ae1b080d300ca17d4a6480a9195a100c03191d92282024c07f810b04960f8a0cec1a32b8e0efc95482f12b11047e04591b12ab2550c4f792a903f60bc4747410b8bea0c1446f87ce81a702a40328cad0bea1fdc0ce91450536049cae3830f0e621e4c0c4818f028201ac064811f06a6034c0d5810b05c1034e0328cad01521fdc0ce91450536068c1ef95c70bea049c18787310f2606241a9814101a62c843b08c9505ae24e42d981c086a72cf42088b67165e0e0c5de8af8861f4c542c485c50a26184a14dc065033a45143fb80a9195a107414d825980ca06ac2098cad04b10b865748d2916450a6e0328cad01521fdc0ce9145036f10745908df51651067605480650bea022c0ce8793036e347c178829b024e068cae38589077e4aa40259295239d0a6e03285f5036e06843fb80a9195a0a6c170841304b206aa170c065195a02a43fb835285370bc420786dd191a0b8461141b780ca1fdc05491d9049606da12cc44d192a389c17384008497092c11fc4110dd20a6a0dbc0650bea100c8a080ff23b21fdc0548cad07c62cf20cec0650fee02a4656858f033a06dc22984ff08a209640d5830f01fe332411f430f873e4b7211fc30f070608fc2ee846a861f2ed459342598dba0c3c12c89252296325463a8c7317024372187c6dd18fa0c3c6418dd1190d114e09395c7073f4aa41cf445180ca06743fb80a9195a10762078b3c873f4b740c4968502cd06de03285f50116067468f87f7015232b41cf835305e21074209845101260a6c3718453059606dc16444539166017c31986270d2a2d32228c08b031e063408b84130b1e0a6c0b386e31d2510760328cad01521fdc0ce808b0bea347c1cf8353081f2d9c206cb2f16b62be41c1840d128d0d4e59e8b3b06a6465412c439f8346571c41283bf25524a5473f4353992a2c820cec0650fee02a465685f50116100c03191d9228203fc0ce806d00d20d8420883e305361b8c16582d3081d0a6e3eb844d03550966a108a14833b01948ec819d0bea100c8a080ff228602c4031808b0fee02a4656818d06c2104412c82d30839096620881411d261b8c1a9829b04b10d8603280a9195a0d82069cc7901a630821a9c7d7126e) (q (ReplayFast.packedGroup 6 0xca40dd8d9702f20d8420c927a85630d0c12482e903a6061421182b12ad605e41aa81ed03aa408c374810923c64092180c42307ea0bdc6cc833a856309841a1824903a6061421182e906aa093415883012ad607b2180c1d507260e1419483e3122e48641b082b70e6e355427c865b20410ac633d81ed05d20e141f183012431098617483550686074c0c282b103da0754130844120050c064c486432c424eca130c24903a60614174835506860ac40f681d51ffe0c0408482610fe605e48f186e920010c060e98423270d0ac6174818503a609241fa82b107aa1ebc3da8df924ca0cea158c3f50686092404481d3030a0ac43fc87f302f20c041f182f7146e0cec3c283b886030ba41268355060255a41a9430185d20d5412683f1179a0b56183836085630fd4130c1d3274d092617483550d6e01f436187270499074e1d581d2843b0fbc436826083a70e941d781651a050616174842305a600bc0c28443087a30d41a1821d0112074cabb86652b2e0c7400682af0562092431b82d483a7108c3e4824d07560d541f88343011200bc0e981e503ce588c0f680110c560d4c1d283af06020f8c19483dd1102115210ec6b70439061617483d7289a55dc0c2821d86aa01f4361824d07f623e20c2c3d703da0d0c174944d27965204a3f9577005e0874b4f82ad030a431c7ca83112275061672982d3088211ac104818506510f5e0e982e908460b4c1eb844506aa093436183f11ca611bc1a98bcd06c217943df892d10d6097c12e80b1046e0cc493a446f888a0934174835507ae2e9c01781d305a61b0c72983f11c222494496914b10d6097c12e9637016208dc1cf8a370a4634e41f1853d227a1b8cab281790fe65742222c6a907af0ba439c82e90cca1adc72b9597001a00bc1a180892c0a0b5621189890212273c1688a3711650a7638e8e10852303045118c4e851f019421b80d883b3016c8db874903b2538a10dd49701b1069e51f85c70dc104263139202820f07b41c9834281d341347d3859320c9038e8f18e7280fb332456b839f0d8a0d52039c28f078a108c222828f00fa1adc07183d7078a03a46c8966505062ebc83d829d00e615c4b3280cb00fa1adc1eb83c50506064c0c885d1273e4ccc09a821b0b16041c0848b68820f01f469e870d1a9903a6147807d0d6e038c0c98191075646cc006807300d25a540f2813501d22acc5668a9915a2041c67981a6851f038c2e585c3051e583c3fe82e9078a1f8a147c1911a05038e1d780e2843703a410d800d0539038e07191b284b70f5c1e2807d0d6e4802071c06900e600341e2842304b60ba407195b50685096e1e28444843703a49a681a397923304652821b1951038e52f93eb01c505960b2824d03da0f8c0d18203084646c405895c901fe1804ac587f908da1adca4f834305a655e41aa41a38686059412691b10162572407f83e303da0bd41c281a306aa034c0668329073e05146fd888b102a28ea0d1c3e904720b540ea886904b505961f181ed07f2059419480d303460d541b08737051e1b0c3ae428f925621fc18b834282cb0f8c0f6829106c217ec20b816502f253b449b91bf124e50848dc839f016203341aa83430d861df20b2c7f303da10941f1829106c217ec1c383ed05ea0b3c06c816510f62494a108343073e4e1407f831503aa45141aa416585220d842fd8387028a0fb43d382f5082e210444b8d43046e080c0b2949f23724e141698355068602c407f828e88d711ac2218f7502ea3b2a235cdb502f605dc748445d849a1b041cf445ba28a2dca22ac2f5020e5092229d1451a0511467f282191d51113e1f3916e885313442a9441d899e0114244440f8c0a186c309403380663162206c0330a051006019898c87c700cc595439f80662d3a1b0c03316ad0d560198af486a700cc563434380662b7a194c03315590c660198b44861f1fdca4843098c065262182cf871ede08547b442e585ae3fea170c3f307da2ae216bd0b3042a40f214dcc091822303460996cd19f1096601981ad0a05092e12094a1230d08fe3ec8207927224ec40988150e5a16520fdc77f1b11078e3018bd0839b273c16641cb8cb245ca0e0c5f30fee18420dfc7b30f6a00a20dbd64b071a2c820a4c7f100b223dc4f886a10d46067c1038bcb033e27c43f881b7038206fc0a48ab315c22fcc56a81ad039a1094a6f414993e206fc07281cb03e2052417782dd01ba3cc20e5c967006e2cb20e0c19f13e22b3c5818b0b156e2bf42f483f30d82105c0e08ba515fd07060cf8b0b16061b044f88afd245e3124167842507ee45cc3c780d92b6a053c54e8343071a3eda0a4c03313e248bc62482cf084a0fdc371878f029203620dfc0e515b22c940f882dd0dda037479882a505de21dc16788472c8203620dbc6dd05d633240db81bf15b2070459241bf837e07045cd8acc838307c416e9030837f2e6c57441b781aa0bac5678b0315ca360c1718f08829356d4281834302920e3470c419f8fe2067c0d541b58be60c120d5c42b28bd067e3b495d2833b15746254165829e210444283288247157418c88190b710156091806501b2044c30185f5257614f465680fd01a6067402a80c317a22cc40b24055822617d403280d9257614f465680d301fa067409186030aa6015409f8165abb6103209fc8d1098e40a2091c06501b2) (ReplayFast.packedGroup 6 0x1c14839410d805e47dca1b850721d5041e9939321058d040e262921e810b0214150406789b607ba019c4650541007608186230066019c00e853f0615040e033803305ee00741ff819108420e745e69149021a0d840838179134e04bc12685e52b4638c449b8355124e114c138845d0cf20cea019c0670066040c0dd81b08207040c18581b30651040e03380330206093400e82cf0ee206c40898329024a13b410181ed073e117467c892d10d6047cacd8b4706a907b6033811306524f1400e411380660b3c0d981b0820f06ec033403382f2040c12683e300ce007408383ab179a0d842f2810d1c62568c1aa8939006645144448329073e0514b1a83b511960d0a086c59900cd041e0bc8103049a06c41f38107021a116c60b839e821b040c12683e707c61064033801d024a34ac1cf8ce1126222a421a8342820f06c41f18103049a0d540838329003a019c18583550d860f9c73382d48207019c00e8601020645b4311410783620e2c20c83a2820700744d3806780ce06c400e81130c45019e00e810307f207b4a6094bb1012041c3f9824d02f20fb403395a32c6a5b2c49b839f016246fc8a283550d865572033c01d02060fe4a608809020e019c086430b803a0bf603280d885b335940f042a58ef20bdc3d088232ce24db2151c3a50ef235bc3d042998fee5322148c5bd2d8d09be301843884c3337c20641b7836e2b5211ec38d18b908de2e386148383154c0e04049ab9e012210ec1af1591075e1b2807703ae22ca0fac487261e12120ebd3cd03ae4b7c24b869703dd07ce5908b3516762af44b58b1083df12c415041d7a64e4b7c0f784db03ae0a820f8c42b2a7107be1b2818102c1075e96f8365095226c42584165812e027c03784d2829b1e9c2708b6f17cd040e0b2801c806700cc00e40a984c20a82019c8a501a60194092959b0522036200ec3531a0600740198be10206035408180a9073e0d5405b86c5051a041c2d786dd1e120b8c1a14103875e464405440338066106c1a9801d073e17ac6818be103760b641d787f303da0f7c1fd83f7014209341aa82d30f4e02dc3638239043a38bc73a40339a062f841d787f3020e028200ec01d00661fcc5f0403397c200746818353075e1094a6684492b4e2fe4169810707ee07b4126841b01ba0d542f68870803b05e4681835317c20ebc00e824d0bda0fcc01991912ae60d52019c179040600cc1f183432b4624ec43a86eb05ba07c406e82a480670d4c6818179083e2f8400e8203049a00ccad18937127621d41518237124e459c39886eb07e617b453786b707ee0ebc210826f087e03640818361021a15746b182f70f8e32dc19d81190662137c13981950b8614942a6855682070d4c681817917c200741268033087e03641fb826f05a60d0c2108203083e568c49b893b10ea0a8c11e83bb124e459c398893d108e244443e88390dd60fcc2f68a6f0d721af435b83af0802534427182fd03da1cd414c82a52d4207bc0fa81f3028205341bd862505fe203c3bb810303ae066c18a80b1043e1fb429e871a85330d0c10181790dd6036c0d4829904861cbc2a681570632063434e806d1f4634347d242a3849a249c8b387310dd60fcc2f683af0f5220bc179833d03da043417a830b09c60f8c373842105fa0b4cad782a301b607bca35872e867b1bac1fb8d63067a0d0c08c82dd2b5e0a8c06d81ef03e21cbc1f181570af900ce10185ed1c620d5200ec179083e1ea441d801d194220244a885af03da0b4c21183e306aa00cc1f582f504720ef22d7c10700391666101810724ed16562ae95250aee24dc49c8cb710261bca298c8cf05a10d5e3b0841906ae221c44688891062238449c859b0a6255f229fc12502b6313a258d65b0a7e12c477145918bde3cbca48458b858e20dc1654587837e2f4a2aaca0913ee08644fe420f8aaa38d4107895c8aef2e34a9245758aea2fdc61645758d861b045fa4227844e15d47f98231203515d611582232125089e83890bd044e3ffa2b0c56117b105ae0b58f7e8ae705d40b78f648ae33a540b58e9c8ac352c402791548ab322dc30a41739f86429c0b98ee28aab258481a41c18c0607022a5d29f0a96430c38590be8a974a7c2a587052179152e380929e8a0314040734215842a3a2c79982131e5908562a58e85042a3a0a2a5c22d0ee515263588524896312c47764547a01e5a34ac18eb68a7f12f472c4503a17e085482145019aa613fe0a4931089fb09e41ee44f9a1f223ec88e44418366110225dd0b702e23f4217cc82901e60be4b3544b58b7a4f9a257c71f149112b682590550b263e82255cb79256e2e7223ec3bf1b0911be2a482a088d706cc20644558f3a11cc3d144458c4e4742220c6e90dda315221ec5ed14dd0fbe3c9949087af16fc9bc43b996324aea188c49f29721a3c4bc421b8bea019410d430787f213f209dc55f0ace04ea158c761047d09862568261096a12bc8744261a20212ec867425d926e20e449e85e7113225640cd42498ffa37f20e9c54f038106166de83251165041e10181d3030a0d0c124808904c209749728329020e0e3418083e284bb080c0c2824904c20934174835507e20ac418383430112074c16983010fe607b4083817903aa0ca41888925125a452c435956104b90c46126810d115621441a9430786860f8c1c2838d03da))) (q (ReplayFast.packedGroup 6 0x17bc14d84158b0a16242e287930c290a6e00e85ef034e0f2c0c08183070201140fa8a4d07c603642e28615074e0eb4aaa878d0fee04941a982d50ec226ac515829a8803011424283e38bde513a194c5a90b7a3674a4b428787fa0a1a11bc603096a1a7c1dc41e38b7e08da0d3c01d0be20f2c1f18603292e078c0d383812aaa0e9c1d687f705aa0ca45fd81f287c704a406c43d39b9e432a1e5c01d0302060c96e803f00ca0f2c10d80d903c64cfc6ce43cb803a060c96e803f0092060403292a90436036404d8d9d098e23fa16ecad505ba2bfa150c4a908e1000625480008107020c15043bd89720a821ddc4670541020604082a0876f12cc15043b589260a821d1c49105410a3e25e82a0824b0a3c87a411382260492083d1e5020d0e7e2b9857085f303c417c407d8d6e01f21cec0c30bc10e6e1208d1e872317a4732431181720c42081c68902050e3662884148717197420e41fb8c0e07ea1b2d1b700390afe21382be86c306fc6074355837e1ca21a6c39507220e2c603434396f212ac5bd4341a6e25a94076432f8cba3352196c4fb256902e600e8e0b1c0e1fc405c87712ade525c986833d163201e48f787991a1232d216dd145081902e605c801c859f4b342af8d508293451417640b98c0e1dc43f889f1059e0cbc0a4832d0c220a4416d80b8865b1dc43f882cf065e0524b698552859f1fc4b698771059e1fc4705834d07920efc17783cb1c0e46dc1a083430f321e843a7832d22e6451c5f8434382921a14352874f1c1d0d061a683cb077e0f247058e07236e27c43f8860706860d0419c874f0f2a45cc400914721121b942ba4343869a0efc1e48e070fe21dc41968e7d09fe1e82196c7f1065a1e640a4945a834f00742f88615001606742af878d0f0a4c5408d85f702b235e40c6419d8abe30f496681550bed04a600e85f10b1e01940ce82a117a209c467885c50b8e1fdc0948301034e11d48ea92390b06046c095879109ba135c68280930e5e0422094c01d00ca17c4aaa82d5033a0a8467895251272204c49b87f70dd2157409483530ec22ee40a7859b0a660edc65b85e7159104a6032801d033a0a8467887f70be2555416a9525126e249c2b58329075a2f442e586e902522af459d88ab15d610ec27a80e515fe0bbc56a82dd2b1d04a6094801d04e206bc56483e70bca29bc3de86b70d861cc46988ab5018a0ff42a6811919710ca61808b29035e2b245ff8ab886032b0c0d78b34833b00740328545091e12a42f8955505aa1ba420f9525127224ec49f8813102a244445487450a6e06a406e84df0b6e06742cd87590ec20ca4930869d068635c43898301031d0d4e5188b208687036c34e8c2b05ce0b8c59a8b2115fe2bac09582430e790ca61d383ad161e2c844b28ad2860300fc022897685ab2b2c0d78b3c853b1dac2b2428f9f9a164c88f42718a9e0072122c199152d073e2f882852a8a14920aecad915c62b34aeb8ad4826f3b8c0bd90a6826b03c40ae8779254503460689347026a04dc0b1c4d900ce153c41441378ffa03c491280790f420ebc6a441358ffa1e8c1d783a50756058c09b40d18ffa1a8c0a481cf01a204d494881c909960a3c3c387fd2d6e4cac948805b0f0e477c3c7853d05a609c43ac869b028209141fa95a72d7e1f8c211827501ce07b416a829d22450b568cf8b52853b1b044228b0a848b1e3c8ef93470d3603c40a08995027a36dc023829d07ee28641a18244853b1b7466496bd15c22acc5718acd2ad22b4a138d3470d3651dc6fe83f7132a1b7466496bd15c20a7455941358d461e3c3c381490ffa058c16a877906da074427d842101e204d41fa8943067634fc13a8a1904e2039c2ea8cea85ab058c3fe813702c231342f78a210996330a0b1c437060e0582068c0d1075e0e941d58795026e10dc19441378272058c2f7887881a3073c3fe80d10846558c50c80d50f3a511c398934702921a8434d80f106024a4499595b5194214f426282d307821b7419e813701b200346db882506ee48d4664835505aa0d4c2f485eb0bc62faa1aace8106323c7a16ac35306aa2b0c55a82d515910d5605b829d15ed0d4e5a8829d15810c063fe81cf01a2108cab1832906aa48ec0e787fd01a22864211956306520d5409c91b70dba0e6c3ce8603288e0034b0292c306a61d0c18092350ba2170c2ea892886ab28842628c2686a71a8435181bf28c6482c1bb8aab0272506c1e9897b0d624e82194c4fb065103463508d5d0ffa1e74a23934702921a6c07881410c32028429e84c505a60bac1fb94bb08920cf406c816701a20d0e23e86b703da1c5c4868841134a350c56740d1808e0ca403280d0867b180c2ac41378ffa4caca238423232256c465095b50dba04dc06c83c1078652443b285c70d6a0adc1bb807d2d7a449c571876115a50ca60788161060e18fc09a43198dd22b8a185c7fd02d20d140b081451fad0aae36d86e928fa1034948851715ae14f41858419228a0fe454d8aaf07e21b0c15591ad153a0b4c21194b6862b1b0c557430b87f21ff4a5d8aa085ab15740a642618c364aea126c69700f6180c8e84203836607be0d68abc83db1ba43768b0c8363140c8004179831e352c20640f981ea03e40c38260825f3f440b78ef0824b42fc856870920dd03b6076867c82270494089906a824b1c4438390b08227) (q (ReplayFast.packedGroup 6 0x47407381ed02621afc0b0413189764564206411d84920072043c01d2b9e1034ad5830b16a60074a4e81312b562d6c08e83f5086e1ff40ec83ab01b2021c224855d028e108c5398b0c86170074ae7840d06160c1c00e949d02620474593843703b203642038b2c86170074ae7840d086e0c2a2fec01d07fe51ec05895cf081a17d40d98b3306ca2cecaaa85fd16791a7e96b86e923391a760e8837e836f592c0db434d8c66127a11ec34d04791a0e6ed8c1c8cff141c027857f2cd919f6836817b1d8d19ee6308ad48cf30b9c16e46518be24cd2327d10d21ba0d3c87b45ff8d0a1a949a79359037a17fa31bd3710946189c130462ba1ba446c08090f68c4b00843608ac9035e2cea311d04b26be3ae230bced321464d7c853460ba1c243ec9af8ef287d31a041f44609a1aa3b9c9af90ec83ab075483f46078b3a52e2300c60f17dd17fe4a481ab1aa517f6a9483908bf733542bf847f8c4e11fc00b91e68bf311cc16745f79c7a0a3c72745e1836630722edc5db1ddd177e633807919bd176e1db90f68ba327acaa045b9a59e52e49a99479231916be934802c88bb180c22e956f0abe05fc6684599a23643dcb6f8eee8b0b180c4318a790dbd15f6b6f81011db915ce3cb80ec8ae33bbc2b2d0dd280a446a2acceef21ba4d7c87b4557877a437223fc62908fe13ba2aad121051e444a2a7d0e522260ef477b454d9f7605c4851443d8ef22c621d0c3a10ea25382155d07d21024d7c76642158a9a085400e82ab077e1b0c1278b970dd210f454b454d80262aba282cd2513d643ca10ac01d15361ff410a446d8aaa286c50b4447acea348a140c241084e227452b407385d2108c12083f70a0a4abc0399605230e0a0418e8be8842b0854558820b293e039ca2a80e50dd23d6a1f0c5070afd0efe5588215803a5b44206420b881a451492641d59d8e4d7c83c40a9a10e41e4080907e80b70efc97a401386ca2a7c54c801d0fee0d9420685fd12ea490c00987af0152016c1fd9401042a153c04f87e3074a1e543c48d0902c257c41058a2b202204940ea8b8e842b572c00e40a9803a1034009897505e1004e00e840d06ca1fdc4ba93bf03ce15641c08a990026155c1d889f101522e8446c8b88815310344ba83e1070215341b78b9280271fdc30c87f7081a156402d87950f122b5c54c93bf06ca25d40f3854f0a22027c3fb840d298e111c00985fd08da342430a842302c213d4a2a80e5042a1a5c05484ff13a9156654c87f7014210343fb93bf06ca25d40f38557081a1fdc9df836512ea079c1738fef05ce26bc1158211212a40d43458cf10d49155e5bd8b8b173a153617181d51fdd15167128aa28a7f109c1208e408a2f180cb2945039c96444227fcf53070f3c942c98f44847b0d0c11e8c15070e302211ed2b7047913b612094650daa4fca26ecf491e8a4b6c7a644db9e863d140808f4c89af349406c44bd886a00fc6b844b99e2e12ce78781011e21033e1238241019d12c688f810121c512ae198813c89534cb49b044938c0643aa1f4c02306a21d9a12fc3e91e12097c790819b08860c3478644679456119a248c21120b50ac669282b0891f3ecc85385932171117630185ef0c2a157c8aa85850cce1e4c3c2817919ee1172238cfd502de3bd221cc43921f5119e0428efa82cb05940764325974e4e6c4f08894840b3404192820488bb121c9b98d7d02f10ea61fa83a90fc50b6621382d888b719346d742bf8df6240c6d7412988ce2cec22d8b1107da007415f8b3508ba180c06c8605167a16ec2e286e92a4a24dc49d8927102a04a455e914515d61b0c3df87bb0b6a1cc42c184751a4a2df2094c01d08ba180c06c81ad02522a8a233c01d057e2cd422e85bb0b8a1d243fb93e90b06144430c44658bd62af222dc2bf166a17144e9845b1579117659982bf166a00743028b3d0dd2150c302845d225a468c2329517011e4fa2232cb3b22e65aea22ec6050c1a1fdc8878b3b234645cc4ed445b857e2cd447e81ad15450afe00e860301b215ac15f8aa300ca2af42f3855d0c0a2cf43d48129166613845454407828e165215fc01d0c0603640a38605167a2cd415f859516750afe0f78b35003a180c06c8605167a0d945888abf16421ba43fb814702d255645308661080e172c2e48de129c657247e880f30d56116c15f84f488b71c8c377445387ee51da21fc5ad098e0ee221cc85b225d10d61d781a6883b2c64a4b441b859637043ef93aa832706540c9894c882b1e3430a43cb87fa333a14dc5bd1632522c36f41a787960a6c55981a7082a02e416a4415957a0e041b783e1075a2ae20d3c0d907960a6c55981a7003a0e040108abd074e0eb41a98ab9029e0f84173957f06de2adc16a95d311ee1b8c6238ac886af180c9e984c308350a6e1e5829b012600740c1835727a6186425a81af07020e9c1d687930fee38a40f94357879600740c18357060217bc20a43578796069c010801d06ae10741d38352883b06bc47b8b3b07020eb405c8b1101b20bd40914357875a0f2c16a81af0ad6069c01085eb003a0e0458883a706a60bd41ab80d91a1207ca1abc7a90aba053c1ab441b896a16a214dc29b00de026c00e841b0bde35f42af93708837069c1e5818108350a6e0d383cb03020a6c20d43298c060ca220dc0b500420c040198fbb22fe325a14dc01d0306) (ReplayFast.packedGroup 6 0x154c60d806685ef4ccc201824105120c2423d82f700510c2600e8799285e186217bc01d0d4e11ec999840304820a2412c8c3301b20d8420685f503221e5c17b9433099a18346908439024a11c4afa812f0386192438f86711006240c6d786ff0c5d0bde00e840d0c260bd60d981288183007461980d91052100c0c886270c62121c55587991a6a333c0608add093613bc2bf860d0a060b862a1801a818f031c8a142ab85024a6c1ea8374855326fc00e42998036269485a86c115c1097e6a08ed284b320f400e423383861954257941c841f083c3cb822f845e3fbc11989ba845f26a41178956843309541558ef721ca086431142558f2e0d6c0ea8ced045e08649af9038846708441148eb0840b035c1548e1a83b34ecc67341d19a4a3f0a0d8cec7076e41fa0cbd333132a03b2099c52b0a5a41cc9188f36826300349c4411da3f236ba08dc30b1d31043e0be930881bb01d48f440ad815a029c8e540d58cc608ca052d0a907164282050c5f71975008600d85eb003a008405095211a3a02945968b2f07e62122052c01d01421ff430c853d1a3a54840cb801b1e0a52ec16983df07ee01f406a83630149035605095210dba01f40cb80d50d623c6205bce2b074a10843fe83f50ea20bdc4a18459074204cc31f87a306761ddc522960127d60c240e88a190baa140467540a581aa1b742728f188143096401080a1014a2c3c593801d00364cac1d780b7165a531c6848ca1165e036421180dd03da13da05bc01d0d8256443ae8ae9124a0fdc174914b03b2365457e40a5814200743fe810f2b76029422995e300fa02dc0cb80d503323c8205bc10f08420074ada83c1145e03643fe845300fa0284add80a52bc61cc499582d3252214f41d289f1003617ac05b8205066e1ea408d899929ce408c863822b1599046e0cb801b0bd62d643588ca6821f02840cb81390ef602de00e87fd297620241fb807d0dba3e52050c11d06ca007401087fd00362cb41f98259003a5704ad38b2f084658d457e4021835a10341d7801d0ffa06b420680a5299218640108829099a063a010c01d0ffa02dc2f794c92932006c01095212ade036409881ad081a02840cb810f05d620942e28a8f0dba01f406a81e30c320d142c896b701fe03443988741031a046c214894d040a1e844d6899701b608d418c8bb882630074a4c85c50bde0eac0989302816f06c40108b5b003a1ff400d80b707ea0eac1b2844916b2108c1f98254816f06c400e801b016e0fec68480d9035a053c20695b5084655fc58240b783622c5c1f5802116b600743fe801b0bd6065c5ac96350d8206b45828ce1081a527c496892f2656029457880d52bc621ac40b82d3016e097a0d8c1b104b10946851817b1db9081657c899916cd06c60d8801d07ea56d4211932b05a64a4429e83650042006c07381ed01ca3d4463b8820836300841a2801d0036096499583af04a217ccac58ca117060a6421180d901ce07b410282eb036a09d435082f503620e141708afa85eb2b3c170c14f2afd094612c83af003a4a442b58021068a1ff40cb801b01de043c03e86dd151a08e45708acd2b222b4211cc14d08521a840c296bc829b1e9411a8da70c4e36f2087c3af003a4cac16992910a7a0d143fe949f040a039c0f6810f05c245aa087c0e516162b844108d9281df532c00e40a5875e007494887fd0f461e740ee818f031a03444be402184b206ec0cb8021084a0074a63860500360ebcada949907ee2c5c578807d0dba035405b8f0d070a2b6a010c0b901b206ec00e8425298e0d1400d855d004206b420695b507ee01f436e8425003a56d41fb83af265648bc624868d0ffa17ac546818505d6067c0de87a3046a1cc40a68acc804306ec212801d298e006c58e81ad081a56d41fb8af70a722b8200dc01b162a008459980a503762d4a052c01b162a0084599808715820fd400e83ab06ca1ff45a894ab08920b4c2119291160614f4ad186eb126e30ac493869b1cf50086217801b162a007401081b32b9e103200dc01d00362d4405294c72a420fec5a98b4b01de2c9468480d9157e1034ada84230c822c0a077c01b16a22024052cb3308d62ccc00d8b51060603f4010401b8d9210340528b33003a03bc57786bf003503be00e8049004102960528b53003a1ff41d780ef293e114c5818ad9040a146459240ef803a086c20f87b706062bbc06a807d0dba3c848638251151a408a052c3ed0f4e007430289f1017232b459280d915820bd420b814f0bda06bc5998425189256d4a4c875907ee2d2c577807d0e6e157408787c1124a24ac497888511b603bc44b889b10fe205c1ac859b014a08e418d8317292600d46e946c98d962d4c0d686c88d971b2c0d98b328d97007436580d9086e06b456046cb803a28cc0d68b25060e2b02364cac10d8f32b400e46bfab9e015235cc6e922111ad689096a521fd037606e8afc8d632d4456480b715ed1aae101840c8d53037455b81af15fd101e68482fc86c3573c06943239a4a43fa185c1711da50c266bb836085f3349487a42499a4a41fa0ecc7f51b9904c6098808707ea076412488292d0e0be493689910039092619f8d5b02f10766098801d03b220a43fe96be83b304c43a8833e82630074a2091f702620c8419181791c52133425a4131a88200741848ba723220074a2085ef2b52))))) (q (q (q (ReplayFast.packedGroup 6 0x4de3d786dd0aea37e46ef843315a904d600e85c90b8218541ed85d30b9e0004078c9870bf9023617882ef0bfa00c2043ca0305a6021c00d8ad115c20c641f68c4680f70084559400180f603c400e85c907b6174c2e785c10c2a180421a81690f6a1ecc55587930f1a0eb409a817f026e2b440008e51197e023445c8b3e811b00bc2e985c90b82173c9b48d45062638ca000c7b50f62129c65f81691ca22e1c0468daf12120df400041379ca232fc1168b3e826b00742e485c10c2a1e341ed85d30b9e18043d987b515560ebc21a83a7005e334406c9261026a3944690822d1c1904d600e85c907b6174c2e785c10c2a18043d987b5155600bc43195f081e300742e483db0ba6173c2e086150c021ecc3da8aab003a17242e086150ffa39446f9926104562cfa060cd210456498203dc01d0b92170430a87fd0ba60f6c2e789870d5501a608d86d8806300742fa840322820074201836101e2380403d803104b201a41d892e9003a100c1208191052a0d8495180d90182033420693271c1a05bc6b34069803a01ec1b080f12546100c700803104b2090409a817b084e0804034813682371964330879e80d30f540df8379037a002c034801d06c211dc08d413790b21dbc0604135803a01ec1b080f12546100c06c803104820644993848f0d2a22cc6f9836a81e3451400e8361081a00741b08259006207fc1d8806d00ee041203dc01d080617d48a0801d00620d84078800d00f601dc09d86de81e3007470280310032159c078813511661de400e86030b5504d600e86030d2a1a5c2d8411b820a1032034d327007900c600e84030bea450400e81730c0604dc034811b006209641b085f5032204d4961929b02764514356817b151e0a6209ac01d026a04dc034803104b20d840bd825e81bb03742eb4173a28a0074018836102c2096409b8069081a05cc00e8361081a051c06c41739a8205ec74b4137803a0d8412c8031076104d600e836105b501a600e803106c2100c09a81371c0201a4037817282f708f41a14173803a0d8412c8031076203648a2840d0d8e05cc9d584bb047a051c61d4173876208f4247415f80de4e9209bc01d006204d41b085f50c0604dc020813b0b5229ec95d4137803a100ca754135803a0d8420185f5196637aa08dc031023600740da86930d121fdc12c836107621e8208dc01d036a18c42a0897311be17d43fb94752a220d842068031023600f43ca8687155604d40e08160826b16b40b980d91c1a4d7c1e9411b803a06d431887f72ab225cc018825906c2100c120811b0762027c4e486a103b25ac43d0827b0835046e00e8a8712e60d840348a82818f04943888502806300741b080310a1e25cca714031803a100c2fa8031228101760d98ad480a711bc00d403d89b21182018c01d018e007421383610806064401882ab003a450c00e80530062046c09a856b06c2093c2fa80cd2922186420685c5285e160c3c3837b29924d1c01e4053803a00c408d81350ad606441208427080601741b087a10f461ddc52285810b0e0db406080cd081a53241278052826b2654a2387a2823700741b0811b253600c44f8842704b24d1c09a869b269a1e2c1bb81370af2502428b92a300e228d41699145081a269457185e10a8634ba09bc01d0f161e449a3856b01e20904213825906c2093ca5880d92546057c03882d1228a10340e58137007b2694128803d1ff605ec753403d807a4f8209bc60b0c2e156409b89a504a205ec34183b51dea3a9c1dd86bb046504d600e9347084e0d8420182410bea064409a83770f3e0f542c0857b02ca18348a281a51522175ca1f82d0826b109c02e836d026a488c1ee828b00f233bc005411b803a00c40c8842708060d841bd930106ea1e2c06c83d5050215ac8a2840d01822b74082809f122614fc139824f0236014e12b854d00a605c47cd42579ff6014c851411b898613340a38fc31e4a14b47e341059a82046a060d1430039014e01e8657054222d4408810514220e4c1724031803a27c42138361080609042fa8191228a103401880c105020f7442c835f0ad60d7461980d905ee06944ce825700a61e4c3cb8345049e0a34184847106160a2418b4257848209cc12b81ea862f1e5c6f683171f3605bc7534317807a195c082884f10ae1bec8fa81fd05423ae4a02905086173b740b78fba8613014c1a2828d013e14fc03782731a4210e409283d3095a195418442f7803a06441b0840301820a04120835f084e0f741ae8c3301b215ac42c8031228a10341a2828d133a5adc30c80530f2a4fec2a982f700de3484092864d07a612b4184c03d0cee07f445682a085ef11c4144905703fa1bec48195f12242116c80c42898ce61a0482840c1803a00c421383610bea173c2e480c107de160a060c7b507aa2724502929b0d3a0dfc31381bd0ef2030425284608183474426c4031803a109c1b084030bea0644018828125360f542e4841506fd00c600e9145084e090406085c900621e34a4840318322100c02e87b505120f544148345049e0dfc9a3800b08f600a43378cbf167e36b40188655170e39c2144caab065d030600e9333228a064412084270806017412c83dd06be0d7406082890cc645cca30827b22850a2600e8241080606441af842707ba0d746198579266620a402e836105120c243cb82f7013e) (ReplayFast.packedGroup 6 0x11403784c3013509f66b085751a2d09b694987050e02446a10bc78b0b59005e00780170135075e7c18f8102023e1a0cacb3b167a2af4590956915d5060e14483e30142003c5444167839606548c1411b8abe140206ac35f061203540b381cb0892046c076818302fa10f40eb82170a2e0b846ac4217895e0d7c0ec81cb07ee006c5718ae11b422aca01ac035069222420ebc35f01aa0c240b3811b01da05f421e828b053a49cc2e081d903961b7413685c304fa0f74205866522e634d46de961907ee0aac257842d0596036c00d89b705a9046e1af81d90396095c36e83f701aa11241eb828b0f2e1e2c1dc85a702fa056c08d8275009a09fc5128a23003635fc06d81d715a63aac57141d78a86085a08dc2570f160ee40ad80d502fa0d7c0e587970d360aac35b801b07ee112428b89a515aa25a457140d5889e095c06a87850cc2046c0eb843506be072c0ec86b705560fdc36e8d3522e612bc14583fd06720f2422485a7031205540a0839906be072c00d84a3012a29a416a8353082e0e3422f80db0d520b4caf7444f83ae10d40c4814106be072c0ec83d7095e010c51182ab07ee1b7413f8d7f01b60e362bb82d481ab046c0eb843503120d7c0e5830901aa0a2c2248a7d04ae0cfc1c680430f3e1694310438d85160e3208dc1d70516095c224811b071b1e2c47d85a682370c241af81d9039658b40eb84350312035408d879f262e12da08dc1d7086a06241af81cb061203540ec84d30b4a1e7c08d95e083af061c0c7815b03ae15cc1d6830906be47fc0e596050cc60e040ec85d90d6e12bc15583f70dae45cc357838d05a60bbc168840b03e6113c10e438d859607b40f9838d0ac23cf422788208af31e5c12b4573831e15cc12b4167809e47fa07ccdb702ce121407c83e28aeb196c0de879c8ac30b9c16f8c0517fa2efc6d08c028a9b41fc841834f20f112de25b90d521964b6c86d44b7896e43b4080910a896f0d3c25b90f4815b088c1189010803b02b400e40b7816e00722a4c6bf00391506328801c880f101c00e453f8bfe007229cc637003914ae9c9801c86c30d8400e45198c02007228bc5850039117622e801c86af0d5c00e429b8536007210dc21b00390ca6194801c8a2b5b2400e443f887e007220ec41d00390c96192801c8a1f1b7c00e43e387c60072200c401003914069d1801c8927124c00e44f78a2e007227ad5a900390936126801c81a3034400e416382c6007221bc4370039073e0e7801c846f08dc00e44ef912a0072272d39b00391366714801c83c7078c00e41c98392007225ac9b300390cf619e801c85230a4400e4049809200720fac1f5003912be47f801c894f158400e426f84de0072252cf0500390ee61dc801c88e327ec00e431186220072237cd1d003911aeaa3801c860f0c1c00e446192ea007222dcb830039116652c801c84c3098400e41d383a60072224c4b50039103e207801c87af0f5c00e44419a1200720cfc19f00390c3e187801c835706ac00e4439aba60072212c9d900391086af4801c88372f2c00e441592f200721fdcc3700390fde986801c87df30cc00e43eb97a200721b4c36900390246048801c87b734c400e43d9944200721e9ccbd00390f3e4f8801c8783312400e405980b200721ddcc2700390ed627a801c874333c400e437fa96200721bdd49d00390ddeaa2801c86eb5adc00e436dab9e00721b5d5bb00390d8eada801c86bf4aec00e435d92e600721add47b00390d66a3e801c8687525c00e433baade007219bd49100390c6ea64801c863323dc00e4317a6560072031c06300390c4e96e801c86174d6400e4309a57a007217bc6e100390bb630d801c85b74acc00e42aba522007214cd4c700390a56917801c851b472c00e428b8c060072144c5ef00390a0e302801c85031fec00e425f8fee007212cc7f10039095e30c801c84a3185400e423d8c260072119c611003908a6307801c83ff183400e41f18bea00720ecc5f30039072e2f8801c838306a47da41b5a0f2501476341a583e200720bdc01d0d2217c45c28549005105d60ba87090e2244720bacf1302ea413c88a8cb11dd105d6383910e82df00743018a210f160b3a09dc6e9077d04de2f38b9e826b00742f88685123644fc37c40e3803a17c434280e281e31ff400e408d8a2a0072043c627091101ceaaa801c808f05d47774001803a17242e086150ba60f6c2e78987008e00040438d1300e61ff43d880e705da2fc40f68de280e700741e785c90b8218543da83d90f661ec4a1882c714720b32023c01d010e170400085c907b6174c2e78615130e1ebc3d880470062023431a94b500e5023600e85c90b8218541ed85d30b9e03c2023c01d0b8200048a081a5008e174c1ed85cf0b9218544c38361081a00bc1ec87af011a0bbc14186ad0bfa272494d87b101ce1104097408d803a17042e495b2810f00742e485c10c2a1ff400e8137000217241ed85d30b9e170430a8601011a0d840439141130e00bc3da83d90f661ebc1778aab026a0a0c6e386ad139104de04680010062464409a408d803a021c2e085c907b6174c2e786150c02261c3d786dd1992281c6fc822b045239a42688cc6810f00743d887af079e17242e086150ba60f6c2e78987000245040d28047005e0f64043808d026a04dc1b08283081a1ab494d89c90209)) (q (ReplayFast.packedGroup 6 0x234098418384be34d40c181792906154c07681810f16127ca1183b883071e5c2a9806701da0914b2b413181b2014c1a040a1814204c48f640a1869e306c005855f05160a2405085d708fe121c66a800d03050d3e9108483016a121431381f700cd0d0669290ec830318240c08edd069e3b8a122c30918360d02118c2f1228a17f2101c2032499047e06c80e9853634948844069a6be3bc200ac6850d0e1054034853d002a1a6c178836105a60a6c61582d480d300543428687082a1a1c224808d01b20bf4342829b0a09005600a82ab075e03c44be8687067a0f0408f868b0d0a45fc122949f08a603640748189288e01a2074c06b1b6e026a034c387091e34846cd8761046203a200ac2ab075e03c44be868707460f0434586850c62063ca238553002a0ef450c8423194201a21dec0f105560ebc4be818f288e03941de40158396063c0c681e30a4e0054122949f077b18b456781ed103d0e8e15580f1075e0c0c22a8347a6e6063a181c045086a35c49b9897c85af072c241429b8dd20b52122c2eb0fc6108c8c2411f8d0e43f408f8ef5048a135c34390fd26be438ca178f1b1cbe1a14895868b20aa0a2c1dd810d13f259b480b9127001e003410981db0a6a213c9e08f52823f1a1c34590550536047c2d680d8823f027c21a90b902fa12f47c68d711e36066402190170422047a14dc6871a4a43f2122c9eb0d0e44420e0c18f0489060630483b7077a432a0aac035091a0a2c0e583eb002e157c6be85150776002c205403785160fec1f5801b084a008403d894b159200dc55b4017823a03c408e82d7166200d42468441002e143c2d68d9d0ab61e2c0c480ff02aa056c21682a1166a125459d4155802e00d4246811d1b3a062402082d70b5a143c2e68237053602e4220800b051605a43a583030f161d642a9853d06020b543749193127624440aa86b72c361c4c08090de82ab464c49b855b0a7a12346c093c309b614cc0aa8cb716750556246862b02aa10cc38681c082ab0e8c8cf81011456105c94b8fbb208e10c444783472479005e22082d7006a12341fb801701aa0f5c32784e50c49005e14583f7023a02e416a86e913d60c040c0844105ae00d42468553089e005c3c58d150d6e055421e85d0802f060416b8035002e10b221ec6e902aa10cc96b84171265055659d81371579005e16b83f705160c042a9844f030205f401a848d29fe02e4220800b1662005c169843d02aa34543cf95fd132635c20aac035091a0a2ca7f877508161b349f14017823a0a2c2a9844f045227ac0c0815500d600d424694ff088202a400b914f004a136c021853505e2145c3ba87850d9a19b429384e908ad145e05c828b1a2a1e7c35b87310e32243c4938e1d167617445b3444f82fa12f221ec433032910b685984178202428a1fbc15500d605f425783130192154a08ec11d04ad0b5e21a83f7016a072c145835f0a0e002c5af804522c612241c582d70816062400b80252b1a01b405c91a3082e590c1b082f116ea2b542a48acc882f50dc1b696871a8e0b4417780d724c1102e1458a230b42059a16bc04505ad0fde05a83e383960a2c1a4c0f104a10b5e1c591630f3d0a861b0854907062ba20adc36d06c22b9c2a48b10823b0d0c052c1cb0aa500d601a811d014a056c149c28b047a0aac0ec83d701aa139425782618c4a44320adc3d701aa1394170411d806a10d4145806b2b1a01bc049850f0b7a094408e82170c8e136a08ec69b0ada136a052c435014a025401f804300822cc408e8f791ff60c4c0ad90a710c61a6c78582d7249d056e85988fb214d047621a80a50082062401f8313012a2cc40218169023a218c2d288fb02b6098414982a120a208445e1834b223d0afe07887a08543066478b4293845636c40d78ab284c309841158f8d1ede0d2c56942619f223dc41a5823184222b4a0adc3131e063da47f181992022405c10f834b17850476021900900823e0c04a803f1662047402f815b023e0664788415b8422412a08fc041007e0c4c559411d808200fc1898095008600d487a84b3021f3e0c804819904562aca052c09b098e134405290f5006a432c0b4843502fa429c04d864b1f0600ec087904b0cee087c08e87ab201236bc48289072386224c150856f21f64fec1818397069643fc3c290fc823b192c08e410f82fa026c0ad8435214e3e0c325819323be36f4680866f0c4e043c804822b023a48fa087c435006a429c711807f28de07ac08f919107fa498411884410f3e41fc8af91ea814b00d404d84d1098e10d40c4810f288e0a4c0528261214d0296052809a85270a4c866865322050a4e325864921a1098682590f50cee087c7e182bf25e1043e04d84c709a2043c87a84c7086a029409f90a704562b4c5bf8fc2821f131c80440a5827e39da03fc28b05120c242af8d791afa1404087809a806b0a2c01a83091af24f4a01ac045006a19ac1bb8260806b09fc022807f006a029400b829314463e62052c27f071600d480584cd01aa4034807403584fe118c21a8035014a0d2426680d5214a1c2c855434984fe10d402280171ae6288c7a081a91f6100d61c5827f008a05a487a83491f0605f42878fc3089213349e9810b22c601b478890fb006a412a1a4c27f071643d4022843501fe35c426680d521da1c2c87b4339974e5104062854084ff) (q (ReplayFast.packedGroup 6 0xbbc0d3814301b2095c0c4804103ba029404984c709a203940dd83b91b92081436e80d7023227b449089e1015d077601b81a70312095c0f1828903b2170c2e0814301b2282c0dd81dd01ce354c92387df0d661e8c19a87a483c701cc01b82ef0436050c0b48251076a498416b81e305ce427a0f1c037025106ee01b82ef091e0af421982dc828700d41a1848d1b0d01ee0e5823c806f0c5c01b807b05fa10d407882ab02860a541e0829909ea06ec237937703ba072c3d187a5045a0084b168669046a2aca0a1c0f1006e036418b82fd02860dac650842303da115401088bb05d5050e15580f100f60c5c01b82fd086a050c0f6842305d20d8cad383c303c60e8401086e91595050e15580f1062e00dc03d82fd086a08e421182e906c6569c1e181e304c60e840a142638472108c1b183c301e2569c18b82e9055614f403d82d3006e0bf421a81e3074208b420f91ac83c7078c2a996c5060625f48bf81cb0a4e09444c495fd0cc217146be91af27020b4211cc0f1062e08e422982ea847308e407380f1006e01ec06c82fd159600841d080e51b364dc41de4239806e039c078807b01b20bf422a802107424dc4131407b875e03c411c807b006e0d1a11cc3af081501ee03d80f1075e0c5c2ba818f031a034400a86a480f701ec26282aa80f71a2401b969709e500de22d847f02aa00d42468435067603c415584372052121c01b86dd07524f2c03d8cc9047100de23f8487086a464401b448788fe121c19dc035091a0a2c144855f06764d2428a817d2559121e00b847f875e11fa046c4bf01191216145811b0902067223fc3e3031a063c15580d10aa5115e2e0800106bd11565658abb11aa2ee2205c18f01a20632096c12d05120eb447e89a122ca133411e419d88160672096c9a1025a0eb41c24001878e0002050c0ed0142019a227c1cb04a10a763198a410539109629f80b9084a03c43cb82f1228a113c14d8068889f4b3c08189a4889302e40e5853d05a60d0c07882f1228a0b545158d2e887b0bc4218d145040510960aa809e88030f5c27240f384ce03cc6a743b78a16122a1c5cb9915790bb633382ed27f63274674852527610d1e3d087a329720d1c01e4385831e01146b843519b1608f2093c0ed024e12da130ca5116422b541c28b10824f123401a40b5895e0bf204cc257089203c412f8099081a02d42008b6100a6049c130409984ae112402281cb06be14e406c80990a560e2c3c884d9200a0cbe4f585028133095c07881cb06be0364022853901320bf469289eb21de06a6515926081330364634809909ba01ac69289eb03523f0216bc29b05fa04ea14fcacb0ec22aea131cd250d71012e025804f062508b6010801b0d822b220fbc0e703da234a0faccbb1c9e5014704402589d213ac014849d0049070614585f8835b157c144828b1afa35e404d416f804223520b6c0f107410476178898105dd04160d68ab281eb06b4565400f808e03d400783b72219003e00780470bb643c207ac00f008e176c7754047801e1664023800f0ab1011ea17800f21ee3c6407a8f89020a04743cb8313008e070208ec65d021b0cdc16b8250820b003c08290f681eb395472980f5020b0a2c26b40f58cfe0cba040c04f01ea45a4b41400f8102003c23185708103003c040810d2219020604096a5284614f42a98311088205443cb80f1040645140828a9b155e2a8caed8ab0821b118c2ab8eee81030474b52400f8102446c086800f010205bc72996a523da0034b3684930a0e0c22086c08121ce1a24a118fbf2d4a163c08692cf2092003c0e5816f1ca605b42ce91270d4a197c61790070e3e084c1f4416d85160a742748263037a00a2007c08102de0434729800f0aa6155c86b400f98360a2c0b681f5001e00348f389010c4e120c90b84a682df39a4709865d0fcd05460c6878f0f2e10720a1c021159504360408edf1df21974344810d03ee121a086c65d198e394cb5291ed001a1224249850702dd02060408eee810f168c0418693297205b48f3800d03e9020e0e585070c0d020621280870102020c147910d02860a2c72a8e53259e414c0a8810d02db17ec91641518516163c147910d1caa021472981cb0a0e175c2ce859f224e3f3c1f4816d0e3e3e249b991248287287c829867728f2306c61493531f9e144c7a791231e320a7c0518142821b011c7c44087851e1a6c8868087143e332c50f905328f252e460d8c291f9e449c2898f4f004616bc78c4087851e443472a8e5305160434809822d010e0a242af85d70a0e11fc243800f001a2402043c9e7259e414c0858f190516163c72a8e530396141c2eb859d0b3e449c7e783510046217c430883506fa05440168f891e9e013c04392be885b128424f80192c89109634d8564882f12c487e43f7884e162a1decd251e8d06c60d8908283fb444c77b83b721fd071627486f4828b1c7c1f44143828607143e28861028a07f21dcc3bd07720fda0bbc1771f150fde89c870721350ef689a83b987721bfc386909e877344dc381909487470b9c34f429786820e8c1dc96df1e9a0a5c88e43b99d120a5c77843a3a1f20a5c7a243879dee4484a0290e4869f07542ac870300d343e403490de8683421c76396df20fd091627d9250836b10b48534183836a421a098c5530306097c69a84a3030611245b084b70f16) (ReplayFast.packedGroup 6 0x4b3cb238e1b01da0bc41398449094252e424f9479001a1e7c31381eb288e0634a01820281bb005cb23802f029e009496780ed02fa06240cb819d089205f40fa81cb199a080c06e804c833b079c4ee81e4832f0eb4195819705e259bc0c141979a56080a0c4c4a1093e387c006862705e207ac60c81859a560eb410140dd851601e42cf80dd1801060601a809e82fb0bbc33c8182802f053c967801726e257c200bc14f004a005c0be844901d905f60a7817c802f027c0d6801682fb4b3c372414f804a4b3cb5288fb0d121a9432f814f041e0a2c0e5842504a1053e012960908010096a04827f259e0094af8412788860942012c02506ee4ccc13f8127006e08540428a2b1dd9049e2898cfb025a080a012c025024e053c335816399d20f6a0a7c27f259e57c20a6c1cb06bd049e13f92cf193a27ac2a3402584fe4b3c0128511024d00966dd80250c524d4c34780b90de90096903800d00324d4c14592cf04fe11b42448025034643aa093d66f024e421a0a5c5471c5a2a543888450827b13540c0412b87ea0eac15241279d8e0a3c84140eb84e203b2029c0010a7a014c09580eb001a025409384a1015104ae02280eb800214f421a80e91ae202d401b92610326000429e8053023201fc0358001086a014c843906d1ada08ac7f7870513d21a448454001886a014c01b812b0326024c04a908300fe000409e908702960bf40a6815324c235b411583731fde03ac3cf820906664fea0a6c14b05fa014c21a8037029a35b4930414d829601fc0958093006e05a48ef8d01238e069416b908a829704f421a80e9006e0e640a5836d04c1052e21a80e90732014c0958093006e49846b68dab030a471c0fd829b211504f621a906c825704ac0aa937104920362095c5532105014e02980d902aa04ac214908282570554170405380a6163c9b7824880a7134402990828183133c04c405380a6133c4f5405385c2014c1f582830181014e29e80530a9a05549b7411981da134c01b848d006a069c9938d6c81d305f403f40a5838a1492030c48502560a2c0ce404d80fe01840c6818705160ca446883ad10c6029466885670abe04f402695f0814b115c03f825703921074043838680c328ac030807f031a061c0a7846f01d21e343c480a481d3036403f8187031a049450f95f118a63062052c00b006e03641d38257039204643cc831b0aa208941c3836701060adc074406180fe063401b87970f2a054406c814f00c211bc1ba9409014901860a7807f031a01843cb879504ae132c1ba4061806e01fc0c683a701b2053c23782d50536058c49d8815030e04ac1d6814b029a065c5798271091a018400d414d80fe053c0a58037031a0e9c06c846f05aa0a6c0b1893b102a053424688630311052e29e814b05c106262a3853704e2138400d4163aafa4b5c590414d829e11bc01b829b05aa01fc0c683a7075a0e040c3806702c60aa400095f1029a1e34ac083672756072419b812905ce0dbc84f83df23d505363cc825f0299053e03f818d074e0eb41c08187006e590c0a7818903420774033803d02c609c43a3848b0c4e198c4e883690c4a18ba0eec03701b20c042ae9643091a474c9d2841505aa0a6c3d481bb0a7a09c400d84e10bc6516429b41bb84ae097c0f981a987ca0dba0d0cc19009a1114579418981b201fc0c3818d0f1e50a435089d123a2348425682131c19053e1d6964301b20e9c0a7878f285245dc6908e0d042634ec256414f945600dc7e68ead035e050e0a78b20823350a4a238e4d183101fe08c8095008200dc12f825900fe13449e4878b016a10fc06c850324c20534060c4d107ae02549e484cf01c60a349e1852e80ff010412c825f023210d40c48093006e05a406087590f0a01fc0aa83eb04e20bf42e2921305ae0b5418087d3126e249c094821d082611341f385e50f7e1adc36183db035e2ae455a80c513d901fe0208259006e01fc930836102b901fe060804104b2097c21a807f0d2a06143bc814c80ff010412c825f028601fc0a6c03705fa0b5400d816905c20b5c0dd8b3b1b422af203fc0c10eb2010412c811901260d5c01a807f05c21234149850f0452156c0a6836d06c206820a6c03700360b5418087a909c2464c2f194a48287010412c825f086a00dc06b82d305e20d8400d82d50c4a107c22f40c18232010412f843f086a062401b879f288e036417e80c10286131c99382e11ab249820a1c4c3098e0f5c17e8435012600dc0e583eb051a147c126926123a2042413d80d68183123c060812482330464246803526e1046608c855302aa00dc06c804102d209640a1869b05ae349418584f8828704642a9815505fa00dc06c8143035204920a1c0410232154c0aa853d0eb2096417e803701b205a416b82d51a4a081c8c94119808205a408c878b013212da08cc237065e0362020c0370436010412b853d023209c4268843524c2050c141809106320cdc37181bb1676086c01b926100361b0404886f10f46067c1e783712a661d3c0a641bb80360b9c71f821c8287086c01b811904ae14f4138926100360b540a195d705ce104caa092d70d6e189449f88ef03b222a48e28965080a2b9a0a1c257023209c401b821b05aa006c0948abd04a236840ec8b3a8233050c9b880af86460362052d34f01d1010601b821b24c2078c0e581d90b7e)))) (q (q (ReplayFast.packedGroup 6 0x7404a82710d16418421380e900a6026c12086cd04861cbc1668c7f126900ae00c8001006e00ac02986790136090401a82710326133c00e82cb00b60b1c07183c91381007600e914e806b14fc8bf82ca805700640008017005609c401a801526c500d6138917f04e214fc01b82f101d2047425e847c805705a4060803705e2100413d802987ae13ba00cc0290032095a00fc2cb084e0b241e8824722fa268a00cc001002e00a409e865d0f1600ac23c82a9016a106c3508aab0f2e00d4034801f139e0064991817b05860b04056969501361634814806e815b02d466c80c50e7a230c74f409b806e39b2037c03701b200a4000802b155600d40348017027a1974154847908361a843c5801f003205ec12d8797264618ec16082c3139e06fc12f8791016a0af48f0873d02a60824062856907be102428d833f01fe0b54180855d0f5200dc094821d25ae1b0c12e8ab4803f00dc10686791aba0af406c401980d2283c2238017027a19740df878b0d36273ca0c86b701aa01bc1db8569003e006439e858c80df02d401b812905ce0a6c16a8715082625b2034c03705de0bc415b8a0e806b000400b8029027a197401586a1037e097c3cb8aab08361e2c23c82a9016a00dc1178a5f05de0bc4507815f05764b6406282670e7a00d428d82d5025208741f3836f035e0e2455d403581f615a408a872e8057000400b8029027a1974352868b04ae1e5c4d240298002005c1388029005600d406c8b3102b216341388c810892095201ac00104e211cc00b802900ca14fc0348415006e0a6a015c2710a7e00a40348473082a00dc0b485ad05ad00a6138865d0d4a1a2c4d282710cba1a9434587970c3d000600b80010052019c289803c8053000401b8017007e055421a80e905fa01fc03584bd04e2134c0c983eb08ee147420785c927863cac014805305de0bc413b872f01ee033c1ee91eb0576356411a829b0e1612442a5402985a602cc387822680230b94015806e8003005c01a8155086a03a417e800104e2134c64c83d3002200a2015c22b043e3f8a014c03701ae0bc4138847707d60f6c20782d506021adc36a8129043a4b5c8ca889e8023000400b827109a611dc01a843502f6004402980b30226088c80e40118002005c13884d308ee00d40c98093193200dc0aa80d9086a0bbc17882ad05660ad4397815f1e561a54014822b091e37cc008402982aa03640928e51002303dc27e83da8003005c01a80e9086a055401b84f11456032c036809b002200ac02284b9036a12dc7c39011015a14f418681c300020bbc1789235056a093c50784db014602ec413882d004e215c0ef8a110c8a3ef401482011305032e00b803501d210d41c281b500de08ac10f8fe102023f7a037d0110422414201ac03700ce09c401e8511006a0bc466783fd078e0f14af8806704e200dc178836105de0acc15b82d3007a141c0e5806f019607fc06e87e923be061c3a383e10e950376515803705e20d8416980670a7a1a7c16a40cb806e0d0c048811e80df019c138853d006e28ac6978439167900d601b8341004b0a147364017802e09c401280dd006a01bc065827f01d61a5c23c847708ea279472380b5006e103c1d383ad023103ae06e8037002e032c23b827f006a01bc0128271039600a40af84e90296149406a932681bb005c065847708ea09fc01a806f004a09c4075815f01ba0d641f5828b23a2177c10a40eb802e09c41558017019600d4037827f004a1a5c13880eb029e1b540a5414f84e235ec0e940eb802e00d413880eb1af6116410140eb806a072c084898f0405032e00b803504e20f5c146406f898239e41464035802e09c4065802500de03ac01a80dd81ba052e178814a806b0bc4138848d098600fc0b28435006a4c9c06b40eb82da005a065c01704e20aac00b806f004a0bc406580dd849a0faa065c8fb04e215e4117406f802e032c03786890d9a053a037c0cb004a005c138848d01ba01bc48f8435006a4c9c06b827b1b160faa06ec0cb01d6005a065c27f004a005c26081cb04e2032c06284770a1a037499395f0823306ec16a40dd8516125c24c81bf1141009608c8ba7002e03740129333148e0eac0c2415f839600a43668c6a8233005c06e802504e2046424d80ed086a580a0a7c2710801046600b827100ae072c014866506a1015e0e5805681bb09c40e586890982197c014805789d244fc4f084ee804b009400b8271091a015c03784c30086580c01a932702be474431381e901ba046433c82cb003a038202bc01704e203b402b847708f2386c674960107b50096012801681bb09d413982da804b00dc13883a107d60f5c2e5824d042a0c9401280ed1c36352c999832104c900960379602802f4b3c0a780172c8e009401b80dd1c3605f414a819d0942127ca3c8215001a189c0f58ce903d2363c0fb419d87c600920cbc1cb069105f6012814f259e005cb2380dd1c36072c903800d09ea468c53b80e681bb009400b814f03960374221817d001a50e43cc8343297106260148a0f03d105f622181cb0686128206ec025002e591c0a780dd001a58149038295006e4b3c600861d28aa366c0428a2b0dd23bea06ec025006e005cb23814f259e03746f2817d0cea1874a2a80e703da119a0bed2cf28ba201407240dd802e00941d581e4804b005c0a7802501ba) (q (ReplayFast.packedGroup 6 0xc0888033000e00240fc8039017900ae26b801f007a4a5c25c809f05fa043a013c6fb219600ec01e92f120964a5c25c82ef056a136c0518026803f0e0401e804311e90066631803c802f3e040808f82802b00f401b809e8003007c015800105ce014a000c019002a005c00f827100ce1a8401a86e9006204f40e5803f000241cc834906b1b8a039c99180a50a5a04cc79b822f014e0b145d39333005e481421d807100d1000600b802b003e005401a82a900020114029c12907d501161ca92d700262abc55489370bca249ca8186c304162a6a00cc015002e007c138806715561ed4350813d0cba0aa4015800105de0bc4507815f056e0aec6188277003203cc022838100a618b45518791071e0cfc54f4053870206dc1ca839327722c42022c01f04e2005400b80670d4204f432e802b05e2057c1778aab141e00643da82bb04ce0bcc00082a901e603346188461006a06a40948abd16762cd425a93430f2e1e4419f8b10806b00c400a8017003e09c4033802b0002072c5588b3d0d4200d499180a5008a0bc40668056808b007c1388015002e019c0188001156200ac59e82e70cfa00fe3cb9090806b005400b801f04e2019c555803100022ac40158b3d05ce283c17885790cf900c620d801f805600540008017003e00c434d803f006a14f402280530a7e11cc20a86e9167a015e0dc8aca80a7000401580310d36005401f853f1de1011655183a3077d00fe0428aa3077e27ac1d140358a7e11cc20a8ef103fa1e5c09d8ed3072a1ba459e4031802e000400a802b00ce14f40188aa305ce28ac34f83be806328ac00a80851dd900961788e6d0681007e0158015002e00d400f803d0a22144c0128377007e0bbc17883cb006100fe0128035002a005c00f803d0a0e144c288802b0682073c7364025806a005400b801f007a141c28985110056072c028848119f60d044718024803f00d401580150002005c0e584730a7e105401f81c101b20144022868b003e19e415e81d502c213ec289850713ea238c76a401f8596007c06d8e6f057a0b9c59082691679014617782f119c600c201fc02b007e451417840458a7e011201fc53f002a00d400b803f008b1a949b1865d069d00fe34582190d160ddc76a40358056005400b813d00ce00fcb36804f1a560bc401a403f802a005c033813d0cba1a94345802b038200d417782f119c605ca01ac015002e00ac02d81b0805705b40008215010a00540788ef68053072c1a140198002064410140158002005400b80191bba027c01a84d308ee32640e5823d081e0ed40f68c1e803b085410140198002006401a8029002a000400c8035026a007400b81cb175e08f412b82830f164cb406c936109fe51540f68797097500761458001005500560008ff10002005404f803500a2006401f80450a460074178404583964ca41a8403f800200640228015013e00d4174842307ae0a34272803f1e72196406f809d265e0fe4ab1897b0b0e0a040844051802e00540228001006a027c2698c99265e11dc008961902c501160008015006a01141788001002a00d421880458886095a017c02f266635945d3401580a2011400b8001002a00d404f932f012e244c23b82cb00d6190c0a680d900ae014c15e405785960364063805387ee3632028c0170002005401a84d30002027a00ac0350032005201ac271013d0066267809e802b006400a80350596017c3458427039900d65d784ef0b8e00ae1f5809e8033072c32c8d8b0a462ebc48f806d05961a8c1858232802b190c0714001802e000400a82710032134c02b8aaa8033005413880b50002005c335805126662e9c23a83fd0032090c01a815f00de019c21a80e90126064c605965f0056014c3d6868d15da0b2c17685c70969014e5d3933307fa00ac4e0802f22e200dc04a898509da014c35b82e7166a2cf455e8b3b0dd204da04ac2bb23d61a62015c03705de00aa037c0010cd62e9c00a803504e21a840af4035802a106c01a801504e2005c000866b19d200dc33c805300ce0144073806e806b00045d3826b0cd633a400c933303960054138802f006e005c16c8035239e39048f082cd00ce190c02d8068806b00043358ce9039600541388037002e0254033803500a5025621583cd000200bc9998ba705b201440e5801504e200dc00b84cf00b601a451383ad16a901a603480d918820af2034c21708d5016e0e5803585ce04a411e4019802a11d40008ba7266601443358271005e005c40380e503c2090400c80670a1200d419c80e122fa016c6188069058a01be350818880d302d41d6818b0956278c65280bf1951016e12081cb0a4a0a1c2ea82b906620c74b2a4035802a09c40008ba70032005c033801d8d421b3200cc1cb002a09c4000802f100e11d401b815501264f0c8a7856923d214940b38c9d00a60b9c09440158002005c00c8327003a00f432f93510d4a086400a803c805719e402940198002006400ed333025a50da00cc001002e0064015801d007a197c9a886a5002a0b2a015c017000214fc01e801d808610d40748d70803300dc177867900a60752000c017000200640aa80d905fa00ac3459061003a14fc21c8d25006e0a6c87c401d80320004015805f00da4f1c34580e9006e09c404a801d006a0bc4366872f18fe1d4a01ac019000200ac02f806d278e) (ReplayFast.packedGroup 6 0x21cc00382711a265a141cd92a90a61004600c828b0006009c0048147006e05840008fd08013000c15580f100020a2c0138037074a0c1c6fe801509760cb40bb80110ef63df2000c01d050646941da828b0006009c01b80f1001252ec1d284a51bfa0adc0828b7700020cb425481788013000c078828b004e006401b8161028e00841d0800903a1008614582832756000c1da80f1293e00748d18019004201f4047829f224d007600183b508460a0c8d285cb0b920dec1fc80f1060e21cc22594672615006614580d88007000c094801905160bf406c82830d520e340d78141003a3ab200cc28b00060bf4141801905a9007e03f818c803b01fc46640198516000c17e812925ae24fc4548937124e06bc20f85cb0b9249844b28ab906ca00640d48ab5071222741a94019825a0d94180821d0d86227a008c28b0b8a14046a584cd0489003600680d880070bd4145840d00060e840578009800e0a2c2d196a50f41000e0ff840d0516171c101820b003200743c6878b00ce000c29086f7174e4cbc00880088007019c04c8002803b007400c820b0a8a0a2c06c82f10579007600c840d051605840ff85c50952002403380010f2211a200cc1290416151400f8019040607fc12f840d0b8e201c03a80c92472007200fc1ff05062ac414593530ba25a9435b80388033082c1268019003e0bc4165401f850607fc12f840d0b8e132467e801d85062ac414582d704162a6c551964915522abc2f28e4880330a0c558840d01ca039c37494551c2e00d479e400f8b0616242b180e9268100360a38fd68013017454c4007803e0034004800700cd00260048037001a007c003803d0032009410d82fd06c2048400e804b0652003c0858cc5144500960038009003e00341d6803d26660e9c01b9261009a57c40bf921b00ee18cc31380010906117407c40098012080c00680f10aa6072c1a180ae8013003400f8007001200f42a98017051607fc057401d807a154c289801d00a2581415782f108062d7200ec03d0a22261401e8511005e094c0128acc80330394006801f0062001c01e85530a26072c00c800d003e01cc0738297006a0e941ac8033003900d60a482028063001c0188a9d0033003400f8037003100c6018803503e2072c01d403580620eac006801f02d2027c01e9333074a03c401a831a8077008455b4035807a14442898033005e094c572403382d2049c141828b076a07b40b0812e8063318c006801f003100be2888d7480330bbc0188340801f097c0988cc9001d00360198005003e027c0068019006a00bc1d88e1f0462080a01ac2ef0062060a017cc290b7100660068033003e027c0788386801b00cc002800d01e20e9400c400d8622007c002802f0066027c01d8035143e51e424f8553094252e43138513001a122467d83b11bae0d6a01dca1f00760d34000403ba3ee57c201ac09f28f24d4c54c829b025d00ce002802f006e0bf424f80350aa500c633c867a805f001400f803100660bf401b849f005e00d631980288067007c01880ed000a287c0198035077e08549a980390d6e14744f58aa302ea550201cc9eb252500d600f803101da00d43318005093e18c401c825f01e222bc1014039800a007c01880ed297251e43cc937313d633fa01ac0050062007ca3c935304da04ba019c01f014200c69b88005806200cc002853d01e2097c05c803524c20d845708ad515c6576c5664005806200cc29e878d01e2097c24681810172007c01a8553000a10f454c8ae115aa2b8c0c195db03720b7c5668ab3199a2b3a002c553259e08a4078848d0302144c2838a99007201e4903800480730a2c2d583ef0102337a002c28b00f2167c28c83cd0a520474002403585160a74000855280670a2c03d801f091a06040504031891a0604145801f089e00be2a980a0803f1e5c00f80370436346412b855300530004930401f803e03643cb869b1a4a1ad200fc09f0f2e007c2a98797005100b62068001153100660b08018802700dc009402b89c2277a011cfd702e205aa00cc0190082027c00cc019003f07f42a7801f0aaa3bda00fd6a505160f6411981cb244100660058fd700320e1c00f8e631dee4484b6f90ff005644cc2a985070a22144c96780471e3a415c110802310ba21848f9837d03b600b480c8f5506ee124c614402b9dee5b7c87f8e630016021a00fc019070e3f5c1cf9373009e0e1c0058e631dee44c489096df010a43fc51680470dfe44b4533855326a6415c041858f028a44ca00cc01f091a320401580d9003211cc899402b8cba0a2c0864027806e085200fd0ff2d4a3f5c344801f0cb61a9200fc58f003e3584899401fa2621c7c967905707d2040c30f40198b263f5a00bc1910a260d6c18983ff07c208ea00ac6e304060a5400a86e901e900563748ab0801339445808cbe80070064004800303ae0054001803d086a06d4219803705fa01fc0358abd03324bac25c4015842a082c2a24009801200f2001c03d000e06d4001800981d2027a003c435013d000e06c82f90032005401e80a9096e005c26b90cb003e40240e1923f061a08ac427885310aa1bec41588331126009c7e1806b0056412c33b800321fe12cc6f482fd1b3e18ac25b822903fe40241158e21072e1bfc1a2834b21f2105c34687850fb602ac3c1866d0c720d52001c03b0332))) (q (ReplayFast.packedGroup 6 0x2c0068009000e006ca76800508ca003a006c0090fa20032007c00100121ba4003801b09c21ea400740119b422cea007c937127620c440a855b011600aa004c00b00062cf412c831900b2000c005800915fe02e406c83cf000e006c0a1957e80130004003801b0006002c59d86c1157a002405c80d904b210ac04881ab033e09040de801701620044125810707fa2c4400c8b35051211c4009855308f6003c01e40198f4e17ac636879a802309640d5819f037a000c0058009048202442158b3b07e6001c00d86c10f4e17ac05c80d9079e1ec415b8ad501120064a9982790cca1e8c1ee838105e6004459a8c6d024622fc4928b11172a546418f856f0609004633180110b120c7c153401984b206ac0cf81bd0006002c00480b901b200642378b348033001c00d86c10f4e17ac001800b18da22fc4928b950eba118cb458b10802f02e406c80030016001c00d84e105c20fcc36087a70bd625fca1588c90ab6157441f8b350336004c07f84d8801309640018059000e006c0058aeb0d8a2af400485eb12fe231418c892d1b85002e000800b002b076412f82508017001c0d9840d0036002c1b680d30a921b1c664964915ee32bc57c400b800e006c0d78ac90f4e33e42f4892f001602e406c846f16822b0a005c007003606bc5648cf9124a452c96b8aca800f009400c8017085e080c000801505ee00640108015002e10bc006801d25ae24fc454893b102a24e44098937124e1ba43d4856b001627ac003821d003e0f9c0a0806101b2349401385370ebe1d6c2da84e70f7e36940e386bd0e762594930401d80020c3a00cc0150066005c00e842f005a006200ec0c305f900660008017085e151454d83eb00460d7418a4015802e00740108033005200d4018801515522a7c96b8937124e11045ff8aae802b005c21784af01fa015400c815b002a2bdc57880ff054217745744031806a005c0188001002e0fac59881af15722ad455d838311b100d600b842f005a0c0496b8937124e06bc55c8bff08c20872018c42f040500b61b0820a805300cc010801d005a451400b842f05f600a2016c001002e072c11e853d005a2a6c0d7836d156900b601685492bb60d94557402dabb60d9410e4021802e10bc0168af905aa005c2a48020805b005c217914505a9007600083eb003900860d98ab0803b005c00e80d9085e06cc16a8065156100760008017001603640e589eb1a4a4b5c37480311276205429b84df003a039c01088d50322175c21690f8804306bc00b401d802e06bc06c86e913d6349400b92d71276205429b85b709be24e4409803101b610bc00681cb006600b417e801d047e165c55d80070eb2050421385b906f2315c7108020805b1ba44f58d2525ae24ec40a85370b6e24e4409801d0b2e2a840038141084e0bfc01640338366005a018cd2525ae1ba449d88150a75005e00081cb04a200040018033167a00c406c825f16760fac00580071a4a005c55181ef2a4a051c8a2893712722bac493881307e21b0c2cb85b30f7d005e00b800300662cf43748b3b00620bf400f8abd0282055c0a995250bda0fcc2bb893714de036c3e589270d86459c575873105b21cbc2718b288063072c0188017000600cc0068b3d006a1ba429e8b3108822cec101914515d61b0c8d682e315a900d6000807a80670f3c00bc003002d00c6138835e805f2c445e68b34802f005c59e8025839601ca00bc0010fa2005c8a28025006e0fac590829b2b4224dc49c893b124e204c40a8461000e007c0a0838d01b6090c01780d90ec2009a017c001003e0fac01b800b02aa01840ac818f13da2ca2013c9eb1a4a1cb42cd4025a28a009a00bc025002e009e0018202802f000401281cb00060fac11e825115d6002c29e801704be54943748b3b126e24ec1f886c3124e205448887130f7e16d429b809f0af9009600081cb006e0fac1289525126e249c01282fd080e0db41ce8b28804b00dc3e8825f0329008e2e883be804300041ea8962803b1064158401982aa045a00ac13f1661004e31e843880230a24afb400586da00dc17e8441009202d400f8329000a09c4664807f030e5204468886302a207c4039815d0dba18ba006c41f08222cf2004c38b0035000e00080f100060e9401b8007096a1034004816100190026000803701e2108400183ab002204e400384b5002600541fd949f0dba002200ac001006e03c42108003075600443bd4013800203c40018007096a10840b780e50172039c0f68f5080230004001800701e211c400892cd0a2a1e2425f837e802300042af80f108e20a2400183ab000e108401b80d1187e046c3c4808c800700040788337000500266648f94800700040788011004e108401b800301a2004a001c0271a96000c01b8de70011004e63392ff1ba900460778001032d000e00080f1006e000c3bc82bf0f3a15d4008840d002612d409582a3059e1c943ab4011800203c40018779057e15d42108037002204ac04f86a50d120eec09c8d568023000c0788779057e00440688015052213dc47d8d56802b03c40018779057e131419e40118b5a09bc262827c8007000c01380f10019002601380f10045000e01b84a9004e352c000803709f603c4210832d016e48ea000c003055603c400080370506172c2e485bb001200440f680150846527c1ac83f92ac6) (q (ReplayFast.packedGroup 3 0x24374800700361b042f483ed14dd00060058009000e006c0008b350bc6003459d86c11b422af41ff835b01620e4445f88c5229624b41d994ec801b001422080d880030004005800501b20024003801b0abe2f341848abd0aa617ac6d08b3b25321d5435b837f08c612fc5ca85a712de22fa002c00b001a2cec00486e90016004455e8007003617a43608005081a051c537859507da00ba008c009000e368400d40058012002c003801b000a019455e8011001b000400a400581b20034004800b29da24dc493800502b2005c0098abc802f002c003801b00c6101c6e1401380160024003801b1b42003e2208b3a800b) (ReplayFast.packedGroup 0 0xc005800501b2003c00580011622)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38069 : (runProg 6 (evenMask 217) (s38069,get4 s38069 0) p38069).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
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
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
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
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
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
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h39 h44 h56 h64 h72 h79 h80 h84 h103 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s38069 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3317,Z7518,(R u1 Z3 1)⟩,⟨Z980,(R Z4276 u84 84),Z980,Z980⟩,⟨(R u93 Z1533 93),(R Z5335 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2365 109),Z6534,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z150,Z3568,(R Z7659 u64 64),Z150⟩,⟨Z1142,Z4676,Z1142,Z1142⟩,⟨Z1756,Z5720,Z1756,Z1756⟩,⟨(R u49 Z2590 49),Z6726,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z460,Z3774,Z7783,Z460⟩,⟨Z1304,(R (R Z4816 u8 8) u72 72),Z1304,Z1304⟩,⟨Z1947,Z6106,Z1947,Z1947⟩,⟨(R u56 Z2843 56),Z6905,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z599,(R (R Z4022 u8 8) u72 72),Z599,Z599⟩,⟨Z1413,(R Z4945 u84 84),Z1413,Z1413⟩,⟨Z2182,Z6366,Z2182,Z2182⟩,⟨Z3044,(R (R Z7250 u44 44) u108 108),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3355,Z7558,(R u65 Z29 65)⟩,⟨Z999,Z4362,Z999,Z999⟩,⟨(R u93 Z1580 93),(R Z5371 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2494 49),(R (R Z6574 u44 44) u108 108),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3613,Z7688,(R (R Z193 u72 72) u84 84)⟩,⟨Z1169,(R (R Z4739 u8 8) u72 72),Z1169,Z1169⟩,⟨(R Z1813 u103 103),Z5974,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u124 Z2662 124),Z6794,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z495,Z3866,(R (R (R Z7822 u44 44) u64 64) u108 108),Z495⟩,⟨Z1341,(R (R Z4838 u8 8) u72 72),Z1341,Z1341⟩,⟨Z1972,(R (R Z6144 u44 44) u108 108),Z1972,Z1972⟩,⟨(R u49 Z2901 49),(R Z7030 u64 64),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4048 u8 8) u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u124 Z1443 124),Z4990,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2231,Z6408,Z2231,Z2231⟩,⟨(R u124 (R Z3103 u108 108) 124),(R (R Z7325 u44 44) u108 108),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3460,Z7583,(R u65 Z63 65)⟩,⟨(R u93 Z1070 93),Z4470,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1647,Z5459,Z1647,Z1647⟩,⟨(R u113 Z2519 113),Z6606,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z281,Z3672,(R Z7722 u64 64),Z281⟩,⟨Z1192,(R (R Z4759 u8 8) u72 72),Z1192,Z1192⟩,⟨Z1847,Z6006,Z1847,Z1847⟩,⟨(R u56 Z2748 56),Z6818,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z512,Z3950,Z512,Z512⟩,⟨Z1358,(R (R Z4861 u8 8) u72 72),Z1358,Z1358⟩,⟨(R u39 Z2032 39),Z6192,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u124 Z2975 124),Z7119,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4102,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u93 Z1485 93),(R Z5075 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2316 109),(R Z6446 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3183,Z7362,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3505,(R Z7626 u64 64),(R u1 Z101 1)⟩,⟨Z1119,Z4556,Z1119,Z1119⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5599,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),(R (R Z6648 u44 44) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3722,(R (R Z7751 u44 44) u108 108),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1212,(R (R (R Z4797 u8 8) u72 72) u84 84),Z1212,Z1212⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6058,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2786 u120 120),Z6844,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z561 u79 79),(R (R Z3998 u8 8) u72 72),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1391,(R (R Z4893 u8 8) u72 72),Z1391,Z1391⟩,⟨(R u109 Z2115 109),Z6260,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3018,Z7183,Z3018,Z3018⟩⟩,⟨⟨Z926,Z4156,Z926,Z926⟩,⟨(R u29 Z1501 29),Z5143,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2333 45),Z6478,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3258,Z7492,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3321,(R (R Z7532 u44 44) u108 108),(R u1 Z12 1)⟩,⟨(R Z985 u84 84),(R Z4310 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1552,(R Z5341 u84 84),Z1552,Z1552⟩,⟨Z2435,(R (R Z6542 u44 44) u108 108),Z2435,Z2435⟩⟩,⟨⟨(R Z163 u8 8),Z3575,(R (R Z7668 u44 44) u108 108),(R Z163 u8 8)⟩,⟨Z1146,Z4692,Z1146,Z1146⟩,⟨Z1762,Z5737,Z1762,Z1762⟩,⟨(R u113 Z2604 113),(R (R Z6741 u44 44) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z472,Z3799,(R Z7793 u64 64),Z472⟩,⟨Z1316,(R (R Z4821 u8 8) u72 72),Z1316,Z1316⟩,⟨Z1954,Z6120,Z1954,Z1954⟩,⟨(R u56 Z2850 56),Z6977,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4027 u8 8) u72 72),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1418,Z4953,Z1418,Z1418⟩,⟨(R Z2186 u108 108),Z6378,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3082 124),(R (R Z7273 u44 44) u108 108),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3373,Z7568,(R u65 Z34 65)⟩,⟨Z1003,Z4374,Z1003,Z1003⟩,⟨(R u93 Z1592 93),(R Z5380 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2507 113),Z6582,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3619,Z7699,(R u65 Z226 65)⟩,⟨Z1173,(R (R Z4744 u8 8) u72 72),Z1173,Z1173⟩,⟨Z1818,Z5982,Z1818,Z1818⟩,⟨(R u49 Z2687 49),Z6800,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z499,Z3875,(R (R (R Z7826 u44 44) u64 64) u108 108),Z499⟩,⟨Z1345,(R (R Z4843 u8 8) u72 72),Z1345,Z1345⟩,⟨Z1976,Z6152,Z1976,Z1976⟩,⟨(R u113 Z2933 113),Z7086,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z4062,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨Z1451,Z5003,Z1451,Z1451⟩,⟨(R Z2237 u108 108),Z6418,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7332,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3467,Z7592,(R u65 Z67 65)⟩,⟨(R u93 Z1083 93),Z4515,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1655 u80 80),Z5474,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2524 49),Z6616,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z291,Z3679,(R Z7729 u64 64),Z291⟩,⟨Z1196,(R (R Z4766 u8 8) u72 72),Z1196,Z1196⟩,⟨Z1854,Z6016,Z1854,Z1854⟩,⟨Z2768,Z6823,Z2768,Z2768⟩⟩,⟨⟨Z522,(R (R Z3976 u8 8) u72 72),Z522,Z522⟩,⟨Z1368,(R (R Z4867 u8 8) u72 72),Z1368,Z1368⟩,⟨(R u56 Z2042 56),(R (R Z6206 u44 44) u108 108),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u124 Z2984 124),(R (R Z7145 u44 44) u108 108),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4119,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1489 93),(R Z5079 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2320 109),Z6454,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3206,Z7373,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3530,Z7634,(R u65 Z115 65)⟩,⟨Z1125,Z4602,Z1125,Z1125⟩,⟨Z1729,Z5618,Z1729,Z1729⟩,⟨(R u113 Z2557 113),Z6656,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3738,Z7755,(R (R Z352 u79 79) u103 103)⟩,⟨Z1229,(R (R Z4801 u8 8) u72 72),Z1229,Z1229⟩,⟨(R u109 Z1905 109),Z6070,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6857,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z565,(R (R Z4002 u8 8) u72 72),Z565,Z565⟩,⟨Z1400,(R Z4905 u84 84),Z1400,Z1400⟩,⟨Z2133,Z6270,Z2133,Z2133⟩,⟨(R u124 Z3026 124),(R (R Z7208 u44 44) u108 108),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z932 u84 84),Z4182,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1505 29),Z5155,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2337 45),Z6494,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3263,(R Z7500 u64 64),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3328,(R (R Z7546 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z991,Z4322,Z991,Z991⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z5350 u84 84),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R Z2482 u108 108),Z6550,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R Z167 u8 8),Z3582,(R (R (R Z7672 u44 44) u64 64) u108 108),(R Z167 u8 8)⟩,⟨Z1152,Z4730,Z1152,Z1152⟩,⟨(R u39 Z1771 39),Z5816,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u113 Z2614 113),Z6759,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z480,Z3829,(R (R Z7801 u44 44) u108 108),Z480⟩,⟨Z1323,(R (R Z4827 u8 8) u72 72),Z1323,Z1323⟩,⟨Z1962,Z6128,Z1962,Z1962⟩,⟨(R u56 Z2859 56),(R (R Z7002 u44 44) u108 108),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4031 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1425,Z4964,Z1425,Z1425⟩,⟨Z2203,Z6386,Z2203,Z2203⟩,⟨(R u124 Z3089 124),Z7281,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3403,Z7573,(R u1 Z38 1)⟩,⟨Z1007,Z4396,Z1007,Z1007⟩,⟨(R u16 Z1618 16),Z5432,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u113 Z2511 113),Z6590,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z247,Z3635,Z7708,Z247⟩,⟨Z1178,(R (R Z4750 u8 8) u72 72),Z1178,Z1178⟩,⟨Z1824,Z5990,Z1824,Z1824⟩,⟨(R u113 Z2719 113),Z6806,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z504,Z3879,(R (R (R Z7831 u44 44) u64 64) u108 108),Z504⟩,⟨Z1350,(R (R Z4849 u8 8) u72 72),Z1350,Z1350⟩,⟨(R u39 Z1989 39),Z6164,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2946,Z7095,Z2946,Z2946⟩⟩,⟨⟨(R u16 (R u15 Z781 15) 16),Z4078,(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R Z1460 u84 84),Z5010,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2241,Z6428,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7344,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3489,(R (R Z7612 u44 44) u108 108),(R u65 Z71 65)⟩,⟨Z1101,Z4531,Z1101,Z1101⟩,⟨Z1659,Z5531,Z1659,Z1659⟩,⟨(R u49 Z2529 49),(R (R Z6632 u44 44) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3688,Z7738,(R Z295 u72 72)⟩,⟨Z1200,(R (R (R Z4786 u8 8) u72 72) u84 84),Z1200,Z1200⟩,⟨Z1863,Z6034,Z1863,Z1863⟩,⟨Z2778,Z6831,Z2778,Z2778⟩⟩,⟨⟨Z536,(R (R Z3980 u8 8) u72 72),Z536,Z536⟩,⟨Z1380,(R (R Z4874 u8 8) u72 72),Z1380,Z1380⟩,⟨(R (R Z2077 u103 103) u120 120),Z6224,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u124 Z2988 124),(R (R Z7154 u44 44) u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4132,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1493 93),Z5095,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2324 109),Z6462,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3211,(R (R Z7379 u44 44) u108 108),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3538,Z7638,(R u65 Z125 65)⟩,⟨Z1132,Z4619,Z1132,Z1132⟩,⟨Z1736,Z5637,Z1736,Z1736⟩,⟨(R u49 Z2576 49),Z6664,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3758,Z7771,(R u65 Z434 65)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R Z4806 u8 8) u72 72),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z1924,Z6080,Z1924,Z1924⟩,⟨Z2828,(R (R Z6865 u44 44) u108 108),Z2828,Z2828⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4008 u8 8) u72 72),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1404,Z4915,Z1404,Z1404⟩,⟨(R Z2157 u44 44),(R Z6290 u64 64),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 Z3031 124),Z7221,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z941,(R Z4256 u84 84),Z941,Z941⟩,⟨(R u29 Z1509 29),(R Z5316 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2357 109),(R (R Z6506 u44 44) u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3296 124),Z7506,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3339,(R (R (R Z7551 u44 44) u64 64) u108 108),(R u65 Z25 65)⟩,⟨Z995,Z4334,Z995,Z995⟩,⟨(R u29 Z1566 29),(R Z5357 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6560,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R Z189 u72 72),Z3591,Z7679,(R Z189 u72 72)⟩,⟨Z1160,(R (R (R Z4735 u8 8) u72 72) u84 84),Z1160,Z1160⟩,⟨Z1800,Z5939,Z1800,Z1800⟩,⟨Z2626,(R (R Z6772 u44 44) u108 108),Z2626,Z2626⟩⟩,⟨⟨Z488,Z3852,(R Z7811 u64 64),Z488⟩,⟨Z1330,(R (R Z4832 u8 8) u72 72),Z1330,Z1330⟩,⟨Z1967,Z6136,Z1967,Z1967⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z7017 u44 44) u108 108),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4044 u8 8) u72 72),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R Z1438 u60 60),Z4977,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z6400 u64 64),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7311,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3452,Z7579,(R u1 Z43 1)⟩,⟨(R u29 Z1044 29),Z4422,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1639,Z5442,Z1639,Z1639⟩,⟨(R u113 Z2515 113),(R Z6598 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3644,(R (R Z7716 u44 44) u108 108),(R Z268 u8 8)⟩,⟨Z1182,(R (R Z4755 u8 8) u72 72),Z1182,Z1182⟩,⟨Z1831,Z6000,Z1831,Z1831⟩,⟨(R u56 Z2736 56),(R (R Z6811 u44 44) u108 108),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z508,Z3883,(R Z7845 u64 64),Z508⟩,⟨Z1354,(R (R Z4854 u8 8) u72 72),Z1354,Z1354⟩,⟨(R (R u39 Z2001 39) u47 47),Z6180,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R Z2969 u60 60),Z7112,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u16 Z789 16),Z4088,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1474 29),Z5020,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z6436,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨(R Z3179 u64 64),Z7349,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3496,Z7618,(R u1 Z91 1)⟩,⟨Z1114,Z4536,Z1114,Z1114⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5580,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),(R (R Z6640 u44 44) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3712,(R Z7747 u64 64),(R Z299 u72 72)⟩,⟨(R u56 Z1205 56),(R (R (R Z4790 u8 8) u72 72) u84 84),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R Z1868 u108 108),Z6050,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2782 u120 120),Z6835,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z547,(R (R Z3991 u8 8) u72 72),Z547,Z547⟩,⟨Z1386,(R (R Z4887 u8 8) u72 72),Z1386,Z1386⟩,⟨(R (R Z2082 u72 72) u120 120),Z6246,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2999,(R Z7166 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z901,Z4147,Z901,Z901⟩,⟨(R u93 Z1497 93),Z5138,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2329,Z6470,Z2329,Z2329⟩,⟨(R Z3237 u47 47),(R Z7394 u64 64),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3543,(R (R Z7645 u44 44) u108 108),(R u65 Z129 65)⟩,⟨Z1136,Z4654,Z1136,Z1136⟩,⟨Z1751,Z5661,Z1751,Z1751⟩,⟨(R u49 Z2586 49),Z6680,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3765,(R (R Z7778 u44 44) u108 108),(R u65 Z447 65)⟩,⟨(R u93 Z1286 93),(R (R Z4812 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1940,Z6094,Z1940,Z1940⟩,⟨(R (R Z2836 u103 103) u120 120),Z6869,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z579,(R (R Z4013 u8 8) u72 72),Z579,Z579⟩,⟨Z1409,(R Z4940 u84 84),Z1409,Z1409⟩,⟨Z2171,Z6356,Z2171,Z2171⟩,⟨(R u124 Z3035 124),(R (R Z7241 u44 44) u108 108),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z959,(R Z4263 u84 84),Z959,Z959⟩,⟨(R u93 Z1529 93),(R Z5327 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2361 109),Z6516,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u124 Z3303 124),(R Z7511 u64 64),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3318,(R Z7521 u64 64),(R u1 Z5 1)⟩,⟨Z982,(R Z4280 u84 84),Z982,Z982⟩,⟨(R u93 Z1534 93),(R Z5338 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2409 109),Z6536,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z156,Z3570,(R (R Z7660 u44 44) u108 108),Z156⟩,⟨Z1143,Z4687,Z1143,Z1143⟩,⟨Z1759,Z5723,Z1759,Z1759⟩,⟨(R u49 Z2591 49),Z6734,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z465,Z3793,Z7784,Z465⟩,⟨Z1307,(R (R Z4817 u8 8) u72 72),Z1307,Z1307⟩,⟨Z1948,Z6108,Z1948,Z1948⟩,⟨(R u56 Z2844 56),(R (R Z6952 u44 44) u108 108),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z605,(R (R Z4023 u8 8) u72 72),Z605,Z605⟩,⟨Z1414,(R Z4946 u84 84),Z1414,Z1414⟩,⟨(R Z2183 u108 108),Z6368,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3051,(R (R Z7258 u44 44) u108 108),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3357,(R Z7560 u64 64),(R u65 Z30 65)⟩,⟨Z1000,Z4364,Z1000,Z1000⟩,⟨(R u93 Z1581 93),(R Z5372 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2497 49),(R (R Z6576 u44 44) u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3614,(R (R Z7690 u44 44) u108 108),(R u1 Z195 1)⟩,⟨Z1170,(R (R Z4740 u8 8) u72 72),Z1170,Z1170⟩,⟨(R Z1814 u103 103),Z5976,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u124 Z2668 124),Z6795,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z496,Z3868,(R (R Z7823 u44 44) u108 108),Z496⟩,⟨Z1342,(R (R Z4839 u8 8) u72 72),Z1342,Z1342⟩,⟨Z1973,Z6146,Z1973,Z1973⟩,⟨(R u113 Z2921 113),Z7057,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z720 u80 80),Z4050,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1445,Z4991,Z1445,Z1445⟩,⟨Z2232,Z6410,Z2232,Z2232⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7326,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3462,Z7584,(R u65 Z64 65)⟩,⟨(R u93 Z1076 93),Z4494,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1650,Z5462,Z1650,Z1650⟩,⟨(R u113 Z2521 113),Z6608,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z282,Z3674,Z7723,Z282⟩,⟨Z1193,(R (R Z4761 u8 8) u72 72),Z1193,Z1193⟩,⟨Z1848,Z6008,Z1848,Z1848⟩,⟨(R u56 Z2749 56),Z6819,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u15 Z513 15),Z3970,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1359,(R (R Z4862 u8 8) u72 72),Z1359,Z1359⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6198,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u124 Z2976 124),(R (R Z7130 u44 44) u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4114,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1486 93),(R Z5076 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2317 109),(R Z6448 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3195,(R (R Z7363 u44 44) u108 108),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3506,(R Z7629 u64 64),(R u1 Z102 1)⟩,⟨Z1121,Z4587,Z1121,Z1121⟩,⟨Z1712,Z5601,Z1712,Z1712⟩,⟨(R u113 Z2554 113),(R (R (R Z6650 u44 44) u64 64) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3733,(R (R Z7752 u44 44) u108 108),(R (R Z349 u72 72) u103 103)⟩,⟨(R u56 Z1214 56),(R (R (R Z4798 u8 8) u72 72) u84 84),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u45 Z1879 45),Z6062,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2787,(R (R Z6849 u44 44) u108 108),Z2787,Z2787⟩⟩,⟨⟨Z562,(R (R Z3999 u8 8) u72 72),Z562,Z562⟩,⟨Z1393,(R (R Z4896 u8 8) u72 72),Z1393,Z1393⟩,⟨(R u109 Z2116 109),Z6262,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3019,Z7185,Z3019,Z3019⟩⟩,⟨⟨Z927,Z4164,Z927,Z927⟩,⟨(R u29 Z1502 29),Z5146,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2334 45),Z6480,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3259,(R (R Z7494 u44 44) u108 108),Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3325,Z7533,(R u1 Z18 1)⟩,⟨(R Z986 u84 84),Z4314,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1553,(R Z5342 u84 84),Z1553,Z1553⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R Z6544 u44 44) u108 108),(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩⟩,⟨⟨(R Z164 u8 8),Z3577,(R (R Z7669 u44 44) u108 108),(R Z164 u8 8)⟩,⟨Z1147,Z4702,Z1147,Z1147⟩,⟨Z1763,Z5745,Z1763,Z1763⟩,⟨(R u113 Z2605 113),Z6742,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z475,Z3823,(R (R Z7797 u44 44) u108 108),Z475⟩,⟨Z1317,(R (R Z4824 u8 8) u72 72),Z1317,Z1317⟩,⟨Z1956,Z6122,Z1956,Z1956⟩,⟨(R u56 Z2852 56),(R (R Z6985 u44 44) u108 108),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4028 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1419,Z4955,Z1419,Z1419⟩,⟨Z2187,Z6380,Z2187,Z2187⟩,⟨(R u124 Z3083 124),(R (R Z7274 u44 44) u108 108),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨Z35,Z3375,Z7570,Z35⟩,⟨Z1004,Z4382,Z1004,Z1004⟩,⟨(R u93 Z1594 93),(R Z5381 u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2508 113),Z6584,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3620,Z7700,(R u65 Z227 65)⟩,⟨Z1174,(R (R Z4745 u8 8) u72 72),Z1174,Z1174⟩,⟨Z1819,Z5984,Z1819,Z1819⟩,⟨(R u113 Z2708 113),Z6801,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z500,Z3876,(R (R Z7828 u44 44) u108 108),Z500⟩,⟨Z1347,(R (R Z4844 u8 8) u72 72),Z1347,Z1347⟩,⟨(R u39 Z1983 39),Z6154,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 Z2934 113),(R (R Z7088 u44 44) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z4066,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u124 Z1452 124),Z5005,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R Z2238 u108 108),(R (R Z6422 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7336 u44 44) u108 108),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3470,(R (R Z7598 u44 44) u108 108),(R u65 Z68 65)⟩,⟨(R u93 Z1088 93),Z4519,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1656 u80 80),Z5489,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2525 49),Z6618,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z292,Z3680,(R (R Z7734 u44 44) u108 108),Z292⟩,⟨Z1197,(R (R Z4767 u8 8) u72 72),Z1197,Z1197⟩,⟨Z1856,(R Z6026 u64 64),Z1856,Z1856⟩,⟨Z2769,Z6824,Z2769,Z2769⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z3977 u8 8) u72 72),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1369,(R (R Z4869 u8 8) u72 72),Z1369,Z1369⟩,⟨(R u56 Z2044 56),(R (R Z6208 u44 44) u108 108),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u124 Z2985 124),Z7148,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4126 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1490 93),(R Z5081 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2321 109),Z6456,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3207,Z7375,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3531,Z7635,(R u65 Z116 65)⟩,⟨Z1127,Z4603,Z1127,Z1127⟩,⟨Z1730,Z5620,Z1730,Z1730⟩,⟨(R u113 Z2558 113),Z6658,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3739,Z7760,(R u1 Z408 1)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R Z4802 u8 8) u72 72),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨(R u109 Z1906 109),(R (R Z6074 u44 44) u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2796 56),Z6858,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4003 u8 8) u72 72),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1401,Z4906,Z1401,Z1401⟩,⟨Z2136,Z6272,Z2136,Z2136⟩,⟨(R u124 Z3028 124),Z7210,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z933 u84 84),Z4183,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 Z1506 29),Z5176,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2338 45),Z6498,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 Z3291 124),Z7501,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3333,(R (R Z7547 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z992,Z4326,Z992,Z992⟩,⟨(R u29 Z1557 29),(R Z5351 u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6552,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z176,Z3585,Z7673,Z176⟩,⟨Z1154,Z4731,Z1154,Z1154⟩,⟨Z1773,Z5852,Z1773,Z1773⟩,⟨(R u113 Z2615 113),Z6761,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z482,Z3830,(R (R (R Z7802 u44 44) u64 64) u108 108),Z482⟩,⟨Z1327,(R (R Z4828 u8 8) u72 72),Z1327,Z1327⟩,⟨Z1963,Z6130,Z1963,Z1963⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7009 u44 44) u108 108),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4032 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1427,Z4965,Z1427,Z1427⟩,⟨Z2209,Z6388,Z2209,Z2209⟩,⟨(R u124 Z3091 124),Z7284,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3417,Z7576,(R u1 Z39 1)⟩,⟨Z1008,Z4402,Z1008,Z1008⟩,⟨(R u16 Z1623 16),Z5434,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2512 113),Z6592,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z255,Z3639,(R (R Z7712 u44 44) u108 108),Z255⟩,⟨Z1179,(R (R (R Z4752 u8 8) u72 72) u84 84),Z1179,Z1179⟩,⟨Z1825,Z5992,Z1825,Z1825⟩,⟨(R u113 Z2720 113),Z6807,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z505,Z3880,(R (R (R Z7832 u44 44) u64 64) u108 108),Z505⟩,⟨Z1351,(R (R Z4850 u8 8) u72 72),Z1351,Z1351⟩,⟨(R u39 Z1990 39),(R Z6166 u64 64),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2952,Z7101,Z2952,Z2952⟩⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z4079,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u29 Z1468 29),Z5011,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2298 45),Z6430,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7346 u44 44) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z88,Z3491,(R (R Z7613 u44 44) u108 108),Z88⟩,⟨Z1107,Z4532,Z1107,Z1107⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5537,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),(R (R Z6634 u44 44) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3707,(R Z7740 u64 64),(R Z296 u72 72)⟩,⟨Z1201,(R (R (R Z4787 u8 8) u72 72) u84 84),Z1201,Z1201⟩,⟨(R Z1865 u108 108),Z6036,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2779,(R (R Z6832 u44 44) u108 108),Z2779,Z2779⟩⟩,⟨⟨Z541,(R (R (R Z3986 u8 8) u72 72) u84 84),Z541,Z541⟩,⟨Z1381,(R (R Z4875 u8 8) u72 72),Z1381,Z1381⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6226,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2990,(R (R Z7156 u44 44) u108 108),Z2990,Z2990⟩⟩,⟨⟨Z883,Z4134,Z883,Z883⟩,⟨(R u93 Z1494 93),Z5097,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2325 109),Z6464,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7380 u44 44) u108 108),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3539,Z7639,(R u65 Z126 65)⟩,⟨Z1133,Z4620,Z1133,Z1133⟩,⟨Z1737,Z5653,Z1737,Z1737⟩,⟨(R u49 Z2577 49),Z6666,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3759,Z7772,(R u65 Z440 65)⟩,⟨Z1254,(R (R Z4807 u8 8) u72 72),Z1254,Z1254⟩,⟨Z1925,Z6082,Z1925,Z1925⟩,⟨Z2831,(R (R Z6866 u44 44) u108 108),Z2831,Z2831⟩⟩,⟨⟨Z573,(R (R Z4010 u8 8) u72 72),Z573,Z573⟩,⟨Z1406,Z4916,Z1406,Z1406⟩,⟨(R Z2158 u44 44),Z6350,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 Z3032 124),Z7224,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z942,(R Z4258 u84 84),Z942,Z942⟩,⟨(R u29 Z1510 29),(R Z5317 u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2358 109),(R (R Z6508 u44 44) u108 108),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3297 124),Z7507,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3341,Z7552,(R u65 Z26 65)⟩,⟨Z996,Z4336,Z996,Z996⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z5363 u84 84),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6566 u64 64),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3594,(R Z7681 u64 64),(R (R Z190 u72 72) u84 84)⟩,⟨Z1164,(R (R Z4736 u8 8) u72 72),Z1164,Z1164⟩,⟨Z1801,Z5954,Z1801,Z1801⟩,⟨Z2628,Z6775,Z2628,Z2628⟩⟩,⟨⟨Z489,Z3854,(R (R Z7818 u44 44) u108 108),Z489⟩,⟨Z1332,(R (R Z4833 u8 8) u72 72),Z1332,Z1332⟩,⟨Z1968,Z6138,Z1968,Z1968⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z7020 u44 44) u108 108),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R Z696 u13 13),(R (R Z4045 u8 8) u72 72),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R Z1439 u60 60),Z4979,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R Z2215 u47 47),Z6402,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u124 Z3100 124),(R (R Z7313 u44 44) u108 108),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3454,Z7580,(R u1 Z44 1)⟩,⟨(R u29 Z1051 29),Z4450,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1641,Z5452,Z1641,Z1641⟩,⟨(R u113 Z2516 113),(R Z6600 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3649,(R (R (R Z7717 u44 44) u64 64) u108 108),(R Z270 u8 8)⟩,⟨Z1183,(R (R Z4756 u8 8) u72 72),Z1183,Z1183⟩,⟨Z1834,(R (R Z6002 u44 44) u108 108),Z1834,Z1834⟩,⟨(R u56 Z2737 56),Z6812,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z509,Z3884,(R Z7847 u64 64),Z509⟩,⟨Z1355,(R (R Z4857 u8 8) u72 72),Z1355,Z1355⟩,⟨(R (R u39 Z2002 39) u47 47),Z6182,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R Z2970 u60 60),Z7113,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 Z790 16),Z4094,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1477 29),Z5036,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2313 109),Z6438,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3180 u64 64),(R (R Z7355 u44 44) u108 108),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3498,Z7619,(R u1 Z92 1)⟩,⟨Z1116,Z4547,Z1116,Z1116⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5586,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2550 113),(R (R Z6642 u44 44) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z300,Z3716,(R (R Z7748 u44 44) u108 108),Z300⟩,⟨Z1206,(R (R (R Z4792 u8 8) u72 72) u84 84),Z1206,Z1206⟩,⟨(R Z1869 u108 108),Z6052,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2783 u120 120),(R Z6838 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z548,(R (R Z3992 u8 8) u72 72),Z548,Z548⟩,⟨Z1388,(R (R Z4888 u8 8) u72 72),Z1388,Z1388⟩,⟨Z2083,Z6250,Z2083,Z2083⟩,⟨Z3011,(R Z7169 u64 64),Z3011,Z3011⟩⟩,⟨⟨Z906,Z4148,Z906,Z906⟩,⟨(R u93 Z1498 93),Z5139,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2330 45),Z6472,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3242,Z7489,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3563,Z7647,(R u65 Z130 65)⟩,⟨Z1137,Z4655,Z1137,Z1137⟩,⟨Z1752,Z5662,Z1752,Z1752⟩,⟨(R u49 Z2587 49),Z6690,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3767,(R (R Z7779 u44 44) u108 108),(R u65 Z452 65)⟩,⟨(R u93 Z1287 93),(R (R Z4813 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1943,(R Z6098 u64 64),Z1943,Z1943⟩,⟨(R (R Z2837 u103 103) u120 120),Z6870,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4014 u8 8) u72 72),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1410,(R Z4941 u84 84),Z1410,Z1410⟩,⟨Z2172,Z6358,Z2172,Z2172⟩,⟨Z3037,Z7243,Z3037,Z3037⟩⟩,⟨⟨Z960,(R Z4265 u84 84),Z960,Z960⟩,⟨(R u93 Z1530 93),(R Z5330 u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2362 109),Z6518,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3306,(R (R Z7515 u44 44) u108 108),Z3306,Z3306⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3319,(R (R Z7524 u44 44) u108 108),(R u1 Z8 1)⟩,⟨(R Z983 u84 84),(R Z4294 u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u93 Z1535 93),(R Z5339 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2411 109),Z6538,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z161,Z3572,Z7661,Z161⟩,⟨Z1144,Z4688,Z1144,Z1144⟩,⟨Z1760,Z5724,Z1760,Z1760⟩,⟨(R u113 Z2602 113),Z6735,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z466,Z3794,Z7787,Z466⟩,⟨Z1309,(R (R Z4819 u8 8) u72 72),Z1309,Z1309⟩,⟨Z1950,Z6114,Z1950,Z1950⟩,⟨(R u56 Z2846 56),Z6954,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4024 u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1415,(R Z4950 u84 84),Z1415,Z1415⟩,⟨(R Z2184 u108 108),(R (R Z6374 u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3079 124),(R (R Z7265 u44 44) u108 108),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3359,(R Z7563 u64 64),(R u65 Z31 65)⟩,⟨Z1001,Z4366,Z1001,Z1001⟩,⟨(R u93 Z1583 93),(R Z5373 u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2505 49),Z6578,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3615,Z7697,(R u1 Z213 1)⟩,⟨Z1171,(R (R Z4741 u8 8) u72 72),Z1171,Z1171⟩,⟨Z1815,Z5978,Z1815,Z1815⟩,⟨(R (R Z2677 u84 84) u120 120),Z6797,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z497,Z3873,(R (R Z7824 u44 44) u108 108),Z497⟩,⟨Z1343,(R (R Z4840 u8 8) u72 72),Z1343,Z1343⟩,⟨Z1974,Z6148,Z1974,Z1974⟩,⟨(R u113 Z2927 113),(R (R Z7061 u44 44) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4058 u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u124 Z1446 124),Z4995,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2235,Z6414,Z2235,Z2235⟩,⟨Z3105,Z7328,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3464,(R Z7587 u64 64),(R u65 Z65 65)⟩,⟨(R u93 Z1077 93),Z4506,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1653 u80 80),Z5463,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2522,Z6610,Z2522,Z2522⟩⟩,⟨⟨Z283,Z3675,Z7724,Z283⟩,⟨Z1194,(R (R Z4762 u8 8) u72 72),Z1194,Z1194⟩,⟨Z1850,Z6010,Z1850,Z1850⟩,⟨(R u56 Z2750 56),Z6821,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z3974 u8 8) u72 72),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1360,(R (R Z4863 u8 8) u72 72),Z1360,Z1360⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6200,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨Z2979,(R (R Z7138 u44 44) u108 108),Z2979,Z2979⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4115,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1487 93),(R Z5077 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2318 109),Z6450,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3202,Z7364,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3527,(R Z7632 u64 64),(R u1 Z103 1)⟩,⟨Z1122,Z4595,Z1122,Z1122⟩,⟨Z1723,Z5606,Z1723,Z1723⟩,⟨(R u113 Z2555 113),(R (R (R Z6652 u44 44) u64 64) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3735,(R (R (R Z7753 u44 44) u64 64) u108 108),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u56 Z1216 56),(R (R Z4799 u8 8) u72 72),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u45 Z1880 45),Z6066,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u56 (R u39 Z2790 39) 56),Z6852,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R Z563 u79 79),(R (R Z4000 u8 8) u72 72),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1394,(R (R Z4897 u8 8) u72 72),Z1394,Z1394⟩,⟨(R u109 Z2121 109),(R (R Z6266 u44 44) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3020 u60 60),(R Z7187 u64 64),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z930 u84 84),Z4170,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1503 29),Z5147,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2335 45),Z6486,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3260,Z7495,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3326,Z7534,(R u65 Z19 65)⟩,⟨Z988,Z4316,Z988,Z988⟩,⟨(R u29 Z1554 29),(R Z5343 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2469,Z6546,Z2469,Z2469⟩⟩,⟨⟨Z165,Z3578,(R (R Z7670 u44 44) u108 108),Z165⟩,⟨Z1148,Z4706,Z1148,Z1148⟩,⟨Z1765,Z5752,Z1765,Z1765⟩,⟨(R u113 Z2612 113),Z6753,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z476,Z3826,(R (R Z7798 u44 44) u108 108),Z476⟩,⟨Z1321,(R (R Z4825 u8 8) u72 72),Z1321,Z1321⟩,⟨Z1957,Z6124,Z1957,Z1957⟩,⟨(R u56 Z2853 56),Z6987,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4029 u8 8) u72 72),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1421,Z4956,Z1421,Z1421⟩,⟨(R Z2188 u108 108),Z6382,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3085 124),(R (R Z7276 u44 44) u108 108),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3378,(R (R Z7571 u44 44) u108 108),(R u1 Z36 1)⟩,⟨Z1005,Z4386,Z1005,Z1005⟩,⟨(R Z1604 u79 79),(R Z5388 u84 84),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2509 113),Z6586,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3632,Z7706,(R u65 Z233 65)⟩,⟨Z1175,(R (R Z4746 u8 8) u72 72),Z1175,Z1175⟩,⟨Z1821,Z5986,Z1821,Z1821⟩,⟨(R u113 Z2713 113),Z6802,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z501,Z3877,(R (R (R Z7829 u44 44) u64 64) u108 108),Z501⟩,⟨Z1348,(R (R Z4847 u8 8) u72 72),Z1348,Z1348⟩,⟨(R u39 Z1984 39),Z6155,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2939 113),Z7089,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u16 (R u15 Z778 15) 16),Z4070,(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨(R u124 Z1455 124),Z5006,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R Z2239 u108 108),(R (R Z6424 u44 44) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7338,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3473,(R Z7604 u64 64),(R u65 Z69 65)⟩,⟨Z1091,Z4520,Z1091,Z1091⟩,⟨(R Z1657 u80 80),Z5521,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2526 49),Z6622,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z293,Z3682,Z7735,Z293⟩,⟨Z1198,(R (R (R Z4784 u8 8) u72 72) u84 84),Z1198,Z1198⟩,⟨Z1857,(R Z6028 u64 64),Z1857,Z1857⟩,⟨Z2770,(R Z6828 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z3978 u8 8) u72 72),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1370,(R (R Z4870 u8 8) u72 72),Z1370,Z1370⟩,⟨(R u56 Z2047 56),Z6210,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z2986 124),(R (R Z7152 u44 44) u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4128 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1491 93),Z5089,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2322 109),Z6458,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3208,(R (R Z7377 u44 44) u108 108),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3533,(R (R Z7636 u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z1128,Z4615,Z1128,Z1128⟩,⟨Z1734,Z5623,Z1734,Z1734⟩,⟨Z2574,Z6660,Z2574,Z2574⟩⟩,⟨⟨(R u1 Z421 1),Z3741,(R (R Z7769 u44 44) u108 108),(R u1 Z421 1)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z4803 u8 8) u72 72),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u109 Z1917 109),(R (R Z6076 u44 44) u108 108),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 (R u39 Z2797 39) 56),(R (R Z6863 u44 44) u108 108),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z567,(R (R Z4006 u8 8) u72 72),Z567,Z567⟩,⟨Z1402,Z4907,Z1402,Z1402⟩,⟨Z2144,Z6278,Z2144,Z2144⟩,⟨(R u124 Z3029 124),Z7212,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z934,Z4187,Z934,Z934⟩,⟨(R u29 Z1507 29),(R Z5313 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2339 45),Z6500,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3293,Z7502,Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3335,(R (R Z7548 u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z993,Z4327,Z993,Z993⟩,⟨(R u29 Z1564 29),(R Z5352 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6554,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z182,Z3586,(R Z7677 u64 64),Z182⟩,⟨Z1155,Z4732,Z1155,Z1155⟩,⟨Z1789,Z5879,Z1789,Z1789⟩,⟨(R u113 Z2616 113),(R Z6763 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z485,Z3847,Z7804,Z485⟩,⟨Z1328,(R (R Z4829 u8 8) u72 72),Z1328,Z1328⟩,⟨Z1964,Z6132,Z1964,Z1964⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z7015 u64 64),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4042 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1430,Z4972,Z1430,Z1430⟩,⟨(R (R Z2210 u44 44) u47 47),Z6392,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R u124 Z3093 124),(R Z7286 u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3427,(R Z7577 u64 64),(R u1 Z41 1)⟩,⟨Z1009,Z4414,Z1009,Z1009⟩,⟨(R Z1628 u64 64),Z5436,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2513 113),Z6594,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z256,Z3641,(R (R Z7713 u44 44) u108 108),Z256⟩,⟨Z1180,(R (R Z4753 u8 8) u72 72),Z1180,Z1180⟩,⟨Z1828,Z5994,Z1828,Z1828⟩,⟨Z2731,Z6808,Z2731,Z2731⟩⟩,⟨⟨Z506,Z3881,(R Z7836 u64 64),Z506⟩,⟨Z1352,(R (R Z4852 u8 8) u72 72),Z1352,Z1352⟩,⟨(R u39 Z1996 39),Z6172,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2953,Z7103,Z2953,Z2953⟩⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z4086,(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u29 Z1469 29),Z5016,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2299 45),Z6432,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7347,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3493,(R (R Z7616 u44 44) u108 108),(R u1 Z89 1)⟩,⟨Z1108,Z4534,Z1108,Z1108⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5541,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),(R (R Z6636 u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3708,(R (R Z7741 u44 44) u108 108),(R Z297 u72 72)⟩,⟨Z1202,(R (R (R Z4788 u8 8) u72 72) u84 84),Z1202,Z1202⟩,⟨(R Z1866 u108 108),Z6038,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2780,Z6833,Z2780,Z2780⟩⟩,⟨⟨Z542,(R (R (R Z3988 u8 8) u72 72) u84 84),Z542,Z542⟩,⟨Z1382,(R (R Z4883 u8 8) u72 72),Z1382,Z1382⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6238,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2991,(R (R (R Z7157 u44 44) u64 64) u108 108),Z2991,Z2991⟩⟩,⟨⟨Z894,Z4136,Z894,Z894⟩,⟨(R u93 Z1495 93),Z5117,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2326 109),(R (R Z6466 u44 44) u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7381 u44 44) u108 108),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3540,Z7641,(R u65 Z127 65)⟩,⟨Z1134,Z4651,Z1134,Z1134⟩,⟨Z1749,Z5654,Z1749,Z1749⟩,⟨(R u49 Z2578 49),Z6674,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3762,(R (R Z7776 u44 44) u108 108),(R u65 Z441 65)⟩,⟨(R u29 Z1255 29),(R (R Z4808 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1936,Z6086,Z1936,Z1936⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z6867 u44 44) u108 108),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4011 u8 8) u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1407,Z4919,Z1407,Z1407⟩,⟨(R Z2159 u44 44),Z6352,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z3033 124),Z7233,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z943,(R Z4260 u84 84),Z943,Z943⟩,⟨(R u93 Z1527 93),(R Z5318 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2359 109),Z6510,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3300,Z7508,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3351,Z7553,(R u65 Z27 65)⟩,⟨Z997,Z4350,Z997,Z997⟩,⟨(R u29 Z1568 29),(R Z5364 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2490 49),Z6570,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3595,Z7682,(R Z191 u84 84)⟩,⟨Z1165,(R (R Z4737 u8 8) u72 72),Z1165,Z1165⟩,⟨Z1811,Z5958,Z1811,Z1811⟩,⟨(R u56 Z2647 56),(R Z6778 u64 64),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z491,Z3857,(R (R Z7819 u44 44) u108 108),Z491⟩,⟨Z1335,(R (R Z4836 u8 8) u72 72),Z1335,Z1335⟩,⟨Z1969,Z6140,Z1969,Z1969⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R (R Z7021 u44 44) u64 64) u108 108),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z714,(R (R Z4046 u8 8) u72 72),Z714,Z714⟩,⟨Z1440,Z4980,Z1440,Z1440⟩,⟨Z2229,Z6404,Z2229,Z2229⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7320,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3456,(R (R Z7581 u44 44) u108 108),(R u1 Z45 1)⟩,⟨(R u29 Z1056 29),Z4462,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1643,Z5455,Z1643,Z1643⟩,⟨(R u113 Z2517 113),(R (R Z6602 u44 44) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z272,Z3651,Z7718,Z272⟩,⟨Z1184,(R (R Z4757 u8 8) u72 72),Z1184,Z1184⟩,⟨Z1837,(R (R Z6003 u44 44) u108 108),Z1837,Z1837⟩,⟨(R u56 Z2745 56),Z6813,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z510,Z3885,Z510,Z510⟩,⟨Z1356,(R (R Z4858 u8 8) u72 72),Z1356,Z1356⟩,⟨Z2030,Z6186,Z2030,Z2030⟩,⟨(R Z2972 u60 60),Z7114,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u16 Z793 16),Z4095,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5073 u84 84),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2314 109),Z6442,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3181 u64 64),Z7356,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3500,(R Z7622 u64 64),(R u1 Z99 1)⟩,⟨Z1117,Z4551,Z1117,Z1117⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5587,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2551 113),(R (R Z6644 u44 44) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z3719,(R (R Z7749 u44 44) u108 108),(R u39 (R u15 Z320 15) 39)⟩,⟨(R u56 Z1208 56),(R (R (R Z4793 u8 8) u72 72) u84 84),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R Z1870 u108 108),Z6054,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2784 u120 120),(R (R Z6841 u44 44) u108 108),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z3994 u8 8) u72 72),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1389,(R (R Z4889 u8 8) u72 72),Z1389,Z1389⟩,⟨(R u45 Z2084 45),Z6254,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3012,Z7177,Z3012,Z3012⟩⟩,⟨⟨Z907,Z4151,Z907,Z907⟩,⟨(R u93 Z1499 93),Z5141,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2331 45),Z6474,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3246,Z7490,Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z139,Z3564,(R Z7651 u64 64),Z139⟩,⟨Z1139,Z4671,Z1139,Z1139⟩,⟨Z1753,Z5715,Z1753,Z1753⟩,⟨(R u49 Z2588 49),Z6694,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z455,Z3771,(R (R Z7780 u44 44) u108 108),Z455⟩,⟨(R u93 Z1292 93),(R (R Z4814 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1945,Z6102,Z1945,Z1945⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6873 u64 64),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z593,(R (R Z4015 u8 8) u72 72),Z593,Z593⟩,⟨Z1411,(R Z4942 u84 84),Z1411,Z1411⟩,⟨Z2179,Z6360,Z2179,Z2179⟩,⟨Z3038,Z7244,Z3038,Z3038⟩⟩,⟨⟨Z962,(R Z4266 u84 84),Z962,Z962⟩,⟨(R u93 Z1531 93),(R Z5331 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2363 109),Z6520,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 Z3309 124),Z7516,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3320,Z7526,(R u1 Z9 1)⟩,⟨(R Z984 u84 84),(R Z4306 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u93 Z1536 93),(R Z5340 u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2420 109),Z6540,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R Z162 u8 8),Z3574,(R (R Z7667 u44 44) u108 108),(R Z162 u8 8)⟩,⟨Z1145,Z4691,Z1145,Z1145⟩,⟨Z1761,Z5736,Z1761,Z1761⟩,⟨(R u113 Z2603 113),Z6736,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z471,Z3797,(R Z7790 u64 64),Z471⟩,⟨Z1311,(R (R Z4820 u8 8) u72 72),Z1311,Z1311⟩,⟨Z1951,Z6118,Z1951,Z1951⟩,⟨(R u56 Z2847 56),(R (R Z6975 u44 44) u108 108),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4025 u8 8) u72 72),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1416,(R Z4951 u84 84),Z1416,Z1416⟩,⟨(R Z2185 u108 108),(R (R Z6376 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3080 124),(R (R Z7272 u44 44) u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3372,Z7567,(R u65 Z32 65)⟩,⟨Z1002,Z4370,Z1002,Z1002⟩,⟨(R u93 Z1590 93),(R Z5375 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2506 113),Z6580,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3617,(R (R Z7698 u44 44) u108 108),(R u65 Z221 65)⟩,⟨Z1172,(R (R Z4742 u8 8) u72 72),Z1172,Z1172⟩,⟨(R Z1817 u103 103),Z5980,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2681,(R (R Z6799 u44 44) u108 108),Z2681,Z2681⟩⟩,⟨⟨Z498,Z3874,(R (R Z7825 u44 44) u108 108),Z498⟩,⟨Z1344,(R (R Z4842 u8 8) u72 72),Z1344,Z1344⟩,⟨Z1975,Z6150,Z1975,Z1975⟩,⟨(R u113 Z2928 113),Z7082,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z722,(R Z4060 u84 84),Z722,Z722⟩,⟨(R u124 Z1449 124),Z5002,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R Z2236 u108 108),Z6416,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7331 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3465,(R (R Z7590 u44 44) u108 108),(R u65 Z66 65)⟩,⟨(R u93 Z1082 93),Z4510,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1654,Z5464,Z1654,Z1654⟩,⟨(R u49 Z2523 49),Z6614,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z290,Z3677,(R Z7726 u64 64),Z290⟩,⟨Z1195,(R (R Z4763 u8 8) u72 72),Z1195,Z1195⟩,⟨Z1851,Z6012,Z1851,Z1851⟩,⟨Z2754,(R (R Z6822 u44 44) u108 108),Z2754,Z2754⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z3975 u8 8) u72 72),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1362,(R (R Z4866 u8 8) u72 72),Z1362,Z1362⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6202,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u124 Z2983 124),Z7141,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4118,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1488 93),(R Z5078 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2319 109),Z6452,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3205,(R (R Z7370 u44 44) u108 108),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3528,Z7633,(R u1 Z104 1)⟩,⟨Z1124,Z4600,Z1124,Z1124⟩,⟨Z1725,Z5608,Z1725,Z1725⟩,⟨(R u113 Z2556 113),Z6654,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3737,Z7754,(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u56 Z1219 56),(R (R Z4800 u8 8) u72 72),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6068,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u56 Z2792 56),(R (R Z6856 u44 44) u108 108),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z4001 u8 8) u72 72),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1395,(R (R Z4903 u8 8) u72 72),Z1395,Z1395⟩,⟨(R u109 Z2122 109),(R (R Z6268 u44 44) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3023 u60 60),Z7203,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z931 u84 84),Z4172,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1504 29),Z5148,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2336 45),(R Z6490 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3261,Z7496,Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3327,(R (R Z7539 u44 44) u108 108),(R u65 Z20 65)⟩,⟨Z990,Z4318,Z990,Z990⟩,⟨(R u29 Z1555 29),(R Z5345 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2475,Z6548,Z2475,Z2475⟩⟩,⟨⟨(R Z166 u8 8),Z3581,(R (R Z7671 u44 44) u108 108),(R Z166 u8 8)⟩,⟨Z1151,Z4707,Z1151,Z1151⟩,⟨(R u39 Z1770 39),Z5800,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2613 113),(R (R Z6757 u44 44) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z478,Z3827,(R (R Z7799 u44 44) u108 108),Z478⟩,⟨Z1322,(R (R Z4826 u8 8) u72 72),Z1322,Z1322⟩,⟨Z1961,Z6126,Z1961,Z1961⟩,⟨(R u56 Z2856 56),(R (R Z6994 u44 44) u108 108),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4030 u8 8) u72 72),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1424,Z4960,Z1424,Z1424⟩,⟨Z2189,Z6384,Z2189,Z2189⟩,⟨(R u124 Z3087 124),(R (R (R Z7277 u44 44) u64 64) u108 108),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3401,Z7572,(R u1 Z37 1)⟩,⟨Z1006,Z4388,Z1006,Z1006⟩,⟨Z1606,Z5430,Z1606,Z1606⟩,⟨(R u113 Z2510 113),Z6588,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z244,Z3633,Z7707,Z244⟩,⟨Z1177,(R (R Z4749 u8 8) u72 72),Z1177,Z1177⟩,⟨Z1822,Z5988,Z1822,Z1822⟩,⟨(R u113 Z2714 113),(R Z6805 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z502,Z3878,(R (R Z7830 u44 44) u108 108),Z502⟩,⟨Z1349,(R (R Z4848 u8 8) u72 72),Z1349,Z1349⟩,⟨(R u39 Z1987 39),Z6156,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2942,Z7091,Z2942,Z2942⟩⟩,⟨⟨(R u16 (R u15 Z780 15) 16),Z4074,(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u124 Z1458 124),Z5007,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R Z2240 u108 108),Z6426,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7341,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3488,Z7606,(R u65 Z70 65)⟩,⟨Z1095,Z4527,Z1095,Z1095⟩,⟨(R Z1658 u80 80),Z5526,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2528 49),(R (R Z6630 u44 44) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3684,Z7737,(R Z294 u72 72)⟩,⟨Z1199,(R (R (R Z4785 u8 8) u72 72) u84 84),Z1199,Z1199⟩,⟨Z1860,Z6030,Z1860,Z1860⟩,⟨Z2777,Z6829,Z2777,Z2777⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z3979 u8 8) u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1374,(R (R Z4871 u8 8) u72 72),Z1374,Z1374⟩,⟨Z2067,Z6218,Z2067,Z2067⟩,⟨(R u124 Z2987 124),(R (R Z7153 u44 44) u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4130,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1492 93),Z5091,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2323 109),Z6460,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3209,(R (R Z7378 u44 44) u108 108),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3536,Z7637,(R u65 Z118 65)⟩,⟨Z1131,Z4616,Z1131,Z1131⟩,⟨Z1735,Z5624,Z1735,Z1735⟩,⟨Z2575,Z6662,Z2575,Z2575⟩⟩,⟨⟨(R Z429 u13 13),Z3756,Z7770,(R Z429 u13 13)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R Z4804 u8 8) u72 72),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨(R Z1920 u103 103),Z6078,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u39 Z2807 39),(R (R Z6864 u44 44) u108 108),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4007 u8 8) u72 72),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1403,Z4911,Z1403,Z1403⟩,⟨Z2156,Z6280,Z2156,Z2156⟩,⟨(R u124 Z3030 124),(R (R Z7220 u44 44) u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z936,(R Z4254 u84 84),Z936,Z936⟩,⟨(R u29 Z1508 29),(R Z5314 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2356 109),Z6502,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3294,(R (R Z7505 u44 44) u108 108),Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3337,(R (R Z7550 u44 44) u108 108),(R u65 Z24 65)⟩,⟨Z994,Z4328,Z994,Z994⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z5353 u84 84),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R Z2485 u80 80),Z6556,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3589,Z7678,(R (R Z188 u72 72) u84 84)⟩,⟨Z1158,(R (R Z4733 u8 8) u72 72),Z1158,Z1158⟩,⟨Z1799,Z5899,Z1799,Z1799⟩,⟨(R u113 Z2617 113),Z6768,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z486,Z3848,Z7808,Z486⟩,⟨Z1329,(R (R Z4831 u8 8) u72 72),Z1329,Z1329⟩,⟨Z1966,Z6134,Z1966,Z1966⟩,⟨(R u56 Z2863 56),(R (R Z7016 u44 44) u108 108),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z671,(R (R Z4043 u8 8) u72 72),Z671,Z671⟩,⟨(R Z1437 u60 60),Z4973,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R (R Z2211 u44 44) u47 47),(R Z6398 u64 64),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R u124 Z3096 124),Z7308,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3451,Z7578,(R u1 Z42 1)⟩,⟨Z1042,Z4418,Z1042,Z1042⟩,⟨Z1637,Z5441,Z1637,Z1637⟩,⟨(R u113 Z2514 113),Z6596,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z267,Z3642,(R (R Z7714 u44 44) u108 108),Z267⟩,⟨Z1181,(R (R Z4754 u8 8) u72 72),Z1181,Z1181⟩,⟨Z1830,Z5996,Z1830,Z1830⟩,⟨Z2734,Z6810,Z2734,Z2734⟩⟩,⟨⟨Z507,Z3882,(R Z7839 u64 64),Z507⟩,⟨Z1353,(R (R Z4853 u8 8) u72 72),Z1353,Z1353⟩,⟨(R (R u39 Z1998 39) u47 47),Z6178,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨Z2965,Z7107,Z2965,Z2965⟩⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z4087,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u29 Z1470 29),Z5019,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2306 45),Z6434,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3158,Z7348,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3495,(R (R (R Z7617 u44 44) u64 64) u108 108),(R u1 Z90 1)⟩,⟨Z1111,Z4535,Z1111,Z1111⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5576,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),(R (R Z6638 u44 44) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z298,Z3710,Z7743,Z298⟩,⟨Z1203,(R (R (R Z4789 u8 8) u72 72) u84 84),Z1203,Z1203⟩,⟨Z1867,Z6046,Z1867,Z1867⟩,⟨(R Z2781 u120 120),Z6834,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z546,(R (R Z3990 u8 8) u72 72),Z546,Z546⟩,⟨Z1383,(R (R Z4884 u8 8) u72 72),Z1383,Z1383⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6242,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2997,Z7163,Z2997,Z2997⟩⟩,⟨⟨Z897,Z4138,Z897,Z897⟩,⟨(R u93 Z1496 93),Z5127,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2328 109),(R (R Z6468 u44 44) u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R (R Z7382 u44 44) u64 64) u108 108),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3542,(R Z7642 u64 64),(R u65 Z128 65)⟩,⟨Z1135,Z4652,Z1135,Z1135⟩,⟨Z1750,Z5656,Z1750,Z1750⟩,⟨(R u49 Z2579 49),Z6676,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3763,(R (R Z7777 u44 44) u108 108),(R u65 Z446 65)⟩,⟨(R u93 Z1281 93),(R (R Z4811 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1937,Z6090,Z1937,Z1937⟩,⟨(R Z2835 u120 120),(R (R (R Z6868 u44 44) u64 64) u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4012 u8 8) u72 72),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1408,(R Z4939 u84 84),Z1408,Z1408⟩,⟨Z2170,Z6354,Z2170,Z2170⟩,⟨(R u124 Z3034 124),Z7234,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z957,(R Z4262 u84 84),Z957,Z957⟩,⟨(R u93 Z1528 93),(R Z5325 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2360 109),Z6512,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 Z3302 124),Z7509,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3352,(R Z7556 u64 64),(R u65 Z28 65)⟩,⟨Z998,Z4352,Z998,Z998⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z5368 u84 84),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2492 49),Z6572,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3596,(R Z7684 u64 64),(R (R Z192 u72 72) u84 84)⟩,⟨Z1167,(R (R Z4738 u8 8) u72 72),Z1167,Z1167⟩,⟨(R Z1812 u103 103),Z5966,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2652 u60 60),Z6793,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z492,Z3861,(R (R Z7821 u44 44) u108 108),Z492⟩,⟨Z1336,(R (R Z4837 u8 8) u72 72),Z1336,Z1336⟩,⟨Z1971,(R (R Z6142 u44 44) u108 108),Z1971,Z1971⟩,⟨(R u49 Z2895 49),Z7027,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4047 u8 8) u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1442,Z4985,Z1442,Z1442⟩,⟨Z2230,Z6406,Z2230,Z2230⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7321,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3458,Z7582,(R u65 Z62 65)⟩,⟨(R u29 Z1057 29),Z4466,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1645,Z5457,Z1645,Z1645⟩,⟨(R u113 Z2518 113),(R (R Z6604 u44 44) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3671,Z7719,(R Z273 u8 8)⟩,⟨Z1187,(R (R Z4758 u8 8) u72 72),Z1187,Z1187⟩,⟨Z1845,(R (R Z6004 u44 44) u108 108),Z1845,Z1845⟩,⟨(R u56 Z2747 56),(R Z6817 u64 64),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z511,Z3886,Z511,Z511⟩,⟨Z1357,(R (R Z4859 u8 8) u72 72),Z1357,Z1357⟩,⟨(R u39 Z2031 39),Z6190,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u124 Z2973 124),(R Z7117 u64 64),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u16 Z796 16),Z4099,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1484 93),(R Z5074 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2315 109),Z6444,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3182 u64 64),Z7357,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3503,Z7624,(R u1 Z100 1)⟩,⟨Z1118,Z4553,Z1118,Z1118⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5597,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2552 113),(R (R Z6646 u44 44) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3721,(R (R Z7750 u44 44) u108 108),(R (R Z347 u72 72) u79 79)⟩,⟨(R u56 Z1210 56),(R (R (R Z4794 u8 8) u72 72) u84 84),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1871,Z6056,Z1871,Z1871⟩,⟨Z2785,Z6843,Z2785,Z2785⟩⟩,⟨⟨(R Z560 u79 79),(R (R Z3996 u8 8) u72 72),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1390,(R (R Z4892 u8 8) u72 72),Z1390,Z1390⟩,⟨(R u109 Z2110 109),Z6258,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3016,(R (R Z7181 u44 44) u108 108),Z3016,Z3016⟩⟩,⟨⟨Z908,Z4155,Z908,Z908⟩,⟨Z1500,Z5142,Z1500,Z1500⟩,⟨(R u45 Z2332 45),Z6476,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3255,Z7491,Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z141,Z3566,(R (R Z7653 u44 44) u108 108),Z141⟩,⟨Z1140,Z4675,Z1140,Z1140⟩,⟨Z1755,Z5718,Z1755,Z1755⟩,⟨(R u49 Z2589 49),Z6696,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z459,Z3773,(R (R (R Z7781 u44 44) u64 64) u108 108),Z459⟩,⟨(R u93 Z1293 93),(R (R Z4815 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1946,Z6104,Z1946,Z1946⟩,⟨(R u56 Z2841 56),Z6875,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z594,(R (R Z4016 u8 8) u72 72),Z594,Z594⟩,⟨Z1412,(R Z4943 u84 84),Z1412,Z1412⟩,⟨Z2180,Z6362,Z2180,Z2180⟩,⟨Z3042,(R Z7247 u64 64),Z3042,Z3042⟩⟩,⟨⟨Z979,(R Z4272 u84 84),Z979,Z979⟩,⟨(R u93 Z1532 93),(R Z5333 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2364 109),Z6524,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3314 u120 120),Z7517,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38069 ok38069)
