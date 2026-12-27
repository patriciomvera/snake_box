import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s37255 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 972878684111962126) (lf 57349)) (node (lf 3154468903) (lf 14362001475) (lf 3154468903) (lf 3154468903)) (node (lf 8707854107422429315212) (lf 963865983540903982) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15772246187) (lf 9371954913417183887446) (lf 15772246187) (lf 15772246187))) (node (node (lf 80396297311661228071944203) (lf 3506553) (lf 127553416003606) (lf 80396297311661228071944203)) (node (lf 101717107957927) (lf 9371729701549977747484) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441649815) (lf 1144013269854961716) (lf 119311441649815) (lf 119311441649815)) (node (lf 7584211049) (lf 936857579513495579) (lf 7584211049) (lf 7584211049))) (node (node (lf 810733704834072708) (lf 1116987273641295907) (lf 15973417070) (lf 810733704834072708)) (node (lf 12819292335) (lf 7084333445201925619756) (lf 12819292335) (lf 12819292335)) (node (lf 15101304989) (lf 9372080996614564446262) (lf 15101304989) (lf 15101304989)) (node (lf 136905775440055) (lf 6125057697579801018376) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 15369347237) (lf 918839888039215168) (lf 130857722298476) (lf 15369347237)) (node (lf 57729796874249) (lf 131952938975276) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443580645) (lf 13690847308) (lf 16443580645) (lf 16443580645)) (node (lf 9408965512754617893054) (lf 7231790286609372577804) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 7158066364012550996100) (lf 3162451) (lf 9002686729286012026900) (lf 7158066364012550996100)) (node (lf 1071961176664227982) (lf 1080981565829988419) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750412361) (lf 9371909855430677545006) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127639725) (lf 9372081032898448162936) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 42334217805837) (lf 3506559) (lf 127554355527716) (lf 42334217805837)) (node (lf 12416639157) (lf 8264961085922410414108) (lf 12416639157) (lf 12416639157)) (node (lf 6510288983) (lf 9150666023434607001652) (lf 6510288983) (lf 6510288983)) (node (lf 16443662547) (lf 1130537661385048152) (lf 16443662547) (lf 16443662547))) (node (node (lf 118209782145159) (lf 13087653934) (lf 118760409858116) (lf 118209782145159)) (node (lf 1663171) (lf 8264952087519248678956) (lf 1663171) (lf 1663171)) (node (lf 1827031) (lf 1135012667535769664) (lf 1827031) (lf 1827031)) (node (lf 66528440393833) (lf 936849886690279432) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 15503646887) (lf 1116999922857476160) (lf 15503646887) (lf 15503646887)) (node (lf 128107668906181) (lf 9298276000423524368428) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927751) (lf 9298122895628379537484) (lf 7449927751) (lf 7449927751)) (node (lf 3408153) (lf 82472767504396) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221601413) (lf 3473761) (lf 7969930269934786052116) (lf 13221601413)) (node (lf 12282388627) (lf 1135039058432458864) (lf 12282388627) (lf 12282388627)) (node (lf 132506252353737) (lf 8855256909476329340980) (lf 132506252353737) (lf 132506252353737)) (node (lf 9298240007367613317292) (lf 9396248588) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5301723147) (lf 13087506460) (lf 9076770953051996094502) (lf 5301723147)) (node (lf 516123) (lf 8855355975473992138780) (lf 516123) (lf 516123)) (node (lf 1117015867454570696) (lf 7896107283534492270646) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 139104933028083) (lf 5460866824533992112136) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10478164998020038606860) (lf 900818886352863267) (lf 9076843028238220197958) (lf 10478164998020038606860)) (node (lf 47834057990151) (lf 7527136367765052981292) (lf 47834057990151) (lf 47834057990151)) (node (lf 1013431976714764496) (lf 9371954901322555981888) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 136904835801273) (lf 9002902895471056437256) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15637880969) (lf 1117002669690388552) (lf 15637880969) (lf 15637880969)) (node (lf 5302214667) (lf 7527091332868290822190) (lf 5302214667) (lf 5302214667)) (node (lf 1908841) (lf 16912449614) (lf 1908841) (lf 1908841)) (node (lf 3211559) (lf 7674737324360576057356) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355786375) (lf 3244397) (lf 936849887629803542) (lf 13355786375)) (node (lf 101716973625493) (lf 94568469331996) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426915254343) (lf 9150485879449511854132) (lf 65426915254343) (lf 65426915254343)) (node (lf 140203907735783) (lf 1130533259848810532) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10134659219) (lf 878307491996762156) (lf 1062958376059502662) (lf 10134659219)) (node (lf 4094074909) (lf 8265105201110486532124) (lf 4094074909) (lf 4094074909)) (node (lf 1827027) (lf 1144014369366589494) (lf 1827027) (lf 1827027)) (node (lf 69827109511255) (lf 7674512142180183867400) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 303139) (lf 107214598160438) (lf 130855843250256) (lf 303139)) (node (lf 57729259987013) (lf 112161729380396) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990851) (lf 131954818023496) (lf 1990851) (lf 1990851)) (node (lf 14020088513050675216444) (lf 9076842994153359736840) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 3020251173) (lf 1144026468625399884) (lf 3020251173) (lf 3020251173)) (node (lf 130305886871749) (lf 9298023799943902789678) (lf 130305886871749) (lf 130305886871749)) (node (lf 132506789388489) (lf 131955757547606) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359035) (lf 9076842996352382992396) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3375433) (lf 7969885230639977381902) (lf 1204357)) (node (lf 61026049810471) (lf 16107044931) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028331806735) (lf 1135002771931119662) (lf 61028331806735) (lf 61028331806735)) (node (lf 68726792478797) (lf 9298276023513268551766) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11476787339) (lf 3375485) (lf 972878685588357156) (lf 11476787339)) (node (lf 135802102669479) (lf 810733700068573212) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164759) (lf 136351522422836) (lf 135804116164759) (lf 135804116164759)) (node (lf 132507192107241) (lf 1130534361642156102) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 98966516703364) (lf 1135014320024813612) (lf 7969885260326791331908) (lf 98966516703364)) (node (lf 17114325167) (lf 7895990184446622285868) (lf 17114325167) (lf 17114325167)) (node (lf 1135030266232406172) (lf 112163071557696) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 135805995245751) (lf 8781388844198808289288) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 99517413499013) (lf 107215269249088) (lf 99517413499013) (lf 99517413499013)) (node (lf 119310502125765) (lf 8265105209906579554348) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676933) (lf 1117004865827618892) (lf 15906676933) (lf 15906676933)) (node (lf 3293443) (lf 8559955859918876213260) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409392645) (lf 3539287) (lf 882806691967041556) (lf 1409392645)) (node (lf 532527) (lf 1135024764781297750) (lf 532527) (lf 532527)) (node (lf 7583965263) (lf 9371954891426951331886) (lf 7583965263) (lf 7583965263)) (node (lf 132507057823917) (lf 16845438984) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 95118293049477) (lf 783715955829489692) (lf 891813892429758502) (lf 95118293049477)) (node (lf 16711622839) (lf 105563585773596) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769417) (lf 9372062981116543303732) (lf 66526963769417) (lf 66526963769417)) (node (lf 16309182643) (lf 1130533264412213352) (lf 16309182643) (lf 16309182643))) (node (node (lf 5972877321) (lf 1008913530592428078) (lf 130855037943876) (lf 5972877321)) (node (lf 11953940559313576148996) (lf 9371756731943835041836) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 12986944728738600517712) (lf 131954281152576) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1693419988264583256) (lf 12349145096) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 127005338427527) (lf 1135014321366990912) (lf 127005338427527) (lf 127005338427527)) (node (lf 119311039013001) (lf 7084360467899201519662) (lf 119311039013001) (lf 119311039013001)) (node (lf 6912794663) (lf 9298167931624653324364) (lf 6912794663) (lf 6912794663)) (node (lf 3391773) (lf 90169349013516) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7231862348606289805445) (lf 3162467) (lf 9002983966861419020308) (lf 7231862348606289805445)) (node (lf 1482805) (lf 1135043458626453624) (lf 1482805) (lf 1482805)) (node (lf 131956429430984) (lf 864790089736650804) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129856700463) (lf 1130517865209397262) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 95667109314694) (lf 1080949679992627228) (lf 130853024677926) (lf 95667109314694)) (node (lf 1564851) (lf 10469621788) (lf 1564851) (lf 1564851)) (node (lf 761931) (lf 918834384776822838) (lf 761931) (lf 761931)) (node (lf 139104933028021) (lf 8707493781512778776584) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 120956816359564) (lf 12080021539) (lf 134153707094086) (lf 120956816359564)) (node (lf 98531217821735768159698950) (lf 8265006130714777223212) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892581) (lf 9298276011418640646208) (lf 1892581) (lf 1892581)) (node (lf 9187586568371679461560) (lf 8560226073697495678984) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1044936279761125512) (lf 1144024267454660680) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15772246155) (lf 8264961095818015064110) (lf 15772246155) (lf 15772246155)) (node (lf 13282196226605860044900) (lf 1135024762163740750) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359023) (lf 108861046964236) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208417415) (lf 3285391) (lf 7674728322658879438870) (lf 11208417415)) (node (lf 828761849185206420) (lf 9150359765465805717532) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 47834326425623) (lf 7896125296833490157620) (lf 47834326425623) (lf 47834326425623)) (node (lf 140203773452463) (lf 134152767569947) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161207443) (lf 918841537910636588) (lf 1044949475108126800) (lf 14161207443)) (node (lf 8389107741) (lf 9371909845535072895004) (lf 8389107741) (lf 8389107741)) (node (lf 2056403) (lf 138550679928886) (lf 2056403) (lf 2056403)) (node (lf 69826975260727) (lf 8781316786604770230280) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1351843) (lf 963877534855512118) (lf 9076843038133824847960) (lf 1351843)) (node (lf 44535120453641) (lf 9150503889449974857772) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876069) (lf 8265105225299742343240) (lf 1876069) (lf 1876069)) (node (lf 139105000063196) (lf 9003083039456151584776) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 7315234829) (lf 117653516173347) (lf 7315234829) (lf 7315234829)) (node (lf 114912724033677) (lf 8265042160611307880494) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638241481) (lf 136354475212896) (lf 15638241481) (lf 15638241481)) (node (lf 3350935) (lf 135249326424076) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3457357) (lf 114358739402766) (lf 1204359)) (node (lf 131403384971407) (lf 16644595832) (lf 131403384971407) (lf 131403384971407)) (node (lf 100949364581849158054887438) (lf 131953073193006) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 62129722466349) (lf 9298240000213807661152) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1155085) (lf 3473789) (lf 8707755005684329529380) (lf 1155085)) (node (lf 135801968320663) (lf 8855247889082935050268) (lf 135801968320663) (lf 135801968320663)) (node (lf 8191327264458147414166) (lf 8855401024664405458996) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1085498367919587536) (lf 16845946950) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3691175943) (lf 810743593928343587) (lf 7969930296323065118788) (lf 3691175943)) (node (lf 12953575609) (lf 9297942734051098345516) (lf 12953575609) (lf 12953575609)) (node (lf 8523620447) (lf 9150503900445091135552) (lf 8523620447) (lf 8523620447)) (node (lf 135805189939383) (lf 7674593206973476683784) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 56628540203047) (lf 13087801408) (lf 56628540203047) (lf 56628540203047)) (node (lf 128107132035271) (lf 9371909854331165917228) (lf 128107132035271) (lf 128107132035271)) (node (lf 15369543845) (lf 123158993305676) (lf 15369543845) (lf 15369543845)) (node (lf 3449251) (lf 6051207673089068548108) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 1098979474081218580) (lf 4630683653)) (node (lf 925741) (lf 1080987068958376032) (lf 925741) (lf 925741)) (node (lf 7583965261) (lf 9298276001523035996206) (lf 7583965261) (lf 7583965261)) (node (lf 139104127590573) (lf 1130511268005314572) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 774704907278172292) (lf 878301993364799516) (lf 7969876236634862157862) (lf 774704907278172292)) (node (lf 16711688377) (lf 9371810766343270563868) (lf 16711688377) (lf 16711688377)) (node (lf 12691900407449987498056) (lf 105565330604086) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 66528306159669) (lf 16846258284) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 153937533648904) (lf 1080971124630487086) (lf 8707800060372300988486) (lf 153937533648904)) (node (lf 1026932878649893058) (lf 819749695416352812) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1585320401457315920) (lf 8265105220901695832128) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 136905775554777) (lf 8560172030501967134728) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 11208532105) (lf 918844280247222339) (lf 11208532105) (lf 11208532105)) (node (lf 7969930299079227113608) (lf 98967723868206) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257831) (lf 9372026965513663807564) (lf 15638257831) (lf 15638257831)) (node (lf 3522845) (lf 936849886958714892) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617368583) (lf 3309923) (lf 9076843000750429503508) (lf 2617368583)) (node (lf 11363716799950764785684) (lf 1144052852273938499) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 5839151123) (lf 8855301945472603127860) (lf 5839151123) (lf 5839151123)) (node (lf 69826438291535) (lf 16845488142) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5435940873) (lf 1134996726765027356) (lf 972885284000301124) (lf 5435940873)) (node (lf 2056371) (lf 1116978477548552220) (lf 2056371) (lf 2056371)) (node (lf 778267) (lf 8855355989767643299894) (lf 778267) (lf 778267)) (node (lf 9298276040563618513076) (lf 7674485120582419595272) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1564815) (lf 963869287243235380) (lf 9002983999846767853648) (lf 1564815)) (node (lf 1035945575462789314) (lf 9371810775139363586092) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1876131) (lf 112163608428616) (lf 1876131) (lf 1876131)) (node (lf 1040507) (lf 9076734907762302648328) (lf 1040507) (lf 1040507))) (node (node (lf 3154485291) (lf 13690830883) (lf 3154485291) (lf 3154485291)) (node (lf 44535388872717) (lf 9371765740242601426990) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282196226605860028488) (lf 1135030259721961550) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3391797) (lf 8781587004781436207116) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1122313) (lf 3228021) (lf 108861718052886) (lf 1122313)) (node (lf 1098979476296204436) (lf 7527055294175667142684) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 103366625961301253300994070) (lf 9298077846437966217268) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1144046262788374702) (lf 1130522266879852612) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1946329107) (lf 13087637548) (lf 13960151120) (lf 1946329107)) (node (lf 8523358271) (lf 9371954881531346681884) (lf 8523358271) (lf 8523358271)) (node (lf 6510321741) (lf 9371909859828724056118) (lf 6510321741) (lf 6510321741)) (node (lf 113038991888536552793096246) (lf 828744803935240200) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1351717) (lf 1080971125167358006) (lf 130856380121176) (lf 1351717)) (node (lf 48933703852101) (lf 963864884029276204) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047258149) (lf 9298167929425630068808) (lf 7047258149) (lf 7047258149)) (node (lf 14093884496544902529086) (lf 135249057988616) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 130303739125901) (lf 123158389325902) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306960629957) (lf 9371846805035894243374) (lf 130306960629957) (lf 130306960629957)) (node (lf 16712016073) (lf 138554572243056) (lf 16712016073) (lf 16712016073)) (node (lf 3506497) (lf 7305586271203111387150) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335435) (lf 3408207) (lf 129751902421006) (lf 1335435)) (node (lf 855780147877691534) (lf 17046683683) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1712209) (lf 8265105211006091182126) (lf 1712209) (lf 1712209)) (node (lf 139104396091627) (lf 9372081019704308629600) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1946263557) (lf 3383707) (lf 8707836070477622345764) (lf 1946263557)) (node (lf 9076626847213796245654) (lf 7084369465202851627036) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 8855446060660679245876) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 132507124957392) (lf 1130538760359821392) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 118209782145171) (lf 900815593925050414) (lf 114362363281476) (lf 118209782145171)) (node (lf 614467) (lf 7527082324569524437036) (lf 614467) (lf 614467)) (node (lf 15101321431) (lf 963875879145553984) (lf 15101321431) (lf 15101321431)) (node (lf 9150697582724241866934) (lf 9076545756577952743432) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12282355879) (lf 1008911876090257472) (lf 12282355879) (lf 12282355879)) (node (lf 128106595147913) (lf 9371954890327439704108) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986815079) (lf 139651667968076) (lf 7986815079) (lf 7986815079)) (node (lf 3358987) (lf 7674521151578461880332) (lf 3358987) (lf 3358987)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 9076680871163843870740) (lf 11074084997)) (node (lf 3691421747) (lf 1135030259721961539) (lf 3691421747) (lf 3691421747)) (node (lf 101553901350691461298487368) (lf 819754093462863924) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 9298240007368016167084) (lf 1130533258238197772) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7527046286980775231620) (lf 918841536836894748) (lf 7969930279830390702118) (lf 7527046286980775231620)) (node (lf 499739) (lf 918820091125661724) (lf 499739) (lf 499739)) (node (lf 136904298930377) (lf 9150449851752004452406) (lf 136904298930377) (lf 136904298930377)) (node (lf 66528306044981) (lf 1130538762775740532) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1286173) (lf 1144009973803499566) (lf 8560262136579375169606) (lf 1286173)) (node (lf 1026932878448541828) (lf 8855256905078282829868) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15101321425) (lf 9371909865326282195008) (lf 15101321425) (lf 15101321425)) (node (lf 136905775325369) (lf 7674737322161552801800) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 15637733513) (lf 13422362691) (lf 15637733513) (lf 15637733513)) (node (lf 8560262142083443753096) (lf 9150395804158429397038) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577781959) (lf 14362001486) (lf 16577781959) (lf 16577781959)) (node (lf 3260709) (lf 7969876222341210996748) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4765048839) (lf 3228009) (lf 90170020102166) (lf 4765048839)) (node (lf 134702591025331) (lf 7084324429206577840156) (lf 134702591025331) (lf 134702591025331)) (node (lf 16309182611) (lf 7527172400960118521908) (lf 16309182611) (lf 16309182611)) (node (lf 110621361578709332567834670) (lf 1130522263792844822) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 663565) (lf 810742501865848876) (lf 13154844740) (lf 663565)) (node (lf 4362575917) (lf 131951865233436) (lf 4362575917) (lf 4362575917)) (node (lf 1827037) (lf 12214452278) (lf 1827037) (lf 1827037)) (node (lf 1135043461982748852) (lf 6051198663690790535176) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1843357) (lf 1144013272338382900) (lf 9076843033735778336848) (lf 1843357)) (node (lf 1035945575395639430) (lf 8855337969871575646252) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892515) (lf 1080973869248528456) (lf 1892515) (lf 1892515)) (node (lf 2056435) (lf 9002983960264349253640) (lf 2056435) (lf 2056435))) (node (node (lf 11745452171) (lf 1080976068271767619) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947084) (lf 7896071250339426730030) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835915977) (lf 1135043453861691470) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408183) (lf 8707836057283482812428) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13490004103) (lf 3342711) (lf 9076770944255903072278) (lf 13490004103)) (node (lf 11437512784544503578662) (lf 8264925057125391384604) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135804250415315) (lf 1008905279020580916) (lf 135804250415315) (lf 135804250415315)) (node (lf 62129856946281) (lf 1130538759554515012) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3556941829) (lf 1008900880973979692) (lf 14497022040) (lf 3556941829)) (node (lf 12953575607) (lf 9298275991627431346204) (lf 12953575607) (lf 12953575607)) (node (lf 6241755165) (lf 9371954895824997842998) (lf 6241755165) (lf 6241755165)) (node (lf 140204444672231) (lf 8559964864919107715080) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 10773348927598900822020) (lf 1144014371850010678) (lf 129757942218856) (lf 10773348927598900822020)) (node (lf 48933166948361) (lf 1135001672419491884) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852564549) (lf 9372026963314640552008) (lf 7852564549) (lf 7852564549)) (node (lf 1148555360443678942) (lf 78074720927756) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 129753983303820) (lf 138546787237955) (lf 129753983303820) (lf 129753983303820)) (node (lf 8707854109071898132676) (lf 9150503890549486485550) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726091) (lf 139654889193596) (lf 15906726091) (lf 15906726091)) (node (lf 3195205) (lf 90169483231246) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 12349194254) (lf 77978150488493595035746308)) (node (lf 3154436111) (lf 14362894422) (lf 3154436111) (lf 3154436111)) (node (lf 8707854109071898083468) (lf 1008901980485697582) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9224444023324234301610) (lf 9150666042126304673878) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9597722763) (lf 3539321) (lf 130851950936086) (lf 9597722763)) (node (lf 135802102669491) (lf 6715425576528734748700) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804250415255) (lf 117659824472116) (lf 135804250415255) (lf 135804250415255)) (node (lf 62129722695761) (lf 1130517868967493702) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 85771907383428) (lf 1116987276527599660) (lf 16376070260) (lf 85771907383428)) (node (lf 1564855) (lf 7527055302971760164908) (lf 1564855) (lf 1564855)) (node (lf 16980353229) (lf 109964048269376) (lf 16980353229) (lf 16980353229)) (node (lf 136905775308983) (lf 7305649318299359805448) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12148056197) (lf 918841539252813888) (lf 135255768875116) (lf 12148056197)) (node (lf 57730333745161) (lf 136350985551916) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638241477) (lf 963882476215320652) (lf 15638241477) (lf 15638241477)) (node (lf 3187075) (lf 7305577262904345001996) (lf 3187075) (lf 3187075)))) (node (node (node (lf 872488965) (lf 3359063) (lf 82473304375316) (lf 872488965)) (node (lf 4362461229) (lf 1080981571400237142) (lf 4362461229) (lf 4362461229)) (node (lf 5436465225) (lf 8855446057362144362542) (lf 5436465225) (lf 5436465225)) (node (lf 130307900154029) (lf 1130493675550572552) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 95118293049483) (lf 3539327) (lf 130852890460196) (lf 95118293049483)) (node (lf 136901614297269) (lf 9150404801462079504412) (lf 136901614297269) (lf 136901614297269)) (node (lf 66526426882121) (lf 9298239976024551850036) (lf 66526426882121) (lf 66526426882121)) (node (lf 16443662515) (lf 1130538760896692312) (lf 16443662515) (lf 16443662515))) (node (node (lf 963870385950048390) (lf 963865983540813870) (lf 9076843027138708570180) (lf 963870385950048390)) (node (lf 1728707) (lf 8855247897879028072492) (lf 1728707) (lf 1728707)) (node (lf 2089183) (lf 1144019866924728384) (lf 2089183) (lf 2089183)) (node (lf 66528440393817) (lf 972878683709308936) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 15503515783) (lf 1135012667535654947) (lf 15503515783) (lf 15503515783)) (node (lf 119310502109321) (lf 9372062976718496792620) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449927719) (lf 9371909871923351961676) (lf 7449927719) (lf 7449927719)) (node (lf 3424537) (lf 7305649320498383061004) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074183301) (lf 3490145) (lf 9002947938064399990804) (lf 11074183301)) (node (lf 16308953267) (lf 1135039060579942512) (lf 16308953267) (lf 16308953267)) (node (lf 123159329734856) (lf 9297978767246163886132) (lf 123159329734856) (lf 123159329734856)) (node (lf 1957999) (lf 16845471756) (lf 1957999) (lf 1957999))) (node (node (lf 5301985295) (lf 963877533110681628) (lf 118758396592166) (lf 5301985295)) (node (lf 1007679) (lf 9150503880653881835548) (lf 1007679) (lf 1007679)) (node (lf 136354476007624) (lf 8855337975369133785142) (lf 136354476007624) (lf 136354476007624)) (node (lf 136905641320629) (lf 5534653800828964536328) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10537312397) (lf 900818886352986164) (lf 127556637229126) (lf 10537312397)) (node (lf 98531217821735768226848834) (lf 864785691690139692) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 843877) (lf 9150666030031676768320) (lf 843877) (lf 843877)) (node (lf 1121531563521933528) (lf 9076689871766028861448) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 101166211170440) (lf 1117002671837872200) (lf 101166211170440) (lf 101166211170440)) (node (lf 99740291179273090748661770) (lf 819750794927980590) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129454243913) (lf 17046683726) (lf 62129454243913) (lf 62129454243913)) (node (lf 3260711) (lf 7969885229540465754124) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10134610055) (lf 3309933) (lf 1044936278686892054) (lf 10134610055)) (node (lf 134702591025317) (lf 7895981168451274506268) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106488855) (lf 9298059832039456702516) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192058031) (lf 16845668388) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013707411) (lf 900827139401121836) (lf 1107994372333289542) (lf 12013707411)) (node (lf 8389107765) (lf 8855401011470265925660) (lf 8389107765) (lf 8389107765)) (node (lf 1827019) (lf 123157516910646) (lf 1827019) (lf 1827019)) (node (lf 69827109511223) (lf 7969660047360073564168) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 319523) (lf 12214362166) (lf 134154378182736) (lf 319523)) (node (lf 40136939708425) (lf 7896125292435443646508) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990819) (lf 136352864600136) (lf 1990819) (lf 1990819)) (node (lf 14020088513050138345532) (lf 127552476479496) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 59926403964965) (lf 639011) (lf 59926403964965) (lf 59926403964965)) (node (lf 112713566560397) (lf 9371810776238875213870) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175145189) (lf 136353804124246) (lf 16175145189) (lf 16175145189)) (node (lf 3391803) (lf 127552744914956) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 9076689875064563744782) (lf 1335429)) (node (lf 61026049777679) (lf 16107724912) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197523471) (lf 1144009971320078382) (lf 61028197523471) (lf 61028197523471)) (node (lf 68726792478765) (lf 9372062999808240975958) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13624270987) (lf 3391869) (lf 12349374500) (lf 13624270987)) (node (lf 135802102669463) (lf 98966515908636) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068487) (lf 138550545711156) (lf 135804653068487) (lf 135804653068487)) (node (lf 132507192107217) (lf 1130537660177088582) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1237015) (lf 1144008871808172067) (lf 8560181070686570725444) (lf 1237015)) (node (lf 2089151) (lf 8264925065921484406828) (lf 2089151) (lf 2089151)) (node (lf 1826911) (lf 7896125303430559924288) (lf 1826911) (lf 1826911)) (node (lf 140204310323415) (lf 9002749773083725561864) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 125906229502117) (lf 12885426211) (lf 125906229502117) (lf 125906229502117)) (node (lf 128106595147973) (lf 8855401020266358947884) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676901) (lf 1135019264605536332) (lf 15906676901) (lf 15906676901)) (node (lf 3326211) (lf 9002677717688710758412) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483134469) (lf 3211609) (lf 891813891221798932) (lf 2483134469)) (node (lf 925743) (lf 1135024766928781398) (lf 925743) (lf 925743)) (node (lf 5436448841) (lf 9150666020136072118318) (lf 5436448841) (lf 5436448841)) (node (lf 139104396091597) (lf 1130481581190922252) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 112710479093893) (lf 878297595318222876) (lf 936849888703545382) (lf 112710479093893)) (node (lf 12953526453) (lf 7896071240443822080028) (lf 12953526453) (lf 12953526453)) (node (lf 6510288969) (lf 9372080995515052818484) (lf 6510288969) (lf 6510288969)) (node (lf 9224480056519836713138) (lf 16846225512) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5972860937) (lf 1080959575597105187) (lf 134153572876356) (lf 5972860937)) (node (lf 11953940561512599404548) (lf 7084369473998944649260) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 12986944728738600517712) (lf 136352327729216) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 13872496543863466164312) (lf 7305793433487435923464) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 127005875298439) (lf 1144019869408149568) (lf 127005875298439) (lf 127005875298439)) (node (lf 128107132035209) (lf 7379508373079091216430) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040927463) (lf 9371954907919625748556) (lf 16040927463) (lf 16040927463)) (node (lf 3440925) (lf 7674593209172499939340) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1105927) (lf 3195235) (lf 9076770943156391444500) (lf 1105927)) (node (lf 64324987297813) (lf 1144050655733727352) (lf 64324987297813) (lf 64324987297813)) (node (lf 1080987069898653896) (lf 105565196386356) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 69826438324303) (lf 1130522263255973902) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1006739465) (lf 1080971123422527516) (lf 135251071254566) (lf 1006739465)) (node (lf 1564843) (lf 963856087936253980) (lf 1564843) (lf 1564843)) (node (lf 1007709) (lf 112162400469046) (lf 1007709) (lf 1007709)) (node (lf 136905641205941) (lf 9076428662987640897544) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1237135) (lf 12080930868) (lf 135253218738246) (lf 1237135)) (node (lf 127008023060679) (lf 8855301941074556616748) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925349) (lf 9372062987713613070400) (lf 1925349) (lf 1925349)) (node (lf 1121531562716496056) (lf 8707800026287440527368) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 127555698213000) (lf 1144024269602144328) (lf 127555698213000) (lf 127555698213000)) (node (lf 1053954476615417994) (lf 8855256906177794457646) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13282160193960349040712) (lf 1144031961552699470) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3178801) (lf 7969930265536739541004) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13355901063) (lf 3309935) (lf 9076680872263355498518) (lf 13355901063)) (node (lf 1098979476296319140) (lf 9297933718055750565916) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 65426781003799) (lf 8265060178308352278580) (lf 65426781003799) (lf 65426781003799)) (node (lf 1144046262788374758) (lf 2056376) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 14161436819) (lf 107213927071788) (lf 1062963873617641552) (lf 14161436819)) (node (lf 1564735) (lf 8855446047466539712540) (lf 1564735) (lf 1564735)) (node (lf 2056395) (lf 139650191573046) (lf 2056395) (lf 2056395)) (node (lf 69826975162455) (lf 9002677715489687502856) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1368227) (lf 1008906383028650038) (lf 127557845188696) (lf 1368227)) (node (lf 57730333745223) (lf 9298077842039919706156) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315726437) (lf 9150548940839411433544) (lf 7315726437) (lf 7315726437)) (node (lf 1139548161054703836) (lf 9076870015751124008968) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 59926403915789) (lf 117658683621454) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960662733) (lf 8855337970971087274030) (lf 130306960662733) (lf 130306960662733)) (node (lf 136905372803273) (lf 138553498501216) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375425) (lf 8781316789903305113614) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335431) (lf 3490125) (lf 9076770939857856561166) (lf 1335431)) (node (lf 131404458746023) (lf 16912769148) (lf 131404458746023) (lf 131404458746023)) (node (lf 100949364644900102929465358) (lf 136351119769646) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68726792429645) (lf 9372026976508780085344) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1946263563) (lf 3506557) (lf 9002902910864219226148) (lf 1946263563)) (node (lf 7010591510958326464662) (lf 9150395794262824747036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571222) (lf 9150548929844295155764) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 132507124990184) (lf 1130533262801600592) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5838921751) (lf 878300895061114926) (lf 8560226106682844512324) (lf 5838921751)) (node (lf 12953567416) (lf 9371729710346070769708) (lf 12953567416) (lf 12953567416)) (node (lf 6376054863) (lf 9298077853035035983936) (lf 6376054863) (lf 6376054863)) (node (lf 9372063017957968363734) (lf 7969741112153366380552) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10846928735012479320070) (lf 963875879145463872) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912455614601) (lf 8855446056262632734764) (lf 114912455614601) (lf 114912455614601)) (node (lf 9003074085041038983332) (lf 131955086458956) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3482023) (lf 828744804203675660) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630814725) (lf 3473755) (lf 12349243412) (lf 4630814725)) (node (lf 925761) (lf 1117015860944044099) (lf 925761) (lf 925761)) (node (lf 6510223433) (lf 9372062977818008420398) (lf 6510223433) (lf 6510223433)) (node (lf 130307497500845) (lf 1130512367516958732) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 918820095354028164) (lf 864780749122306076) (lf 107763280150566) (lf 918820095354028164)) (node (lf 1116998273120780468) (lf 7527172387765978988572) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 123709622509769) (lf 7896071254737473241142) (lf 123709622509769) (lf 123709622509769)) (node (lf 68727329415221) (lf 1130537662861443182) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 153937533632520) (lf 1135002771930857507) (lf 8781587036667273412678) (lf 153937533632520)) (node (lf 918844288368394372) (lf 100067101294636) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1585320401323098192) (lf 8855401031261475225664) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 136905775554745) (lf 8707745983091911983112) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 15637733541) (lf 918844288233209928) (lf 15637733541) (lf 15637733541)) (node (lf 8560226109437932765320) (lf 7896017207143898185774) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577847527) (lf 9298276018015710412876) (lf 16577847527) (lf 16577847527)) (node (lf 3178789) (lf 972878683977744396) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764852231) (lf 3342691) (lf 127553281785876) (lf 4764852231)) (node (lf 11363716799950764670996) (lf 1144052856904466556) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 12470512451469747699730) (lf 9150449850652492824628) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 69826438291503) (lf 16845537300) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 663567) (lf 1135014318951071772) (lf 1044942878038360132) (lf 663567)) (node (lf 2056363) (lf 1134992876326469660) (lf 2056363) (lf 2056363)) (node (lf 680011) (lf 9150503894947532996662) (lf 680011) (lf 680011)) (node (lf 1135043461982863540) (lf 8707502788712033533960) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1826959) (lf 1008905279020490804) (lf 9076770976141740277840) (lf 1826959)) (node (lf 963880284776317062) (lf 7527172396562072010796) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1925351) (lf 8855355999663247949896) (lf 1925351) (lf 1925351)) (node (lf 1007723) (lf 114358336749576) (lf 1007723) (lf 1007723))) (node (node (lf 11745468587) (lf 13691543628) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162573) (lf 7527136368864564609070) (lf 59928820162573) (lf 59928820162573)) (node (lf 136905372803303) (lf 1144037459110920270) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424565) (lf 9076734909961325903884) (lf 3424565) (lf 3424565)))) (node (node (node (lf 73735) (lf 3277173) (lf 7969930271034297679894) (lf 73735)) (node (lf 1499191) (lf 783712102304301084) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 9371864822732938641460) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1144046262788341934) (lf 1130533261996294212) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 3556941843) (lf 963864884028997667) (lf 1044953873154637912) (lf 3556941843)) (node (lf 4228309039) (lf 9150666010240467468316) (lf 4228309039) (lf 4228309039)) (node (lf 8389402717) (lf 8855446061760190873654) (lf 8389402717) (lf 8389402717)) (node (lf 140204444672243) (lf 7231799291609604079624) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10773132750418740527108) (lf 1116992774085738550) (lf 134154915053656) (lf 10773132750418740527108)) (node (lf 57729796874309) (lf 1008900880974069804) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852630117) (lf 9371954905720602493000) (lf 7852630117) (lf 7852630117)) (node (lf 14093884496544902398014) (lf 5460875833932270125068) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 130303739076749) (lf 131954482479182) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793800333) (lf 918829986730311726) (lf 121509793800333) (lf 121509793800333)) (node (lf 9150666052579048063176) (lf 139654083887216) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3522881) (lf 7969669057857863204878) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597579) (lf 3457359) (lf 135249460641806) (lf 1597579)) (node (lf 1071961176664260774) (lf 17046986878) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53331750412365) (lf 8855401021365870575662) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057873101) (lf 9298276037806919712880) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3020136461) (lf 3408255) (lf 9076770951952484466724) (lf 3020136461)) (node (lf 9076653869361651826838) (lf 7527091322972686172188) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 9150593965840568942644) (lf 1777753) (lf 1777753)) (node (lf 132506990739664) (lf 16846028880) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 12282159239) (lf 918829992434565166) (lf 8560262135479863541828) (lf 12282159239)) (node (lf 680003) (lf 810742496161595436) (lf 680003) (lf 680003)) (node (lf 17114603743) (lf 1008911876090347584) (lf 17114603743) (lf 17114603743)) (node (lf 9372063017957162926262) (lf 91268592222216) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 11745419399) (lf 1008913531800387648) (lf 11745419399) (lf 11745419399)) (node (lf 119311039013061) (lf 9150666019036560490540) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047274567) (lf 8265105227498765598796) (lf 7047274567) (lf 7047274567)) (node (lf 3522827) (lf 7969669056758351577100) (lf 3522827) (lf 3522827)))) (node (node (node (lf 13221568645) (lf 3375457) (lf 107762072190996) (lf 13221568645)) (node (lf 12282405043) (lf 1135030264486920288) (lf 12282405043) (lf 12282405043)) (node (lf 123709085556937) (lf 100067638165556) (lf 123709085556937) (lf 123709085556937)) (node (lf 8855504637150434525356) (lf 1130534357749841932) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 918828892453707908) (lf 107212853329948) (lf 8707800042780114944038) (lf 918828892453707908)) (node (lf 1007677) (lf 112160655638556) (lf 1007677) (lf 1007677)) (node (lf 123159866687688) (lf 9298023804341949300790) (lf 123159866687688) (lf 123159866687688)) (node (lf 68727329300533) (lf 16846323828) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10478020865789331144716) (lf 1144021519413788718) (lf 9002983994349209714758) (lf 10478020865789331144716)) (node (lf 1630279) (lf 9150404810258172526636) (lf 1630279) (lf 1630279)) (node (lf 15101305049) (lf 8855446067257749012544) (lf 15101305049) (lf 15101305049)) (node (lf 136905641238745) (lf 7969885227341442498568) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12416491657) (lf 13423370312) (lf 12416491657) (lf 12416491657)) (node (lf 1663051) (lf 9297969756748374245422) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 15033172046) (lf 16577781927) (lf 16577781927)) (node (lf 3309861) (lf 8560172032700990390284) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9597689991) (lf 3260777) (lf 91269531746326) (lf 9597689991)) (node (lf 99517816152213) (lf 7379472334386467536924) (lf 99517816152213) (lf 99517816152213)) (node (lf 1089988771729391762) (lf 900818886755680308) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 110620845065368920025317422) (lf 1130534358420930582) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 663561) (lf 878300894926897196) (lf 936857586492899398) (lf 663561)) (node (lf 4362575901) (lf 136349911810076) (lf 4362575901) (lf 4362575901)) (node (lf 1810643) (lf 1008906378532208694) (lf 1810643) (lf 1810643)) (node (lf 2023543) (lf 6124985639985762959368) (lf 2023543) (lf 2023543))) (node (node (lf 1843393) (lf 1144021519816441908) (lf 127557308317776) (lf 1843393)) (node (lf 1646665) (lf 9150485875051465343020) (lf 1646665) (lf 1646665)) (node (lf 1990891) (lf 1144024264971239496) (lf 1990891) (lf 1990891)) (node (lf 2056427) (lf 9076770936559321677832) (lf 2056427) (lf 2056427))) (node (node (lf 15772016811) (lf 1080976073842098252) (lf 15772016811) (lf 15772016811)) (node (lf 114912724082885) (lf 8265006131814288850990) (lf 114912724082885) (lf 114912724082885)) (node (lf 16712016103) (lf 1144050653250650190) (lf 16712016103) (lf 16712016103)) (node (lf 3424567) (lf 9076770938758344933388) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13490004101) (lf 3375481) (lf 118757322850326) (lf 13490004101)) (node (lf 11437512784544503578646) (lf 8855220867485170778140) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311441748119) (lf 1080962874132250676) (lf 119311441748119) (lf 119311441748119)) (node (lf 62129856946257) (lf 13153894427) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10182836931262867980292) (lf 1008913530458210348) (lf 1108013064030961768) (lf 10182836931262867980292)) (node (lf 12953575599) (lf 9372062967922403770396) (lf 12953575599) (lf 12953575599)) (node (lf 8389369885) (lf 9298239977124063477814) (lf 8389369885) (lf 8389369885)) (node (lf 140204444672215) (lf 8707538817509052563464) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 88255274414894044026257412) (lf 1144021519950659638) (lf 130857453863016) (lf 88255274414894044026257412)) (node (lf 57729259970569) (lf 1144008871808450604) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564517) (lf 9298276015816687157320) (lf 7852564517) (lf 7852564517)) (node (lf 1148555360443678910) (lf 5534689831825006821388) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1062944631225090188) (lf 138551552344142) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8117504253868195217548) (lf 9298077843139431333934) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726059) (lf 8855446079352376918102) (lf 15906726059) (lf 15906726059)) (node (lf 3260741) (lf 91268994875406) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 1106053) (lf 3293511) (lf 107761669537806) (lf 1106053)) (node (lf 7449468967) (lf 15033172035) (lf 7449468967) (lf 7449468967)) (node (lf 61028331806791) (lf 1080959575597367342) (lf 61028331806791) (lf 61028331806791)) (node (lf 1941613) (lf 9298239994716249522262) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 3187075) (lf 91270471270436) (lf 11476770955)) (node (lf 135802505339063) (lf 7379508363183486566428) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116164807) (lf 123157382692916) (lf 135804116164807) (lf 135804116164807)) (node (lf 7584194665) (lf 1130522267014070342) (lf 7584194665) (lf 7584194665))) (node (node (lf 98966516703378) (lf 1116999921515298860) (lf 16510287990) (lf 98966516703378)) (node (lf 17114325175) (lf 783720898397323308) (lf 17114325175) (lf 17114325175)) (node (lf 14832738461) (lf 9150485886046581620800) (lf 14832738461) (lf 14832738461)) (node (lf 140204310421719) (lf 7969732104954111623176) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 15369412773) (lf 105564055650368) (lf 135255903092846) (lf 15369412773)) (node (lf 99135164195684672269221896) (lf 138550008840236) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241445) (lf 1008918473160114252) (lf 15638241445) (lf 15638241445)) (node (lf 3195139) (lf 7674512144379207122956) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483101701) (lf 3424599) (lf 90169885884436) (lf 2483101701)) (node (lf 385069) (lf 1117010366271782998) (lf 385069) (lf 385069)) (node (lf 62128917192783) (lf 9150593962542034059310) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104396091621) (lf 1130522262853320712) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 112710479093899) (lf 136350381572163) (lf 134151425392676) (lf 112710479093899)) (node (lf 12953526455) (lf 9371765730346996776988) (lf 12953526455) (lf 12953526455)) (node (lf 5973401673) (lf 9372026952319524274228) (lf 5973401673) (lf 5973401673)) (node (lf 16577880275) (lf 14496522328) (lf 16577880275) (lf 16577880275))) (node (node (lf 1543675913) (lf 963877534318641198) (lf 127556503011396) (lf 1543675913)) (node (lf 1613893) (lf 9150395803058917769260) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 117660629778496) (lf 1843297) (lf 1843297)) (node (lf 66528440295513) (lf 1044936277747367944) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 100617059360903) (lf 1135012670153392192) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595131529) (lf 9372080991117006307372) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986798663) (lf 8855446073854818779212) (lf 7986798663) (lf 7986798663)) (node (lf 3522841) (lf 7969732107153134878732) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 114359142055956) (lf 13221666949)) (node (lf 16308920467) (lf 1144046259834699888) (lf 16308920467) (lf 16308920467)) (node (lf 131955422757064) (lf 9371765743541136310324) (lf 131955422757064) (lf 131955422757064)) (node (lf 69826572574799) (lf 1130511268139532302) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 11745222795) (lf 1080949679992365084) (lf 8707908129171172032550) (lf 11745222795)) (node (lf 417835) (lf 9298077833243826683932) (lf 417835) (lf 417835)) (node (lf 778333) (lf 9298059833138968330294) (lf 778333) (lf 778333)) (node (lf 139104664576181) (lf 7674476113383164837896) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14832345237) (lf 918841538447507508) (lf 129755660517446) (lf 14832345237)) (node (lf 98531217785703672605851654) (lf 105564659515436) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 942183) (lf 9298239982621621616704) (lf 942183) (lf 942183)) (node (lf 1121531563521933496) (lf 108860778528776) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 127555698213028) (lf 1135017065582231619) (lf 127555698213028) (lf 127555698213028)) (node (lf 15772262603) (lf 100067235512366) (lf 15772262603) (lf 15772262603)) (node (lf 66528037642313) (lf 1080981565829988430) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309863) (lf 8707754992490189996044) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208351879) (lf 3211631) (lf 1062950677196406806) (lf 11208351879)) (node (lf 134702591025301) (lf 8264916049926136627228) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426915254295) (lf 918833285265195060) (lf 65426915254295) (lf 65426915254295)) (node (lf 140203907735727) (lf 16845684774) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14161191059) (lf 918828887084204067) (lf 13289062470) (lf 14161191059)) (node (lf 4094009373) (lf 9150548916650155622428) (lf 4094009373) (lf 4094009373)) (node (lf 2056415) (lf 131953610063926) (lf 2056415) (lf 2056415)) (node (lf 66528440148023) (lf 8559955857719852957704) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 352291) (lf 13087719478) (lf 135253889826896) (lf 352291)) (node (lf 48933703852103) (lf 8265060173910305767468) (lf 48933703852103) (lf 48933703852103)) (node (lf 1597603) (lf 138551887888456) (lf 1597603) (lf 1597603)) (node (lf 139105000128748) (lf 9003074032256896827400) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 3020201997) (lf 639043) (lf 3020201997) (lf 3020201997)) (node (lf 130305886871693) (lf 900815588220796974) (lf 130305886871693) (lf 130305886871693)) (node (lf 136904835899593) (lf 139652339056726) (lf 136904835899593) (lf 136904835899593)) (node (lf 3440955) (lf 129751768203276) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1597573) (lf 3375437) (lf 108861181181966) (lf 1597573)) (node (lf 91277957943849737030778894) (lf 16644333688) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100949364644900102929465414) (lf 117659421818926) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930637) (lf 9372081014206750490710) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624500363) (lf 3416479) (lf 8560172045895129923620) (lf 13624500363)) (node (lf 135801968418983) (lf 7896017197248293535772) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116066455) (lf 139650057355316) (lf 135804116066455) (lf 135804116066455)) (node (lf 132507192074449) (lf 1130538759688732742) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3691175955) (lf 1144008874291871788) (lf 9076689904751377694788) (lf 3691175955)) (node (lf 1581121) (lf 8855220876281263800364) (lf 1581121) (lf 1581121)) (node (lf 6510338135) (lf 8265060184905422045248) (lf 6510338135) (lf 6510338135)) (node (lf 140204310323383) (lf 9076536749378697986056) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 8412526040113556504708) (lf 12886237248) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 110514274869385) (lf 9150548925446248644652) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547845) (lf 1144026463994495052) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 9076464693983683182604) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3277145) (lf 936849887495585812) (lf 4630618117)) (node (lf 532525) (lf 1144031966183538774) (lf 532525) (lf 532525)) (node (lf 62128917192781) (lf 9298239972726016966702) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104396091565) (lf 1130485979237498892) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 112711552835717) (lf 810737553593761820) (lf 12349390886) (lf 112711552835717)) (node (lf 136902151184565) (lf 8855301932278463594524) (lf 136902151184565) (lf 136902151184565)) (node (lf 8120967257) (lf 7527136373262611120182) (lf 8120967257) (lf 8120967257)) (node (lf 2007157) (lf 1130534364192292972) (lf 2007157) (lf 2007157))) (node (node (lf 153933104447496) (lf 1080959579020197934) (lf 7969930297422576746566) (lf 153933104447496)) (node (lf 125907840344261) (lf 7379517379178834346028) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401457348696) (lf 138551351017536) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1693419988264484952) (lf 7674728314962298044424) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 8486322024707295297670) (lf 1144019866924638272) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107668906121) (lf 7527082325669036064814) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577798375) (lf 9150666036628746534988) (lf 16577798375) (lf 16577798375)) (node (lf 3473693) (lf 91268860657676) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617319431) (lf 3228003) (lf 118757188632596) (lf 2617319431)) (node (lf 11363464594523139899412) (lf 1144050657881211000) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1728595) (lf 7896071253637961613364) (lf 1728595) (lf 1728595)) (node (lf 69826438324271) (lf 1130534357884059662) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 122893) (lf 1116982328255512604) (lf 891820490707484740) (lf 122893)) (node (lf 2056383) (lf 1008892084881047580) (lf 2056383) (lf 2056383)) (node (lf 778315) (lf 7896125297933001785398) (lf 778315) (lf 778315)) (node (lf 139104664461493) (lf 76974940848136) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1564823) (lf 12080144436) (lf 8560262142076933308496) (lf 1564823)) (node (lf 118210990497927) (lf 9150449846254446313516) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990885) (lf 9372081002112122585152) (lf 1990885) (lf 1990885)) (node (lf 1121530463204868280) (lf 8781587002582412951560) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 127555698196616) (lf 112155421147203) (lf 127555698196616) (lf 127555698196616)) (node (lf 1679437) (lf 9150404811357684154414) (lf 1679437) (lf 1679437)) (node (lf 13282196222757368004680) (lf 1080987063388209230) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3244337) (lf 8560226075896518934540) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13356032135) (lf 3482023) (lf 107762206408726) (lf 13356032135)) (node (lf 1098979476296319124) (lf 9371720694350722990108) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 65426780905495) (lf 8855355988668131672116) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372026984762366017710) (lf 1130512371275055172) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 945853788350218387) (lf 11544059948) (lf 1098992670636671056) (lf 945853788350218387)) (node (lf 4362592311) (lf 9150593952646429409308) (lf 4362592311) (lf 4362592311)) (node (lf 1126021967398977738) (lf 8855401025763917086774) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 69826975162423) (lf 9076464691784659927048) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1400995) (lf 1008906378532118582) (lf 129756868477016) (lf 1400995)) (node (lf 48933166964745) (lf 9371864818334892130348) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852597349) (lf 9371909869724328706120) (lf 7852597349) (lf 7852597349)) (node (lf 2089087) (lf 130851011411976) (lf 2089087) (lf 2089087))) (node (node (lf 95119232770189) (lf 117653516173379) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301325) (lf 9150485876150976970798) (lf 121510062301325) (lf 121510062301325)) (node (lf 16712081641) (lf 139653010145376) (lf 16712081641) (lf 16712081641)) (node (lf 3408193) (lf 9002677718788222386190) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597575) (lf 3539277) (lf 118756785979406) (lf 1597575)) (node (lf 131403384938639) (lf 16912449603) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929432590) (lf 138550143057966) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68726792233005) (lf 9298276029010826690656) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3020005387) (lf 3539325) (lf 108862657576996) (lf 3020005387)) (node (lf 9076653869361651925158) (lf 9297969746852769595420) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076770979996205891734) (lf 9298122882434240004148) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1085498367919587536) (lf 1130534362313244752) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12282159251) (lf 864786796906020910) (lf 8707800059272789360708) (lf 12282159251)) (node (lf 565315) (lf 7084360466799689891884) (lf 565315) (lf 565315)) (node (lf 8523604055) (lf 9371864829330008408128) (lf 8523604055) (lf 8523604055)) (node (lf 9372063017957968363702) (lf 8707610875103090622472) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10847144907794593103878) (lf 963877535526600768) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128107668906183) (lf 9150593961442522431532) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892455) (lf 136353133035596) (lf 1892455) (lf 1892455)) (node (lf 3514795) (lf 7231799293808627335180) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 3490139) (lf 7674728321559367811092) (lf 9463472261)) (node (lf 1369155863667130412) (lf 1135030259721961507) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 7583965257) (lf 9372080992216517935150) (lf 7583965257) (lf 7583965257)) (node (lf 139104127393965) (lf 1130517865075179532) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 918828891447050372) (lf 878307490923020316) (lf 7674737338654227218470) (lf 918828891447050372)) (node (lf 516157) (lf 109961632350236) (lf 516157) (lf 516157)) (node (lf 136904298930391) (lf 8265006136212335362102) (lf 136904298930391) (lf 136904298930391)) (node (lf 68727597867109) (lf 1130538762373087342) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 237595) (lf 1135002774548742190) (lf 9076734941847163109446) (lf 237595)) (node (lf 8412634141899923931268) (lf 7896026213243641315372) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123710025179345) (lf 9150548936441364922432) (lf 123710025179345) (lf 123710025179345)) (node (lf 136905775456473) (lf 9076680864566774104072) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12416508041) (lf 109964249645128) (lf 12416508041) (lf 12416508041)) (node (lf 8560262138234951729288) (lf 8264952088618760306734) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911047) (lf 9372062994310682837068) (lf 16040911047) (lf 16040911047)) (node (lf 3195173) (lf 1107986672799105036) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617434119) (lf 3178857) (lf 134150351650836) (lf 2617434119)) (node (lf 101716973740197) (lf 6420241642551826022428) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309215443) (lf 9298023803242437673012) (lf 16309215443) (lf 16309215443)) (node (lf 61029808201775) (lf 1130511268676403222) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 106505) (lf 1144021518205829148) (lf 1071964475802632260) (lf 106505)) (node (lf 137451705614506) (lf 117658213859356) (lf 137451705614506) (lf 137451705614506)) (node (lf 1007691) (lf 9298077847537477845046) (lf 1007691) (lf 1007691)) (node (lf 1117027414004498612) (lf 9076437670186895654920) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 122058542596238) (lf 1080971125033140276) (lf 118761215164496) (lf 122058542596238)) (node (lf 1035937878814244998) (lf 109962706092076) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990887) (lf 9150503904843137646664) (lf 1990887) (lf 1990887)) (node (lf 2072827) (lf 8560262102494514708488) (lf 2072827) (lf 2072827))) (node (node (lf 11611234443) (lf 13690830915) (lf 11611234443) (lf 11611234443)) (node (lf 59928551661581) (lf 864786791201767470) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789404873) (lf 1135039055815114830) (lf 132506789404873) (lf 132506789404873)) (node (lf 3506485) (lf 114358605185036) (lf 3506485) (lf 3506485)))) (node (node (node (lf 73733) (lf 3252619) (lf 9076734915458884042774) (lf 73733)) (node (lf 65424633159703) (lf 95667980976156) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215052822) (lf 12080234548) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1144045712696983726) (lf 1130534361507938372) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1946329093) (lf 1008900880973791267) (lf 1071975470918910040) (lf 1946329093)) (node (lf 8523341879) (lf 9298239962830412316700) (lf 8523341879) (lf 8523341879)) (node (lf 6510321693) (lf 9150593966940080570422) (lf 6510321693) (lf 6510321693)) (node (lf 136905775538391) (lf 7674521149379438624776) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10773348927599370608674) (lf 1116999922186387510) (lf 135254426697816) (lf 10773348927599370608674)) (node (lf 44535120437257) (lf 1080958476085739564) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693637) (lf 9150666034429723279432) (lf 7315693637) (lf 7315693637)) (node (lf 14093884496544365527102) (lf 6051171644292049518604) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 95119165653132) (lf 136347495546947) (lf 95119165653132) (lf 95119165653132)) (node (lf 130305886822541) (lf 112161863598126) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976939) (lf 138555109113976) (lf 7449976939) (lf 7449976939)) (node (lf 3547567) (lf 9076473702282449567758) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335443) (lf 3178833) (lf 7674521155976508391444) (lf 1335443)) (node (lf 1071952929991475342) (lf 17046683715) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62127843434573) (lf 9150548926545760272430) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057873069) (lf 9372063014101892137072) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5167620109) (lf 3441023) (lf 118758262374436) (lf 5167620109)) (node (lf 9076653868811560468630) (lf 100066027552796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348809) (lf 9298167918430513791028) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986913395) (lf 1130533263338471512) (lf 7986913395) (lf 7986913395))) (node (node (lf 14429642887) (lf 107214061289518) (lf 8707836088069808390212) (lf 14429642887)) (node (lf 1614019) (lf 98967589650476) (lf 1614019) (lf 1614019)) (node (lf 1843423) (lf 1080969471202017344) (lf 1843423) (lf 1843423)) (node (lf 9372058511608756486326) (lf 882806691161735176) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 15503581351) (lf 1080969474624847936) (lf 15503581351) (lf 15503581351)) (node (lf 128107132035269) (lf 9298239971626505338924) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274535) (lf 8855401037858544992332) (lf 7047274535) (lf 7047274535)) (node (lf 3457297) (lf 8559964867118130970636) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10000375941) (lf 3408225) (lf 9076689878363098628116) (lf 10000375941)) (node (lf 12148170899) (lf 1144037459110920259) (lf 12148170899) (lf 12148170899)) (node (lf 132505178579145) (lf 7896026217641687826484) (lf 132505178579145) (lf 132505178579145)) (node (lf 9298240007368015970476) (lf 1130537656284774412) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1171471) (lf 10940022812) (lf 114360350015526) (lf 1171471)) (node (lf 516147) (lf 7896125283639350624284) (lf 516147) (lf 516147)) (node (lf 136354476007638) (lf 9371810780636921724982) (lf 136354476007638) (lf 136354476007638)) (node (lf 13724936103172250681444) (lf 16846340214) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10478164980977407000588) (lf 878301994975412276) (lf 9076770970644182138950) (lf 10478164980977407000588)) (node (lf 47834058006599) (lf 9297978762848117375020) (lf 47834058006599) (lf 47834058006599)) (node (lf 15101305041) (lf 9150593972437638709312) (lf 15101305041) (lf 15101305041)) (node (lf 136905641238713) (lf 8560181037701221892104) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15637880997) (lf 1080973869248479299) (lf 15637880997) (lf 15637880997)) (node (lf 5302231115) (lf 9371756733043346669614) (lf 5302231115) (lf 5302231115)) (node (lf 15503777959) (lf 16107044942) (lf 15503777959) (lf 15503777959)) (node (lf 3326245) (lf 9076680866765797359628) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10134560903) (lf 3309929) (lf 882806692101259286) (lf 10134560903)) (node (lf 134702322573477) (lf 7527046286976412385308) (lf 134702322573477) (lf 134702322573477)) (node (lf 1761367) (lf 109963242962996) (lf 1761367) (lf 1761367)) (node (lf 140203907735787) (lf 1130538756467507222) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1225023080049508360) (lf 878301994438541356) (lf 972886383511928902) (lf 1225023080049508360)) (node (lf 8389140541) (lf 138548935098396) (lf 8389140541) (lf 8389140541)) (node (lf 1810635) (lf 1080963973643878454) (lf 1810635) (lf 1810635)) (node (lf 66528440377431) (lf 7231790284410349322248) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 15033958556) (lf 878307492667850806) (lf 8781713142954398154832) (lf 15033958556)) (node (lf 44535120453701) (lf 9371846803936382615596) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925315) (lf 117661166649416) (lf 1925315) (lf 1925315)) (node (lf 2072701) (lf 118756383326216) (lf 2072701) (lf 2072701))) (node (node (lf 8633859947400709554314) (lf 1117004870861127756) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306155323595) (lf 8855301942174068244526) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638257865) (lf 1144052852273938510) (lf 15638257865) (lf 15638257865)) (node (lf 3473719) (lf 118756651761676) (lf 3473719) (lf 3473719)))) (node (node (node (lf 109960357789828) (lf 3424633) (lf 8707908120375079010326) (lf 109960357789828)) (node (lf 11437512780695877238806) (lf 9150368772665060474908) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610110881991) (lf 1116991671688085556) (lf 122610110881991) (lf 122610110881991)) (node (lf 7584211053) (lf 13154345028) (lf 7584211053) (lf 7584211053))) (node (node (lf 99516339626131) (lf 1080958479508570156) (lf 15570763880) (lf 99516339626131)) (node (lf 1581247) (lf 6641611587432091074604) (lf 1581247) (lf 1581247)) (node (lf 15101305037) (lf 9372026953419035902006) (lf 15101305037) (lf 15101305037)) (node (lf 140204444672183) (lf 9076473698983914684424) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 12148121765) (lf 900825489529700416) (lf 134155988795496) (lf 12148121765)) (node (lf 57730333810761) (lf 117659287601196) (lf 57730333810761) (lf 57730333810761)) (node (lf 6778560549) (lf 9372062992111659581512) (lf 6778560549) (lf 6778560549)) (node (lf 1148555360443547838) (lf 6051198665889813790732) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 129753983254668) (lf 139646433083459) (lf 129753983254668) (lf 129753983254668)) (node (lf 8707800064226900869260) (lf 9371864819434403758126) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943819) (lf 9150593984532266614870) (lf 16040943819) (lf 16040943819)) (node (lf 3293509) (lf 882806691564388366) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 1138821) (lf 3342663) (lf 7674737325460087685134) (lf 1138821)) (node (lf 7449468943) (lf 15033983072) (lf 7449468943) (lf 7449468943)) (node (lf 44535523106831) (lf 1116988373153202222) (lf 44535523106831) (lf 44535523106831)) (node (lf 68727060930667) (lf 9372026971011221946454) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13624254603) (lf 3219847) (lf 891813892295540772) (lf 13624254603)) (node (lf 101717107859607) (lf 7527082315773431414812) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 131953475846196) (lf 118211661586583) (lf 118211661586583)) (node (lf 7584161873) (lf 1130533262130511942) (lf 7584161873) (lf 7584161873))) (node (node (lf 98966046916740) (lf 1135001675037114412) (lf 7674737355146901635140) (lf 98966046916740)) (node (lf 1564847) (lf 95669054717996) (lf 1564847) (lf 1564847)) (node (lf 16980353181) (lf 918839882334961728) (lf 16980353181) (lf 16980353181)) (node (lf 140204310421687) (lf 8707601867903835865096) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 15369281669) (lf 105558351306816) (lf 135256305746036) (lf 15369281669)) (node (lf 114912455614661) (lf 139649520484396) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443613413) (lf 1080976068271784012) (lf 16443613413) (lf 16443613413)) (node (lf 3219847) (lf 7969660049559096819724) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630585349) (lf 3490135) (lf 91269397528596) (lf 4630585349)) (node (lf 7583686701) (lf 1117010368419266646) (lf 7583686701) (lf 7583686701)) (node (lf 6510223439) (lf 9298167915131978907694) (lf 6510223439) (lf 6510223439)) (node (lf 132507057823949) (lf 1130533257969762312) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 112711552835723) (lf 878296495806578716) (lf 882806693175001126) (lf 112711552835723)) (node (lf 136902151184567) (lf 7527136358968959959068) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120901719) (lf 9298276004821570879540) (lf 8120901719) (lf 8120901719)) (node (lf 16577880243) (lf 16846094424) (lf 16577880243) (lf 16577880243))) (node (node (lf 5972877333) (lf 1008901980485607470) (lf 129755526299716) (lf 5972877333)) (node (lf 97926681079912863791333380) (lf 9297969755648862617644) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690018385) (lf 123158187999296) (lf 53332690018385) (lf 53332690018385)) (node (lf 66528306077785) (lf 1107986672530669576) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 127005875364007) (lf 1135012667535679552) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107668971721) (lf 6715425586424339398702) (lf 128107668971721) (lf 128107668971721)) (node (lf 7986798631) (lf 9150593979034708475980) (lf 7986798631) (lf 7986798631)) (node (lf 3375389) (lf 8560027917512914272268) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221798021) (lf 3539297) (lf 8560262109091584475156) (lf 13221798021)) (node (lf 8929043885775664726162) (lf 1135043456478969976) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 131956429430988) (lf 7527136372163099492404) (lf 131956429430988) (lf 131956429430988)) (node (lf 69826572574767) (lf 1130512367651176462) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11745222791) (lf 1080953531236483100) (lf 127554489745446) (lf 11745222791)) (node (lf 94905178124558540946620442) (lf 9371864809538799108124) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761939) (lf 9371846809433940754486) (lf 761939) (lf 761939)) (node (lf 139104933028069) (lf 7969624018563054534664) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14832345229) (lf 107214463942708) (lf 130855172161606) (lf 14832345229)) (node (lf 98531217821732469624815622) (lf 7896071249239915102252) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 106994141370981130044981282) (lf 9372026958916594040896) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1121531563521802424) (lf 7969930263337716285448) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 127554490237064) (lf 1135017070347386952) (lf 127554490237064) (lf 127554490237064)) (node (lf 13758980235) (lf 7896026214343152943150) (lf 13758980235) (lf 13758980235)) (node (lf 108807751488355205487820872) (lf 1117010363385823310) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3326247) (lf 9076689873965052117004) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355835527) (lf 3244399) (lf 12349259798) (lf 13355835527)) (node (lf 134702322458773) (lf 8855211860285916020764) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426781003847) (lf 112162266251316) (lf 65426781003847) (lf 65426781003847)) (node (lf 140203773485231) (lf 138001998348358) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12013723795) (lf 918828892922937388) (lf 972891881070067792) (lf 12013723795)) (node (lf 8389107757) (lf 9298122869240100470812) (lf 8389107757) (lf 8389107757)) (node (lf 1728715) (lf 136351656640566) (lf 1728715) (lf 1728715)) (node (lf 69826975260759) (lf 8707529810309797806088) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 417827) (lf 963870386754863158) (lf 8707908156658962727000) (lf 417827)) (node (lf 57729796874311) (lf 8855355984270085161004) (lf 57729796874311) (lf 57729796874311)) (node (lf 8929278100447367282850) (lf 139651399532616) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 139105000128732) (lf 129751499767816) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 7315234853) (lf 1597518) (lf 7315234853) (lf 7315234853)) (node (lf 130306155323589) (lf 109962840309806) (lf 130306155323589) (lf 130306155323589)) (node (lf 16712016101) (lf 131956428636256) (lf 16712016101) (lf 16712016101)) (node (lf 3506491) (lf 130851279847436) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 8707800029585975410702) (lf 1138823)) (node (lf 96218744414351) (lf 16643981379) (lf 96218744414351) (lf 96218744414351)) (node (lf 100948774286038799349235726) (lf 123156980039726) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727060930605) (lf 9150666047623862812768) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 909820592747806859) (lf 3441021) (lf 107763145932836) (lf 909820592747806859)) (node (lf 135801968418967) (lf 8264952078723155656732) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061571270) (lf 8265105214304626065460) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132507057856721) (lf 13288562758) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5838659603) (lf 1144021519279570988) (lf 108864805060676) (lf 5838659603)) (node (lf 175926223028284) (lf 9150368781461153497132) (lf 175926223028284) (lf 175926223028284)) (node (lf 6510338127) (lf 8855355995265201438784) (lf 6510338127) (lf 6510338127)) (node (lf 140204310192311) (lf 90169080578056) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1368103) (lf 12885450816) (lf 1368103) (lf 1368103)) (node (lf 119311039013063) (lf 9298122878036193493036) (lf 119311039013063) (lf 119311039013063)) (node (lf 16443547813) (lf 117661435084876) (lf 16443547813) (lf 16443547813)) (node (lf 3416479) (lf 81373255860236) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483200005) (lf 3359067) (lf 1044936278552674324) (lf 2483200005)) (node (lf 7583834157) (lf 1080987063388209219) (lf 7583834157) (lf 7583834157)) (node (lf 6510223437) (lf 9372026949020989390894) (lf 6510223437) (lf 6510223437)) (node (lf 132507057627309) (lf 1130493675819008012) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 112711552966797) (lf 878300893853155356) (lf 7674728331454972461094) (lf 112711552966797)) (node (lf 16711622837) (lf 9150449837458353291292) (lf 16711622837) (lf 16711622837)) (node (lf 8120901705) (lf 864791189248278582) (lf 8120901705) (lf 8120901705)) (node (lf 68727597867123) (lf 1130537662727225452) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 153937533648916) (lf 1080959575597277230) (lf 8560226107782356140102) (lf 153937533648916)) (node (lf 112713432342661) (lf 7527091331768779194412) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585320401457348688) (lf 139650862661696) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905775554793) (lf 7969876220142187741192) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12416508069) (lf 1144021520621748288) (lf 12416508069) (lf 12416508069)) (node (lf 8560262142083443769540) (lf 810743595673223214) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257863) (lf 9298239989218691383372) (lf 15638257863) (lf 15638257863)) (node (lf 3490077) (lf 891813890684928012) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764803079) (lf 3260771) (lf 8707908119275567382548) (lf 4764803079)) (node (lf 11363716799950764785700) (lf 1144052854756982908) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 7718232147) (lf 8265006135112823734324) (lf 7718232147) (lf 7718232147)) (node (lf 61030076637231) (lf 1130538755930636302) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 122889) (lf 1116999920441557020) (lf 936856486981271620) (lf 122889)) (node (lf 1466539) (lf 1080949679992717340) (lf 1466539) (lf 1466539)) (node (lf 1007711) (lf 8265060179407863906358) (lf 1007711) (lf 1007711)) (node (lf 1135043461982863588) (lf 6051171642093026263048) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1826967) (lf 13087703092) (lf 8707836094666878156880) (lf 1826967)) (node (lf 127008023044231) (lf 9298023798844391161900) (lf 127008023044231) (lf 127008023044231)) (node (lf 1876163) (lf 918844280381472840) (lf 1876163) (lf 1876163)) (node (lf 1024123) (lf 9002947931467330224136) (lf 1024123) (lf 1024123))) (node (node (lf 1400875) (lf 112163272900684) (lf 1400875) (lf 1400875)) (node (lf 59928820162629) (lf 9297978763947629002798) (lf 59928820162629) (lf 59928820162629)) (node (lf 13282196226605860044872) (lf 1117015860944044110) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3375413) (lf 8707800028486463782924) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7305658333200028598407) (lf 3178869) (lf 7674737329858134196246) (lf 7305658333200028598407)) (node (lf 1098977826827436180) (lf 6715398554930970476572) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 103367511432038939215151174) (lf 9150503893848021368884) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1080995317913796782) (lf 1130517868833275972) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1220629) (lf 11543273516) (lf 1107999869891428432) (lf 1220629)) (node (lf 4362592303) (lf 9298167905236374257692) (lf 4362592303) (lf 4362592303)) (node (lf 1810525) (lf 9150548930943806783542) (lf 1810525) (lf 1810525)) (node (lf 69826975031351) (lf 81372987424776) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1466531) (lf 1008913531129298998) (lf 9003083083436616695896) (lf 1466531)) (node (lf 57729259986953) (lf 11543363628) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258181) (lf 9150593976835685220424) (lf 7047258181) (lf 7047258181)) (node (lf 14093884496544902529118) (lf 134149546344456) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 130303739125925) (lf 117660831105102) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323533) (lf 9298059828740921819182) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175145161) (lf 136355548954736) (lf 16175145161) (lf 16175145161)) (node (lf 3440961) (lf 81373390077966) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204363) (lf 3359055) (lf 127552879132686) (lf 1204363)) (node (lf 131404458745999) (lf 16913031292) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364644899552838074382) (lf 139649654702126) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 110016382146554406048989228) (lf 9372063005305799114848) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5167489035) (lf 3359103) (lf 114360215797796) (lf 5167489035)) (node (lf 9076653869361651925142) (lf 9371756723147742019612) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061472918) (lf 9371909858729212428340) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 132507124990160) (lf 1130537660848177232) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 14429642899) (lf 900815587817930787) (lf 8781587035567761784900) (lf 14429642899)) (node (lf 581699) (lf 7379508371979579588652) (lf 581699) (lf 581699)) (node (lf 8523604047) (lf 12885540928) (lf 8523604047) (lf 8523604047)) (node (lf 9372063017957968232630) (lf 9002758780282980319240) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 10847144912192639614982) (lf 1008911880586788928) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 119310502125705) (lf 9298167914032467279916) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449944167) (lf 138552156323916) (lf 7449944167) (lf 7449944167)) (node (lf 3547567) (lf 7305586270103599759372) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3539291) (lf 7969876226739257507860) (lf 10000343173)) (node (lf 1466419) (lf 1135030262339436640) (lf 1466419) (lf 1466419)) (node (lf 7584096337) (lf 7527091336166825705524) (lf 7584096337) (lf 7584096337)) (node (lf 9298240007368016167116) (lf 1130522263121756172) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 918828892453707914) (lf 900827138327379996) (lf 108862791794726) (lf 918828892453707914)) (node (lf 499763) (lf 9150485866255372320796) (lf 499763) (lf 499763)) (node (lf 136903762043081) (lf 8855301946572114755638) (lf 136903762043081) (lf 136903762043081)) (node (lf 68727597867061) (lf 16846274670) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 221195) (lf 1135014320159031342) (lf 114362497499206) (lf 221195)) (node (lf 1026930679425286276) (lf 8264961094718503436332) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15101321433) (lf 9298122889031309770816) (lf 15101321433) (lf 15101321433)) (node (lf 136905775456441) (lf 107761266884616) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15637880999) (lf 13423108168) (lf 15637880999) (lf 15637880999)) (node (lf 8560262142083443769480) (lf 8855247898978539700270) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911015) (lf 9372081008709192351820) (lf 16040911015) (lf 16040911015)) (node (lf 3227941) (lf 12349177868) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764917767) (lf 3211625) (lf 828752501456273430) (lf 4764917767)) (node (lf 101716973740181) (lf 6715389547731715719196) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134419) (lf 9371810779537410097204) (lf 14430134419) (lf 14430134419)) (node (lf 69826438094895) (lf 1130512368188047382) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 5435924489) (lf 783720896249823267) (lf 1107993272821661764) (lf 5435924489)) (node (lf 4362575925) (lf 123155772080156) (lf 4362575925) (lf 4362575925)) (node (lf 104576584825608356753915930) (lf 9371864823832450269238) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1135041812513980596) (lf 78074452492296) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1581213) (lf 1135014320561684532) (lf 8707908152260916215888) (lf 1581213)) (node (lf 8486466154191170060422) (lf 8265042159511796252716) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892547) (lf 13422411848) (lf 1892547) (lf 1892547)) (node (lf 2089211) (lf 8707836055084459556872) (lf 2089211) (lf 2089211))) (node (node (lf 15772000427) (lf 13691805772) (lf 15772000427) (lf 15772000427)) (node (lf 100344237589254090412032012) (lf 105564793733166) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175145191) (lf 1144046255204073550) (lf 16175145191) (lf 16175145191)) (node (lf 3359031) (lf 8560262104693537964044) (lf 3359031) (lf 3359031)))) (node (node (node (lf 598025) (lf 3277175) (lf 114359276273686) (lf 598025)) (node (lf 11437260579116744491030) (lf 7895990175650529263644) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 119311441748167) (lf 963869282075787316) (lf 119311441748167) (lf 119311441748167)) (node (lf 1974385) (lf 1130537660042870852) (lf 1974385) (lf 1974385))) (node (node (lf 3557007381) (lf 1008900885470511148) (lf 1098997068683182168) (lf 3557007381)) (node (lf 8523341871) (lf 9372026939125384740892) (lf 8523341871) (lf 8523341871)) (node (lf 8389369933) (lf 9298167919530025418806) (lf 8389369933) (lf 8389369933)) (node (lf 136905775538359) (lf 7969669054559328321544) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10773348923200854310916) (lf 1135014320695902262) (lf 9003074085033454960744) (lf 10773348923200854310916)) (node (lf 57730333745221) (lf 1116987273641574444) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693605) (lf 9298239987019668127816) (lf 7315693605) (lf 7315693605)) (node (lf 115457101795695841518534718) (lf 7674485122781442850828) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 129753983303844) (lf 136352529055822) (lf 129753983303844) (lf 129753983303844)) (node (lf 130306960629901) (lf 8265060175009817395246) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040960235) (lf 139654620758136) (lf 16040960235) (lf 16040960235)) (node (lf 3178821) (lf 82472901722126) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597587) (lf 3211601) (lf 8559964871516177481748) (lf 1597587)) (node (lf 1071961176664260750) (lf 17047249022) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5436465229) (lf 9298122879135705120814) (lf 5436465229) (lf 5436465229)) (node (lf 139104127639757) (lf 9372081028500401651824) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5167751181) (lf 3473791) (lf 8707908128071660404772) (lf 5167751181)) (node (lf 106115288719541) (lf 7896026204447548293148) (lf 106115288719541) (lf 106115288719541)) (node (lf 66526963769431) (lf 9371954894725486215220) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577896691) (lf 1130534362850115672) (lf 16577896691) (lf 16577896691))) (node (node (lf 14429905047) (lf 11677491246) (lf 9076770969544670511172) (lf 14429905047)) (node (lf 1630403) (lf 7896017206044386557996) (lf 1630403) (lf 1630403)) (node (lf 17114587351) (lf 1116998268757852224) (lf 17114587351) (lf 17114587351)) (node (lf 2039929) (lf 891813890416492552) (lf 2039929) (lf 2039929))) (node (node (lf 12282290311) (lf 1080971125838446656) (lf 12282290311) (lf 12282290311)) (node (lf 114912455598217) (lf 9372026947921477763116) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986864231) (lf 9150548943038434689100) (lf 7986864231) (lf 7986864231)) (node (lf 3277077) (lf 9076473701182937939980) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074117765) (lf 3440993) (lf 108861583835156) (lf 11074117765)) (node (lf 16308936883) (lf 1117024662070427760) (lf 16308936883) (lf 16308936883)) (node (lf 132506252353741) (lf 8264961099116549947444) (lf 132506252353741) (lf 132506252353741)) (node (lf 9298226494919463764140) (lf 1130538755796418572) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3154239499) (lf 10469531676) (lf 8560262118987189125158) (lf 3154239499)) (node (lf 516139) (lf 8265060165114212745244) (lf 516139) (lf 516139)) (node (lf 136354006221000) (lf 109963377180726) (lf 136354006221000) (lf 136354006221000)) (node (lf 13724918087124272316468) (lf 5239505895649074839560) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10478164998020038606868) (lf 878307492533633076) (lf 118760544075846) (lf 10478164998020038606868)) (node (lf 56630687948871) (lf 9371765739143089799212) (lf 56630687948871) (lf 56630687948871)) (node (lf 15101272273) (lf 9298167925027583557696) (lf 15101272273) (lf 15101272273)) (node (lf 136905641107641) (lf 8707754990291166740488) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 15637717129) (lf 1080973874818842696) (lf 15637717129) (lf 15637717129)) (node (lf 7181295691) (lf 7084369475098456277038) (lf 7181295691) (lf 7181295691)) (node (lf 9076870068535266164902) (lf 16643981390) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162407) (lf 107761535320076) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208302727) (lf 3178861) (lf 891813891356016662) (lf 11208302727)) (node (lf 134702322573461) (lf 774704903049543708) (lf 134702322573461) (lf 134702322573461)) (node (lf 52232775720983) (lf 8265042163909842763828) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507192090799) (lf 16845553686) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1543675923) (lf 864785697394393132) (lf 1044943977549987910) (lf 1543675923)) (node (lf 4094074925) (lf 139648446742556) (lf 4094074925) (lf 4094074925)) (node (lf 2056413) (lf 1135007169977630774) (lf 2056413) (lf 2056413)) (node (lf 66528440377399) (lf 7305577260705321746440) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1335331) (lf 900827140072210486) (lf 129756331606096) (lf 1335331)) (node (lf 48933166964805) (lf 918828887218683948) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925283) (lf 123158724870216) (lf 1925283) (lf 1925283)) (node (lf 14020088513050675347516) (lf 8707908112678497615880) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1417261) (lf 1135019269370642508) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 9150449847353957941294) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803301) (lf 123159664394326) (lf 136905372803301) (lf 136905372803301)) (node (lf 3506487) (lf 8707908114877520871436) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1006739467) (lf 3449251) (lf 9076843001849941131286) (lf 1006739467)) (node (lf 11437512784544503480342) (lf 9297942725255005323292) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 135804250415303) (lf 1135006070466002996) (lf 135804250415303) (lf 135804250415303)) (node (lf 62129856913489) (lf 16845930564) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 99516339626117) (lf 1080971124496269356) (lf 15839199340) (lf 99516339626117)) (node (lf 17114341567) (lf 6715398563727063498796) (lf 17114341567) (lf 17114341567)) (node (lf 16980386013) (lf 9298276005921082507318) (lf 16980386013) (lf 16980386013)) (node (lf 136905775440087) (lf 82472499068936) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 11611185285) (lf 900827140743299136) (lf 135255500439656) (lf 11611185285)) (node (lf 48933703852041) (lf 123156845821996) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906709733) (lf 9372081006510169096264) (lf 15906709733) (lf 15906709733)) (node (lf 1148555359906676926) (lf 6124985642184786214924) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1433647) (lf 139651063988302) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132620) (lf 11677581358) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943787) (lf 9298167937122211463254) (lf 16040943787) (lf 16040943787)) (node (lf 3342661) (lf 891813890819145742) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p37255 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7a42ba83d526054b8e2c192e2a62300ec03e47e191321f84163438b8b5e0e2a987c5a108160d12986c03700f90d5618f85af07320d5243cc6f110f21f1a985c70309290cde18e8336a613152c337530789ce138c24747cb8f961efa982c03500f90fce18e804107e5095e12b82d4a60717d430b52bb8b5e0c7c95d53018a76130a95dc39525754bfe18b827505364b9496bd2d710090fce1fa833487c70fcc1f184ec8717160c1c54485890a13b297ec1ff01914bee0a1803d01654be63798566910f013c2d248798fd221e2425c8871096151a97bc08301914bd62fb863a87170e2c2f952f3862a009c19452f18bee19ba977c6890b5619ba976c45d25d709cc09152e3863a4b8a974c1db05a94b9e0b185a704ea065a971c04525c54b960b185a9032d4b8e1d083368b4b0c5c2d28461068d2126002801510914b860b180c303294b7e0a192dd800a004408152db8286057296cc7f910054b5e41c87c4a5ab138c1fc52d38ab619d2968c5cd259f498c42a52cd840a0652965c3150af20ca224bc7150cce159a24ac49509c2125a905c06d24154b2634f858d0acd4b1e2c6926ca58b0c7442452c3807a050c94552c184ea4ae214dc5a508da0d1a14cc29905920a6a95fc0350e354ae60b192b8a57b1df433a52bb89020d5a95cc59d00aa065a95bc69f0e661c621a8c31f06a14ad60338354a56711fc1a846d985ba0b5c16c8b268da7038408046418db21534369463d8c82152c31e52b1887613f420152af8d6e34b2956c59b0b994aae2c8818ca553163436852a7822a039c13782b2850b0a1414182d4a54b027c7e752a386020a4a950c429086e10c46c2529f813e2afa0bbc161005607ac0bb529d8bee18fa38dc08301691c5e38b85550e3506b62dd81aca5370bec90052998192075404181faa52f0c7427e8338a52b18348af52938a42123a948c27b113a1f6e43f87daa51f07dc0fe81d501654a3638a871305221242945c08301654a260b681d500414a1e0ff866ea50b004c2b352838b520d1618b8344a5030c5c02c8346a4ff013402c8f40a4fb1ee4439c86910e549ee11d82d4a4f30114081527782d616dc2b3447b81d211ec22d47cd90ea1f3293ac5cb032a49ce33988548f9722143e5481da4c62072938c1d3043149be2138d58a4db0c741d1803b066d49ae2b387590d4a13b2445c16123c605ea3c7c88b0f1e49a641e852c90fb223c39487918f2221f2193c315064d499e01580331f0149963d99263910a2002930c16102ed1d7e3a7875ea4bf017403e525d838a07340cd807ca4af1d6492b525b862a15bc1b98326a4b3468433752578d4213b292ac56f06ee1732929c0e1020549461de84f107ad02ee291830b0efd02de05b80070175493e3ab851f0e1e1df2926c5eb087a1a6a925c2ff0eae1bcc3be52498ea21b843b7524785ce18543b15245908621143f852438eae0bfc3bf47698a061da2920c425247f19148b041098eaa1d9c3b4869f0b0e159a082c105001204223c3c04506651e1600187870f0948f62fe83ca86b301ac1ac523b8eae1bcc3be84e10d5548e62978775246f464441d47a390fe1e8a1acc31f091a16e41ac523586121e02919c583066148c62b88176a45f090c16a522d84760a52915c045020d48a64428854a31b4634561809f14d1489e07081228f031d5c3c04353863e0d4a912c58907e20ce2911c7b510ad48862c8804706691ff641c87fc8f6b221c3da435389020e3c1a9521f872248762d79214a437038c16a47bd8086099c083478d8f1a1ef290cc09d013e299a416c8691059485e18f8352a42b0c7c1aa520b863e482a909c25d0b1e1a8c36b521182fe00828cac58b0c75206e8ca881aa41f17dc335520d8eae06b42db85bb0f01482e2de8354a41305ac0d652078272057240bc817113220ea902c6a70e31480e2ad86d0a403074c10f51ff8b7247f618f8358a3f7479429751f9863e16f41ac51f782d616f40d651f589fa10ec1fd51f39132205a3cfc8690f3d218643a8860a3e31a7c36751efa3de38443178b96a3df18ac31a8b92a3db13f41fd51eb89fe47a63aa87688ff3221c3fc48239132208a8f3c7a910791e4e3c9881aa3cb464c41e4827908a209a412c7911049478e3fe88390f7520ae3fc8887105547863e9887f0f551dee3ab877aa3bf1fe44438856a3bb1adc1718760a3b717dc31c51d98fa621fc4474897912e22643e751d783a6086a8eac5ad0be5474e0e98633030207da8e8c5490e29473e2aa855b0cd547362a4854b0cd5472e3ca8892a393024430291bea38f16cc38a51a585ca46928e2c7510a2e19143b751b585c246d28e1c2b704f547060b6816f05a946fe0e981f8a37b08cc8ddc22d16b146e61e384eca36f1d5431a876aa32f1d3c8cb51b58e9e13ec35b8760a367466c18751b18fda1ea644687a8a35f05f40fa51ad8fda1f4644687d0a3570c8419184eca3530f7c27651a784aa46828d2c4fb0c1e1d8a8d1c23b2343074c16a519f826a13ec09f519d81de04ba8cdd1930fd9466611c827aa32f13ec3b048498b1a0cda3f9c7b30ce722143df46718ce2154c33947978f2e1fca3c1c7831092151a8cac86d113d1f2644c87c8a327223444551919132225a8c7c89711321faa3cac7950f5d463604d809d16d1462e21291898a1e14ba299c3c507f114c629984c50a61) (ReplayFast.packedGroup 6 0x4f8630a8af4a7bf1e4444e53dd8fca22829edc6ef0ee54f66089827aa7af0bd49eac6e30ee54f4e11c87e0a7a34f341eb47a18f4204b29e7c3d9279b20443d653cb904e22829e4c5b926691fa63f48892a78f0f2c27653c5912220441ec47a18f521e829e1c19904314f060359216a77f15f49bf51a5873246929dec5a903294eee0718246a7731c7c2a1536380ca4d8a9dbc21501914ed6185877ca767146c3be53b180ce4cba9d7c591073621a29d6c24902f14e762c8939c900315f440053ab85aa4ea63518246a74f0e2419b53a58ae24dfa9d1c591008e0ce291ec08724794e862ff81dca73f156c2a586d4a6f715c42cb868126f64dfa9cec047066d11f623e847709d94e6e1ed84eca7330fb48d45397870e21a21a2c5970cfe10141a253958b060e7443452cd808a4b12434c04110d1202e1ec88111015168e2d192cca72701ac90e53898b5e4e229c8c3c50c054e3e11d8296a71b018c97e538b8a7e11229c4c39125694e1e995807ca70b1a1c1b385caa70701443f99340a643117429f84c0868b4c841a25381864e477c2e5537f80560794930537d8a9248529bdc7b510ae172a9bcc7ff0f1a05e29bbc0590b524b329bac05d074a01f29b9c0330ae24dc498e87f70ff219cc42b8195044e172a9b8c37726d94dbe01c81fca6db15f493091e326390d560308354a6d7018490e5369802e041a9a2c39300f92006019880102f1100e2ce934487fb0ff426e8402a5d719cc97e92e5002e4baa9b3c5a900b20814202920ca5fb16a402c867325fa06529b2c62f0d294d8e10a93618b6e48229afc303052d4d7622c86a701d94c5e02b9316a6b73fe40699096a0af118c82b408583e217ec042535985f20c4a9abc52d0fc620f29aac14304e14d4e0ed85668b8f11943784085810a0772194c32923be171a918c5b324614d4628e8540a69f147427e8540a69b0c1416a534b89fe1daa9a4c5890c6d4d1e2da91fca5db15bc97653458ade1a1c2e588550ce64a0a1fbc3f709d949260169248a687056c68253418406065299fc03b267b160c19a533b8076018403e45d1847a03b22e7d2d9068d150e2e885430b9d4ce642a85c6a667018490b51a580c2469298fc24501d94c662918154a6270f1c04752ff859e0a72964c0030f894a9e42b87f926394a362cd8344a507014410192758b3a065292dc7210b91494696b92e4a4930f4492d52478e9a1a7c3a5520da41a4a0a918d1cf0e25483640387c7032947762de8356a34b16bc1ab489981c24a9a446d1ab263d125e2d98496910b16ec946487f807a4cca43bc59d24e921b60b5920c90d30c7499c485386d64c62428c67d2625213e18e92c8909b016497f429b862e0a6a422c1612461210e3a792469073145492448378836494209fc135027d05d60b0817482f705840bd417382c205ca0bcc16102f1050609a8140827704d409d413d826a04f2195c3150655064e0b18192868f0c5c1a3419582c606523b8c7510ee11dde3a887768ee71d443b9476f8ea21dba41ac74f23491fd63a791dc8ec31d3c3b04349862e0d223b1c74f0ec51dd63a8877486530ddc19447898fea1e223d8c7f50f611e963fa87a48fcb21143f24813908a210a3f4c84510251e2e3f4878a800720e4001480590722012408c86d10211e76436879c8fa721fc3e947e3911a1f8a3ccc88d0f31203e446880e8fcf22643f34081913202023ebc8990fad20ce434887688a7221422943c3910a0f0a2a3c8530a8d20c64288546905f213c2a34821909a151a26bc83709ad202e41984d68fcf20bc26b47e5906a135a3f1c83109ad114e41084528787202c1e142c78fce0b1a3cdc7e5058d1e663f182c681031e6404047898f360202001c78900051e2e3c58002a61f156c31c405380a64c3a972c05925c9221e1b68886a56b0c7c95a52ab82d24aaa0bbc57702ed11ee191847aa50701649415267805e499a91ec32124791da63aa87688f0f0c743c3435380d60d4a912c31d244948ce18e92328d571d6435541dd82da07723bcc7570ef11df63ab877c8eff1d5c3bf43cb86420f2a0c6c16903190cce18e833286730c7419c46038eb6180a3b3c7550ecd1d963aa876486af0c7c1ab424782de091a22dc32308b51dae3aa876aa32f0ba48cb4335863a0cd2198c31d066112362dc848ca49f0c1492740bb8eae02ea8fbc06d23ed488618e9220a36f140c8db533987d20cd2968c2cf05960a521a1c59b062e4b441a1532586ee4c9299bc69f0e394c8e14592b6832f16740b19323032d4cd60309214865300c419453338286040400b80b0a6630184997c5b524294bb62cc9323258148a62fb86368f7f166c3df922925590fce2c483f2a3470c048d147af8f5e0b1c42287e69003092408347c78fd21f1a3dfc163062e1efc400819725da0d1a996c05b00f94cae00380c8a4eb058c102868124e94ca693985caa46b147c91a53278b6617dc2b35325806249548ef8328a64749cc2e65321a59e172a959c5b925650ca618a856f06514c5e18b9316a63f495c27680e908b54c7618a8328a6371cfc25f429182c6065a0d6c06902d60a440d653198ada1c9c956531788c60d1a966c16325994c5603391fca57715bc2cb86810b9547e60f882d4891701b48fc44858916121291cc06b2575123618f806b091a0d5a43ac5112471219e43a8866a627)) (q (ReplayFast.packedGroup 6 0x9540fd55758e0e159aab3d5671bd955a62239294aacf313cab4951f2acd55ce04f9571883e50ca9c8c1d7272155be3b1956d85da46caab5c797061d55a61148bb4aacf08cc64c5565815e07e2ab1c0af237d558637e93b4aabf190c05d555d8cca1a4aaadc30305a955660be951304dd510e3069442aaaf06140e6555583b24f0aaa9c4fb28cd5546a7b8692aa9f0cb42c9554d8466384aaa5c83509f6472ca3355498ace55040d38294aa8f08eca075545859e07eaaa1c25b03f5550637b87010acd54fe0a18268a6bf08ec9af553d82fa0732a9dc18b2a73074c0fb54f78cbe198c2b348758ea221d213fc36104fd0d161b38344a99f1674a67549f85ba527aa50c2e529414dc60199370a70b166c9c2440386e6100aa13c2f7284d53d62b694f6a90315eca7a5475883652029f7c50328e94db617093eea68300cc9b6445380a24d0209bc31b08a5020609b80808f1304dc3c443c386320f0aa86c2e529494f6e17a93daa77b0ba4a8653a780b24ef2959c045274d0a6e18f92b280af015c14d52a78b164a9aa7ec25f29f954de2c694faa67f141c3b351dd874a4cfa036c06d23b94aae02392aaa64f0bfc92193270ef954d61848669033a475aa99c4f1085a14baa52c4f9294954c627a82e1095a14b48f3948ea8170ba427d87a9232604fca059196a547066495153db8a2a4f6aa97c51b060a1df2a96c4fd087e1502a82c4f92a0954ae288852caa53548c2b38759047e4682a93c1d30eae0c2433291a12a4b08f4a035523833a198c8eb55218a1a13d4296551f8cca02eaa8ece3709d9546e2508530aa3314b4a8bd2370ee54f0e18093c2a76b148c9da55158d921d92a89c2cf2a2305f40fb54078436087c0419406aa1f0abc0be93e9a7d2503aa86c4fb0281542e165862f03f13fce2308ff2aa130114a0f55078c6a1da2a82c09d0281540e23387e2a5f31be497c55018616148c05d877d0cc24be298cc30b26314a9e01f81f303190fc61f083f109d9173e2c394b684ff166c013856f04fe4ab425385cf263909fe01392a684fb09fc15e827ca9ff17d432c54fd81c64ea293ac04d24e920063da8800a9f7011419c536b874a4daa913c05d244d35a625784ad094e35a2a7cc5f70b6a19aaa7bc5990e421732a7ac24b02f153ce25b874a868b01641a254f18ff2537aa77c005242953b64249214a6534ca40ca54eb8e4e1732a74c7050acd539e2b7837710ed483602c920ca50f16a402c8673250e0652a72c0330afa4982a71c62f01654a1600a9284a41b16a490654e183fe0652a6fc56f064d52d61c394b4a9bb0e1ca6c51fba3f61d8aa6dd1e50ec553661f39220a9af16cc33754d5806e040aa60c58d2981534e3f99260a9a300d405954cf8ad6172aa66c4fb05d21d8aa65c4fb0ec553263d888950ec5531e37d848ea3c700cc2be91e3277d52be2c4803b073e52ba8f1d1e3064d53161cb8492a5df17dc97754c38d821d9aa60c39b0661480e9018638a97f1fcc0ca54878086521a97ac58925e952f62ad863ea977016443b52f587ce4bd2a5cc04f068d52de2fb9276a96b1624a5754b38b321c942e654b18b120e6ca57c3e7066952b62a9863ea957319c07b8aba94b7296c04e8b52a9531a34222486390c61ff4193486b900a21aaa53c079033e072aa52c0a10281186e30d86270acd528e191831f0921528620d84f1014205049e69480a93f13cca4ed1b30ec5526e2908703023e124aa4cc5070ece47a4360947ea92f17ac37f834b0cc606742df549585da09dc18794938fb61fbaa48c75b0bfa13b2a47c4f527dd523608b811d0041522e2888751026a13d43f1548989861252a43c26728a952160ec821ea9070c7419083f8a90313c4a19547f8c4a18642b3547d8d8a1b342b3547b8a224f5491b852ca8f314342888d38a8ef15542a486d4a8eb18ac200547389ea519a9eac2f527a951c627a946723ce14b2a37c4270a1e51b627a946728d7479c297546981560522271c4e709c6124aa33c2e501360502a32c44907f9518e8898f4906c644ba97ac68b25e951861ba83731ec5517e88c8f3707024492a2ec1990439516e2fc83caa8b348f427654578a0e47a2a2ac58f0319514e18494018df6088628f877c843b0884165821c908713c4a008842a8a318ac1fc544f83320a62a26c66528970c243bf544989e61fd2a23c4db0925511628f9242a81703bca05544389ee1d8aa20c0e50d4a116aa1fc87d232d50f637e877ca877191c3b854398332086aa1bc58f0b161daa9eac51127a950d627b8842a8670ef41ec54318d921d9aa17c1a5254550b6314861d0acd504628a9410a8570bc43b954138a2e504aa14d3cb08e522064098880a84f191c3ba5425847609b2a11c4e307fd508632090f6a83f162419b472b8b821caaa0ec19f0525506e27f8766a833063c13c51d985c647643b0541789fe500aa0ad1910ee94f960b893e4a82719143ba54118dc21dcaa07c17d04d550363fa8a84a8171ab41365409877a104aa03c0650041501635b8c5ca80718b48f454019126204c29453ff84ca19029fec49f0a614fee2d98712a7f316e41a853f78a2e0ef49f553f58c0a07e29f9c6570ee94fc637186ef1c054fbe07b813ea3b3476412853eda3261fd29f5c7751036104a9f4c2cf03ed4f9e16581f6a7cb02440fe53e38a2e4f5a8c2c6e32309) (q (ReplayFast.packedGroup 6 0x5748d780af2c720b744b582f1061e1fac3f6919123261d8c26284f70ee6333c3718da692d75684b1c815d03a646bc054817d12d60bb416e91b32b2d25ae4b7896b2a4e33e2b24c1d32b2f07d40fb80af2b2d591e05481f4ac8b042c0aa56438186374214bc703023e0a5ab20c07100ee071c2f78d70ac7f46bcb1ec2cf04d158ee2578de8a67313dc1e987628ddb1ba43768783267158ae11d95f723461d64b1556398602074c0be82a1033207dc8eb8689038958de176830eac6b467c8cb95bf81de56fa93ed27d0d7d21b6291830b10d958ce167826eac630b743b0562f8e1e1e02b16c6c9267d54fea9f82d4a8771a5c2f784428ee31b8ca1d420984121dc2b15c23b23460c043ad9548ac5316cc38e562781963ca2b12c17d03f9588eab88dd2ac431b2c0c28270ac3f05f4b0ec62f03f9540605d865d2a01586e20f8dccac3310c46cd5617a3560422b0ac18304d157761848669043616ecac0486d90da5774ac056138c561da2b08c62f03ed583e16d9504a7e7145c9f9560d95da54146d354bf80aa52fab05c5f10e995826ab588a2aa4b0b241679524ac0f4e74b02c4db09ce1002b01c5ed0d2558060b795c6abff1d8c8e593bcabfb464c3d484fb23934ef48e48762abf718bc94555f98eb6075c16a55f783161b2c13555f58c861a52ae0c0af2b8157ce36d93b496172c2caa98a78abe3108c19e840eabdf17b40be81c4858b073c0fb4209858a082413c55e5847a4682aefc4fb05d2503c09f55cf818e573a3f4d4350fd255caa34c0ff28d156c60e2805f0399559e03280c8a81f472c8cb53559542541466749f194f254145fb4929887a4d9244cd28f000a4a6212acded2ace095444c95e51252568c9aa815d13e202ec330830b0eae0b54a9f81d72382148c9da940f0d3e56c431495a6ab631b3caef553f83da54fa4f8c0bb0cc2197411f82cf06161d5c8e095b12bde4a142b3801b13e2032480155b1859e198432e823f06161d5c8e08523028e46ac2b3942d031607da9aac30b0eae4704291923b0176057432e866126aa577c3659501003e56c29aac30b24761d5c8e082cf047a56c4365818b26aa57baad8d3b50df602ec330865d0616148c94295b102460552af7c629031607eaad8c0bb0cc21974a8092852b6151660a380af28b157b628484ecabd71b3c13654a781924c62494d5a3060a08ec3ab91c105aa07540ae823b045224a42f7817d294e09a4af4c0fd01fe0082af3c09d102255c2af2c8992a3e37b2ab9c4f70c2a55ca44cc8992bad578e2fb81f6abc30b3c12d81f4abbf09ac136818b028a46ac2b3486d835a21b40329318a613152498455dda6c621b40348154abb7044c09755d78466575aaecc6332a9d575e1148c22abab0b3c9a955d3833601e40e455d1859e09aaae7c0c5004122666f6956704aa2264ac555cd847e1aaa91dc23f0d8648eaae5c40107360ffaae4c4f709f62afa44cc899017548d637d9234ab8f08f4010489991320c243ab95c70c665722ae3c6670cd2571aae4c15d03a6141405791a103f6096c0a455c786121d5c8d39583846628c296dc6670cd20c243ab91a7a342470411f85669133199c0e995830c6e161c0c5827125b607d212ad5671bda095444c91a72a3e570aae2c5e10d35570e5a4822517b5532617384fb2992554aae0c505029156fe356826eaaeb1e8c098470d8e1a55d2adec19b018e0872addd59b000a00ec8fe83b6ab7301041dc5353a3824d4c16a51a79bda559c12a8899234d568e114822d161555ee66d80c31791469e1168b7e9133568c8d380bb132e266c314861d2a0222628d3d5a30176265c4cd91a726320574abd87570616561c0ea8661276a0a2c0be81fd25f602a4aac948d256d469e8d395b78bde1a6a8d3d1a706161d5cac381d50192019402d868d2b5305f40e355a3ab52568aadac5eb0d3156a6ad480baab63006c06455a9ab62226633086650d161a243ab830b276a4704ad4931905160d640d6817d038e01e4ada83af09064adc44c8122ab6b0a2c30e831d109e50b444c8705024556a618593b50cc2199434486292b524d8c0be81c700f203240448083235d56ce11f82d4ab63198434586890eae0c2c9da91c10de61ce4a1695af863a0c7c1d755ad95ae54146c85545aa8a09baad5c2d52382075c2b355a98eae08ec38382d503aa075c94280c8ab4f062c0fe49f193e2030c49455a5a3564a22ad1d1a72b4308a460751a78eae0c240e991a703ed567e02d9298ab2b010419c558f802e048a12ad58f04aa55f669d823116910956ac7835b2afa0abc12a95950c465622acec6a50acd565669d82551a1a10c45ed8d3b1a36111c32491610bee535c9da42559a76346c21483090eae468411f82552346077c4cb899b2b2a56741f78446ab3b425c9a093b5017644642c48496aafb563cabe8d3b1a1a10c469d95691a19566e1dc83af00c247f2accc05b2631563eac7958b0c0a564616e8757045208cc61182a1061233ccaca82ed01220c3c3f687a923264ef43b184f72b21565e302876309ee3642acac1d3234e07d2ac9c0af02b956466d280af15d5563eac1958aab1b02240ee558b846608b45c95589a76a535c05d558783ee561612a82d4ab0708a41198c2302fa54e2ac0c5230ef155fe35f8873105d55f60ae957b8a0a02bc0a4826103f955e63348566aaef) (ReplayFast.packedGroup 6 0x934b488c272a3e38643a882f52dd55bfe5cb82311c215bf61528aef04ba095464e80f71f6e21fc81956f5849a5bae0f087e0a8ab00e4a2a4b0b9616384ab71d6eb2dcd5b660cc92d1289e052c9e156d185ea1bbc94893da9933190c36d876e9617095464c96d119320ac415296d9044a2c2a901c5872405326615882a519325b6612a8a65166e2c845ca82e12dce03dc11c86b72d553266b6c951f19325b8c1188aeaadc7554c3d8889509f61fd41188e0eadb30954b718a8f193e326c61f95532db21e9ab71c2e72dea5a945788aa12dc62bb2b7dccf91c2e5be611c86b72def03dc12856f5aaa61ec444a91b51bd1579eaf38890ade7181434d558b89f6562c70756f182e2093a64cc255151e2c84aa58c98addf16140fe56ed81ee04eab75c7b1112a46d2585cc250d6e2c2ab74c4fb184a562eac591b4adcf13ec9b656e58fda58dab71c2f52dc31adcb6f93e315995b7e11c889b113a1f443ed879104a209ec0938728adbb4db43d587b10fa62254126876302e218140fb56dbacda472ca2156d9a3224f8c63c51c985d213ec3d3888923915b5e35b9102adab0bd4a0956d38f561f4c12656d1976a089459056aba3c20942b4ac011294d570e61f8aa1232e13ecac5c8930f2a4db28ecc23909f64762abec019001602caabcd6951725507617894129337199cabc48fbad9a507405a425584aa570cb55958b2da255f499f86cd0d8a515cb0988fb0eaa0c1c8e0850728fe53dc0ce85d7133608740a492bf0e36060c0e356d1ab160572b67c26d008609aab0dc1532356573a950d2a12c363692b66c00f000a02d2b13cfb72c4e400ab65c01b001a02c2b63c2fb2cc558eeb1d8d5ead8313840aa5645ac8a04b2b5fc1d9014a4c4a3afc0b50291078e0f1875ead575aac150958b2d8e570c12a957d2a3e5b0412a96bf16922cdc5cc8b9516e60b74b64c2f10a2e0c3c8c793d6ad8f0abcb55558b85565aaaa17c11b285d55f6ac5957cad875b0c68d56c58b0e18e2b61c7e91a195b065cb822d1a7d5aaeb55825516fe5afe1168d26ad7b58243ba499bad7603fcb5e48fb933608b447d56bd81fa573ca42821d03520082b5dc16d02d6086ab5cc07903955ade2c58638ad6b067410e56b38c861dbab58c6ef0eed552611d86cb0d865522974c75b25d15abe2a98638ad5b046c08a8020ad5754ecae156a98bd21122ad9c7592b655a9e01e803f04e15a965768aa10dc62bc294fd29f14ca02745b253a181124e82b51d1c12d43141ca2b96170bee02ea30fc5030ed2187cb0b529f81364a7ab4fc0bd2c89570e12a95c302ae568ab4ed59900f951a62829468ad371ea4a3355c3ab860aac0ae56998d3e474436753d98dca4f629e5d3cb08dd5a5e22b84ecac2b03fcb0a429786060a5aa1ec30528795a0e134858f04d9570e12a96832b4522360a7888c92d70c0c4b5555b8476556aad1d5a32b855a0e0ab9682ad2b10a45b95693838a073402f9208ad2308945cb420985e646443eb82090fc15a3e2908154ad1b0bcc3f0568b8a2647cc41196898826134c23956878bd61d32b41ce1302b9466e8cd9196ad03148408f8154abaf0bcc17b8cf8ab6316ec38a540f8bda1a6a585cc2714f2503c585425d972e026c577425584aa59f412e933eab07042c0974d3b814656c4010425dacfa0954aeb825d060e47e212ec25502fa575ca9c86350c4218b40e981f50eaa59f48d186cd0d8a1b24b3d8d3b060e4704ac1825c9a77266c4cb8d3d1a1a34ec65a8567086254d40ce8d41038a1b8c2ee85ad08964592aebd6812bae5a0ab42c52323555a0eb40967b17b608ac69d56518b565942b40c2552cfa59fe3169456acfb59ec0ae55a5a3620c3aa9fd45702b949760a7811b022a5692133c51727d509763aa850704ba18840e996772bca573c92e947d0352086212ec2672a7e0b3c12e81f684cf07f41338148ac2f1d549da80bb0a4616ccb0b567b8556384a9f3d3e7062559e61798770a3f31d54283933f28ae099412c91f9029159de0c49646aceb155c2ae866aace70bfc18956718c5a1a4ab37c09d027959b61749504acd30ba48cf425584aa349c17e9668acd7115437a86c32b9959a6b3182551a4d599e28f944aaccb0d8479c566385560c4aafec2e92bf9598611d8292ab330174acc565f82865562b1ac2e92c6959760928e52abff0ba427d95feacb7049c77741ef83de0b52b2cc0d5019e3de2b2bc0cf1ca1538ea7181f4acab22248c893daaca7175c2b356518b5a1e02b1fc037006a58fab27c2d509d6023ab26c10304d1592e17b94109b9b195c6e647a185d21e848cf564984b60b52ad0c7d70f4d565e07684e905a956460c480ff04d14976054925caa9b0174091553b85f60c4aa92c18b27d150760048122a6c3069c10d525d8286028cae382689c270bf41894a3b86b6173251bc05f26c125ae08d941c84ab0c344b582550466384212ac25505e228dc16e815d236605f4b244255946e074c4b5825502fa07dc30282332b22384a12ac24904aa28dc0e9896b02ba05f40fb91af015e02a492e857f0c6e1d6c2ae855f0bee54948d083092a9928deaeb896bab42074c4b58a37147625bc0be81f70c3a0c1ca945527860e46824b7c6292a7525aead081d302ba092416e817d235e02a44b582af0bda497412a82f1236605f4acb496bab42074c0be81f70c0a)))) (q (q (ReplayFast.packedGroup 6 0x95405680a70c5e5b440e781ed0f5e1adcb6d87e1047255ec07b95db0c823fb40a5959f2042071c77581290e55576e08086d32d291f5625395da89970b8409a87cf0faa1f843ca84cb26d95bd607b82e1026a5b4c12684cb0f355bb629193b50d4e4c9ab6ed6dd23c347849b656e9add2073cb7187af85c204d46128cf526da0bcc11c87aeadd313ec0fa96e185aa05c411b96d385c203dcb69936cadbb0b8461296f917915b6e17082bd2ded5b468e082d503ee326c35381810acd383e1708cf32df2383ab5ec2e92db55aae01e8100ac4702b40fa529f85fe5c1a100c20102b936aeafe87ec84131aa422b824684030824100808105f64a7c3aa8255193e2bc417081d305aa08dc07b96ab1b5613e404e95050f5a1eac40887d3049a05c4a9c86052c455aae1708635236e07e435680912d554a7e12a8c9f1c322bc40e980f72dfa4a7c67c56b1854e4d62b52c5ed2ce159e61218294849f08e4127560d83320c048eb55d785e25af2ae1c4590d5556b617a8f850dde044c94854958472525299bc74b266e1d32ac5d3eb01b2036c7665579a02250660678f52a7d73f5406a8f52841308240ae53559ea64a86822812520ed47263ac824505a936162ac855f0cd5326e2b0801f048d225e00b80090165223e00b80b28413020410082fb03a609541048a8f2e122bb4b7e8aa12d4a0bd411c889715de1d5416a888f15d6541c55f8431159a145cb6a8645077a22749f587db017a506244bc2f505c65b82104c255190a0204100820905f6074c3aa82d52dfa541c11b970705c2326cb0696ed26aa1b8c04882f501ee4db40fa84c502e21dcc44b824c99370954040820104120bec0e9875505aa223cb7e9507046e5c1c64d488f85f65c1c316888e99371eac3e987ad10221e9c8c882e119364a84abc8d85013a03dc8e4824d0c0a05c4a9c557985ea145cb6a87730dc6383a8e4c2f51b0a373c27c86e307b213343b94c9b8f561f4c3d6881105c2333c04e80f7049a05c4a9c86052e25223ea9c876503021a8c36a420984aa082464e888f2e12326a447d1c9232231e428b93e3111e30fa9f2c2e12dd9326611c80f70499223e17d8199054a5b6464c91d68413074cb8496fd111e08e407b82091bd5223e4478cf4a53f08e4104519f85ae23e27f5c2e12b593e1628a96b09ba71b843944dcd8bde1a4a635c5f12439308ead2936c91ef05a40b581c4840305743b8808105fa0804b8396fd2bae23dc53c8af12d4a2b3406186570a2e1ddc44f879313e2541c55f49f1877a107c20948f781025bf417e82012e0e077c1708c6b11ee30a467c8dd31b5608e407b80c32a0a13e404e83bd083e1eb43d5879d10221f4c06e83d7049a01dc9a048f785c223dc5e48c25180627c411c80f72dea1eac61187d30c5a0944356876491ef0b843aa825511ee18b48f4876509de1ab4082947701ee4db43d587d304a2094c11b823902e257e416a8cdb2af64a3c33a81d50cae5c0c7f548f78ce24a8422388f722c131aea83808094cb05fc05681fc91ef23dc6118645180523de3238dcc840308043b8c2551909097608996d084130b8427d96dc84030bf418996fd0562575c1008aef14f22bc45508aed2d4a1d3c17186b704725b7c3b984c509a21d84104888884030204b7e95d705fa0c4c158813505c21dc4100825d111e23dc11c8a650f4e1f3c4449505236a36a431780f702764f94126425d9c2a30946e784fb26da1e9c8c893f284031dc43a882e1026a575c12a8c6b04ba223c47b889b113a08e437187990fb6080413c4c6b984a2e4e1158e0e8ee303dc3b84a658ea21b8c10448f7add2309a447d6e319ed1dc61708e192df647848cf425d85c2575c12e958b2dd213ec35b87f52b86223c3b887d32df5097670c8c2719ee59e4708408198d60974b80808104aa23dc5908a652a3e187cabc929f016e111c07b81051f090206040815c91f30bc418748f58fd64644a08408184aa31ac590825d2e025bf459b8a65173208e417d82e111f223d4b848b950dc62dcc28b96f51726584c94f8b652dda0ef420f8080adeb145c37182f505c2390444d96df0f521ab49b684ef0ecd4b2618b92c8a7df0c7419096cb27dd52962238fd4a8ab10f4adb543b838a51540e54c6b98d60572a0cd41904313906322876e98d731ac56b408185ea1e9c3d691910fae1e743bb827904f6190c0c78055021a087410d85a3017a073c3e080dd010201d43c24c6b81360b9412e970104aa5c34a8f9613016e39046358c9f2e125bf4a5284f9193630fc3d387ad0dc60bd48c8881118f2145cab887770c0a190ca1d86929c83584ca8f809b05ca5bb43d687ab10221f4cb7e8e4101ee026c172970f2e260bd46f64e4181363904b7e82e50136584cb7687ab0fa61eb440887a701ee026c17281352e1e5c4c11c96f4ae27333c66d971189f255c2b87c60503ce1d943568252ae1b08c46f3570ba3c204eab55d6ab02755c2617d970785620c4ab17c3052c5d5c162d78566ade31ab4b785703800a0322b40c3032d015c065bf8225181d1e6e3e9879aabaf575c5e482f518515bfe3d7813aadfb0bf41528312a593016496493a6add717c40e553a1a7424f0ab48c6430c0a1a4a9d0c2cf2545097612e815c961708449d0425d9616097457796fd19ee5bfc12a8c9d04720b8409a8b9701ee04ec3d387ab0fa6) (ReplayFast.packedGroup 6 0x4cd487257b788924552bdacb810c2a364a270c4e10a81354e219842f1aa55dce28897729117222c19557b380ee3d72aa2c17d2a8955de1679576af6313ec29491e5232d5ebe11c825caf5b144416e82f12f5755ac29757a985ba54acab5d56b108d5e9e43e9630af4b1b243b557a3895a14c2bd0c30f2f3f5c7c3f8579d861a5cb2bcdc5af06a15e6692288f8af2f0b5c18757958a1a127c296579385ee5462b6cc2a52db159be27c966eabdf0abcaf7427f809e09faae4c4f32b914fce17b93f2a90300bca40548f85c2523aae1c2452b855e4601290968f7f01643df53738b3a4dca975c06325d5501eb5d9406a3f713cc8fd578f8956340abc6c2f5177d5dfe16d977eaa4b1604a9254158a225054296435789020d5abc5c2f105de0bb45e857899e5e0dcc7aa5787895a12845c65785802e040abc1c4f309ea234abc0d50d16555dfead28140aefb163419c577ba39650d2bbccba52cda29b2762c0cf019a034c7624ebf81b6036475f435780d60d5abbbc00f000a02c2bbac5bd0acd56561fa9594aeb75d64797975b1ea95c9eb9388a0aee7545c2975415a82a20eabb8c22516a15dbe288942aaedb08a41168b12aed70b24135576981ca040abaec1692eb95d9e283876aaecb0bc443a576380ee04c2bb0c37b22215cbe056972f07f95d7e16d8140aeb35d6488d836322715d760b681f6aeb70d8479d575986de0dec884575789e23422baac4f3142d5a9e2c5863e8e375a9c38d5683abd25804b414e378eaa141c16a82590ed5389671b80d51c495d4e2b794baaea3160c19b574f89e634b269ac6e30dde34d2ba6c4f509e22aeab97c0472e5d5d2e3718a9eae9313c44eb5747a8fa1daaa8cc5112a3152f62a694bcae8b5804136826b02d257a21fcc50507f15cee0b4973aae8715442af863ea95b1524a56574189e613d42788ac4ae7f13cc27a8adcae7b34445a6950d155d5cee0b581c2ae731ea4a865737a25a45341b78f46ae6b162419855958b1256525a9c3d516a55cce16e830ea69b1d5c11d934cae63052c076572f80820114aa24d63895a12ac6b1572d8a4a0572b95c22517b15ca627984f11a25571e8e095c705a95c9e409852eae4b15542a486ceae4712b4695572189e613c46cb56838292008426d80ecabd709b434f96832bd55c7e409853090f721ec411846e9bc712842568de2ae3b12b439650018a1a11ba7d9c4a1095a34d2791d0011e46032c7d948818e522204298558f801e563ab80c5610aae1c62a65c5610a9e1b52a53d70102a91f6e17487a923264ef4a658091294d09e63ed8278ae3713e49b657198d5a1d9a140c2d505020862b8bc58f0da137ae6f586b7190951960a19464ae2b0a941558246ae270aa40cc92d127855c362c786d6ae07162c0c65701851e0b52b10c2af2c41591e0bf9646ad470c2c3ab96a2adf70c2cab0940102455be60c89652ad2b0a2c159428f851e5a52b76c03525155ba60039702ab3b46acace84ecadbb18c4b6dc6c70ec95b46ae794d68c3f1d5c8e0861ead2b039cb29c6a7048d369628b80c31b49590e2c386d6ac834bf43d953dfa7be1cb2b11c5d907693e1617a8f84ac2f03dc56b55db820a3e3a128c2d704a1379e02181f4810302041198de6ab3f03bc0b8824caaf70b5c16c8b20972709045c954e985ba1d8a9f2c6f508aa123a9e9c6ad0e854da637a86ff285949aeb669304a20b115c07682d109d93fae2dc926a9c2318bcab24e0f80e204c26d2c65713e133ce2a4858b2d25326e2aa92d297270aa49514aeb800e4da251ac2b322091f26054814881031f240404a31a326510a3e4c1571a4d1ebeb1b949304f91dc60bf96228ea7190cb06472b830207f226ac1810389132e2f19652882f07d42fb858b0c6d083604583ca84030c2c3ab91c1099647a20c8c01700220322040c15d0402020412a819103a60bfc3ab96fd23820b5464d81d32bba02ec9da86670d4e159c12391d30302005c00480b303e906460c8820101024ed4a8382ff04aa5c1cb7e886d041a29e426a862d0f5e1d940ea869f0daa060420b44d584562baa106c255190a5bf4436950704aa3fac3d587d309aa083460744d585c20bfcb7e9707276a541c31687af0eca0754356869f1c1e1b540b884178bc607f4a6881c6841b0bfcb7e9707041a0bcc5c9822b082d132e3109616882f08e417082ff0eae47049da85232a0e28c46d280f72a0a1e9c3d587d70fa64f641288dfb0d5a1c143b28631264d08361158cf28323080404096fd15ae4a7c0ef82550a4621b43958c9d146a28e46138e1519ee0b8411580f705e608e470892432c861ebc9da86431ba2073c36d84cb2dea09440b886b10d7259040c88091013a07f48f78da8832308e417980f705c204d49f287a70f5a1eac3e491f30fae1f843ce87a3041a09ec26a84cf0ea603740998191082e212c2118803262d1cae3b884fb253e5b7494f82ff0eae1cac9e954a78c0a07f29e9c4fb0e9e5ba2810c2f327a5383e07b82528e5708ac17f8757238221b4291929f04aa02449f287ab0fa6383c9218661276a197439587af03aa07b405994d1001a002400281c7294e178ca7481228f5f148c921865d276a198417f875723820b54b688c9b0c525bb2395d29f045602449f287ab0fa6383c9da86db0a46490c32e86610f221e9c27d82e90e9e0bfc3ab886d026a)) (q (ReplayFast.packedGroup 6 0x21543e097f50b3a39ac0de84df02d2126c7258e33063a011c2c897db07e6391472a839b1c9e52c49d782a1055e098415581491c921a142e4892f2ff216cc74587211d1924be342859d02c60b4c16687550eae086c3498e5b040a17d44978c2f14f630b45e5884b0dc61abca1f4e498eb60b4c27584e5059a137c7578e872ff23fac10d8ead0d26460c34082050e4230aa1f9c56b0ada3a2c75780d507120fcc71e4e459c8a0e0434385ca9c8b1d6c27584e509be3a0c74b8feb0b6a3a6474a87210d021722719ce6b1c96221c33988550f821fe4bfa97d71c6639141c0837b1cdd39162ce85cb1c8a1a1c7374e458b3a172c33b804d0eae009ca6f84311d0621dca678e9529f23a4a719ce6b1c96221c33988550f821fe4bfa859d0eb61d54722835b071e39b406a94cf004e537c7198e87079a162c0f9863e9c8b5f5c73f837b0b9a1c7c29f84c2910f0134bfa8e6b037a221c1ad838107060dec1b78e451c9639640c18185055e05f41558e491cda168c72b4e49809a397494185a31c91397618e804d24ea07fc0b494b1275e168c72d97f901aa38ca72dc75b09d6139426f8eb31d121a4c7f597e50e423ad272cd2830b46392472a8e6d1caf5fe473a4e559c9e4aaa724ce951d064ec47244e4f808e0b4cbfb4e4d8ad615b47578e9729ba3a2a725c7590eaa098c39f97169c8b168cbf648879cd6391cbfa88871c96393402697f5110e035442a85a3250649d40ff8e751c8a38c40418e4f2582395403197e325fa39b2727ce750eb61d5cbee8e789c9b5fd44438e4b10ae1fe4beb92f29c975f5c2ce85cb045649d2723c7590eaa098cb864e2d8b221d643aa8e2584c61b5a443c04d0b46221c71280db1d29389644397f52fb639ac3ac87550b6603547238e25299e53d47158e4b254e38d47168e3c9c971d643aa8e931d5e38b634393b92e2d38ae2c8875b0eaa098c0be8eaf1c7a0fd431f4e25afea39ac2ce804d05224a0c44397db0b66389493a81ff1c8e4b0406a875710aa498c35e86e50dde19c471582af02fa0aac5d182231a9538ae73581bd1c5a052c7258e2a9c5b38b4725d2a70d35391e06d8e989c4b5f6c2da80db1d05221e02685a32fea4a0cbed859d2ff6215406a8e4d0b6a16cc4438e471d1a4b040a58e56910f5f6cbfa859d250601342d197fb10aa035472685b324c60a4493a81ff1cd65f7c16987570d7a19c434588871c4a0e6c9d78e3f03f21b9437792ab055e35f2712d2831d46389472592c101064e3472c48878b3a4c5c4438e4f1cb9393693185911c9a38ec9d7939701063a7c74492fd262e018c72d57fb809a168cbed8591008e0c74bfa8e6b037a5f7c3ad84eb0eb2139426f875502d2533cbfd85b31fd63ab474494b107ce3a7c31f88532b523acc3999716aff7533c02685a32fb65ff42da97faaffb5f6c2df94dd1d59533e34294ceaff75f6c93a81ff0eae16fc33886770d16533c75857f98eb60b4c16687570b6a4ec410c8674afef4ebca5881f8afeb39ac0de8eaaafe71d643ab87130e2a1174139925093871b8475e495f93861b8c4af5251a4a21af2b82c75b0eb20c7cb8257f1863e3faabf7cbf10c8a2faabf6ce851ce23a7c2da97daafd715ac33c85c8afd3191475b4bd1979a2f1c3708bd092eb39fc1b18e2892d325ec4b486e112e95f9e24093c0afcb5f945cd8c2b0446350abf2c6811d6d5f8e3ad87572fc5393e0a58e4eafc716d433a57e182960862befc1bb1cd55f762d98674afb71d6c3ac8169063a16442b352bb9d5a4aec73957d9840a4832bebc56f0ada39dabead39d08764e8abe9c5a908a61fcca7257d180b24ca2be7c1e724c15f3601d8332af97003c1e557c983ce3e92be3c2ad2a755f16216860d23f55f0e2d585b7038d4eee12d93baaf8316742e653298b3a4ca2bdfd52b2f7b4914b1b57a985e213ccbd457b98c8e21d29bac62f0d2d4dae173860f23f54d9e27f9430a6830bfc3be5281804e15d498e488b8afa222a8d0c02f0af605ea880d1a12bf219ba845d08b22023d128edc3cd0889218e4319137221e0dc489f5101a21e0de489f508ba1163d741b19120a1170d7c1b68f368f97016410285a30f9608d2431c86322420d748aa486386760d94bde4545a2020d6c2a287370e6a43e44318045007640cc794836d21ca1234092906690c70d6c8458f2906da43942468862a1170d6c9b581bf0372439484590ad06ca16a487894af272a43fc7db81770f6619cc229932d2005440639b854522023ca49b590e50e6a43e41d2803b037242b402c85a923b6419c98b88070f8e01f402d81950406400a8edc5450e6e4404794803b26e944062a2873701aa3edc9ca80db21e1151639b873521f2151479480cf200604a40a5906690c704a483347fb825640ca35ec5a92501151639b97bf21e25ee4397910321b215e42f385ad0e3e218c87f81bf211600cc96587f70ff619cc43985f10bda06e49a090ad03be151488093670b46439402a848d20cd151633985f723b64a1c3ae90e50d7a4ec42a284532005218e39b88630e6e4364bdc934103ce218e0df908a90a30f54016886310a15efebdc872f0e6e43640df85ed21164d040ef81e703ca43fc7db83ef0c7a4cfc05b57b98e6e436439a90f90b5a0d6cbdc57bda2320d7c89b57bb806605eab04d60928555c9e288972728555ee61af83791e52) (q (ReplayFast.packedGroup 6 0x39d618f8015001a520c20c8eb91cea3a447538eab00fa09fc71454838f324d44a1fc4ff0a024f464e389e7116d4ee618f831d08820eba9d7c6d70e994e5e9cb89db0c2a23fa9cbc60d0c1e23a29c6c519092149c617d92708aef15dcbe7533989fe14642a052fd83ce5392845c1e72fa53e6e2368f9a8f331e6484552f583ca3f62979d75906da0e0c1bc910aa5970d7c1b58f30911700cc445508b863a0c7c84552c986ee3cf275cc32106463ae295dce57114d477e21b8a42a397109445d51b389fa520a4f3c9e7093a3ab6756831f06420c8c8d98eb30a6e14ec1ae8e9109d946ce8d98ead063e3a9c1af8e90a3670c7c190831d0646218c75cc53d0a7213b2756c31f063a39d420c8863063a14dc29d8e7f235512764f3831f063a1274756849b10c53ab64f3831f1d723ab41ba835d0f323d12756ceb9093a3ab45034feb86f65992756c31d0a6220f43d491931d5a59a49de9197299a00a404885790c0a0ff419587ff0f1a05dc84b96e7128a05f4aa988e89d73127418e9119063e0c7488789e706b60c741b481671e6d3a260be9633235d27be74496688f330d6c0b3449d893a281a254d77b2a19127620c849d107a1ea48c99669277a465ca6680ef01221ab4302955311e25514a47894e893b279c27d85310a5e126c254849d0a1614445088a0313de287a0b3c015001a01f20b2c16502ce1e6275ad7c702b9279e4f38527140d3ace29f85370a763a6c8d54eaf8a3a46aa293c00d0272006c4dd88830166149c4eb8eaf013a11047ea4eafad7a282a750c31f063a11042f783ae9d1708ec14f940a93df0c7c19194c693cf149c4dd84fb13de279c4eb852713760c7441e87a923264ef4a6680910c0a0ff421e8a0b2a963a2a4f3c9e71d4220f4756c7a923264ef41ea94cc9d43149c4dd84fb13df14c4297850f13de12b44fb4e99895a28fa4f7c50b13dd3a36266852e9d0702749e849e793ce3a8474c85271cea26ec17484fb140e275c4f78e830a5d279e74689bb087a3a642938e7509f6281c4f38a0b231620f43d484fb02720c749b6815d21b20ab44a74ea186420c74285852709f61364750852f107a464ca6686050f524ef404884011d4702744eb4ea18a4e39d45034e8d8a4e3a324f7c31f06461434287851113de27fc25b94c69d33149c74c8e8c9d1713ec7508e8b0a5d3a8641e88f1141657f411589209d330c742938e75140e26ec74c849b075214c479b883d0f5203549de4e9994220c7489085271cea12b45034e759d1a14f473a4e8d863a446273cc0ef2cd1220e21d88828a4f26ec2938e79140d149e293841b13cd149e29384fb1d3220f47464e9988323a6274fc1e911d13a668c994cd063a1ea49de80910c0a0ff4749c427139d3a3624d852d1d17143c4f345278a4e39e600681390036106444180b3063a275c04e8e8b1f7d149e2938a06910713f473c452788320c742938e8d107a1ea48c98e93277a5334048860507fa275a293c419063a0c7c1d785c107620c8c28585271d32528c247810b0db63a742f5807102621e94441872d14213a7621b8a0a9d33143c28689ee9d2b12b45084e9385d21ea48c9933927793a3627d8e8d0a5910b674989cf085a27ca749c41b084a276a746c419063a0c7c1d784ad142217ac505918b13cd3a2e1e883cf2bfd3a268e594cc9d0f1ab407795de9d0b1d5c28d91aa9d0720f43d495049cf30c8418e948307f639de30280912bfd39d618e8e7f0a7246aa738c43d2b5d39be39e86d09cdb00d4adc43298b320ddc2b78725065139762fb85fb043d396e2a485530c7539662b885ca9caf0b9c30784f30ec5395601d92c49c9f0f448f14e4d80664c72725c6ff091d392617491b32999391e2178dac9c8b3adc2028e909c7f12b4bd4467b8cf64c0a71dc04d265138ce90597f884c34b2c8ef82609c5b16dc33a4e2b880e39426bcc7590eae16ec14487149ab73aac3908eba9ab3356432486571af135666ad86471ab138963a084c2925f058c96448878bea19e430b45918eb61d6418f977487e713ccbd64047808e06bc7354047808e39921c3c7590eae1ce41c34047afbe011c71443878b7211fc38942618e4e4952023ce6b1c8e5fd4443867310aa011c1b78261299e03542ce875b0eaa5f5c2e58677070e53d471e83f31d5d0e1ebfa88870ce62154023836f0b3a172c33b92ad0e3e0134735826110ee533c3e280d5100a1af422e8757070e164438b85b305424aec9538e3a8b231d6c3aa91831c7e0fce0f996b6870f1d6c3ab866b2fe63ad2130ce6b2fea221c3e2867310aa011c1b78e2d100a1af422e80d5299e09844298e3d1c560fca130d7f509d6139426f84e904c216441c38e9d254e54722c8c71f2fb60cecbfa8e6b037a1d5c150817d1c561c5c2b687210b7e4e148c192f51d310e1e72a8387270a15b471e83f3a54e3aba1c3ce93254e38d2130d7f51cd64ab42a1856d0d0e3a847158e551d2d011e443867310aa1f043fc97f50b3a39ac3ac8755008e09841c385911c4a5f6c2c8831d0eb613ac27284df02d239142b68e4d1d163a841c086871fd6150c3928eb884c309841c3ce472fae0fcc1c38e770e4e39c21f9c59d2f8217241c1837b0d025fb21c3c37b25e5098620c82611c5a3932130ce2d0b3a0984a6e94d91d163a141ad94ea84c34e741ad8387299e3a1a023c8870ce6) (ReplayFast.packedGroup 6 0x59d4c0f87690c3e3a14b3a875713f6126c29189d7140e267cbfd96b7272e280e223915e933f14c441e91932d0a267c2818a032946234a501d81b13ce4aea4ebd675306227ea4cfc531107a1ea44cf88f1140654344eb4a03845e232a4cfc8b511c254344c14769acea3a14b42855d0a9e267c31d461f82ae3a142ae854f28a2187c8f58a030c75187e3b49675140e2594742815728a20bfc2ae854f0c3e18ec3b294cb088e0aac87554738a1e14aa3b4c9fb1d0a055ca2886050ed2281cb65849b063a14c441e87a928e623a422395b8a8e751cc4658611117160d646589e714855a862879470a72f4e5c52189090c22277a501c9fb0a7e280a8e5d2870f664bf2742d8352d4259d4742875723955a86b3a98351d4615942ae85570a9e5a8431b866f2cea148c3ab832328b246fac1ac9fb1d6659d42ae85570cde05740e983090eae007c2b0983385aa5c5418958318a765a12516c9690dc61b94516582b808e07daa30c31f063a446489b836122b5477ea30945e827b03bc048813c9f330ad4a2142e585ca07a40a049fba3be2304c158f990a4e281c2ae855713ce60c4337967513f651bc484968507da0fac8df5831b056140cb429674b05f149c503982d8a22287ac15c527088e3e62c14ca5313ce23528efc55d0aae477c335582793525d945295825808e0b4c0fb51df8a4e1d5c7cc91cb888e148cbfd4f998a4e281c18f831d13760ec41d781c11d3a43c2751c321063a141405783fa940715742a78321063a5b2c1fd83fd133f140c31c49658a12149400f801506165a144cf956128025bec0ab91cb0a06111c00d800d01662304505843714063a8c08989649d473a8c7cc51cb8a120c2cb4284ef133e558429192432802007c00a96fb26821b6c0ab8155017a472c4f389771456477c05e86430a1a1284295811310765a2c4fd51cb8c86232c46188b12396143425081130a5620ecb4588ba933f2644119830b280255842848a23133e25c428484a10a1a5a1427785650a5a211c3cb96372a3a0b6c52196a11195608e16b9636b0430aa4a27581f8a123a72c0ec44722a9606e4f388cab03322ac4f389369aa710dc6a95815863e0c74c0a946306c2605e1b78f2cb02b0c7c18e91071fd644bab32c321063a1a3434483f88a131424186951f2cc95e661ad9798b0270bbc1875739ae7220f2c08d50727dd3abe20c84ef1d5e5fa2c07c41b0a5d292646789e71491603645d89e713f525161859400915f251446d950d115d602e455948f122560263c988410a554fb69f6883cb00f20ec29845098a1226424ddc7991375600e2f7807c8a130bfc3ab801f0ac24a7cb3996fd2e2a0b54b80866505561494c018015003603240ab8508b00b13cc27889deae030bfc921877b0a3e5c02738c0c313e11426b4293b526325c042418799137614242f78e70b007157400d951f03ba6006a6597d6afff14acbfed1e7291d5fee28291aaaff3109c45d57f7855a0c4abfac42713113a4e2178e92ada708e4b6957ed853e59cabf4c4f509e222e2bf2c3a921e15f7e18882d4ad0b1d5cb4257db8c56515abebc62d0ec95f3e2818eaeaf33130c3cc577b82661e8c3f7830ea7730c8418e862f27715dd636d938ea8671074a19479b8f360932bacc62d2a7123d617888f4a6b30a7c9ac57178a0650c2b86c6c904d923d616b88f511f15ade3aa8507235546c68d8813eaccb24841148990ab7344641ea8fd4ab5f08ec14f826caa3b0b74b1b54eb84760a7c17c8292a9bf17ac34d54dd855e05f413854cfa3ce14c2a63c8b71366028447154b1af3254aaa51c9e7142d520e21389fa8af315e48d55451942e279c4604e4d85e254622bcc31d1cfe15e4a288e4d26f30d6ca414e4d863a39fc0238e6300664de47265483863e3a4418e8015001a01f44ba5451808e398c00f800d0492092c0838e52a87f0c841918ebb09d94f464f891f30f4d4ee628280af08013f3e217852e9d7358dc18782f112f53a86085812502aa02f406e4e75a46e14a2293ce751d42149a757c321063a514273aceaf0a4e39d43cc800d06420c8c00d94830a721a3c21f89b309da1d541698047138e07dc47180b50c2a027c71c4eaf8f3250fa4e7c4ff0eaa3aba293c5272962149c27f93509107146c2a0452791063a143cc93d11d72146c2a084fd0aba153c31b8a17139e3f3c29388b89f9f10a494a49cf801a006c05988bb139e183404e84311f9d3ae63ab8eb89d0b1404742523f93c250d44874883a7a2220c3cc93b90aba155c33594a313be27ec529841d247d528e9dc85270aba155c3358159299e23529e8c799298d220e3cc93b90aba153c190831d09fa46cc1fd8639015e4f444df8a431106232a9e8c799277246cc2a7855d0c720c7427e832107f602bc2ab866b27a2528c529888311a9528ea678883294627eaa67c8bb294710a491f53b98aba155c335854f277218dc21d89bf136a272c3228eb71d714ee675c855d0aae19ac9dc843b137e26d4bf489caa773528c4e789f3277227eaa51c55d0aae19aca5194c79486149c0ac88caa9475fa452989e1277318347584e75a9460c7418f8e75075e4ee421d855d0a9e3ae43aa82d3008e18dc0fb815b02b222d4465822f114d528e18e831f1cea0ebca5194b18eaa3ae2a51c31d063e39d41d7843b076a006c09c94d113ce277c04e8e431d71))))) (q (q (q (ReplayFast.packedGroup 6 0x272c4af91828abb059c87580b982b615742a7863b0aca17b41d881572f32003400d80b9298e3f522b2c55d0a9e15944eb863a8acb059c1d8831f063a44c488a915706c226cc471800d003602d4952416787620fe430288510d22059c2b248518c0a0fe434b83b10aae153c45a85f28acb238c4d98611137d0ec62ae854f063e003418e801b06b627744ef863b07620ecc2b29097036202d44c188e913b6444c4288fcc91d30fe47e881e911d1276e2b5800d003602d418f867913b623fc04f8fc129763eaa4c1c3f9063e0c74898915d222a455cba990ba8acb15742a789df0c7627744c1856491d30fe418e9117001a006c47483d5016a3f422b2c9df13ba27ea1d8c9df13ba27ec4ee89df0aca0c7418f83b1037e425c2ae854f0c76260e006831d0036515c8af80b92b72260c7ea45658aba153c4ef863b13ba0054006801b075a02d44fd87650aca54ec0648a279faa3d4c065901093f715742a7863b272e457a4efc5ef13ad21462ba885093bb056c7498a0693af0fe434c49a9877a268617b86570186099a4cfc1e71d6126560ab96ca93131e3c3b1498383d623a24b4c36707023caa323c6470c8a247230fca2d12d229343778a2687f30fe450381590c3d22be29b96b68f333ab450345798af250fa30fc3f9140e1e6427e861f087e46cc317831d06425b2c1fd4799915e22e44c488af07f2281c293855d0a9e003400d853b0a6e02cc4c1863f2356027418e87991c720f3c7184989915e0fe45038527001a006c29d85370166260c469855d0a9e18fc4538615013e38e48d54983a356238616988c3808e07d245cc8b913ce277a457c3f9139e281a3ccc5270a7e149c71a853b0ed314dc8d543f98ed20fe43cc84f1133e260a3ccc3f90ed2190c45789950a225d9443a852f1306238441d88c32d0247cc05e89f113111d7e00f800d0036141cb16967f020e1d7a3b4c769132a0c7c3cc9137063a446474d83f90c3e19dc006801b03fe055c0598fd5134254ec4d4915f0d1251848ad94c70ade5f441d989af836a42f24d4cfd5063a56e474f49a185f6007c2b081d33065267e4ca88af07f2190cba49764932b0fe4749495d885e10cc4d948b58562384a0b3c167302922be30f850907f22784457841b13fd22be457861f0a120fe44f084f10f32190c297883b107a47cc40789ff077a104c45a869b0c0a24fe0669474916b190c30f850907f227843b489ff077a22bc278852f107647cc2098799107a464c3d48689132a074ca0c81bf03ed22be30f8509115d1e6630f8509116a1e64457c50f13fd1e6630f850907f222d44f088af135e1e64345893f0832190c4ae883d108e1ea48c98797132a267c17782ed127625ec0e9982b2345267e4d7899f28ae5cccc13499fac1e23524cac9e1247e243c529950d28ae23524aec4190a5d238617882f512b9230e3a88643107620f48c891f30eea1dbc16082f1130626544c483bd2a06103245ac5110ea222bc1fc861f0d1624fc20c86432eca21d4297898305820bd441d883d12ba46448f9876f13120ef4209840d0fc602f42339681132922beb3d879987f2187c34585090f3222d418688af133e294c4f389d6915f22d43cc83f90c3e1a2c49f84190a2214bc41e87a9115e27740ab88cf14925434c008904915f22d40ab864307f2106430f868b127e21d4288852f107646443b788390db620f43d482f505ee0c7c00683230036602c05991bf115e54c445888c30a42047c24c48b58f320fe430f84190a12190c45a88e0933f27842a7800d0036515cc0080b911aa063448780a112ff3f940f38fa8927f6014a2b97e891c327744d088e1149922d63cc861f0d1610641fc85090c8612b4298883d0f52464c45a899f28ae6004bf488af26da5d9446a48b5930626bc49f84f10a2254c43fa88b528ae26a23ccc61f0d1610641fc85090c861e644cf94572fd225fa4cfc61f08320fe42848643300a25febb28a1e91c313c4bb247998f32238424d94a3133e25fa4ebc9af02ae23524cfc3f9300a187c34684190a12190c2ae8557133e26bcb848674933f144443a852f056a20ec41e919123261dbc3b086db27a525fe4d4815711a523863cc841911c222244f38956929f0bd443a48e19182055c4c847998c3e1a2ca2b88c10f32253a444d4cf291d1e661fc861f0d16515cbf484190a121e64a4787b1108e60bc2974799a8ae126c21089ff11aa256c28797fe8ed3187c284855d0aae19d22b2c2b10556532a24ec5250885108628897fe87f30fe41e6861f0a1219dc2ae8557063e0c7424e96650aca446489b915b28c2166c2b78421212e4e040138f53036219d485e81ff2fa1159624e85050c3e4ee41fc843d0c3e155c2ae85090cea055c30f868b28ae142432187690aca243c11689ae8acb13cc2928565003e003428888750a5e0bc417a883b12fe25748c887990ede4de4b0d86db2d025c4c25e4769921208b44d4449d8c3e6044a2844218ade00cc9c043f98c3e0c8418e84192f9e10841fc948313ce5fe2210c4190c3e5f3c302862f08425fe40ab8769290613cc24e87628ed3187c21097f902ae142444491910ed2109c4ff47698c8614443ba82f12fe9127616e82e711c1108630f86890c5e1064be78525093a187c2848a531212144409c8419063e0c7421089c7075e126ca3844218842603230fc9d7140e) (ReplayFast.packedGroup 6 0x398c2b883f92966215c3da842d1c52009442285091cca05ac2c88589133d14260238e631d7a3aac2b894b310ae1ed40128179049221543398599093639ac026812b0522394c13992cd008a1b4c3a18157056510b6035931087f30e1c75e83cf1d561c942cc8e6b07060df47148e9b00c24cbca5792b51d6e3ac472897eb036a21547328673041601440ca43cf8eb61d642c1928524290e1e2dc8387266a38a21c3c48d1cbe39ac1c381291d4d0ec69668e52864716cc3ac8757238e1c7422e834706d6151475543219cfe3ac40238e6305a613ac26f8e4303f610040f58b52863f109c8c4431d801a07e40fb80832421059e0b3831d1f960f3c7dc431d87a60f548884167a29e3f641e8911c80370b6cb1b40158dc250aa006c3f9063e00545038527001a14047568eb3003626d429b8e452355006e00a8a07001a149c28088af0a4e12e42a785610d9e1da42728578801b005450385271d6600545038167139e10640068321063a006cc068429083e22e48fa91b3016218bcc1a4167802a281c0b38323116e26d44f3841f138e26cca0b93ee864700543cc416782ce26fc21189f282cf10a421a89b4802b255400a88c0803f0bc428897aa802b005474a8167003e0c8c1198a0a803f059c00a8e9512ca287c428849b142e5d542f8831f063a0ebc20c97ac802b007c00a899082cf007c4c84015802a25540b383b10466232a1d8c3f90a122354bd488d3076220ec8c893d5045a22c411488a72c1a22aa1d8d52b1d5e14c20b3c1670762187c284842c8c3f059c30f875e8763059c28396b70a160ec442387970c765a143af463b87f21424114822d1276243cb0697591d7205f416b895a876314b429884f108323a7428497cf13c1059e00a97a902ce54ac2988a172e92106421b97cf1415059e32396b70eaa144441d919128561b6c17894110eda1c7c31d822d046608a446788db02ce272c1d848db84760c0416a819905424b42467c5211249191e41d91910eda0fe4467822d04522424b0689368c770bc41fc883b108e46443cb93d5061e08b411482d711b6244cb06893c802b007c4c88955002a18ec323896511aa0c8c3afc233148918ee00a863b0c8f187c526463b92ca60a4216ca5307f208cc114822d148a24ec487960d277225ec4f0951d085e5e7a00aca11002a08b421697a9121110b64aa88a7064623fc21b9807232223aa191d6130ebd005650882f1046608a421686470c76211c3cb80152e6624da00ac3f92c1a144441d919128561b6c423879705e20054b998976802b0bc418f8015001a0c8c9ed951d061e28ac52182d70bda14844ab848f055e54f425b807c8c8f25541fc98192f06234ca95960d108e22c43cb951c885b0bc44aa83f90c8e10b441d919112625a94465493187f259fcb5b960d12e24f6c2908a22885b14c446084192cfe3a8c216463baa5614c431d98048c8f255445585112cfe24c421b8531107646443238774939705f4bac49bb89ea54ac4b0d24506092556292801f240d251e302945692430bc4b9948eb91fe5074475491d8e06608246ec51b0ef122ee33c91fa860b0b6c47c4263860a1dfa00fc3f9003e02e62919242803f007c131815b1d3a281a00fca1f003e02e446e8157123a541c52497091175247613180b91196279ca838a4291bb23741318a0a91bb007c46e864704c6056c1fc844722c12376131815b140e0fe422392412e1227da45dc15b140e10dcbc19829120a606200fc157003d18ee20c8ea2803f056c50382630c3e007c38f80b91d3a18ec3aa88bb11ba232c74c8a4512aa13d4bc9947b1262468c4b848bb82b6281cc1680b913fe22ec25684f52ffe5e4ca3d8947123a468c4b048dd82b6281cc1682631d3a237427a88d52f4648dc72048dd82b6281cc1682631d3a14bc41d9191238a287a31dc15b140e187cc1682631d3a007c38f978330522374c0684ad0a5620ec8c88e4126b2255230fc3f90175155e17c863a803f056c503801f0aae098c1fc86db2b020bf438f84ad1376272c30f88dd0a421d548d58503124210b4298883b2322059c4ca8a1e93970a7c91645578aae0054b7e92089377056c5038955086e5e8c41d883d23221ea44dd980b1306265446a49bb9226256c4cac511284d260e256888892ab056c5038263119629144aa85112a61007e36d871f07f2560405c81d307f24a6c17d815b140e583446e801f12bf1d5416a495d886e241617b97b8803f007c0068561048e46bca898635251523c617d91d684c722d40ad8a070a1202e41fc826311e2055c52488dd305212b4288852d10764644c0693f32c1a6062478c0b902b6281cc0293b92f0523a62888fce91c739d49ea48dd94925e0cc1484ad28f622c44f38976919f294c9ea897684c702e400681570c5a584c3b29801251e098c70940b982b6281c0ab88dd11c61424b0997e90172235445a88cf095a51ecb7e88b091c7055c05c88a70462232a05cc15b140e13d405c883d0f52519c47840b982b6281c05c841907f214bc298850b0936490cc1748dd82ae5142428c49b137518ee14f938e8acb5a6c41e455d8bd61d2a1d8c90f120a4f5446e4167948a28fc9ea8970817302e4190831d132a0fec282850328a102e60ad8a070762257418e81670172445418f91310aca0ec41fc85570ac215740e082b1054a3d2cb80871506c6)) (q (ReplayFast.packedGroup 6 0x1d6c2c1857f0bc639fc8e58eb080c70034321818f009e3aac1938e910eb60b4c3ac82cd0eae086c10297d912322fc432284cb17d5014e0278eab064e3a4473580531d6e018c40387c7036e4ddc73240638d7a015e0db8e6480a7013c75583271d2239ac2d5875b0eae06dc0e08e651c5216a402c86bd100e1f1c0ca81ff01b619b43468e9a809f0c9c74883171cd6011c731816109ca1d5c2748571009e3a9c1b580571d6e014c75e848f08c21c946b68d6b06860aa4322864b0dda3302029c0571d6e0c9c748804f1d4e39ac0298d791cca0c9c74880571d6e013c753836b008e398c2b894ba80a70dac2cd80471cc615c438f87330b9a3aec42b88550f6a498ca40931700a6394c72f8e5101c20a2c03187bf0246399422e81b5297238a202bc3271d22013c753836b0b3639ac3ac84e50eae13a402b8e650b6e05d44428289036a1ccc38e8e291d761174a5c92cf10a505d61938e91009e3a9c1b584e509d23af424784611ab9015e1b580471cc615c402c80571d7a52cc96785a480af01640238e6306d6166c2b885b32fe61c7cbe0819710aa09cc9318322809f0c9c748859b008e398c2b885c11cd60b4c3ac87550eae013c39c8d791cca015c714828706c20d9c73f8e9b258e52bc75d8eb103ee1a140f38321238e09cc97287c10ce61ed442a81750b921adc5c24321808e398c75881e705a607dc73282cd1d6e086c349820516190a1e735804f0e7235e473280471cc615c41938e912fe616cca5d8eb680af39ac02787391af239941938e910b36011c7318571004a0dbcbf985490b663adc1a28e9b00ae4c84a5c4057808e398c3ad8755100620143da885d108a39640ef86770cf218e4758404f864e3a442cd80471cc63af41908e29004a0dbc0278e5f00ae200c40287b510ba21141188e58809f0c9c74883211c520dbc0238e63004a3af42cd85710b820c5c0b087550eae0a1c732804f255a1c7c6ad835704e60d4c97292511d621f043e386e10dba1ed42a38d7f0c162112027c36f009e166c42a867324c649d4a5c928d08ba030c9758e5086af0c9c748836f008e398c012859b0ae21d5c1ab83b10dca0e1ca5c926524c10ec692886e1198d0e1e0ef85c11ab61c7c1b780471cc600942cd8571062e05843aa86e50dbe52e440188050f6a212c42e81790c1639641248eb10cee480a1abc7550eae35fc3718cc486a71d643aa85870d9d0a1e1938e911cd60a1c006836f0b36011c73185710b821d641a992ad1cb2356c34086851d6e173c758435386de011c73180d51c8600942cd885710aa1ed493188452972077c0f3845d01b63ac4ac788fb07de3a6a190cebd1cd60d4c0da83271d22399402c805d1cd6011c73185710eb60b4c1ab88771d6e0e1c73f85271d364c1472181f50642478c9df868b079a1ecc72d9286870f01740238e630ae217049638ebb1ab653d43df885701c21ed41e78e5286af0c9c7488361085a39fa1a9cebd064e3a440238e6305a6139416682d109d2397c24c846d06a6399414e884d04ea0d841b38e7f1d3652bc0fb8eb103ce2cd21a9c1b51cd50c9e73583b11d4e0c9c1a98eab24724b8c72f8e53038204947144353864e0ec475383871d7a39ac0238e630b8215c42cc835306ae394c1e787b510ae0fe474d83811c524b1c6ad86870b910fe673583b11d4e0c9c0238e630ae20d5c72983cf0f6a215c3db8861070e3af47198eb70a120fa41fc8e428a1316640238e630ae217043ad87552982356c2e497eb0cee4d2475843f9808e398c2b883cd07ce3ac40f5888686af0c9c1d88ea7256615241ab8e43256a03347284357864e1e1c1a983e91d360e04714806126090d4e0238e630ae20c9c1d88ea7070e3af473584eb09be0d4c1ab8e5f07f20f3c72992b30b121e1c1ff92df260a050c7148105004a4eb21fcc7b30f6a19cc42b92c129ea399475d816b0b1a16421e7c0471cc600bc3ac875502f252041248ebb0e7e4aa21abc3b11d4e0c9c1c38ebd1cd6011c73183570902152498d92b31d76394ca7a922329010d4e2848e2906a6397cb2e832707623a9c95985490f0e4ad41f48e510196390a1a9c3b106a63a9a193c3b11d4e0e1c75e8e7f07f20f3c714854f0ac23aac19383531cbd0c9e2cc80471cc615f4019853f024a394c261871f0b9a215c3fc87b5064e53940bc809f03be092443f8e428ac34e24b2b454f879e38a406d8e9a879f0fe41e785091d55149e0238e631c9e4c14721450980c2011c7319331260a3adc9bd8e4287f339fc1c38ebd008e398c1fc8eab06f638a403093051c864cd42de8e65277e1ecc06686731ca24b040a58e5e87f339fc1d88ea71cd60f3c71483751d3614fc71243cf838239aa1d8c3871d7a139416682d109d2126c1d88e7f079e397c249846500da399414e827519820ddc1bc8eab234a38a21e7c3b1070e3af41e793931d550f3e0238e631cfe00cc73587590eaa1664392837704c24c9492a8ebb1ca6215c13280e1100200f4b21832087630e1c1e785bd0b5e3aac1d883f9070638a4216c03b24bd0fe61c383cf0b7a16bc1d88e650a1210b471443b19d7a3aac3928e650936139416682d109d2397c249829d08ca09d4677812707621d0a1e7c49b070e3af40238e6309ca13a41e78eab0ae20fe4a5988550ce6149c72f8493258201b47324527870e3af41e78eab008e) (q (ReplayFast.packedGroup 6 0x243e0b7816904dd243615089c0920705bc0b4829584d63a1c134415f82be04b41578294914b0bc416d816f02d213ec50895bf11b50a560af89030259057e45e82db02be259c14a82f1121a22945238a250a2a23541828e4914221fac2b991910eea50ac2fa86eb0dce55fa486c29505e224344878a28921b0a5417882db02de05a427d89131422236c35686b701de09bc4a842958ac615643898a4f149605b40b4822d121a0a543d49193277a5334048860503f50a5616d816b02de1fb418782eb052a5b8c150895892cf22f416d816f02d2259c527897914960bb400d8a110fda1ab435b87a912b259a4077826e92cf0bc418287eb232225cca08896727c627aa4b9ca2527b625ca515c51b2899288e16e956d0ec1287e8f29794942f13ccb184a11a3360c3a506c4ad28f5282e25386e50e51281e7ae907b024a41324ffd193289127ee279852c91fb1ce49da48ed91da23f24e9c43f0d3523b611688ec92971d5c18591c091fb18e44c648df93a6252a46cc42728e5234628b95d6919b141c0a448ad91fa267411888de8c730bf431c4207840e08147fd463991a24704b31970711b215442b187550da2157c0058019009e055c05880630c0a18e4ba194c9087a22b44668e9701b238f2468d1c12cc65c1c46c81570aa2158c3aa86d10016006405888d1013627dc71e48d9acc615442b191c10eaa5c1c36888d91d7527de50989e793ce252a466c8d10d6e23324f9c3732701279e35b8a0c93c318d4bae49df85fa47021a2c34524e64b024eec4b92c15276e005816d02d20064a71975c93a703dc45e48fd845a08cc47e49b78fb65b92096c15b0259259622095b4825b252c4b2812d131a05644a289b6939f1fb418249b7942622f446a8a1a92cb05640968a13117a252c00e800b0202263446a8a1b09f64db43d487ed00260074ab093b52df62594a8e896692cb03dc2ac801320661ce48fe8964825b04b400e800b020e12e4009894b136e01f403b8159117a275c07b89cf1d8104b60ac812c939f026c04e88ed2a0e274a096c8bd003a002c080812d1295239e21d8540825b273c4eb816d02d204b404d809d03ea239a096c5510016273c19c80f713ae0b840b581691efa3dfc7c3813b1f021eac3d189db06b62774038812d0be201549b98f8893bb275c07b8f871d8204a47bd814b019e3dca4edc0f70016004c03e8ec100ee26da4e7c9d709fe002c0099507139e14742a0815b087601f44ed80f71d8201dc8de897c93b7026c47649d78016006405895072af9273e27f952d087e18aca1149cb85c2308a4e4c895120f1e5cbcb4903801600740b781692c9923de2f788f691b3240c46c86b7120d271e30c89c70efe13648f449c7859647a426e86028ef31c2c3bc441d883a50223c0c6650f01270e2d793149383066491649bf9d8a3afc76880d51eed26d604f809d14d926ce830902d024a3c822d2c21f0b4a08624cfd5fd1079266e9658f2a93230e1c45785ab075d262610f96bb0db925ee0078005016525de27c809d2efd25d631a956492e34f44a824965a0464134231903e92b70ef420f879d10221e4c06e83d7081e01c4192833b0769255e2c091f092ab01dc099493d894214b249dc1090ef924de22b8117092524c600b8011001924963858705070d2466250952092270bc4487d4111213463c18248ffaa9a002492f48fb84522f2a475c2d50d461d9a46dc2db23620c123bcc51f0ef1235617888d385ae13ec61148cf8a3613fc3be81090efd0a4635b97a6804b009402694d30521232e3b384d90efa47042e6481d86ce10e440e928c918301949db48b9a9865b748f48621070d04262d991e90bee042245bc6fd2a5d22c60339216915f17dc2da8386915712e42f58742914f17b434c488585a21d5402382690dad21a638c934d0e2521760209595067216343b545f98bf2021c1e5400d801a5d12429c00d2b5521460069746900f0034b004803801a5a0a400c00d2da11f1e00695c68f7f0034af44799801a5ab23b4c00d26d11d7e00695488e1b00344cd46df801a34ea36ec00d2b9d1b4e00692da8d7b00348d34679801a4d4a336c00d2ba9191e00695008c770034b15461f801a1c3230dc00d280d173e00695288b9b003497c45a5801a52da2c8c00d285915e600694f68acf0034aa84561801a55022a7c00d264d149e006948c8a130034a4c44e5801a51fa265c00d0c35125e006947c87f3003424b43cf801a4a221d8c00d24ed04260068108870f00342b34021801a00821abd2150aa60f2a1a9c59d1cb10d162cc856d24b50d0e279851113110c9e02297508647143ca98432180ba4c12143c4fb2efd065e2db82150ce905d60238e2303ce389a031c04702ea018c730417583ce079471c406383d238ba02bcd592fde2f92029c03b066d013e029804f1d560c9c7488e6b00c6015c75340639cd60c9c748804f1d5606dc73285a9064e3a4402c8053009e3aac73580471cc61d5c0e08e2912ea00941b4858325c63a6c4348e531c86079403187b30ce606542d181ff1d6e1a343384063808e398c3ac8755290205cc75d82491cdd015e1b681c11c51014e0278eab1cd6015c0068e6b064e3a440278eab00a60a1c3ad87590eae018c75b85ab02ea159c0cb89c8850f1cdc3a08ebd08c23a9a0cbc45d0eb21d5c38989c3138105d62d580471cc6) (ReplayFast.packedGroup 6 0x280247bc9f517e233bc2f588f713aa0274b7995fe99df33045f2429784760a5a663c23317c933061198a08923f08a400d891f2346258a4facbf117ca14749a789d5179608b4b07841f0f521ec42a087ed112a137c11489f5003646d44b188ef123e468c4a64c5d8fd61f9c28989e4984713ec178813505ba1d3c18d83190a2a1f9c3f5830e97e3056445f4be582b6263a5e5c3150632583c27c8e828a6714cc1c342678c8a10a413348e789fa239a5c9d3dd2825009613a802496a7050c6f3810694a707b41a94a4f8dba0552526c23b054258544b5802094970a84a124a49ab820f2a4d0c1d3048207dc8df803f004113264fb84c91341291e28191e72e3529162bc96029487597cb124a4189ee23a251fd36d2b424662237c4c7098a1b842374a2d85ae03dcad2813a911f37ac6f44103807a223c0814a298bb605f40fb854727d2075c3618386944b0854041956694370f9cb9a4a1385f24a8ca278199059e1b6cb59821a93ef0bdc213865710e927ae31791be8a0713c4474416985fe140c0b449e788ca118482f49e1a18609d483d49db83b2023a4d5c43728d9269662e80f7156924b6125892c8b8f1a7439185c6925b49f40bc45c98ae21722005c00b125905a6005816882df002c0b742078016081a457c00b115d249600589249323002c4c841098016042245cc00b1171233e00588ce863b002c18e499780165c12428c00b10a1200e00588029003002c400498d801656723dfc00b0f7d261600597f08f33002c3cc476980161da231bc00b0c6d1c36005870c8c77002c31d46dd80161b72323c00b0c8d154600585508c3f002c30f45cf8016173a2e6c00b0b99164600585908af3002c2bc45678016159a2b0c00b0ac1153e005854e8a4f002c293450980161422272c00b09c9132e00584ca892f002c24b43f980160fe2427c00b109d0e1e00583868043002c010498180aa4b9a2acc3bd0ab123b630295f4801723b40ef800a92fb517c8ef915b06f63d4a4bcc519096a54b24a8c6b72149252e279831e927710dc9b54937830254e249ac6990bee1a6a498c6e12822129c9ef492d818e031401087991725246e2f68915839600e40e248f78a3a54b243ec4f30d6e21f43fa48df8012001409141018202523a463d7fd2315228e17885170eea241c45148bd86020b3c12185a48c6f0a8c31b48858eb222120f7c04703dd0056288801491670db496548878ad6221a454c3731fd5013602685a290b3148449b478186121e023e6c009126115f62be97ba8ebf092c8d04235859608d22fcc3e50bf11bb631193908dbf0e4c998466d808e398a31dc0a90dbd18e637186ec8b9f25bc2e7428186020a0231bc3010ebd158e16b94948abf15fc67945598a2657c22a8c2a30c75151e2bf952486a7011cac2423585a619b2103c51f124a1df20b7c51f05fe05a20b6c2430d5505a649d9242803b0bfca00401983a63842009d56b0a59002e476801d0016151c0ab8013126a276c1158a40802705b40b481f501225d7430295ff1152276c11588c6801723b4bae801d11da002c00c82eb02de1814316862f045224d4009891a803300640b7c22912a224b200cc6050c5a18bc00c8229123500660b6816f00320b520b5c09d2bfd00663ab88df045224d4009c2dd09ee5272005c605003a23b42af85510016004c00c891506a602442a389a52bfe08d445989810c6e18e403e85ef040e47043ab89ab25f605ac32b898482d705ac7328915002605a400c82031cc639447558e531d6e5f8c2b8802f1d225904930420782a2252c175891509ee05ac4d5820702b2265a103c42f040e21d21a9c8ed02da05a40fa4235812202bcaff88b2803b00744768235027226340b588f112f2276c3ab8d84846b151c476855f0ab205ac11a88f112f21d5c335815713b508d600e81ff11da157c2a8800b02da004c0b488b32eba07d405789810c6e19dc2b182350f9a216431c81c100fa0d6c1a9816b02da1a2c183821a86a719dc0b58169130a107c8ad90bd06a6425a31cc16b02d2071c2f7868f12fa01dc2158f528ac7002c009973b11ee01f200ec8ed061a05a42b18139003a5d6431c401d8ac604e4186801d02b9158e0ff855f0ab215440b5816d0ac605bc0b48547117a5d740fa80af0c6e19dc183821b043219e4344804f1cc63aac732835b0ae2052c99480551cbd277e18482d493af0bc472449c189f25dfa128c23904a12676288946a92f30bec8e045478eaa47042a3830712f225444ce8229125925e6476816d02d218b40fd945713ad25ce0658f5292a308cc115891492730bc44bb490f89fe1502481c2650565237e17882ef127122b622d93c68c73002c00c8639115a278405948a58d16087231cc16d02d218e40fa88ac8c7305b40b481f50c71151e3aa89de82bf1aec3598546825b0ba418741018f5220f448c401d9426040445e89511426007448188bc803b0074080c15f117a284c09688a5128a286a00ec8bd003a2544509401d917a007436d8101276a286a080c8a51425007646f88bd1426040416d800b003a040c48786ad14223af417591c0921f243c0964967845a2e1a4acd4470a81237e080812d0e66002c00e896682031544005801d0ac62564368810111be27dc82a4959801600744ac89678206243a4acc5510ac61b3a0afc94b02bd25464f388df2bbd)))) (q (q (ReplayFast.packedGroup 6 0x2724a368b70939313cc4e449fd886e10bc6ce49f985c65f124fac4371bc1279627989e515d227b664b97fd139d2796288852f107a1ea44f6890513c927b6648948f15c5279653b948f176527564b1851115d2552c70349cf89e6252c4e6c52f0a22372a4e4c9f71595271e17e97f6938b0bf40ab8dc915ce143c21384f5062622d470484ad2ffe0aac64a49b9884e37224d8c427099126b6bcb8b1e933308b4b95498fabfa49a24bac1a50041258e49d8de092c31fd454649538476502a4a6cc1d0fea2eca4a1c4ad09e620a247bc5911341237632b841b27ed1be637c88dc852b05f411d8294913718c438640e783a658349e18643017a1072034c0e700d120a63c787f480d301a409147e592c214ba37dc41b0cae5d92212c4250c8a5d92285d2451241135e212936a87af0b741c2d3d7231e58da18dc1d312e90c66b9c9532862f16e44cc42bb81225dfa055c2bb015604e46ad40ab89ae271415d84f506360c640558a150e9e04d44a99356815702ac26b83d70156135c15d89c509ea04d41c2831b062e0c649ab8cc71d4a3a3c1c484c3003a12ea1ebc30d138a0aec286850b0a6220f440783d71ad5142e2858169138a143c21789cc815702ac50e45578b1a0cc226bc0ab138a1bec41440ab938a144415d84f506360c643a8813526ae20a44e282bb09ea0c6c18c8751026a14449ab84d70f624db44c787e505ea02ac4a68963023e1c0c2ab47e58576271427a81350fca282447b89e48fcb26b418d8319138a0aeca45889b0a221dd432187730db613d43a8813526ae12ac41e852f08321f94449867712861ab48cb95b5136126b618d8319138a0aeca45883d0a05250e4e282bb09ea0c6c18c8751026a14449ab84ab09ae1ec49b6898f09361d1c3a182ad0bd6250a4c7c98f138a0aec18d83192916273a4d3c6250ec9135e15d89c509ea04d418d83190ea2144426b4999a3fa0d64033931893271bfc37a8386930f07643cc4909921250aa45fc29f2a751e9632e89c685770e1415d8a0488e314842938154862b2724a7442bb917e0aec2388a15095602ac41487a51372330418a83172fb6142442e834b221d02ae2508a00814b02940558020924716042bf9766905312b450746fb8942287400e8a0088e311c450e82bb095a283c0ab82bb08e2128441484f3124628244d389930df656044c386431331269e15d84a102ae248c6604999a316205c6ae49238616547ca008923132520a625684a119e6283c213830b280227b2238c82902ae0fcc4c742bb917e11c44e282bb02ae5ea44c742bb917e055c50a8471138a22fc4c782bb105214c441d919113ca50746ac42bb93aa13c415d496d89da17e4a2b42bb8a220aea414c42713c911c645f8471070a2884414896d13ea28e24b6c471117e2884414896d142a055c4c78d3b17c91de6330877892db11c445f8a21105225b40ab89a70576143c4fc496d917e055c45f896d2d4626b24b6c2bb0a1e27f4b5188be905320a4500492785da004a414c7a5124e20a44a9c50f13c9249e1c28a3d1466147c0ab899905ba09544a986b714a258dc114896d124e08cc3878781145d29461c28a330fde1e44af98728944322fc2388a51144225140ab8992944325141198a212a3e248e11489229abb0c5c18c850f0819294645f8d5d14a20e1451e8157135a20a428789fc8ba3115c08b80fd0ba135ae4ea8a01131e147c0b44d5dad4628726adc38502b933be287840e97cb13c44ea447188e222fa414c4f305ba20a2238c9c508e2055c5f2898e943f13cc50f87f497cb042c0898be519de13cc4ea8d3b14293566bed8a089a7708ccb098a0899e7109c4fe4cef8a1a0aee29688470f2e0c6c18c82bb26ae0b0415c830e85770b0c15d830e998f0c5418d83191cfa39ec9ab4be58a1a0c6c18b84f10a5a20ec41190010db6263c4b18be50606253462ec2a1271d2f9616b882986360c6400982c105864d5a3d2c157131d11c64e28317063614342388825107e14c441487a501b604c25c9c52302d127161c28a0490bb141c42e88cd008a54dc19c85892ecd26f639f8766936326f44d89613138927d6b518a3c870b0e145f249d981de56ba1ebc3150632027427c83d691930f141c3438baca217ca1c2c385119226e21c2c385095e27945c988c9084627541c5843f062a0c5c4fa438b93ca108c1c2871f141217144ec8315062e45ac89f838b2241276629f8315062e44dc88c838b22b520263608578870b2e4c4ea8c5d1982232428e8a0f096a05644dc9613142a0e141858a0113ca108c4044385919226e428e8a01143a22fc09a84fb13b2258c1818a01143a279428a842307093176660851d172654b44ea48098a260e1618d8317063212941c2880923e6208c207969f08e1308e035921497e313e44e54bcb86660cc4002937c972723244dc8159117e10ac5e54385862a0c5c03b838493eb446489b807726763d4a4ecc75106360c6428a93dd27b523de3a8831b0632145c5c948ef8612233a464c8ef0882331c5f28419087627645e58159119123be28e88f7121e23bc50a48f791de2f9424d84b90966283c4fa82f111ee28024faca15143a0c2c467491f856e4f6247bc31b062e145437093cb282123be47b8bf1096612e43a78be506360c6409a84fb13ea28745078a010eae5b8c116894d11de317448f49f59846) (q (ReplayFast.packedGroup 6 0x325cb7193c314ca002c7054a8d85ba2a324dbc2dd159521ce4db864314ee04dc0af83d70de221cc0ac82dd04662a345048acb09f6272c63b88d1192d2b2e57488d115952a366e288d11c0d26de53b813702be0f5c378887302b208cc54682dd19da2b8c4db84fb139605f46484a8d887e4dd2439c2f105da33c2417c6bf10e620ba50ec759245d25be05795c105aa4eec0fd46f19456074c0ac86f105ba2872378c159061228ac28d88b72766512c379870d05ba08cc5718ced030226da2e7c6f1106620ba1ebc15f14ee04dc5be8a2b02b20c1c2e783d712de0bc41768e0b19e25b8cb1c8c9692df13ec4e5881b198e145c4bb8c691b3e58e45f243d785ba2b2c5748ae50a2e0f5caeb8753153d173e183815903a628ac54685cf05e20bb467893c30552066448d800a8b9f13ec0e989cb12ee31a44b785cf2b6617b430e8566998f25dc6d14a8d957a2b2c57484f70a2e0bc42f68a8d0fd61fb48c891930eea5a44a744a8daa3a5e5c54f855115192df609b815f02b229dc663815903a60b745be8a1d84662b8c50e934d02fa26dc6764b7d916e08cc6ce8ced05da25dc5be4cc784663674703893915c5330617889c08c2f185c641c861104130861198c1a981b187c9da415f981a29da055c0ab02bd18e605586388f1702ac3c5482181562082418c0ab1061212e055884a905f02ac417478381561e0a001c0ab00051e160558784983b08b45314c0d84523032600c1d50f312f961eb8ccc910711044414bb3845a2e2a5bec15915c529de20e8d2494a318bca9d81d30d3606f40fb4a3daeee4c1251cc12722d528ce25c9686946303dc641441d82b604da133c41d04ce206415a8a30945f0c1c0aa4a0f8882537a504c3070c5e074c4b791bf2b66609405685792bca26224f6c4fd0876220e25c88829123183427b9571101a20448c888911f32504a4e6c0d91ef1258e1d785b92b35253629f8f5c917f14fc89041379bbe258c45f813713da2534213842f139a360c00c822d16e1273621382291801253611682dd129a27345b8894b108e1e5ca8f88f91721273618384f3139e074ca8f89cd107a211c8c9879729d25474504860505e246fcc128cf101520b549e182410db9273618f89cc941313cca8e9797192e30f43a99764929b28244a6822918023084285894a941308a4584494d89e608a4600894b107a211c8c98797142e53a4a8e86ad0c0a2f1c5219561129927b609b82331bc104de09b8d2493b3185404f8891112620444098e8d07b127561799198939f074c183896f2b6659dc2bc821f131203f4af2823d09d25cc24e2d46904760a8ca12942f0f9a1efc4dcc6dd2d7d263ea9e95a9054221b24bac0af2c39258e45f81371a6e258c1198e0492c734dc4b18e0d0452547c60f496392c6307c4dc830705e208b45c781d30032368427885032eca211c321879723ae087cbcb8065018a32543df96770f8e201c27497310db9258e4d88dc8917f04dc0ae481b98ee0f0e2e7817d0c3a54e209bc1371bfe055c1e1478f9b4a206c9f943c385fa2b8412a8c8f09f64db43d88895236a5c1c6fe4137938a04dc3c781572a3e4a7c45f83c31b7257f441e894a87875b1c1e148bfaa3e22fc287896316f922fe5078aca8f1f04dc4e288bf02ae1e3c4fa898f12ea57f441e89ce92eb5f1c0e984f305fa2ba45658ae3151a1444322918b05c65f148fd894f10762af43028a9f232246fcc1282a7238a029c05682d50db61e6412089750531263e4ea8b7c917f04dc4e28157117d2586213842f1b0522fe4f6878f89e60bf43c78961084e372c6e388bf0a2212b44c7496192c22764afe883d129614c42568dc693b322fca378b1f2dc62e324b0c96103a654ec1a981f71cee07d24b0c4f3117e143ca37894b17222e34bc3883d28f65ec43d48b350d5a2764b3448bf92c2372a3c7c4f315d22b9428884ad0f1e51ec45f8a9e93db27b450484271b71282628897c709e614bc41e87a9141251b4a4795fd163d2886321894e941313cc288852f107a464cbe38a8d05c61d8c3028a090c86580a504c5110a5e20ec8c8894f0ede2a7c36d96d893db27b42138dca93db2ba4be389ec826f271409b81571411287670196e319210f0e2798ae515c60f0c21b8a15a3ca5e8a507cdc52a962dc2504d29f276a1b6c5008a0909e6283cb718c82941f371c649850f084e378cbff4a0995ca2a34502c4ad10f921a6ad9886894030aacb3949e9abf2529c0c8824693cb0ea4b4e4137938a22d409b815713ca30841158e0693cb27d428884f313ca14bc41e89e9095a51ec500890526b22f1a500cae31d1633b24f4ce03120a307209bc157026d217e6cf947b199904de6f28137084e10bc42f8a008f1f13cc57283c3095a1e3a42fcacb1802378c05582f705d2077c288867709e65e4c2969415068620f4329864d23261d842b9869d2606217c4f487829403258456549c9895a51c24b0c51116e2378ca3841378a2213cc297883d0f52464c09b83c3291e2ecc4fb8c7687872584572413789e61444297883d23261ea44e4813714ee3074b349197095a51ec07786ad2b5e2f1a09bc1df09e61444297883d23261ea441d91910cee1d3c17b89f710ea1dcc3268acb026a59b49de9669232e533404980f10ae61a7430b885f078604dc3f349c98a22272453b946d16112726279851113ee) (ReplayFast.packedGroup 6 0x1aae22a86aa9b73323c5c88e3f163d368624d86db1c99361699f939f0a0e1d542908d851b3f005c6cdc457278d361699f85070a42515c31886210daa495c1e585f9000e041c4664d7f815205fc0fe4d798fe2204c699c31f1a6535b60e996471982074c18385110a421494bb2852f0c8620ec900960d2322052c159976f0db6262422b88590932130c1c790f09ad7347c9ea8cae9abb37044d88c149ab7345c4d88bd69717028c5c54d598c621b5269dc62d237d34e62568df69a6f12b46df4d338a063602698ccaf23462f52692c061268934662a9871499e75c845b184ad28f6335466f86fb179d33361f98cc1884e10bc6c048998566314c320889899673524b90947b1975325e124875d0c8222646954c938452305a4e8c229176123a61148c152a3a2f12329c2d705e21444b9088e913a2332c5fa8d9714460c54aeb86bb0d66194a647d72111d22fd4483c9b11b0123a617888e9120e211a626c1d303e930f62818d089833109c2178d0697b313c46cc4b9198fe2eec37d8c7096c730c44d88dd8968f109c2178d88963f2ee44d88c7c95cb304c4d88dbe953f199491a4961879e0b5244ccc4b255e440a42fc6e325224f520d9c0e72dfa06cc44c852515ca057c073881b1332541c6768a9f10be59ec21789610a5614446f2485f90be368a44cc15f01ce0bf418997d70c5a541c4cc951f276a02ec2d993230cba4adc98c861f0b1e2262142c285240906ce0af852515ca206c25e95070a4a06ccc0e4ae5916a039a13cc89d031e09e254fcae5153e28345744ae38a6212b47054961907620f48c887a92e36258464b4ae18af2086a188c31105564eaa555c011000a041a531c1d316a6038c4af49fd87ba111a0d9c1b313fa37ea522c7bf2bc207544af499982ae039a40dcde31bbd1a8e2bc869681cf057c07384ff10361a8c315843f0a3a15044cc869b0bde12fa4ccc43f09fe14742a0862b0ed61cec34d46a393321a8c0af80e71036505c20e8a45045a2e445b18cc114c52916a0b841d09fe342c5a38aab1a3213e4570950c9333206c0af80e7282e28ac4cc4867aa0e057a40dc81b02be541c433481b9036057c07384ff148a36746e2815915c60274b0784f915c31eb440895710c0a47a2522c233103523be3c188549037219c699815f01ce342c5ec88ef1a720c1c0ac8aab1a32145c32287510a3a13fc3aa81d305aa34641de84f9013a04d4699843110363134170971b01ee25c43d580bd019e1e8cb22481ba35e544c2fc860509da1134405406980d20862351c15901cf206c69880e702be291412a8c8f04523064351951f1712380417897db15c2026c5164a45903634c4073815f1b3608a460c8a452a3e3802522ca4515c2583c3d487ed04aa467c6474a45acfe08b45c449ad8c5a5f5cb6e86c11489206e0ae815f10365f6c07346a3a36e5d642c781d3060e257ca9186a30af21bb41c3496199264f5461e481b82ba32cc40d8d2502be25844d68b1f199926b617885112c5a33cc29788470f2e08b44d64b1f85e220ec42391910f2e5dbc36d8999045a23ccbcb8301121a2c7a679c4f11b1d33c625689ba999b140c29884ad1b3d206e0ae8cb31a4a057cb51881a9967039c0af967f02b93246120829c928f251ca3a4c218af258325c5c0a9004127d6b6e861b81764ed4379870c81cf039c43342bb8d4a03a422d40e781ce34c41198dfa81cf2f640e98c2101ce08cc70382f10c362b8c27a89cb19220aec8d7461b9c0e0bc40e9815f063627d46ce84f10a065d9441d88470c8646443cb960d2ede5e5c5c58c910d9259dc0be91af055e1f34bb5861a81cf05746998c211a7251e45ec815f0636342c281883b232247cc6858ccd1966039c68c4ced89ea13c455e4ccdadaa3462663c6310c420e1a4b5c2a102fa08ec4b5955a992b0aa4364954698d30a840be823b269a25aeb1e896b2b22075407e802098430574b51815e8ef754d433283090bda55743bd86f30b21306e180943890cf30844334999933231a25c5ce0727e233b2584cb8b183608c45844b8b845608945c54c838b221a4a63bc57316f931a65848229168d2906b3691e71481308611682311a65219e4338b4697b331a46108bd898d308a41158d32983b15349874be589da1aa422d4bb385d213ec30695e728852e36409831e8ca7194c3268b7d99064c0a573c00310612b2e9f6831e951b13cc29791e5286923ce5c686e3166921ce572974b15d11bc66d18d9f0dc6333220ec41d013e0274531441d96c6026c55e41b3886e58620afc13702be10744398e05087e1bc460f8a2b1c1a056c69b822d171e006457382db0c5e0bc41838a091b92325428b8a2d2bae024432181fd26ca06cc8eb46f184521bc2439c2330de3056c69b441d82be107469b8da1026e08cc1148e05183e28ac0ac8e0d12722b9a1ebc5ed0e89057e09b86f107ae057c53b8873045a0f344798b9105e2056453183050fd61fb48c89193299a465c5b885730a2e504c3ba942b0c961944981869d190526de03b842301b921ce1168a2b10cf08cc5c546f187ae057c53b86f1026d196e32d882190ce2082378c6f110360bc40ac8c1d045a25dc5b1481b845a2e42378ca2b1766056460e954b2d7a2d8a1ebc13714ee057c1eb86f110e60c040ac82dd2c1a190c4db8233151a18bc5048acb11aa234440d4acb83a6))) (q (ReplayFast.packedGroup 6 0x17642f2838681c70eec292852101c6064c6978d85117208a460b81d3060e194c0aa8a4f018a115c8e48dc50ebe051c0a1910501da0f2c1208d188ebf1d7c12088589173109c2178d8c90b3074c6f5475f8a4a130c1598fb701aa0364bf28f288327038c24d83bb0a4a148425b8d2f0886226429888410f3a361483b81930122050c8228ea1060e324a0c9c4b70a4a110c25b88990a42324c18390f102aa1ce46d08c8e81c722e41dd81df01c634e469786411b0a3a9c83d917310b209ccb408de5209a04947ae90f9037606d484e822921861d7c02a87f3032537961818a4903a60b541208b5290b30acc87c40e391720eec2908d2f1b0a038c42c8de5028e050c05180a91c0a004422b9105092248f41ab85eb0d2521663148769092611542c886d70ba61d0a071cd85077622e42928d2f0a42111c07181470286028c0548e050022115c42c935d220a12442fc83cb06ae324c2a5854506721b5c1dc874d037654e2702c5211926293e1838a4e81c70eec69780e31bc937ee87c906702523ca2071c525088e038c381949b10b2136c0a48107006e562a071c525088e36141dd8d2f0a42324c1838dfb01c6002412396531c03115424940e38a420c1c0aa80c7018a074c010845710b2124437f854529f248540718149244a0ee40fa81b123ad37ee0e981ef03e936161dd8d851a5d37968df8c929b0b052c64986530edd25f608b811d029a052c293828f079e028cb2748b99b0a149445c85072cfe26f425b84471aa643c245cc50707761494a018447117234e44be842f22a922e6a2b86210c62141ca0188b9132621646f28495069e0d2c4b68d531b96455483b81291ea5379608e814b1bc9379e283875512be07ec123862108aa4f1a4becd150d5708cc6d843bb8776570405795071bce25f43558151149231ae0e98c6b01c637ae46182d498d7074c6f546ab8c8202bc290852502aa0b2416582eb060e35745c686db0d5631ac24d84c3282a190c3768deb08ae12641c7834b071238041fe4deb96a65702635d68110b231aa5c6c5112a321dcc69b8b8d114131ae15995c1015e041c01b962692fb379c1dd95c10a4a541c05785050a4231ac25b804f1bd625f40a88a4903a60b540718c8e92fb12dc24d85210a4a055417583071aba5464a0a86db12fa12626f5c4e708ae48acb0283fb0c5e11224becaab261a485490e85492566542c224897d00ad31ae6f383bb2b82541c05785211bd6054452481d3191e570455580af0a42038c16a8c6b008e07ea524caab032229226f5d5c1155614840aa82cb2aca31ae31986231326124c24a84550dae31aa6f3c3bb2b8202bc08f81170296041c01b8deb0a4a14841dd9507023e052cae08117020e48ac0218de7096e37ec701c975089137eeae08107006e02bc4df4de7ab82010c01b80af1bd6570455580af0a0a37ec24486f50dfe379c1c386330bce07ec2c981d30e66482426a4dfb815e14142928dfb091e4c1c9f2960507f618bc31986230892588c1c34dfbab822aac28284871bce31ac6fd92150aaa152436b4dfb815e14141a58dfb0802495c700c633070d37ee0578dfb03f935762798d5c9bf70f744df4c6b98d61d0a6f5c2b32c4d379ea4886ec9bbf04740a585271a9f0f3c98948998866109c2178d4e87770eec27897572e42319c17897970fd646446c0941d2cfe364a3b7c11d022e0f3c6cd45cf8152149a1ddc8990ede1c7c0ef845d0b9e074c1dd814b0ca6366e08b8527020e028c0a484dd011d0eee22e81df0ede1c7c44c85cf060e34cc41d91910a4205541dd80090152323e0e98b53237e07d40a481ef09b6323c3819652991f12646cd84928ca7074cb2345cf9a6620f48c9883b232214446ad8c8f05e25dbc3298b910eea167c13982dd0ec6285c11485730bea1a7448885ce9b43115c29088590932366e25b8cb2877714940a881d30dba472422b80c7017a148400583bb088e366c60c90771d360b5407190451b4232cc25b812722a9368624c8491096e1ce403e89b29b37115c2908c3d2ede32cc36d8dde9967482c9d891d6987b12646d084908777074c28885250bda548c2c889370af20e1c34a86030832110c1dd852f096e20ec2498491232247cc36d833b2ede1dcc20782f5195d25ce29080c51b361b7244cc5250ede32ccb3f84471132379c60c8c3d10764644b3f85110a42055417583070ee619c436d85070eaa515c45c90110c42176c64b89731b3e25b24b9c0a91b9625cc7ea4cb3913259fc29284471966379e08b811d1bcb25b40548dcb137d32ce292967f088e2174283852102aa0c1c33888b90dfe176c64b8cb31b9625b403e8ddf896e21626e5c0a91adb00dc4664cb385e225f4659834b1aa6015cbb24cb3892a0ecc24d80572829325e1a781a30b7d25b608380210146233244cc15111320644a2b896d15562926995810692db188428387550a4223340518a49254e07c406484ed12be019402d8455048e0aa40e1489982a2141c3aa852103a6298cb2388cd0dba115c4b6476f9ada361461e883b232222641819681023e14942888c190ede356a44cd7230566226464b8cb29b8f26c468b476f83a6591c36e91c91b8a1b6c3b786432c1a56c48eb4dc588ae148442c849909860e3c1cb8e9b1ea641dc16a812501c641126dcc241052535b66b68d851b71194e4e882330ca5) (q (ReplayFast.packedGroup 6 0x1b1442e8057069e331ca2b40578a42055436282cb02f6110c0fb862d10c6015a0c4c0fb01be149407185d1011e028c05480210a4213ac0a8806700b6019424a849109d211540c4885d267e1b340d187150b5a0ed422188990286072452989b283931c542d681c6834708ec38888528313149429084eb01f6038c2e8808f014602a4010806709221154274849500ca016c0a880df149e33345c684470886062438a85d52b5106262e880a301520084033955b0e22075c0f885e10cea0e7434940fb81be149407185d1011e028c05480210a4213ac52784c3069a03ec0aa82cb0bb24cfc362817d02f701e403781a3198e07da07dc0fb0a4a023c05e849b0286051c04884eb1b0a05ec21b8427085e500c6c3417b8a6221043ce92a101b903ee29280e30ba2023c05180a90042019402d80bd01be130c24d84eb02860244666853110821e7406e92a1074e56a206fc0e30312038c275808f028e050c2e880a30152008406f97210a42293c07d8067092a4c2c0bd40fb81c613ac04781430a420554164817d01f505ee36d87870ed103ee157826881bf59ac36497a50c62188466381f313260d3c13889bd0929023e27580e30ba214843a4808f039223340a484df09b6149427580e30ba2148422e85cf098617640a896e901be0e3c24c817d0292137c46681f5059e09bc4b5969881bf2334666814909be41142928ccd20ee037c7ea84c3049204e40ef80fb212e05ec1e7805b27d505eeaad835305d503ee014817b223215f43dc879f01f51766b408c8e8b9f1484248849306761b6c1d080bd00ce213406481d52ab50e86b408c6a8393149404781c90a4213ac07185d101fe293c0a28a2702a2173c2ec82cf05a6075c0ea83cf079601942768479053a323a0bdc33902f615242a5867522c10bae32b82ea82f70d6c19c83a107120e8c2b4915b226e3d4c0bd859724ca52e22e7c151028a173c6a98d85a806111a6a9c05b2b15289e29084eb01c6174407f8a4f011e5a045138c8f8cae323a699c4371a63109c2178d868393149429084eb01c6174407f808f1a6205440e48ccd171a111c2218d331aa6124427484550bb2178616783cf00b60ed42ea85e110a5354e07f806706960f3cad981670b2207ea699c525088e0ce49d1862903f93336213842f183222e469b97a91b152e36b908521149e3a6c8aa97231a720bc46668b8d2ab61b6c1e7806709290996b918d371a7210944fb8c1083931d5499f85cf04be1ef436286cd04ca019c02d806510a612542d681c89a63148427580e30ba203fc527808f2d02289c635c65718d5289e29084eb02aa0b2c07185d1267e1ef40fa408f81c6023c0c4c4b703111d263298a4e80af19c402b9160831322642928443055e43c2047c08f0292137c26d80e309d658b4290949b0922124c36d8189017a0cecb908525109a07fc4e784470e9222e48aa9045024e41da3a4cd330e9220ec17882f5232234c48e28cb6909b5c843c38c9311723454691831f077a205c677478790b21d22175c8b921e10626290814909b6124c36d97210ba2055416482eb03121d243b4418983125644399826e811f149407184eb0ba214840a280ff011e12dc0278787144e0544221889920ee44646a981d703aa0f3c1e5806700b6019427691371ea642f423c8363109a45926a9c25721e1289e6a9808f8a4213ac071966b011e05445138067092a124437f84e91b0a0b3c42982af2bed3616071808f02a21762513c0e30ba203fc04781510bcb0f3c2ecc1f502cf011cb24408f81c603fc275852102aa0b2c2e885e5011e200c19c82eb2c5a5c84b3581670ed21444699874910761b6c8c884950eea0d3c1a680610c864a142ec85910c051da67028d2e82cf14840aa82eb09ce059c248834d00c217620b3d7210a42149427384e309221b6c3b4834d08861d247028d152f1e059a3a4c5112a2e34ca047c08f09c60f244c945e58596062c0fa44eb8a4a038c2e8811f023a05340a583bb0bca361426185cf09d6052426e87490312289c3298657192622e46918be301864042513c3a90736012232bd7210a2234cc666883b144e46443ba8d6b0cae36865ef93d5177d36162f283bb0296354e25b85250886226468cd01119e703347ea48e9a8c622a4c0b91068bcb0eec679814901c6174408e814d0296173c2f2811f11d23464635cc931a72348c6358be29a335c8429285111a66333441d8c192e46289c8c88fdd202a45543ba8d6b0816032c221913f07263d72679c0e309d7174408e814d02960eec07f83cf0e9213acaf082d4999b3334679485985e2289a2f2c0e30776174408e814d0296173c2f2814909ba1d2408f852111d22164647cc931a5d31ae061901491d317441dd84dd0ca61d2242cd7211a6620ec8c885110a4a23a460c8a270ee61b6c42c84432f1e4552513c2f72f1921660a484db10b2123a474d7211a66211c3cb88e890b359ac1a588590d960e1c0eb967690b3062413782cf2ced1d2608e8527079e023a2f2d66b0ba204741dd811f01fe1efc1e7808f09d60f2412b82d529fa17944c985e70e9917969838749032648722e7c8cd01fe4cfc1e7825f12bd0eee05185ce81c70eec07195071a5e570405785e5060e31aa2f2ca492d0217943f88dc31026252c6fc475f874e071a2f2d78b2f2e08a45de45d98a4a112c6a98a268327) (ReplayFast.packedGroup 6 0xd4947457d8b7216b41db456b895a36d2285c30517f913ae6fa8df927aa33a2264c22914f511e621b842f1581103e28783bd0836103a1ddc64313e10e866b584c91b410d3626d84550ece35648f442978dae1d0a132c56b2975083601f928a834706fc0fe405780ae5cb2071c0e3014e00820c9d39d283e07ea097d4d725e2075c0fc41218eae074c4ef408f8e0a1d5c04782472bf22492047c5490a9a152c123925880af023c4a2805681bf10dc219926e817f02fc0608bd4811f015c1858121011e0834283851f0eae037c0e9831b1b3e068a06fc0df2e4604bc09040df80ae0c2c090808f041a59fc283851f0eae037c6998d9f0326074c0d1c1a326325a046cd83bb000e23340218de68347031c0d18264841b18849cf976683470c2c53141938a6220fc3d1812100ae064c98c810b0776467446641938a4a015c090967f011e037c223885d0616147c52496e902960644466896d034656640328067056658bc387829d29120b3c1d981bd25de07da06fd67f015e570418d91b7149251dc9cf93192d0219bc3b782b32b02372c2418f22811f015c09080df2cfe023c275972281bf174428f80df01520eec52740df8616074cad987572a4e141c46680df0326226cac0408f8242023c097c2332cfe11e2047c52500ae0484b3f808f088e04ba0d1c3bb02862e2cacc89b2825f59fc1648531107e1e8c420879d18d221b442e830b0492147c0ef81a3222242e40be90970afa1ecc339812f01220eec0a190731d424102097c507119a03bc06f812f1302454a0d1d67f059221742e8830b0a0e147c3ab85250986068c1dd8143171656641a689b30766248c2ee820d09da11544298cc72a25083605185f90796075c71b41a38a6220fc3d188cd034603bcac193188347141c18588cd01be560428f8757031611f4276845503460ecc49192ef0b56064c42941a3919a0c2cacc8a44831717f410640df8e0a1c2c6638851032657e2047c5d10616141c28f80af2b8218d48db94691bbe023c366931903ae037c49282968243062c0d1812100ae547c92780bb276a34dc43682b30cba109c87889250d1a13520c5c1a32e46062cb90812100ae273c6348d37063e211c3cb84ad0741062e09080192b8202bc02b924f03164ed41598a492632589c01b897c89d708cc23cc229182109a6a6b877e8243068c02b826902410ffe21b8e46869f08cc1148c2a8243015c9da870b01760c2c92787570a4a34dc223842721e20acc2e8910102fa0b3c8d781f70bee0d3a08cc121023200821d0c22909210bae35b89d08347015c9278057276a015c17582b30a4a068c11983ff1bde0e845a3847889232f34a8e8c3088f3547c87c90f110da130c1d483a703950ffe02b924f03460bac1ff805705664ed411985250db60e846608531107e1e44394872d0ada08a4a8f90f910da130c23f90ad06b65f4487243a18e161c141858757015e570400c83a11492075498c8471090600dc79143ff80ae149492782b304d2111c66090f084d34ed43858705249e0c2c3ab826903a60e82175c1a304660bac02b8347139e174405d93b50cba2494ad38b8b2b32178c4c7418b80ae4ed405d865d124a062c4ba42eb80ae0c2c3ab80bb276a493c382870b22020b3c1d08d3105d50e8607d896e8347015c0d1839d0c82493c1599102873b34ac9578c4a869f028c054880108e10b2621b842f1a1d068e1648c1905d6273c2e88057061614941a780a301520eec5c584712b3201940338143068e068caac898f12ae52221a7d625068f0c2c30e8629040d0bae02b830b0a3e1d5c292844701764ed48aa90f10e1611e4880945902fa55dc62692f08593174402b851f015e51a46ef8a4f2c3e09a214bc499092a522427395ca84d30c2c3ab80bb276a493c382870b29ae03ec0eb896e84cb2e2c466425b8a1654aa0e4c2a3052d068e2f795a883270b3caa1417b84760a7207dc6330c460e1a071cd4f0041037eae080fd28d2037a047c635236e1ef40fd405780ae038c057808f01f505ce0698cf2811f038c02b94690a4a17440a8808f01bf019c06f83cf2b65023e07185d100ae51a40a880af2b82179402b950701c605f4292805b00ae14840578505011e1d6422a84ed03fa18bc4fe958a811f148402b80e328d202bc2e88ddf011e012c02d806502f60d6c0078a4f0a0a09240ef845d149a064c24a8715238e16542d6892902e634e46ae826482e744fc84e8fdd068e00ac93281728327064c38a85ad2b51064e24c84e72b9618bc31986230ce24a142ee85be82f7570405785050a4a130c0bd8490811f015c07180af011e03ee29085d128d2377c0aa82cb235d023e07180572cd614942e88151011e037ea3495c1015e141403387bf079e0f1c0b381fb0c5e18cc31183870696112406f408f81c6174402b946902a214840578ddf01f6023a0c4c3cf03e903eeae080af0316096c0f795f91326125424c84b72c0d023e07185d100ae51a40a8966b0a4202bc6ef8189092a124437f84e709d203ec04795f910a6064c36595d881f7570405785050a4a03ea0c4c4b701c6015c0c487310e72023c13541898a4a148402b80af01c61744a348ddf2b82141424c817b89ce03ee70180df87f654241ff408fab8202bcaf040579982149406f80fb0a4213ac07185d1011e02a452781890742028c010817d267e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14840ab814b0dba4724368816b276a12642498cb306960e541c783872e7e277c376864322c645948ad872119d105ae1fc88f12cce56c2097c1d30ee2474c17d929b24e223dc2db81af2392353c1c3408f8a4a111c02b80492a76023c0628157025e53440dd8c4c825f012402b8525088e023c0a58d330699023eb7e81d305f654ec15587b9253649c42db81b5035e26fc6a7866b0eae147c0479459112d038e32e8d9a809304bc1ff804900cb18bca2a4049825e015c17e96fd0a4227dc0ab967b07fe0124b7489df0296274418680650f72038c1f58e9b02d60b54572965329890fae1ee83ef07d505ae74d93eb07ca0fda071d825168e0b540338ae480cb541c04789df0ce2190423c973f059e0f3c025805b00ce019424e842101c607c40f793eb0ebe05aa071c2d303be038c27581ed07be0fb40e384ed0bba1e1a275c531107e1e441ad816b0736581424c86db0e5a1ca42b684eb01aa3f9c43b8fac89d73d147b694bb1e35127624d8d391a6e125418f86db12de20ec8c891c481c745848af90bd226e19f43e540498a42055408e80e3015a05fc03d832f020a0122047c77d011e1dfa1ffc0572dfa04bc4e885250a420bf4189967b093a0ffc31798250d261a5c2f185d7037a1e1c9cc81fc87ff14944e8844901be0ffa24ed67b05fa27dcb7e849d0ce2356464d862f048e609453295f905aa19d40ea85b50a4e522224ec2fd13ee1484b7e877d0e0a1c2c4369653011e03ecafc8a651b365a742f189fc891f01ec19783b288f30cb431981810bd2164a1ffc5250986358c8aa41899b6a3884b368afa82d73d7406a8fdc825f123c1ff805705fa0c4c0ab812f02d607040dd8699093a016c03d89f7251606220b5c05702ae0ffc02b967b2dfa04bca2289d108f217bc6e686992ce2181420c974109d612b40b5851116c62c7c29782e329b505ae7108afb02d636d223cc5251132110c23c466d9952222457d448f80ae0bf42908155023a5a041ff8157025e51144e881df2cf6289c2f78dcd0d3259c42478393073e0ea403d8a631d4e3aac33693711cfd123e20c85ef091d256e4ad87ac891f0bf429081552d02055c42681f303e2071c3dc91f7035a123c24d84ea944f015c29282fd062604bc44c84430d32070423c43ff80ae0bf41898157025e51144e88525088e34cc8b08479144e5ba40a5928b07fd289e290815502e6404408e8035038206d40dd807d22b642f484b835b144d11e64e693eb2dd24a2a1ffd6fd038206d40dd83ff040b458483b8fd522b642f484b93a50b2e0814a5f43ff886e10bc1ff84791b62334451bc4f514190d369f592c326a9081e2879408825f015c10382fd2dd206440ab8313251604bc02d81bb031104be10396e900ae055c94585252cf60bf4b7e814b26c60c4c290819113a204bc9da8c9b2e2a57e433a85ab0b6a522424c84950b9e0d3424d841909d504beb7e85b31ab204bc3828d190cba19be2f183868b9f0ecc9d181c6869340d40929068841316a41a4420780ae5bf42e785ab25de015c29282090d1a081c33a81d703ee06fc4e6420785fe19742f1820684136094338866f05fe35740eb83130412561c6c245cfad02173a3b7c68b1399173e4e880570ede384c5248a371aba173c34585f70c52366c6ac8d6b1936015c70985cf2cf6148417e89f702aa5c5408e8173006a07c403e82d50f72123c1d18e9b1d56394473284031cfd366e17f82069493015c292876f2cf6384c6c28d191936148417e89f702aa5c5408e8a49008e05fc4b04d1985fe197468c82069b0b19c4223851f05fe1df44df8897011d35ae36f85b510c5357633882ff062608840dd8d4e9ab3471c2d992d2841319c422387570a3e0bfc4df83130442516415582092bf1354e96c92809a9f075caf14d1990da27f24e6d57901b6034c76b417382e6273468c42218ce2535c1104243834a090c16a4d3183a6066c49b8b8b23920ec2106c1d3041923de938819b01c5090e12181a711ed33ce0d2927099d337dc4a78ce6999b13c46ca4cc78afe5bba660c4d925a9323e16780ed079d31ae28f962e9773022ca2d4b8d8a9a4742572c14b0f72594c24c4ab795564c320b6c45502d9298e2908117079e2e32529d1930f524ef455b44eb8a6220ec41e91912326298c529944909d5298e5728df694a75d34646947b186e30e43c78ba6884337dc531842114a52e36a5387b9091d05b6384816c956f503455b4b47879e0c72531ca7d15e624146fb4a53994237dc4828bb89493071cbe192088b9f06ec2e781fc944f01442b8887693fb06040e343eb83ea0fac02384ec841b46fc10681f693ef005c004819108e1274602b89d11c25277e21384371b7927461588056931f1d6407d982492fb00ecbbe496f9b7a37cc4d88c108ff73ca43fd90f892db5814247495782fa57448d7492992f64c1244dc05b270d218e34c89350ce9214e92393ae909b213476b80d51ef121467ae80cf2029213606780cd1d9920068208f47024a41ca3dec1f90b1607d23dcc4e904120b523cfc4f309e22fea3c3c455041257e41c3476f82ae015a26ac5e309a91da62878d1109e260244f8474984725bda39cc38306ee3cb2387c33b081d195e2568d4a8c472f5c69789f71a2d176636485d92e1917f61d7803b076d179628f944c8bc31a6434b85d30b211766b6792528b9f) (ReplayFast.packedGroup 6 0x55c5584a7380ae062400e80490a4a055c05b8ae5136a29ca572c53110764644024852527e602dc3008a739fba3f5425b84428cd729a43358a568777030c1dd41898312269e0ab8056831301241108057016e148458f81892486493c321886d15ca269c5394ae58a62430c41d8b4723e6143c1de820308250626024822115ca06244d3c0c3134d2b960248ae50a612d1e3008fdc963f148402b82fd0092088424d8531107647cc58f92430efa190c2419319017a081c5584b1f893614c4024822115cb2ac441d919127e608945c34ab1907a1ea41128b792cda297a539c9a70312143c275924311bb20ec3218a728313269c28784eb11ba20f43d484ad031129ce8f9820694df30d4a1a8b12934f12b4254497d9bb63204a248ddc909f2b4c6ec898318fd147e28f83ca855b1b2415687468bab175434c4221885e015c45a805702ae0124110805709e2213c288852f107620f48c887a912fa2c1ca338a7d27aa5bf4537497d89e21444297883b232201249f9822516dd213e4278c3318162c4c54084ad2d41213e7098225174629b44c182ab1651180604e809f14bd17fe539950d1609147e30082d487ab143c2754221885e015c0b78507003a149402482211a6e12b42878adb28da2e0a110c2ff13ee05bc28380b70a3e1df438292430b66493c3aa82210cba274407184e52ca6269c16a884f2b1a4c642418fdd22da0f5489042218a3e0bfc3be92430b66493c00e87550442111c97885ff22aa1d948af82d509064e7c12c94fd2b7225f44d94aaf85b20b745b548dd85ee237242fc2f510bd1bee27886fa94530abc51444eb89e2603a1f6c3ed09d5081e20d82068e930b843a444d78a1e135a53bc75d14ed0be617c927a836701240d94a99871a4cea508c1d327852436180890c93e715bc4f9499185b6284231dc5f7132107ce0f9863a94c70b4c92e4a5186ee4dca096c2ed02592626183898884c30ddc130476b8c5a1daa524c2ef05da2f0247bc4f311ed289e27989fe93a31e944e843ff87fe0c524ffc2dd00252746471849709b61d9431284e5124a57324c7c2dd05b62b1247bc2dd11e312b4009405791ee01244788057045a2d7a02bc42700ad25be16d95d692c30bbc1788bfc91ef10bc02b48f19832015a471c4970ecd1f2e2788d928f731834a74479f85ae575a3b7c425175d1b6665d94351655185654694350c2a13349e243a1895a2b6a044c4f50a6220ec41e91910f525cf40448d1528f632b2044d50d01124f545a84089af022a6202bc0890ede0e8436c805717fa2fec3cf82f10a220b742978877108e2fe43cb97972a3a2eb40e48bc080af0bbc02b8d8d1b16144427982dd044614bc43b8b5f107a211c6c491930f2e53a4b1897970c0a1ab4a878c6480af143c02b87cb0a5e13cc3dc46d987422fd41d080890ede015c17787b905ba21dc36c47b984462daa36cc223128a2da21d0c0890ede015c1d082290db22c146058c090a222a3236cc4f10a1e603c42387970db20b7454688f916251b6661a8b1111da0bc4bcb82d9177621dc0e48c308743015c3b780890f720e84278850f301e20ec42391f30f2e1b644768a8d11c523b65888bcf05b258da471d51d15fd12a65bb8dd909522b4243bc4ad2f41142ea8e8ce481131dbc02b8089045208b4581408980ae1dbc3dc8089074308b458240898f7213c428580570f0e1dbc287980f108e1e5c43b82f12f2e0224116962d15f902263b787870a16015c3dc887709e2143cc0788470f2e0bc4bcb808905b20c3a044c50b00ae1e1c3aa8afd07421744b40955b0112293243bc4f10a1e603c41e880f1626027c4a347b984521dba285c7870ede1ee443b8bf314e2143c27a852f108e1e5c285487780ae21dc1118a5c90ef21dc1118b5e90ef13d4287852f0f9720ec111919127e62db23dcc7870ede015c27887b90f96143cc07883d108e1ea43cb887714aa2a0444cc2d911f121dea86830516251ee643b87b90446297a3dcc4f104461ee45bd487789e2143c37d980f108e1e5c43b822314d921de17782db061d1f96181811f18b91f2e5398c0b0f7314443f24787ad465cb23b8c50f301e2a3441e8b4d13fe2c5236cc5212c5e5a0432186d88edf015c3afcbd70e1708945a246d18da22ac2366c6cd0ec91bb673a93f28db302f410346d195322abc338c4ad0cd7144447144eb89d62f741188b0089d708ac1128b4a88f32c0404f8bd288430fdc23c89b1084112766878231168111e624e8bd4884310845f043a189d60fdc1d0847911420894409850317a513aebc5822d04522c3c5898b0315fe1b8c278977288432f54580842117a512761128b4288f32d0c4d88b008843143c54643ff91da575a1fcd66b0d960e1a1fbd77117c50fbe1168b7a87db08cc114822d16190fae3df88cc831b0634021803f11990e5601a8d6c871f1b64009424383a6090a1a6c18128b207f20d7c17d2a7a58fc0e2805f001a028c4ab416b80760ce2097c52127c9023eb298960804b169c0124049811e015c024953b05f6074ca91816b13d61dc4097898f14a21b7429083df07da5a5a0b5c057009254ec15596fd03a60bec29287b9011e548c290815702d60314106862d0c3a16441e587592bd905aea9d929b24e206d40d7876f2a71023e0478057009254ec0e989d123a65bf43b882ab025e074c17d87b92a0e)) (q (ReplayFast.packedGroup 6 0x88404480490a06211c3cb919f045a0ae4b168b1c857313ac2788089045a140c423879710765c9c36d97650c8608841f785070eaa23e415c91f30a221d44024852100ae0c1c278897f077a1f9c22684ed0932052c10f948503b60f2a24cc52102aa126405e870e89d702241168503108e1e5c8cf883b07de0884024852100ae5a0408f817b017a2474225d1f30a221d442788b1b164a0ef42078cb306760ae461e844d0fcd0fbe11086770112012402b844b0cae13ac16c83ee89d7195c02b8049011219dc110844b174a0b741f7c4eb07dd195e044822d0112140c4238797009223e416e8b84889713c40ff9681017a112c1f7850f063e20ec41e91f3232627c420785a1045a2e9448594e92c62184c30494ff10ca212c35786b317460724594444b89e2140c4238797045a0ab68cf82f10a225a0406282f9089612b4156838e88972c94156c5d114990886bce8089811234cc04484f10442055c156809f0896351c3088657167e14ba32bc83d101e51d4691444b81121c4411082ad013e140c41e880f0462055c4a38d1c85f3047c48e42ad82ae01245a58b510a0620ec8c891f3055a195c59542adad02269c5a1422181121494156815d00ae5c2417c844b04620882225c09f09e251b4a8684cd0f5a1ea4408883d07b214c43088a6e85f313c4288850328da20ec8c882310a222bcc33886d119c90ab638880890a4a057402482f9170e012405b8a610a0620f43d4804909e2149404e8a472a0a3f5415a844b163a5dcc25b86db05590be60248b8700921d5402b84f10a0620ec41e9191101e217c335809d148e21d4a3a897f05f22c6a335c51112b619ac368c11f0da121d6281883d0f5213c4a8282b50cfa21d24bfcb770ce22cc242fcb9b14ce260c3388b2316720be6b40811f05f2083ca754703813e1c0c7f247118112012431e85250e22055c42f809f0c2a35143088a0290bf1494024863d169655a45a747118a4a012405b8711013e5292388c049016e149431e844701bb457c7ea9219013a18345354089885e13c402b808901ba055c38894570c0a33a442f883d0a5e143c2888a9e90bf203c04f94751a2d1c460ab8d190e22055c2888a8d1a59037604481571a5e022406e815710bd21ae183821f290a0b3cb0a847090bf13c4695867119611c466a6809f0c29022602b830701121494b83815c8113012405b80dd0a42015c18384f10112384c388886b136a34e429888410f3a217a435ce1309e2144429788410f3a027c42fc2ab1faa384c18381051f1e3a847d0814b109a06d40dd88a512fd1c464ec8531107a21043d4879d170e13c4335809d2a0a59bc15b8ea11706217c5994497acda290206ec67709e2015c0ff845d2d0202f45098157167e14bc41d883d108247cc407879d1a32125c691809f01ba0ef41038cef28ea01dc2d094b910d653fa24bc4f10a5e21043ce883d101e20ec8f981572d0202f422e8d19013e037403b8d17077a081c6778651106e51d46a994b884df062c5bd83ca82f75a0406380c5023e148418385d10476292c1f587bf02f6293c974803f0e22125c1374d1982ae33a60248b44967f143c2888d22942714944ced6fd02b91b461528a128caf5b545a144eb8a1e13acbde8b3e81131b4404484ad0cae2674b9e4cb38a220bc44784c5d8b1216343b24c198cc65ad25f9d8211661269e32289a6967f34045468b3e94af027c52b45d58cc617520d4c1a904392dee0ed821a96c706645a3d2ff27852c7e28394571cb6238a4fccd1d1a4227e46244b03808e090a54fca9f1a45292e3aa830104760b540ec92e9034e069424b87bf14952ac66539435164929be2568e1c94834db4a868b26934f02f4103431997420c6470d4907a6da543459444d184721344b4647038c224f8230bc157158d08860ab8af6831312dc1104057934e06240248057160629c4a378bf280af1c0c02b81890c2e055c0b7c4f509de5d040b78ac6920b4db458c46178312185c112804904562d9a30bc0490312015c3818617003a08945b6461780ae0624381861702ae0124482850f044a2dac5b48b6d14ba02e4a98866113a22c62482c0491209185e02b81890092055c30b84ad044a2da230bc05703121c0c29082fd009224140618427063e20ec41e883f23e6464c3c882250c2d239615581ca8c2f143c33b8b6916da239452e924301c65ec4a66877d0c8615a435786db082a104cb8e859b077e185a482c22516bd1c0e0c4890684431c0c11045ff975a4db4538455d9b1228346644221854e15720c4c42f044217fc0c48905013e18541188c2c8c2b13c430a4905831217fc024822100ae2c3458896bd02ae29520c4c5ff0442015c4828189044a00740248b9f174a5af40ab8a6c93b312b45c148ef91de172a4adc4ad14d1241602484f1120a08945ce8a4102ae299a2ffc049044213c402b895b156200742ff8c3514de27645894ab180ae0884024895b15622b942568c310fd2301a572c4f10a6220f43d4919328ce50d40ab8a7e95632c14588850f09d620f43d481572cda29522ffc22112b617fc02b4a73986250d458745ff8092055c27885110a5e20f43d485ff14e61fa4a368a7e94e729545208b1092b72ac4110818900ae0074539849b0092055c29280b7136a3f5422185eb044a13c45bd97790a1e030c4ad4ab18442015c28189b10092) (q (ReplayFast.packedGroup 6 0x2d1404f95711a2d1856281883b23224f6c41e91930db210842f2c2a90332246c00593c3130e4e82210c42f084111e6217847917c218545804467803e025c07380f302f6179469585070a0620fc3c884a108cd1796281883b232220fc3c8883d2326203c21784a128f213ac37088390c86179458a884318a917962788a1f2e3a2d3c2e0809f0d261814ab8805689d72d344218d4888cf1b84b8c872882f7007c04b80e728f213c407987530a0620ec8c893db107a47cc217817b0bca32da0bdc097003e039ca3c80f302f61d4c23384eb0ed3194c0058a1089d7140c41e883b23e6464421784f109d62f72233c4a109e225742334753803e039c281883b23224f6c65883031ab6090e0e98243143a18a42c8857926c119b690d81068487074c18191bf304a028c12182d50432031c4d0417b803e025c07384a10a4a10bc0bd8529897a6072128d1a3097a3a9a0bdc0f3003e025c12894790a0620ec8c889cf01ce12840bd964b17ad094600f809701ce140c41d919127b620fc3c880f3094251e4128933f0d5a14a417c8729197114a6356801f01ce0c0c29481d32eb228740c08c208a53140c41f87910942374c250817b97be05ec68f4251803e025c073947904a21c5c17c8a3484a3007c07384a1085e140c41d91910a5209443368753107119b60e9960d2786190c05e87688a53007c073852918a6592c5d44529803e039c294964b143e2f82294c01f01ce12845ef817b04a103ceb9680978a52055c00f8097016e22d407944d395ee08c453640f3936a59ec21780f315d22becb7e8aa50e2e1b947f440f389e2241c3d4883d12322b8a04bc8b503665bf4b3d84f1094210bc286852b107e1e8c41e87a91076208c3eb88470cda1f2c54b8aa50472044c37287d504fa4f64bb1847308ea03cc07c82bf05e64834269892f012e03043c447cbaa0a5c6c15a82b727b23112294c1570a511c6e37794288cd708345084529885e19ac17e801f2dfa144425084f10a5220ec8c893db2e0e12842928717097a45d43708ce68ddb074ca088839056a190c1a1821f0c0a0832335c01f036602dc20e81b3085e5bf445a85110e2e3fa4439946d11e504f60be8957027a09c22f2c40d195d13ae2068bd488cf05ec68e440d8ea20ef432291c52826103423382c10fc5106e3568a0a85f334d43708cb884a3128468f8d2118921b8443e417b89e2106c376416f96e250d46e440579a4250d45a1401f80ae05eca29816f003e0be438882510bca0b6427545e580921c6a275c4eb04661f2a128c01f0bca05bc0bd804905f219ac3888057267e1424b1686ad0d8e174c32b818d061e1fb43e88ccb18ce094407788cd1832067495f81c68cd7007c024816f155e0be4b9087110cd619c2388c2f105da335a17cc05705f205ea387c2f10cd735e418744eb861e1fc44098d9323163602139c1d902cd05ee2f284eb2d4609cc00f816f02f60124338866b05b22d82335c2f111f221dc3f5919127aa109c66444eb803e01240b7817b045a13aa139c01f0e2205ba0bdc04902de179400f80572d0219ac13986710e221c3c0bd86568e3708cc5b347118092199a387c2f110ee1b462138d808cd701240b7801f249e2abc333866b0ce308b45b6466b895a0bc4bd481db10ed199e1168b688caf0b6416b8b1882df05bc00f8d088bcb05bcb96456ba6da311a2b2cdab2a3913ae5b48b5f16d62cbc28782ed11ed12a66888a0d195905be0b7970900ad05be00f816f095201241188b60895301246c3850f02ae2b046d689c916cd126655c898318c905be0ab816e83b7109c6c5416f80ae5c240b780570bca22e4024851102de007c2138b5f1b12272455c416f82ae05bc02b801f0bca01240ed8ac716da51bc6c641dbaf8e5d3402485110a5e20f43d4849882df015c2f2815703b6012400f8b6d0ad605bc56385650a61076e0ab8049003e1444ba681db2e9a14bc41e87a926b2126615c946d1575112e9b68c6687df2b0c9b68c6e8573241452e41db83b651b456186711535076e5b48671165d0226a4b84430d31007e00f81db011234ca0edc01f00ae514c0ed422189e22d3c5a58b430c1a462c41d883d23e6203c49f820683b7088411681db009208841198b8084e7141c3ab830718d6199c108821512e628741ca870d124609ca110c01f04425a8c11081db0a4a111c024863d0572055c04f915f0c2a0c663088d44857301240ab8b4f252a2d2a110c525003e076c2238049016e088405e8fd5013e0ab6278809d14b2297c18f88dd0171088602480b703b61494223801f00ae057498c82210172199c9da8d9b090631748aa95b9095a276469b94a115b5088605b8525088e18f406e8221095a14c441e87a92a1a1c0a139c187038d0886254850f151a0c6457c41db803e02262f28056803f10bc0448221003e08b40248233173d007e04484f10a2214bc42387971132007c04484f10a2214bc4238797233e20f43d497650c86088402480572c1e076c13982ad046656f459182af0d9221ac38d80c507d50ab61198ce52a3a2e72139c23319ca19c45cd41db8466299a00fc22101120c3427880570a4a05740ed82d9003d076e08f827309e2144429788470f2e467c41d91912e4e1b6c02482ad03b607245f9941d1645076e3aa9681017a047c290844b163e076caad4221811208b40248b8707de) (ReplayFast.packedGroup 6 0x29821f5c0bb088e1a2cb6d864681bb057c28684a102ae0374a8f844c81bb02dc2178525088e18f41f580dc889b13c4217852b107a1ea441d91f30176190c0ab8497089a0894572449786165fdc24b444d94be39c452a43eb885e51b438142ad84622d3213dc01f055a3ecc05c827b012e039cb51842f0a6220f48c9852500ae0fac31e84470176457c3218221286a0c621f5c50d085e13ac298883f0f221e8c41e919310761f5c29186770e1611e43c086db07d61b640898a0b02625d8cb8e827d0ada38ea1f5c7570ea610bc27887711a590ab60ab827b812e02e413d84a1085e007c29280b7097a45547ee8447013e027430082ad2a3e030c52a434dab1e4c6213dc01f0a4a266420e80b71bc612f47ee41f3800e001405483ea817302e40f98787012d07ce29280970366143425084f1085e14ac41d91f30fae208c05c827b069a0c2c3ab972d2ac211340e981210176140caf286d3055e544c8d785e703e5140e321812103a606cc286830b003e27e44f880bd00d301a498c444d894214345eb84f1085e14ac41d91f32abe39c41158d1c869b148c18587572a3e191c05d85490a9618a432192bd287a1b6c436815d0a062efc0898473089a0d32281ce71195e57bc08982f32332312213dc0b90366128404b827b0a4a10bc00f852884f7547c27881b3094210bc286852b107647cc13d850b1a42140c5f0450baa3e19dc27881b3094210bc286852b107e1e443d1883b10461f5c2858bdf177e044c50586e504fa5c7423a97630d6a5f42285c4f103661284217850d0a5620ec8f985031a2d0a2e08989d484f75cb43ab896b2a3e19dc27881b3094210bc286852b107e1e4441d91f304f6268c6908d4917c2315473880c30c86193c32a85592b021b6c394971d0d621ae4477427b8366143427884a1085e14ac41d91f304f6547c1458503aabe39c2145cbdf143e2ea213dcd1f143e312205cc1b30942025c291842f0a4a09ec9da80b92dba492c323854f088e1d943989154817302e49da85b30366128400f8525097a455422396732fae5bf495b427b89e206cc250842f0a1a14ac41f87a3107647cc04b8523003e055c92196730c860a2c05e89f1253e09ea145d3b52632042c145958f11be04c4059965884f74ed436d815709e206cc250842f0a1a14ac420879d107a464c3d4883b0fae148c1858503013a5414b37966d1d420ad415b884f04f65fb466f4503acf62b4c5689449151111a60858469263202f420743f394622b52128c7570d925454b6e86211195046e8c987a92c6903ce2d98868812f025c08d8967012e007c18680e7085e546c42387970a1a03cc08d825107e6140c4e7842103a60c1cad989cf0466387c329817d0eaa07dcaf286310dba1692281c1d3085e546c4238797107a1f4441d87d704660c1c281895f046e142c6228ca505da4f644d68ca88a17141c16b982319ca5d64b78876a8a07140c622951d1955140ec118cea87e70c3407384f12f1612842868233002608a416e83f3185d094604b801f061a039c217951b107a464c41d91f3094203cc08d85250a06142c2a882508a17074c18087690ca62844b0680bd0dba190c120820712be25f2281c0970236324a1f9d67f18690e3e2508012835f074c46195268237025c18684f1003e0e3c21780e72e4e08b437086ef01e6046c0d78b3b0a0610bc1f94503ac5a2cf20d7c01f012e0e3c079811b061a039c278842f2e4e1b8436d822d045206bcb16890d161d06be27897270db624341f98b108237140c278842f2eca190c18680e72e4e1bbc370811b045206bc3aa850728622f4418386532402579436e41af908e1e5c28884f10a1606bc6728421084a337a0d7c83d2326273c5e782af0bda285c35681ae8a1733fc5e889cf0841046e278842f04765c9c36d850b054657dc11d959106064d7cafc922d022a046c1e78a1d03420e1a285c30d01ce128429284bd1d4e25aa233c6c904e65e92210c2dd2f8a142a206cc0126bd0e3e04b84f10a0608b44238797233e0e3c2068b23084a2c6a206c38f012e140c4238797233e13c4217801f061a039cb9386ef081a31042128c38881b13c421797650c8658342788503108e1e5c8cf840d0ede2eda206c503108e1e5c8cf84f10df6257463d438f812e140c4238797233e08b41c78b1d0a06211c3cb919f107a1ea4b0784f1085e5d94321801f061a039cb9386e12cfe18b4b018a92871f025c278801f061a039c25082f10a220e3c04b8503108e1e5c8cf84f1085e5d94321801f061a039cb9386ef081a0b7462184212c1a2eea210c503108e1e5c8cf84f103fe2e42206c09709e21c3a0bdc4a12961025e04b817b1a5d09ceaad82a30bf64654ae8417b84e605ec00f809701ce51e420682311a511036281883b232247cc41e842f09e22d2c2068b4284e7007c04b80e701e6140c41d919127b6119c1398755084232c43a9d55b0c47076430ac23b054258543cc92a28843025c278862284e703cc233801f012e039c281883b23224f6c41e919302f61b64181823b0c2a0a8c21092e9285e18dcb67826d04d609cc006461588ce03cc217801f012e039c250817b28f2140c41d919127b620f48c986d90476149427584bd2c963a9c23c955b03b22d1404f8fdd016a0a84b0a4467803e025c0738503107a203c079817b09e2119c30a94570c0a)))) (q (q (ReplayFast.packedGroup 6 0x20f48c9883b2322144417289951cae090c14f816f14ba1544538429fa326000c1728e570f520ae421b85ff0cd657f43028a8705c647ea121c2bf107a090c14f823b2a76502c5384243857e20f43d4883b2322128428883ef0572090ca9886ed17590b963d48ac126da3a2c63641af85e253a433e9414827f04fc5ec81ae827f0b940d784ef027e000c00f8999063250c40ab8c672eae467c3f888130da2546a18cc01f000604fc0d782e5133212842928157199a217425e9757002a0bc444e88a11262209440985c108de4ff419d836708320ebc6a842e5ae4206ba12dd3db02261c6a0d7c01f000606bc6d1825b027e0afc41d88470fae1e5c18c8d1505ca31ccb168db504f6335c116822916da58e45fe42e5af2e25841728710835f04fc12d8003035e0eecb16834d094239343708d94869b0d3409f43bb835e0bc428880032cfe195c1c7834c84b7000c12d8d9885cb01cc338425b85ca04fc001801f1332128412d8d96869b007c4cc431982ae04fa172c13f035f000c0ab8d0882f712b4414413fae9a04fc001801f02f606bc55e8ac709420afc1788e4d108e1b84377879715862a6cbcb8097150d06be00f8003027e363c25089bb1b3105ee4c781af157a05ec56341af931e363c28682bf107a211c3d491930f2e5d7c9b69637063236dc6398cd729d206bc1728db4835f58dc66b823b012223c44b081e9035e2db218cc4a113750b960b78d96858754ac1a1883d0f520b9209fd74d027e081c00182bf107a1ea413589c71a1109ae2258aba8443026c5974167a8ce2daa09fc003040e059c09f8755057e20ec41e91910f52088468a8aa71a2212a4b25823b17a6549ca338b4084430afc41d91910006366400f8525097a128400193db04421b84b2591750e2e0a7ca9d8bf48443000cb7e8cd2827f059c15f883b107a46443d49193027e34545538d111a26592c9de94cd17a6024430291bf2aa62d0209fcabb057e20fc3c887a3107a464c3d4883b0fae4644250813f1b6a36dcb34919701de1ab4ad78cd702261b94098827d0e5a0506038818f0b82239209fd1930f524f6c11094112c960ad409f814101de0244135935919a909ae1a191970c0a1ab4ad78bc1237e554c59742219b663a2c669416784420afc41e87a907de09ac0b342c18ad62a9a135c2bf10764644a0882b52c9620f43d484a10a1a2aec9b6814128e22eb40488d3b1631088615f883b107a46443d4919307de090c9b68c7318e2592c174822084872b1450f8a8684434db40a08c71175a0244a668605237e554c15c4207803e000c6c7416f8546254a0b3cac726da31ca05cc0bb0cba547c9da830b0eae1a7c35397d705aa0774ac6834c812f1b24a8a82a30c4a18642b083d680e70c0c121406986060a8c11d94252d9e09acafc95f702ce15842064057822628fa001c4f1003e015c18680030fe2204c15f80e68007007c04b8057017201cc001806904425a8c0b78233045a2e720b7c50d2ac21082034c4f12d4601a43f687f12326204c1ea82bf02dd01a6ab0951f2d4613c403482bf107a464c103822911d9081ea8e943504522bfa034c0692a3a2cd41118bc680d32e3c1118c1e8007015c278801f00061fc440982bf0441000e00f809700ae02e403982c12d46148c27882210a1a1284296883b107a47cc8c9800303a6048418c82c300d202f41dd955f040d0eee1198dd4858704840e9852306161bf450e82412b020b0c3de870c863313c421094e9048218148df82c38152028c3cc8a4e80075a8c1148003046630b2001c4f10a1a1284296883f0f4620f48c9880f108e20ec21087b900050b06b51830d09e2547c05d86470c86177c9da95610db6039c28684a10a5a20ec41f884723e61f5c3d18797058208a418c8bce858321b4a8e83bb1786081c05e93190302042c70781c6857f143449e40738172025cb51807280071d5c3cb822923e6128428684f1180a24ac1de896b176e5e5c15f82c10586000c3f3407380ae08b403980b900ae025c278801f0a4a5e1c0af850d0a5a20ec42387d70f2e0fac1ec82ea87d70fac207827b1679103ea8e8b3287d72e84a8e8b3a87b32e14278850d0a5a20ec8f9883d232608a41ec8757143e2c1c3a98b1c87b319dc3b684f114e62e844808b770cca53a450b86130c12517405e80c5040e103c30a85a115621964359882087770b74c094073803e14941dd84a100e60bae699852880e713c41dd84a100ae143429688470f2e20ec3eb80972a3e08a4039849105d609ec5e742eb812e02e4a8f84f10942015c286852d107a464ca748a1705d618143568a4280e713c404b805701720eec114951f0942143429688470f2e20fc3d1883d101e20ec8f98c1307b224cc60483bd18d22eecbcb82bf05820b0c3f18003889e1144234813100ea033c06a8073040e103c3c49475106e17d42d080030aea20c21ecc0b9012e1d5c4b582eb89e2128402b850d0a5a20f48c982eb142d0eee00f815e86330bb408991c32c6d01a6185806884f70bb448f963684430c3407340dd85de5e5a05cd79d00af025c278801f085e02e406e80e70a1a1284295883b107a47cc407919304f65a8c21784f100ae0ef41dd8221013e50d418c83d88443557c11043bbaa3e02ec1dd847884f75cb406ec097003e02e413d80dd02ae02dc217852507d63f54223c09f013a) (ReplayFast.packedGroup 6 0x1afc4388861044619ea1f7c3ef04522e9a1f7c3ef05ba58dc3f587f12322204c27982bf03660fcc18f8bae87e7088c59493f316350fbe3ae8525071f251409b82df8a1a0bb416e84f3071d078e11c82df0fda078c3e8824e87d708e4179879a83c71d3c3f587ed0fc2464c0f143d587aa0f661ec873904b50f661b8837d06fe3cc21ebcf492e6e0dac79c43d5af123d1a1ddc04506690d36add977c8683223c8814319863235a46fe42e581c249e2103c81b094e37a205cc20701760b9433080b8867f5b7c3b94319894a129c6b74311878e0082175c30116c50636283943703190b963bc89d085930c040cc82a90ac259e2161c5df058318a434d42b98a2625c2155c61f2a5d0a7e22095b685031b14272424384860d4213dc6610df108360e987552cfe18b469d97d72a76083444b82810621028627c8611014254349e6943284e747244c4426b89f2236a12dd113229a0de47a44243916206aa0d7d75b25e6266a0d5c5b5241608720b3d0d91f6e0f4487841418a26057a09ec5df070d02e69da80b90e310376295968b1075004e00a80dd2d465cb4b3d801281bb004c06e80150006007c2928137094204f40a081671a2608cc6d78d8b084e14c441d88470fae1e5c13d96371b6606ac55741678006005406e8525003e04dc09e8167028106aea8f886d2bdd059e27982bf108e1e5ca8e8d08828332b41148bc12a3e06aa09ec1570a4a007c09b801301ba00540019741057e20f441f87a90f22090c0a08ac502ce4a7c155813d1b65050600a801302820bfcbfb41418a4a007c09b800301ba004c12181132e820afc41f87910f4620ec3eb84a1035e2b0c372971d04fa050409841af8a4a007c09b9741057e20f43d493bd000603740098243022620fc3d184a1035d090eba082bf107a464c3d484a10a1a335454d9471277a59a4a669197165e024407786050d5a5512009c01304865a8c00a4013803e090c4cc84a10a1a037400a800304b6004c61b8c71188e13cc16e892680272664250850d04d6044c68482d705da608c00987eb098e208caf9847284d7335465684f305c608cc0098cd12a3e292212dc1570487000c00f974d020a090c15f883d0f5209aa121c1b307e6107405b8f8e835f0354098413f8af624b206ec1af01ba00543ab955b000604fc3118bf4827f08a409f829e81bb06bc00a96a3002a558406e41db89e653a206ec13f035e000c00f852501ce1284175824301ba090c039866703b608b45b541db943e08b458c40dd8942143406e87f1102614c44fd81da81bb096c1398c7101ba2fea139c50d143e23dc1778bac84b708a45fc4243988e344450f8d12840f1e9405d93b50cc21c1c30f84e50d9907ce19f834115cd046e11d817d023506beb96813f802a0a94b394015802a000c0d78d15027e1aaa0d7c003002a185c00f8003002a368c0d78cd70942143427a8919107a20fc17e87a90f224db4639947116da0aacb838db5027b106c09e41af8006005430b80150006007c6d184f5123220f43d4936d26b231ca00ac13f035e0054001801f01ce05bc0d5ccd1046632b20b7c4a10a220bd4377825b098e546200ac13f02de1d5400a8507035607cc64a846683e704fc0d78003002a081c0d581f3046631b48cf87f1102634cca8d41f3aeae000c68782bf107646444ca8bd30ed212720d5c20702de000c09f81af002a141c3aa9457267e1ab418182432ab617ec58f88e303e607c453191f9119a29140d596608487090c1198dad11ea31b2121c4a11a221b841648880840f06bc00f80e6802b081c00a84a1035e05bc09f80030606090c11d82a31a125d342ec97751c99090e2888003048613d45538ac1150e0b5caeb86451571090e15f883b107a211c8c887a90f2e0b048cf82f118da504c6324015835e04fc00182432e9a0afc41d91911b2a1b8400a91c51a0d090e6878dad12262b02103c1af027e000c00f8d9d1a1633b42128d82835f055c00f8003027e06bc6c782072e9a364c15f883b107a46443d493db132a2a6c5e0936d2f8e30da103c01f000604fc0d78d8f094214441038243098e13d412d8a9a8487000c15f883b23224f6c66986e1238a1572103ccd11b5a28dc56041af840e05bc09f81570eaa000c0d78243054e5d3415f883b107a46443d489950572325436482732a290ae6ba6953b0bfd090e00181af0942090c27a8ac3086e1b84298883b2322471455c4243800606bc9ac82bf1076464441e87a907de1b8421b91c5093106be56084f5123220f43d4936d26b231b20b7c003027e05bc2798daf035e08ccb9441af82de055cba0416f800604fc00f815f09420afc41d883d2322464c9ed816f0486339466a81af1959090e00182bf108e1e5c41d91910942090c4ca82b91a262fec726919f0db6243463842b980060afc250883d2326090c0d7829f80063422121c5111a1e36bc17889fe82df055c00f8003027e057c15f883b23224f6c41e9193094205bc6cb8243195a06bc6684243a3261ea412189951cae06bc55382c117a62d0411d91a3008e046a121cd0f1582263c67888d50586285c6d68c6d16ce1ab4034416f803e000c09f815f057e20ec8c893db107a464c3d4816f1536335466893bd106a53344ca8091165e18148df8bc082df000c09f801f02be0afc41e87a902de2b149b6935918e105be17e8003057e)) (q (ReplayFast.packedGroup 6 0x12f4a349015029e214406981b522aa087421e86df24be127a0a7c14f003d0a2621e85d5099611bc35141a9a0e611b489641a58cc606a206fc0df22ea06944f08b2d19864dac662414f88ba149425e8de321f103a6124806901d2007c22e8289049201a4b6380e9018e031400f845d0a4a053c0ae86150e2e12f46f1849f22ea122c4e1934713c245ac8b8868119c9053e0a580e880df066c03c806e81d309240348421029e03a20d2c52506b610ccbdb414faaaa1852074c013049201a400f8421034a053c074801f08ba149425e8de3202a034c8aa40e988ba378c29284bd1d4e214428292272a9a052407491a8893f117429284bd1bc6142a144c3070a0602ea0d2c30708ba4c6424f815509b2149425e8de320f644fc23691750e2e48c411d9485043a4ba40d38289034a238c3df95ea893f122c24f821c8a1741ec89f846d22e9140e9da82110cd221a2278c19d0bba072a00fc4f1003d12a606380c5060e073425481ca89e30924b63806889d714b4aba883e8743276469b946f074112a610781830f8d127e10c91cf239a16d411a44979cba5b1200fc24900d21494073801f08f20572248c43715ee2e7ca378dd688f30c1c2e894690dba5afc23844258a9a152438e43ef8c4e1a6a1e0c4f31be10e3e27a8ad8857f13cc6e041f389ea29d207ad613002503c62798c148127109c5ea4069812601a4b3d8bb080d3024c0348bd68007000c63640998006311a049c4a9071e01a41f7840d092202641e081b30026541c15f883d23261ea441d91f3012608ac6514093883606cc2868c89084a59a49de94cd232e03d407880930ae61abc63a8c871292030c30381f30c921052212c22b15210f06291943d24964d04291830b077f1d5cac481d713d102661c7806907de12a420681b300261244a8382bf0092148c92196730c864ed436d8317253e026464442bf857e24642798a948133004c31784a10a4a20ec41e883f0f221cb439485c10ada1a6c21e84c1227e026463f833d18c50266250850d09e61abc24b8479084a0cf41df83c1021e2a145298941013207ca24bca8918b61f6c0dd97b289230e3c034840d2e5911a6a388b1c881b055c62543ef871e01a424b849f092206cc1f78c8d05ee103421b899512ba228427a88132f462a4a206cca1081a2a421f7c491036632344d882f70cee0054250961307de103423443ef994e0fbc549440d89ea103224fc497071e127c2758b29152e51bc64044eb8a2226c45448b1b139231f220dc437083512a61c782251639127e1c780690923055c248449d838a2454b8144998866109c62d449780d20e3c45a8491989226c462b422795e6089c534438facf60e3a23cc479102e236223cc4270186104a237c43d2b891096213842488cf2b24a388b6e884b030cb45438f884a01a4233838f08de012418580bb276a535c2d981d710d111be1f6838f8a4a0574385838f0025119e212852502ba119c634886d02fa0abc0e280bb25de28a2233c3ed2ac221b432385df055e06140e2444f86b21d2a206c49f08190fbe17b84f52a32505437386eb0c9a0fba226d3f3089d112e3708aa2884b10940348467089a11bc0ab80132c26112a237c46f13622b22237c15708cf371c697444d889a371c697844d938e11340ab8467009211ba233c46702bd11a637084692f2511be56493f31142204c2138531044a256a233c4a108ce4fcc4508813084e14c2233c2f708ce0afc234c4f315a5119e41d919128222b42227c995159d11360ab8ade889708ac57b442f8dca3402212c13908431494b3e43ef8a2213d4296883d0f5251c4b36851109ea14b441e9193282a1d4409a82e906861d840b28c768237000c63840b99b461b9466b406984522ec4114806902360fbc2108425061a02e41f6412d886e04b2212c30d045a2c4c58282f1084e12b4298883b23225044bb793d501ce1b6c3f28afe825b109c602411b845201a408d812d0366143424f979d084a27ec41e919303b6181400980af2c4910960098233015e587c616412d845a2c1a08dcc31180e252c41e88470f2e10840d9892118661d5c08d8a7d05be25ac5e6411b823604b45e64421845a2c3a20ec2331821106e2138c7a881f13cc27a8a94881b1b84a8c43f3886e109c56743efaa0e004a128c42710ed088e185825080d308cc034413784523052034c0690452004c1118bbb2a0e04da1c7c17d12e9088e0099717182901a611482232ac2004c1e682dd09e601a44888bbd05e20e3c15f84a1107a0d0ca8c9415232608b437586e70bea31dc50b438f836604de1168afc80d3004c1e684f30eba14940e48137057e128441e919303b6285c356857300d20e3c1788c16871f13ccbb6822d2a32505446b86eb0dce0c3e2fa8b7c8447088c47d8223061a0b7c0d983ec84470fbc1118647128a149436585df0026189c15781850e9a553c25d422380260f34bc5838f05ba13cc38f949f061e1fac3f687f12322464c4098a1707e6088c5e243f3863e33821c7c75d0a4a0e3c1f982ed05ba13cc38f951d293e288c3f587f10c0a15cc8c88813081a1444bdf95d72ede14bc25586430b3e17d434e84190d221afc2f5886f122e1e0a206c31f18150fce17684f30e3e004ca8e83cd293e288c3f587f12322204c11184f32a3a1fc4409831f1b85088e2b984f30a221dd4bb7852f0d3a) (q (ReplayFast.packedGroup 6 0x5a8c00e82490cee004c14281a506470c2c3ab95c103a6486c23c4285803a08ac5eb427d92762d12128d4932331048600e8525024205720b4c233045a2e02090d6a302d20484128804904db08b45c1412182d2048403a8013003a039c28684a104a212ec6098233045a37bc00c8b8284a300746954169824257cc502412180ea048400e8d49002608cc70d8169186200641168ba082d300741148d488243048403a801302d208cc6f88019046f08b45c2416982420b5c60a8dc105de0942090c01d1a5901d6b96801d803a09b4024812100ea5f1c142412193ea0a1203ad29f02ae00740b4826d0092057c286827d0836048411b81ff081e14bc41d883d107e1f5c3c88c8b2bfa2a445498a892dfa2a0c37293d92e3a01d415a88ba850b04840e995dd0eae4ed4142953a84db09b4006816904fa055c19183a9163a135caa58a888753003463d8a9128de2c8a191c00d152a089e593946f18fd05a6291822702d2004a113d29f02ae092411381b302021082113c27d044e11d427883f308a20c8c2878ad0844f089c57c83a91741089e256822714d62b4c287819c844f222421b8226864711449b5847514d1007600e826d9726004a113ce1b0646375200ec27d00d2055c13684730366057c00e847509e210dc228822714f913c657984ad2892224c1f9971e88eb523cb7187b1112a37bc21b883513b22222239c06904da055c0808a1f253e2b6a136c15700d209f423981b302be007456e84f5291e1ea441e831f04da10dcbd18dd888e7055c034810115b9114650a9448877f148c1df427d82ae04f407a951f00d24ed436d827d08a206cc2398a69044a29f2239ca0514fe08945354451aa3e01a456d8a1f15b909f6a8f8069276a1b6c27a81010366523c3d4883d04fa0c7c6df427d80d22814a98850f16f2089460440dd835e21ca060d6f9294d01d608984a10a1a14ac06e883b107e030403a426d973a0894616413daa3e558443686470bbe148c92580bb0cba4ed42d982b10abe5a4c0e58915027a27943a5874d0b1e1732098ca1d09c902fe07f826c8127057c27884f31962128428681130a160bcc5ea809311b2037441d883f017e01d63eb88230f4609f423984750262114403a892e8a17044c25091990fbe204c46c8d1689e314345f08d211976030c17984270942044c2784505802608b41148b11030225d2281d0bf21620dec78943ef8bc60fba278c4cb233104f634b869b0cba04f2275c4eb18950be617c8d4b0dca32f2275c0f71551037628680dc89971f743ef8793104e5a2218bc317276906be0d78afb0dca2a9225dc2ef144d12a642c8be305e632f217cc45d05f10fdebb683f6849f0b5c127446f8c4e11ba103cde3040d0f6624d83d885931534164449f9ac658ea106d6130419125e0348bb48427084c698447996a6041209fc75911d500be017813e8897322c49d8c8688435cfc56d8a8b15ba2b2c56443c1935636f21d4d46f1bb109b652b8a9a84cb09940f497c884cb4bd484c425f84662c8a0d2cd2d034a2d120b2c1651431090e83a915308c644d211fcd2f047b08cc6f9423b970e51bc6e14221879657b20d7c6ef089505963a88164834b34a426b8d16833b2b6449d8adc833714c42968437071d061686d846d21dd060e0a78d2881ff027411040fdad9a2332074c3df07ca1a42052d75b035e4bcc45992c8801b0034009401f86d244e2006c01f014a5c5c1248069060e14942f682af01fa013c210847928d212ec006807d018e06940cd81c5030a03a43a6400da8d20abc1839557039a072c0ce819b001a03a636180e881fb092403480a5003e0abc29280fd00f201ec210800d0d860a22006c7cd1372003207ec2af0bda0c1cb75955709e207340cd804703063ad425496bf100e00343618678814b007c052824900d20c1c91d80bb0e1a179c36589450a46149415796c7030a58843a6815d01fe03f425d8a4f2ba65bea052c01f0a4a09240348307014a08f411d8307138a4ba431b423d8546090a0a4c73b04e1029600f82af0149037e8bf914308da4202052c24900d21494b6380a503a6564c8d740a5803e5c5c12480690a4a108423c9469014a037c2f885db0bce12ec19b87470e3a08fc60e946504d9037e1248069084251a405287cd0dba5afc006819b003e11e4292874d2d7212ea052c01f2e2e0924034842108f22664250850d0a0a0c1c36586c304ca17c42ed872f0e76013c1c38679078a08f412f888d029202940cd80de84cb007c36186cb2e2e0924034842108f2266425094690a0a0c1c1d480c5018e054c0a586dd0f7e201c0768803110a4ba416a84e70cf212a4b628211041e4c141ad83c10e9626148b5916d227e45c413290c287831cc41cb85be8753007c361824900d211e41d4874b0e3a58a4b5a43a9849201a4183801f2e2e125c36186cb0a0a11e429284bb078207140e6819d07520e8c29943c18a4a092403484790976126c183801f2e2e125c36186cb2d8e011c909867909e201c41d483a319820554085849f2e9e08cc1e0449f933214342754433843a08642d5823484870c4c0ae414f9a2e191469740e9a42619e200fc01308420924034801f08ba149407484bd1bc63a9c3a940e9803e1174124806901d2547c38b814f0296127c98a8243087a17520a7c01f049201a4074951f0842128422e87170a4a) (ReplayFast.packedGroup 6 0x4c001809301f214440808069002a0124a37947128da5324256860518fa493424c40498092004c58e406982020124049801301ea089a024c049014e02b400980ab012601a410681b3023605bc3178095188502b602480ab012601a410680130006029c65540498092004c055809300d206cc0018a97002a05bc31780951505029e0d984a1014d024e009806901f21444049875d09e60404643844b086e02b458e409381f2144400981010126321c4d58b1d094206ca049c10101f2004c0348003002a02ac645810d036605bc049410d81f2144400984688127024c61d41018026012454540f98026000c64640f185c60bc41ff40ad933e14ba009c0ab00265c240344013802602b40d98049074102b62508012814f01a40d9899f2a410256c12809481271d5431a80948027024c28880f10092004cb9f80930a2214b441d9191014e2a7417a93db28f650540d9864315ba298456d82e3068606743029602814f0124009973f01261444296883d0f52523c04985110092004cb9f82bf15522b744a196b115b5025618081d3237e0b5405680a704821b7467980208127024c0018101036608ea049c04900062b7a009c0930a22004c04a80f901e206cc024810d153a584c17a838f033620ec8c8941308cd043602480130126025407c851101e206cc296883b2322584c54e8ad92daa119a07cc1010a22012407c883b23224f6c54e40f98092584c0cd40f189ea5ff42964095adfa02aa049c0490026000c04981b3012a1ea441e85312c261242055c0492e59025600980930366584ca4780490006134a049c1a5009302ac001801500d2012400c8093001a08b458e4049812600340558049094206cc643822f163901260558093001a08b404a804904bd0256078851101560bc404a883b23221dd4321822d107a464c049800d133205bc07c8b23283a2c6a07cc093001a000c00a806903a60c6c05780f927ea076a07cd60d188503c60558003012600341198ca48157024c006840c812b024c006841b0a61024e0348003002a025400c867701260b5c0ff80f10a220bc48cf95d70fd61fb43f891912326204ca15859f015613cca4f9631129617d42b986b313c6196a055c095000600540348093003202ac11b40f18006259a055c003002a5f6c04ac09301560254049919f0fe2204c4cc89df2a3502ae0248168812b024c001823c8127055c078812d03e60254171809309e6000c00a80691a565e3c21e85eb1a2e252c213883d23261d8c30285e50d2a2884658409580d2000c00a81f3003204b407882e309e61444296883d23261d8435d883f0f4621043ce834301261d74001801500d2262c6958b450c160c1c68b842703f6057c290827d19620bd44a795190ca202ac0c48d0300ee5d8c099810d022203e475080950f15062633b835b031109f62f2806883f701a40498d2b2f5e179465841f3825a03c428881f3094206cc13e8d2883e703c4288812d05c60d0c302800d000600540348d2912762d140d981d3015e57040fd97af1962010c02383010cd9062631c843d096e17ac8a6412d9a5a000c00a97db1a5a34a40348003002a0c6c1188b4481e3055c0018d2e8133074c1808a1d0af2074c1808a1d23ae069c581859103ed01a6034812d0132523c3d4883d01e1026604c818914e904b604c8003002a062403480f5050a1444a8381f3025a20f43d4948f14f608c452a42858132062403480031502302c61784f5118d02660ab818900d2026414282bd233e1fb43d4948f14e90a160c48003182d02661428099057a01a48cf87f1102603c60c480f1063e2ffa15ec18917ad0a16142800303660fda142c4a1057a0b7c04cc09905090b7e0c4806917ae03c415fc2d729610af61428003002a06240348be318160b5c213951b107a211c3e887972f2e0af41fb89752b3e5702142c189083a2f5a096c189025a14ba0c4c069050a1d444d88323077e03d41d482bf094212ac0d9815f05be2b246ab8b6f026a523c170818903a21e9c8108cd885bf12840d983a0857f0ea41df80f5050a26c40348511057e0b7c29643bf850a26c4288806907520efc0cd84a103662dbc1e08ac8877f20ec41e91910f52523c22643a982ae0c8e14289b10452345a16fc83b107a46443d493f3291e2b22142c069050a06940d9800304762b7a142c157000608a469741a58006040456f417b81ee2b7a04cc0032fb60052049c4f30a2205ea001c0930006547c03440758032057200ecb8b237d000e006809901260a1416f801d0a4a05740d9850d01260a1403a8ca309e602640d2841b0a5e20f48c981db00061814ab1407580ea0694009809901260c6c14282df845a2c8a142c23301330074292815d01260074628828518aa069404c8c4909ae0c8c58a42858126007462881a50a4a02640ae801d01260c6c1188b14813300740498098834b01a4049c09300e90486185956113ea4ed437983be81270484b518093003a0694142951f0c8e2514ab080e70a1a141425082df097608b457f4285834a05a404941a5836614340498121034a0a14a8f956109420b7c25d8bc4850b06cc0d2850d0126048425082df097608cc67287691821069609096a301260694a8f85050c8d0696b518093046637c2049c093128a0482049c01d02425a8c29181a51a52547c05d943d276a190c36d8092834b))))) (q (q (q (ReplayFast.packedGroup 6 0x736234822d077d04fe223831f071d03f6bed8aab01f904b62908755060e3064b47811702ba01a42838509031a0acc09f8471072a0734491812d0ab611542769613079504fe283875503b20b5409f824683c3070c0e28395300501d607f801508a2103c03483d5041a105c0f08075045d00760e992011716007410c8c4d0d1606c44df4075881e01a41ea82d7057a087c28b82b700ea08b41d44075860e14840e9952300ea09743219201018a17b4b018c830c3a09cc3ac845504410ade10f840f070a12c212ec40f057a087c28b80690f3e0f52117c1d1081d07860f0840e841b0054bd7821f03c3547c0e8c229097504ee377825d056e115a07fc01501fe11440ab82fd095601a41ea81d10eae547c29180bb276a0af4321813b039e030606082d48277114425d82f3018608e417080f7026a5bd40b881e102761e9c3d691f30fc21e7411284cf136e0ea4738822f00ca12b20f0c091013a026c256961d0751074600a806907aa08e40ab84ab05c203dc09a821f0b420bd40e884bb03c20b1c3ca813b2cde024404d84ad13d60ea20f0c01500d2055c25581cf057a078404d83ea83c3073c1ea82e101ee04ec28887ad02e2204410681e107510836b0881f7095a1814b8841d1843e0bd42d0823902ae12ac17080f7002a07441d4820d039e0fac09d85110f4e05c48f99611095a369415e43eb8752024404e81f909a612b2106c2e10472168410f82f503a20ea409a82c707d61e540b8813b2cde0244b0e84ac83a304d404d81d12dfd03fe034801501fe0834277967f063513bea0184ef2fae1ab41f98253a3c21d22106c01501fe59fc08297d70d5a584c106862d08e611d423c84912e3603dc17087ab0fa6094c0b881fd12f60a1494c80c31fdd15760ab8a6081ff03fc0ab831a81ff0054b09855d08e611d41df80ff2e3613e407b82e10f5a1eac40887d3050a5c3cab8455d82720054b09855d07ee0e3cb8d844709f21eb43d588110fa61d2435687650c0a55c41d0455d87e60054b098139063e02dc07b95da87af1e646dc8020835706ac99a401f87ae157400f855f1e751826370842e8c031adc6f845ff86022d1a2fdc40f00d20f5416b8015045a0ea4b0685f78c86199410f88d1057909ce183865304e6164218fc09f01360c7a282c1df0a0917d60ef844701362aca2f2c5e50256049c76145e59ef604a476045df8bee52b433a45dd990e03dc56c45d982520e0c095901e8baf4c149b745d18bae19ba2e6d0dd20be04a478f42f7888e52aa177c2ef047a0bdc11342ef85e20bbc0f942c58986127c87b41b38366062417a82c48b4b125c11483d884bf1034114825e862b13dc18a42c5858a1f822d0c7510e9e087a2c7cd09013a2aa22bdc519096a243a2bad0811ec60494829456ba0c23c8409490e6865b18cc196455f8aba0d9c7aa432d865a4ac22aec3d7003e0df41b28f3c803f0e041bf801e87af0f5cb9b838306da44ba2acc3972665153e4f390e284d309a447488a912d114ce2c494fa84d323a4134837506ba3cf2134cf3106d2442a0ebc51b0596074c0eb8269276514c6370845785e25822083c457020d14be9c49319091a01ac296d32f2b01106e1fb81db08365ebc1df452b855e1d2a219c1b9086514a625c843b121d01260248b848a4b055c16f451181ee5c2c64c450fadc601a424b450d8a925aba285d0b720b611b48654505936a026c56344f5846a1e3c11d44f38b06162434d43a58c1a27ba029c3a500a5000e00196168633000c18c44f18006223a26bc0031039134e00191ee8977000c61344b180063852256c0031b5112ae0018aee8943000c6d34499800612c2248c003179111e60018aa088eb000c61f44738006333a234c0031969119e0018cf488a3000c67b444d800633e2225c0031abd10e60018d90886f000c67144278006303a210c0031bd110760018dec8837000c5c44417800637fa207c0031a7d10360018d0c87ff000c69e43f780062c821f9c00319090f660018c4e87ab000c64e43c18006327a1dfc003166d0ea60018b968743000c5b9438f80062d921a1c00316910d060018b948647000c578431f80062afa18ec003151d0c6e0018ad685bf000c57642bf800610e215ec0031ba10ab60018acc850f000c6dd42858006336a13ec0031a35097e0018bf684b7000c53c42558006300a11ec00317b508ee0018c24846f000c63c42358006373a117c0031ae1089e0018d40843f000c70c41fb8006385a0f9c0031851076e0018b988367000c6b941a5800635ba0cec00318bd066e0018be88313000c5ab417f80d601741d94133a112415c8434099ac1a0264099809903a6583418080b3143a15e2078c4f701e102ce314872a8133284404180b302fe24dc04c40b38166056400a416f85e20a1a059ca110106074c0b7817f03ee00fc059417f8c5202620b7d60d142206640e9808312f6225c94594d1063a05fc914857f038d04ce0e98417237d04b62bc8235043d046e3ac875b070d04463178a64821b5444afd91ae8203000c5bf409381260ab46a140f980062d24b618d3e81eb0f541ec80f504b60dd488d40f587025d82056c0031a4d02ae00186410681029e00195a2812b000cabd4093846608b45cd4081acaa1d82034c00304a90126bda860f0c1a2d8200ac0030101004e36e8218801b01e40e34003801a) (ReplayFast.packedGroup 6 0x53c215ec9550311091e12384ba83ef6094b7081f6856f03dc58e42a789e60ce2134c5d523f9083e78f905f024a40aa0edd58f11be02c20d3c1a71f46079c7e241a783ca07a4848418d846a5b8c11b4153893e130c320810509e2000c8244131859e091457041099f6a0364877401f876e007c0c440c780d64d1a062c15d018e18943ae867700ea0c0c3aa80c5021222f40cc82d5114a07644df83950f3103163ae867700ea0c0c0a580c5041e069c09840c782ba1d7433b8075018e047c0cc80c4818f0574034818d2a3e025c4cc84bd018e081c13240c787ee0d040ed88f50685031608480c5018e1d7433b80750606025c03487550a0e5f6c0c688cd04de054c27680e500420e5499f92570daa248c0e341098eba19dc03a830302aa13640cc85ff021208720d9c4ed011605520d2c3b304d206220d0c2f5067d06260c481a11a0506260ad8188833b5c9415b419b813a5c420c4c069002a0af455a819d01ee0b1c3a796e72dc627bc3d387ab034a18143e98189033632fc15382bd156a067407b81df206607a443f8fb6833700540ce82c70e9e0af455a96e70f4e5b8c0d280f713de18143d587d303120b840f38c9883130af455a82e1026a0624b588cbf047232640b881b303ee1dec0e7902103350b1e33b827fadfa01d20f0c8972d5506860d0822917cd0686116844b03fe0af455a81e1009e0684515827f058e08cc17b42c7956a068465f844b060e233c51582330aca35da13fc44b060e233c51582331aee234cb7182ed034a22dc65f41a18342359a0f0c44b03422d7451591bc834306841168b5483430b1c0d0832918c608cc6bb822917de0c1c1e141a18896068418287ed0f520784225830d04fe32fc3f5919127b6039c1d481a5096a1464119952d1ac10ea616e96c91aad09fe1d4832908960a541d881a50bda0fac13f8c5887d718bc4e943b1852a0c143f69193280a465a1d4c3290466321c14ac2a105290ca619482c71ac90ca622588d503410bde5ac8c8723462faa163c44b02b20bc455a82f706520b1c4e08d508653112c55a823305e2505c4bb8d9285ef541c119961323750af60ac844a856f0af48be82b7230d0af615e87210e4e45d215ed17f0e4645aa15bc72522e50a5e25a8097052d069615b8d0505ee0adc68283a907d60adc68283b1156a0ca40d294171af60adc68282bd1afa282446a8c6087d70ec455a82bd1afa0adc6828d5504fe08a45f6822d060e0f0c5ad43b182b206921d4c22d16b50ca61148bec857b06949a182bd05ef08cc6ba42bd834a28ac5f682b70452341215bc15b034909fe16d95050f521fb41788233045a08a427c801b197e272c0ce8c8717562c5ca0b809883c3583c6a841a182b22ad209fc4db09c103f628c8958814b15f4add40978eba19dc04b80752836025c3ae867700ea4d9c07e85ed0342505c15b873f020a04fc0da8693114e25943158a1b241602dc05289a5058e3e047c38f891d8209fc7c1413f8d8217b415b813f0eba19dc04b8075056e03f439984ff0e7e4d9c0d081050d821b1c2f694170eaa1c7c2a985bf0a3a54b42a080b708820cc40f08c97057a01f400383cb09da121c17b8329088e2aec04d8b6086533e047c38f7b1f123e347bf837725d90bde05b82f729560c7e2238fdc85ef049c17b8f951f3a0ca47cf42bd8eba19dc03a84ff0a3a154c3aa8d9f2752505c2df82bd029a121c276808d07950af608282bd063e0ea42ec8ee506ee3b721d4d0471dc60dec81b431f816e01dc18f85031eb63b1c77b838584ea02fa18fc1271df23bcc1948efc857b02dc08289a5058e17947c341e1a42e003c00888ac83431d7433b809702b201d207ec0fd0eba19dc04b807503c214fc0d041e18eba19dc04b807509fe1a3c8f441a18eba19dc04b807509fe47a43ae8677012e01d43a6874b248e4d9ca0b84e50b7650ea09fc4e50d2503f615b88a6812f03f427f82bd0a3a025c34785410e761d9a04bc2a9057a18b404b86250c3215843a286c109ca068424e40fd857a18b4315809701fa055c09f40fd82ba025c15e862d01fa14240c682a903420782161c22d03b50af6a2b96b123d6057215bc75d0cee0c7c03a82b70ba6142415e42b7856e0b0a09fc003020a02dc09f8f8e856f1d7433b831f00ea5ac431682b7012e0574283818d01fa14244de85b703c10ade3ae8677063e01d416186250c5a18642b096b10e860adc05342c385861a6a001c00307e50d361a6959a863f0b0c27f9351063e1a2439d934a863f506c16186c10d8e1cfca0b9367126a1a6c1d8849c85871a2c3ae8677058647ac03a42c38d1647ac16142c78bea296a161c68b28ae0af6b58815c856f1b1c40442798a2a14c2139c14b137d09760da814b1399093e0bb81eb0f6e2184443424782ae143c12d42238636088c117c06907e5088eb7180750cee0052090c223024108860339346839b321c3008dee825b11e416f86e3064503fe12791ad3045025616185790bc1022607f815c80eb01d407f801502ba59fc0e680a700d20884096822d012a0e84b5181db0836145c22b95d70dc6190c1a085092fb617b4044412d847201a40c6827d2d46089cbd7851701ce04b4063822f07fe1424bed85ed0cc60222117c2f50e3e1b8c159877304f20782110c3d9045a0fda10fc4a109ea07ea046c08d05a9083613e80c30479)) (q (ReplayFast.packedGroup 6 0x74181843d015207840518799001a01cc5c582412b2d01ce00e85ef0026067c03c81c7254e1a4a006c30303e207b4039819f001901ce94c96c1191d00fe0398c1b033251740ec8089016a4afc01f81c6811301cc062806301f10076220843d0872007404484410bde19dc03a801309ee0b7434986052add02262208436803b00740ab844101590076220815d087a1104117801304460bf420c8dcd0c0a0074b8384a1013a0b7a00ec313044619dc03a95c90562128411a82df077a4f3cb8d40138156004c220867702ae00743ae9673054a022200ec0132dfa004c0ab8441015604f421e822f0cee01d4ae4810b003a023c239410b850a08d415686b704a5023e22080130156190c332822f0cee01d4171813d047608940ab865d0d1a030c00e8479077e25c40478140803b10f4220801302ae19dc03a95c90156199409e823b044a4ed436d822f0cba1a34179801d0a4a0d0402b808f02bd007622080ab0cca004c09e823b018610f40ab867700ea57249da86db0832190c117865d0d1a1adc085815f011e094c00e410b8226144c14584a70995023e43693b502ae280417f8757087a366c4fb80b3030225ec0e3807b011d02ae009868b087a110408580ab02ae0bf433b96fd00ea57240348223045e149409881d303ed04c6b71818d09421fa41a0410b8026055c21e84410156087cb7e8222815722d4009401d82ae096c112855c80271a2c21e84410832004c321801d0cca097c92780e700d254fc2d2804304fa083420783bd0a26104c27b88192326558415540438452109a00ec643003a097c1778043045201a424b8255114607ca00ec0692a7e190c00e83d5081e0b5c2fb401d8eba02ac08582dd0039042e04c80f8803b08b4468801c81570264126401d81320e82009c643088219dc03a83c1046e0b8c009828508d208a4248866511a21132009c4410782004c159867700ea1d7405540138cee110421e83c1046e106403a8013014e097c1718643003a112c021822904aa23440f9404384fa08349fb8226803b1a3434593b50cc221b432389450302135495b81c7073e164a009c3070cca010c220843d0cee01d41e0823704721d74345864302ba004c0038d7f071e093417a95ad02be148400e818f11825a3c0858146803b1a2c03d83c10d1a24540e382b3007e061c25b85670766052c426401382ba0c1c332865f0472190c00e80e72b5a0934c1281d305aa46fc49b82130262004a00ec15d060e199411c867700ea0514238968f001e005c0ec810b003a08641c7824d031e0bd40a3c2770fb2203c2b1827d2ae60d0a0a2c52102ba062c0a586dd220a02b40a391bf00c708b40804043888210f433b8075078208dc11c875d0d1a1a2c32181f90cbe19940f0815d028a46fc12695ad02be010c161897300c60402161c30715d611c2021c007006e010c0e388c110990936161822683f319dc03a825f014e03bc11b823905c61d3c32181e103fa07e40b881cf049a1f3c3e891f30fda0f6413e820d047a13444f843d985c658da11bc677046e01d21e0c44100d108de32185a507b208dc33282dd11a20f0227cd505279a066a27ac2ed12ed090e27a80d30353090c0d4846508c241ba27ac4f509f21194236900889f33fcc7f844f5a016404c2318ff4881b085c20644ef812e28ac25c89650bd628cc2ea8a0f0cbe4cdc92383f92c85138679b835f1e89106e7b183771e6d0ffe7b083771e690fde7ae8f6306d63d121efc0690eba08ec1128a6107ee0efc1a086b723b10aae3fa83fe810f021c1ef42818502106a131c2ab0cba098a1cec39d06d60d7c891439da2d20d8488f434f8ebe091e1168229160d08ae1a78bdf0456350a11dc247047507360e682330739136e7ed835f1f7913667a18f5b06be3cd21efc3df07950cd601d83350a924cd226bc13f271907860a181e089a7165c4f944cf930209d443c44cd800a0cda264c4630a9d12c622084b0836706cc064440d8cbe1032258c4b326710b9e17482e714c112be2548d2a81e703cc3bf44ad88ca3e5a1adc35b0b9512ae1ad931c89330d6c24c437986b6150a0c4c37903110dee1bd818886ef0ddc0c4442b88560622211c423031112a62578188886b10d40c4437586ea06221b9c37303110dfe1bf8188894b12940c444a3894606221b7c36f03110db61b6818886d70dac0c4436986d206221b3c36703110d961b2818886c70d8c0c4436186c206221afc35f03110d761ae818887070e0c0c44381870206221bec37d0311127e2e1818888a317140c4433f936a0cfa000c36700010f5e18183d6889f04e42754391872214ba225d78b09510b262ad82c88577122415d40538b06014a20dd41b00d1105e4678068882b4d9c034426f811609ba208c11b1319103608d86bc87d74cccbcd80f48777160c1dd437186e206221dcc415099a10421dbc677287a01d21dad1e902bd0ece37a8e008763074c17d82d48753132455643958a3e13b2070c0e1072a12e4227439589720e543a640e181c20564a6a4395876a007c21d953680ef01dc0c4416dab520aca08cc16d0e12495c27183c702310e3e206822d071d0cfe2828b6c867b11b4778432989ce1214243829c85ef51dc90a42c790020b1c093812b1de90b1e820901d02523b8207ac0f5077206220bdc17b152d0afe19e818880030afc26b881f0002) (q (ReplayFast.packedGroup 6 0x2d40348002816b19dc3ae827e8007547c0ab8105000608bc05a84f10c82054c006904301b603640698eeb1f163fb4acc92f6816b4ed436d81570636547c1868523076e50f44a280b514ee1e9c3eb8427051610da046c08d072902ce0d38b80815f02cc18d40a3886a0682018c0a3223100960188025033a43c2049c175012500c62c185e30bd200c40c08449036e482c0ba80ae836f3c6c8598189036d06062f185e9089200c42c1854903724cd40c081b78a7e430a0c0d0b306be42da0bac4e106da062488740af8a7e024e4a688bf010f0d8c89f40318bc617a401285850afe16042f38031031e070c04384492696400c02d930d04e20734881408782b61122018c5e30bd211242f38031010e056c1154087804a15fc2f185e7126e54ec0494031831e080c0ba8031017a15242f480250b0a070c99a85e3088a11242c1857f0b024d2c04391cd261224dc18482192a7657440578233169e2c5435b90a522565f4c8a440af973a5b5c6434087840602f40c785850b0615fc10e8087161a30b4663854727ce02bc64396e30751021e33e91472252422c8514031817a00942c285e30bd211242bf85810bce079c118822d010e08748e6934b061200c410c95d1190e54ec4a88d4482eb00942bf90fe810f077c0ad83ec806308c40ef80932a7630aa012c57f0382009401880cf1ecd01362d384ce806300c4043804d038216142b48f0f00664bf43dd87fd03a60caa018c0cf004b021c0268031271217a40ba8189202a179c2f4804d006206040ba81b724724e242c285690a7e13047fc8ffb1fee11fc0f38025203506069c4857f203105d6043804d00624e240e085850afe15a476781751da5021e02680312712160c0e08f37019e4012018c5e3002a00c40e085831e6e443c2f4836d0b06013445f8031810e06042f4803106c6062489f4031838216142bf856900623c0c79f817580664bf43dd87fd03c20caa043c1f7009900c602681b70382178c2f4835f006207b47898181089100c63d98031009a07042c2857f0bc617a42f3854b0ad207e401994e525fa05e49bf81751eae09247648aab020a2bac01e8087097e130c28080210a6a5a5a0fcc1c127163c120f6c0590ce64e9c2d181ff0382178c9848f6c83a7178c2f491da806306dc0e085850afe16042f185e903f200c40f681d31e823c5c7b2857724fe1ecc33993a70b4607fc9848f6883f33b7c76d8ed91dce016401985770f6619cc9d385a303fe4c2477441ed83da01340e085850afe178c2f48f031e7e092c0f391db111507b601881b7038216142f1856903c20cac3fb87ff0ce61e34a408f0100b24e9c2d181ff26123c220f0c3cd0bc601342f48444830314fc026414580b20822026c1b7038206742c285830afe178c2f49097028a06040f085770f6619cc026418183f206040ce81c10b0648e40f683491e5907b60f685e900ed07b60fc81810b0a06740e090970afe16047a58f4f1dc2079c125888b03da08ba0fcc1c10b0617a407141f183e24444796836d220d07c60f8818906c644b20f8cf3906be3d1a0c0c1f90b0a067484b81c10b0605142f4857f03c215dc3d98673030107860f09114830306dc0e0819d0b06178c2f4804d83e217a42f1819d0b0606dc02690af06c642d2026c04d03024c240ff93a7226d06060c0911683e33cb479c8f1103e24e9c0ff930883f317a42f393010b0615fc2f48549041a17a402785e90a9615240fc420d87fa050c96e921483ef178cb5441f3890a4fe20f6c3cd036e07040ce85850afe178c2f48445212e07b40ef9825198e53943d9867303ee07cc2a585492f3648549c9800f079611f497d82c683f35e6c90a97cb08f907de2f485e3033a07040f685010bd2178c1e6844503821524663897b242a16140ce909703be53943d98673036e15fc0f9c1f1126e4c220f8c1f11e723c449bb8f4c83e30d8c0c0804d216907b62c283cd088a425c2bf85810a9207b49a581e7079a01220f6cf4b03c24ad4067900e83c344c41b18f4a83a7424c1b18f0a834310ac6c9419d833a178c2f484231b79067e1ba8f6681731b8405c419d8bd210d20c6c699044206920c3c18d030e0dd41b98f24831b433c790837b21d1061e78e838121a506061b18375226505263a08148828f051c1ae83691e6d051e7a28375221d023604684ec828b425cbc880331e5905068778f2706d2438a079c0f30ef904f61c4833282630b6c16c8a60825b2b7407b8c8a82170adc53040f9a2d60e048aa40e381c644848aa83751eb9038e071911906fe3cda071c37103123d4a062d21d033a485205ad669016703dc11740358a46490c32e93b510da1d5c17e80e313ee1c14b2985d101660b544fe80352b320f3a055c00d2b6902a63208003020a13c4818408987ee02241b6836f22d5028e7a98363226d023e35b8513276a003436d82bf09460a4439484c710f502267a29137228614fc1c1913e80e712e4a96400b8552284416481990016299448a85db01f500fe0068442803b572400e822f26da063411187ad102207dc302819b0941007609682ad08f20b7c191831d0d6e145c17181a0802715bc01684aa801b0074220899d02ae0074009843d088201a42f7803f0b4a029c12f800d01661a4c20c86050c3a18b460682ef00e609f411e89a9044d01ce11483150975003622080a70bde) (ReplayFast.packedGroup 6 0x4220cac49b0382005425281b706aa032c02e849502be039ca83953b1611032e03e803b03290056065835500ee00547ad8f3506e23d4406593891daa3d6c2d793931dfa049c7768f27037a3c3422294a9242a482c3478f6b25be3c648c181fd043a3b2c10581eb160d0b7e0c48129272641aa00ac0150197032c16f82e306da48cc26c42e39e8604ac0c4903d0776443216fd1dd0382065686b835f21c5032e89e80cb1eb647740dc81bf223e430484d80590b520b7c3d9867308a6065480981ff11350b7e9df94e509b6077c93540cba27a0d8c1b4911f22a64e541dd8fdb2096049483c814b0196404a04dc5ab0afe4bc404d920e85b3450c1c08f4485af4e84bee93a11c5a0a62163c2c722aa3d741b4913e858f0b1c1bf836d226d0b1e7a283651ea50b1634e804c85874b7416342b9858a0ae416142c9a1ea0d7c86a42c5857245e2161c68123010b069059335038d0ae6342867d22f50ade2d5805681ff02bc08040f181e203fc8b5837b22410a96836835d20ed06be0389355070215d20a9c1af05f239240a94297852e0a920f2c4a903ca2e0a156ce890565099613282ac856b02d404582638382098a156c1fd16c1005600a921c850b48cc19897cd06661524a77801e81170a1404542ab82be2664a838a3c83e3070c0d040b583e202d40f882ab1e5e0d7479d42ab83e20da41ba91088137073430d809a852f0a5c879835f21a50a5e19d8361052d0a9686f90cd06ee4372143d033024e419a142c28706fa0a12143c28706ca0dc48854287850e444a10fc21f05220a7e1bb9142852f43441b590cc85230d841af916a843f443c10f828b86d64492143c35f225d0a16045836b06ee441a13fc4291b2509f60b891b884f709ec6c984291a0d09ee218841f1a3909de2c391f084e30114912426384c60576138836502b909c6867835f21b5098e86e90e706ba4342045c08b222244241b3911a8117022c89683612299022e1ae83732271000e04580028127024c001425f93ba000a12dc4d700050956131800280e701cc00142538962000a126d38d000502260448002849713bc0014241852e000a11ec979000503860708002847747b4001423991ce000a09fc13f000508de99c800281fb03f400142358af6000a117c529000508ae196800283af075c0014227921e000a112c29f0005088e13d8002843f22fc00142139466000a106c883000508264f68002840f22ac0014203a836000a0fdd7d5000507e6a96800283ef47ac00141eda82e000a0f3d2970005078e958800283c3146400141d3896a000a0e8c4b30005073e25c8002839b146c00141c38a3a000a0adc15b000506de21f8002834f10ec00141a18a82000a0cec53d0005066e29d8002830714e400141818a02000a0bac4ff000505c627e800282bb0dc486641018202000a0acc5370005055e0e381cb06a64aaa04dc3090135054e0d78111122610ba088ce210dde33fa061ca070186596c77f40c3825604a481140af8a7e000a03ac159000501a6001801f0832022202bc0250be500fe37b9678806b178c16040198b1203d200ac0052679000e00c80032e1200640ab831b045e005427d936d0f561f4c3ae803f044601a423384f10e91005600a8677007e01d2001c0030032005433b803f02ae02bc03a88b507bd000e01f8002803b0034a6f40038006005400e8111002a19dc03a875d003201a400e951f0476015c14280c308ea0b8c186847302ae02ec01a831b0c860ae453b4057802a007402b81118222019400c8077002a547c03480352d3a130418c8f5c80af01a400c822f002a19dc03a875d003a547c11d82f3061a055c9da80350636572436d805714ed007600c8069002a19dc03a874f02ae0bf4117831b04460b84b73813509f607ec23387a72da60bd411c81710fc2073cb08801c800700540a980030635054e45a92068117022c04191f480a3014497040ad9a2e02b4a0b84ff2a0e47a46848605040234bc0c1851702a62aa40cd880d102a46443d89505056a1dd20a9c1590159051e84b837d06e24232080c0f101fe22fc1bd916a81ff0e0c0c4912481e3106c7ae40b586fe0d941b88f2a815300948ea4031828e00c2053d2dd2619026e012838a811f0c2c20b4063888e2d7c04d8ab8808743f486c836121c9002e0058098807f00fc00a400382ae000a01fd6fd0005006600a800380d20fcc05682d70032000c20e919f0fd6464414393f311a2109c321960d00c5006621b80030cee01d4056804305c6107446a831b050e5b2421085ed007e0064031403f800610741438517087200fc078408782ea44840438f5c8007029c9278523014e50f4034800302ba5a8c32084f1097a081c87b80a9011e103c2fd81d0815307042f780771eb1023e03483f30a46029ca1e800301ce108407f806902ba5a8c32084f1097a081c87b8317050e44ec047801f22a206ec20f8405087245bc114822d12ea199458340a7800601a433b80750eba02a405a86472a3e21b4073810109aa029a080c6470bce0c5ca8f88fd02a601dc25281011eb9054e00684f3075d040644d969d11be4c6205ac2b3097a081c2789420815319dc03a875d00d2000c4a282b309e2190405482c51cd2003487680b501ff000c05640b58cee01d43ae84f1086e0a1c1f982ed2a3a03fc20f81e302e210e44ba81008007)))) (q (q (ReplayFast.packedGroup 6 0x3400e83f50156086411081a901b2087411d8f9b1f8508ee23084ac843b3e7c7ed84631f8d08664df838d048501ce2f58097001a155433180950d2252b40e1807283cf17ac018800d0baa566a0b5c0a50bd600c4006814b02d6070c0fc81e7040e30641a641e7884a09ec4b1416b829617ac018800d033e05ac1ac85fd075e13cc0f3416b801a00c409f85eb29e6081c949834b02d603d410c858700390866006825d047a025c183821d0dae01ec2ad801d0432149c0ea863e82d700c400682070bd608f42c6816b2efa39b44df421d87f2096497440a58bd600c400680a5047609cc10e801e84f7237c1284273840e16340068031007609460f381f0847717ac018800d075e087610e85b5015508762f5800d10c502962f5800d014a1bfc43140a58bd600c4006842512c6070c0fc816b014a0ce2105d0f3024e418a0f9c74b0e020d320e7c1cf227d07a620c808883a7073c89f829f221d073e148828b2241061e0bc922306b505060a08423029106168a5916506d23dc20a4c14902b3056c68b4149814e24e46c040a780ea2b22036c28103ed01ae036806b1b79028e018822680d7107c13f401b80ea01b40ad827b00d6107c567960f0f521fb4114822d003630145ba809919b901b6218806b80d6056c13d406b861a364c119827a808302bc8ad403f83860552018c0af00621d040e781d3007e0944020915b1ea60dec0369118808301ac036804080d70dd41b98f6280833cdc1c09124807f00c40e780af0e8204ac02781d302b2044401f806b0076153403e932d0022082c0b9403f825649b40884031815e029c0e981cf030e5e6c0208031030e028c02081cf03a6017447f9305060606e401285db047600fc46440a783a6073c0c3979b0e6a01040ad827301ce17b40538ab7043a07cc0c2807503d1029e0c38273039e176c01281bf0e76028c0b8804102925744bb580a72b660e1c1e2814307f509ce0e981cf030e5e6c0208030830f01040e7818703a615640e780410221028e0e780af0146074c020979b0ab2061a128c1d30ab108d683b837321010876830905f06ba4172051c21d015e073c2f680a321e108760e78041015e0442107c0af226d07ce816902906ba40aa0a0c42308563632020c041039e02bc0f98125a1e243f41b390e48083073cba8804100a602bc139815b03a6039c97181cf00a61cd405781f3024a050419e820e8417116c1f141f383a6073c03641eb854a41c20f4c4350bb907960cd84ec833f07840e881a0824b26cc1b4820e82230444092835d06e6450a088d1190222456a0cac1cd01e504ae0ca82d902560da47b14195a2b644dc1b78f5282570d9c16c4125a232443c1b3912482230d8489b41098c120442011c0af00463d9c8a2836d22d900ae02b844503d21002011c0231ece04240c4802a8213067c8af402b815e45b2011c1e500560654084912703d6482c862812b2fce0a6c83e918313021f043da806d03c211dc09283e3273a413c7ef909f2566008c2b4854902f248541248aaa8257482c862817122ce0dfc8ab83db0256460c0f993c1076a119483e41f38b4e0784276848720fa09d44c087c3106604942e3904f259a45da0f5c0f7224d07a60e981e107660f142f3838683cb2f2c89341959d5239cc2c18996828f1fcca40410980563ccc7af80f78b06133490e402b80ee3ccc713802b1eae0df47a581091eca4b34773855702e20f6c095918301ee07842768487024e3bea084c02b1eae0df47a58e270212460c09ec12b0b7248540028332825705c41ed81f2821300ac7ab837d1e96389c5e5817107b6482c78a80f708ba07842768487013e3bea07bc3b52782119477d402b979601b49ce8f070ae2120477d847f230611dc0e981e108ba389c1f18ec9241600ac78a89810f821ed40bc8249013e3d9442482f6813f1c84162406da42e0d442a484cc80d70e8cbe64049807604f200ac49b094a0054024806b013e45041b2839d00da456204fc49b06d60ddc1be910d226a01b601d94af00fa017424a815f02ea0ed2035c06b1e860dac7b0406b86da0e0c8a04049802a01241c1917e80933dc4035801500c22a64982807d007201b407b85d7230604ac04f8147021207940f5940f0091027e36f86930572364c04f8b8082570ff40db932f057207a45c040f780d6005424d8a9900c24c340958127032a121c03e800703c2056c07b875502ea13b40d083dd06ad065683f837720d504260a3823503c903de54c801500c24c340958109260a01b403e803901ee06043e482c1295a14340db823d03ca051a07bc6050a5a03da084c01521ae0ddc87d40f7824e042415782a9025a13ac07b8a8b15be2a7417882512f2d03de22780f713ae3232095d05106ee40e2084c4a915b637dc6fa89d7095d01b67f083771f7901ae99984a502be07dc036801500d60ffca6c81c68197056c073406b80d645641c18f5080d70df41bf8f60802b00540958108802b065403585af000a0094065849b002a0cdc16f8f351dfa0dc40938f511dda3c9c0db8aab055e015a0cac195243a04ae24d81bd01960054254812b1e8613641b28f51036e0f9c9ca918303fa3b2c0f4816917060ac45a2412b86da04ac0c4903d064e44320cad21d021304241b690e282133c9c065c49b002a07040ca810906aa032a084c49b094a017403084950556) (q (ReplayFast.packedGroup 6 0x2bc0e9416f8406057a0aed2e525ae051208cc1e10231052625280e68263069c0984141ac26057a099c2e91a8904c60b8819e81ff070c27640d7800e1a62065c589115d031601881f88177074412d40b98846025a05ac3db288213b2053c5af00ad026e05c8cd30dde36d204bc15b012e547c68b822917fd025e6e181492c2601d40ad80a7012e0744003849b0136345c1788ac900ee0b6c4bb8dc12ef63604b7189d702de2644077822d18ea181404886ad16de5cbc1fe939d2c66064a04bc15b01ce345c03a809b04f2025c0f68130814f029c0318007038601d40ad81f9044e345c5648dc31b02370404e816e814f001c05381e103f20a1415a8007014e07840fc8285046e026c071871f00c24f2406240a7800e029cbcd80bb04c602d205dc0a7038607e491940a78386001c0fc80f5050a4ccc045409b9b7e029c09c809b017600740188007050a070c0fc40bb803a00c400380ba81370074018800703c2251411e82850282026c0b580cb01ea4cd49e485490a560902065c007243a0d549c982c2813700740188007013502ee1f5809b8bda022a04bc27912260b74569409380c619d2016c1c30471004e0098171094e1174015845f08ca118c08981c302b601d496e802d012617342648e67006e5354bb4801709da025c1d790df07c24384341837907c6215c42a8faf0f6a19cc0bb92b9026606c485440978a8a06e41eb8ce681274b748ff848b062e0a6454e8cb1121233aa016d2dd21de47fc86d401388ba00ac049846508c6044c03a8103020a092404b856b21b63ec454c91a5219e43a4016856f00261fdc3ff86730f1a4ae40bc80bb2155025e03a810325ba117406c8faf23fe3ed2049c4a720c201d40778103020a3e4c0498abb01ae1e846ca84151b2d024e1e883d320ba14cc832402b9bf600ac01d8093066e2a6499692c5092a014c98c96810e9a2e32049c4a5019500ae015837706be024c093820b06aa417a049c02b06be0ddc8728061261a0d54817402b894a41740939029006e4c34996806100be3ff40ae8297219a429c003819d0b52114c3e28805028a102c164809b0b560ed496f802a801b1114003c075001a001c04b80af03d2003404b8007015e024c0db800d2465025e00380af036e0034494809701fe06b434781a2835b00340db97cd043d03fe00681b7125200340db81ad03fa1a3c07f41ada44206fc0e74097801a06dc00380af02b606b40df9221012e073a0d6c007015e056c0db800d035a1a3404b97cd039d06b60ad80af000e00340db8929012e06b4347831f04c906b6006869301ff52bc0e74097801a06dcbe681b30bda087a003c19d015e056c0e181b7001a482c07f892906aa4cd499993c91a4a1b7c2a9800700721a4c1e581ad09da121c0e682cb060607d404b94ac839b003499981c3036e349400393350aa60f2c494803906aa1b7c34981ad09da121c9e4920b02aa226c626821b295a0b3c1948097812e06dc00681b31fba430c83d838522e906ce254826d095d06b60db875505a607d4a5640ff801a06dc5e5819d015e070c0db800d01fe52a43478391243e4e4c9c4979b0b5e003c0aa968105960b340d684850796156c2f68714835b138c249860308aa174207fc00d01fd04360f68099021a0aca0d4c0310e8d03d614280f4802b00547ad416b8aaa308c1d940f3af36021a060d393010d02ee0d89096814b52b4a5e871280c7089405d868906164ed407981cd0eae0034060835905760a3c052846f0b12018c1d740a5839a4ed406082bb2a3e06b400e80f302b65a5411280bb0d1219743ab800d04aa2494ac788df03ca258c052862f0939030611280bb0d12198432e830b276a03cc0e6951f0eae00340aa96e901820e1c49286a503ca258c0c6819b2b3206ca060c0bb0d120c2c9da951f039a1d5c3148b0b05aa0304141828d093903ce0b581cd044a00749da80bb0cc219740d481d1061618bc2c880f30d4a075405241e587e20ce20d4c1cd001a0684112816b01760d1c3308689012905ae0ad951f069d02ae82a8727209902960e6875707960792031c19b0119007600680310bd6018c4a28223041a007404ad5bb244a566a031c063012a0aa410940958062003403181c303f204fca4d85eb012a0a8c0f94095812a17ac0188063012e0aa442940958bd600c40068063038607e409f949b0a920d32039ccad19ae2a6c4eb8cd480c717ac018800d02d601cc03180f5018600340cf82710039018e0d4803102d60034039825b071a08f405281e1076602540cf8181016e0cec07e86db08ba17ac38f801d0156190c2bc85690b16018c7dd8fa71fae00cc24c882b095506a6018816b001a01cc11e80a503c20ecc04a819f030202dc26f801d0156092c2bc858b040e425c06980d91eea06a4108821703cd081e0068031014a05ac039823d033e060407e825b03c20ecc04a80ab0c86092c19d86db040e018e031833f017e145c17a8777113e1e4c06680d90771081e018800d036a096c1c6815b0062003407e8733015608f40f083b3012a067c0c080b709be1c7c33b83072d1e08440f39267055e0de442b87b5108a08b42758f811efe3e1c7c5859d04c1079e12b810483533df47d281271f2101ce052816b00e610942f58031001a258c2ea95bb04a101ce2f58031001a081c0f380732b765df4018809702be) (ReplayFast.packedGroup 6 0x42cc847868700aa16742b8835b10aa19cc2d19283225208848024033837606d4000802b024e006c0229027210a050c34380330096034c7fd404b84425bb486483cd09a501160dd8023072600ac00d800100aa01149ad94e70442428a022c00100870154528402b80460e341cc839322aa44848b581b50376430c84e868701b2167420180331fba27cc80a83cd036d006e0118393033e06040988399000200dc00d90f9071a44841c99155036a430c06c84031fba06dc80a401b8002008c1c98399071a04c40cf8181006e00ac38f817501fa0d2c0938727008a006c82280ab00d609dc112401b820a040c0b393ff0086006c8b140459576577c6cb404380c606ec1508225126a218c6268b8d0c7d00de8ad804d02060112015c0230726067c0c0813106960e64000802b22b60134035810300c600747f190fd231a06ec01b402b80460e4c0cf818102ea03f4098834b08ba0e341cc802b22aa4484035867706f2215c3fc87b524923f7405b81df21f253940dd909c8057008c000812700560a1c822903b036a06ec0358225204e409400e82770b3a00cc130905480570414081802b223243647df806b03760abc8c68063006f3134431402b8ade00ac51d83790b3a19dc00d89af21e100ae42d882d093100a68b5846522fd008e01580390052008c0008043037606d401b80af03a61b7c0309305009a012c7ee81271f1d013651c90528097012c9d287b30f6a19cc42b804d22520ddc8b8404d8b2e1a042e484a9218601542d1404ba11e0ddc84e4037806e34940bc4043805600e40148023009600dc6928042809700e40578049850e43e2015c039015e008c0e0802b21f100e60118039038200a4878835521ca0d7486c4039804600a4088806100fa4c1401c804921e24cc40da8204809300a4011811100c24c14024837301b23efa024c029004604440309305008b03647f14029808a008c014803b153201f4996805f0096070402880490099014672a8022809b013484a903f216e40348a480512285013602683672022411485e9163212e01460a39282809b45f480b90c72142414ca4085a92705012e0118a990052014c0924049807601f4008807529a9011601181bb004606fc54c81250053008cbe68023007601f402f804b265a2a6405794af079a0fa4022802908ba07ec19b804922da44fc80a90c322d63f7484e859b02ee1ecc339926300a20512024c00703fa01341b58049016501367f180cd202d01261b5849f1f9242dc84a914502ee093c3d991470ce653849844029833a060c011803b00fa017c025932d153202bca578001076a01241f4804f094a044c087913f21863f74972846d02c601fc3e091750f0a02d4014904c80934054231900c808b014c011c023015e008c00080450b8204ac024804d1ea60dcc79b85c1025600c425f845d08fe3dc490592151e36212404f8f6e809b00041bd838122320a6c8b2804d29da458a026c381006212fc22e920b013e42f2024c0450b8204ac01180010a9201241bd838122324acc0d740498b8204ac2dc85bd0b6a013c7a98f6d1e363dc41b9867f1e6e01241a28f6e809315242aa80310d9e12fc198817503ee0f8423e4045800201dc7b18045004600c403b8f6300ae02e47a940459ea616c42d585af0b5a3c6c7b68f45030a09d4202846d02b9008e011803d858e038c01e80450092456c1bf8f6280930e0c1be8f52808b0b1c071803d01f23d7201ed79b03c206840b89232804700f40788007009e000406192cd008a012425284a9025205bc7b183f71ede07849ce813d296a15b47878f710e86124c011876502c2166434e8def1bea041c3038249105d012603b8f5c807b00f419d8193010d00f6000804d007a0124002921e809b44fcbcd845d000e029c38f80011bf61cdc39e917522e61a74905804d218501260039751010e029c07981e1018637ec39b81ad092500f60948f448003000483b8007007a069c024908100b241c490f80a706aa00140188eff20f60624ba8906c80b3000483b803d034e016477f836d0345016602481b92101012600090770346000483b803d034e0ddc1b5838320da41c454c8efe807b00f477f807120b2020c0009077072641c41cf906d00b641ec024908120ce06d482d805914a101c601e8eff0376419a01ec05b00e200f2041c00120ee068c024908106ee0dac1c1906d20e20cd477f4049800241dc00380490756111202dc001015e41da024c00120ee001c2228eff074e00f606180cf01aa06c2000c1cd007a0124000907106d206e477f4001809200f400080f720d9012601e800120da42041c083671dfe4cec838403d800241b40d9802c800300f4000832508320dd40f583551dfd00f606d803d00020eb4016403d80d600042f780db06e2012483d4027807a5e14058400180b6009c000405b81b23e82013c6872101000620c823521020c940e683cd0262000477f81a5004e03447fb822109a6420a000c419046a073401681cd079a42042b78419046a0e5c8388001080a101c8418ff7144a016c04180c920b607fc9c29273274d073606d80d91f42034c7fb81b780ea5bb206dc0db1dfd012620c81b7009241b411a81b98382419a0dbc41920e207ac1b391dd210106ce1d18eff0736036c83b41b19f424b0c7fb41ad80ea5da20d1c0af20f5064e19380c282f3))) (q (ReplayFast.packedGroup 6 0x16c06b806300f216cc0c882d7000e004400d9347012e01bc0af400f80da13940828459263d001603a800f000a000c03f85ef01ae02240cd801b00c6007401d80a70316025401f81b50606027c14e403f80fe006c044819b000617bc06b800f014e062c04a805b00c60c0c0cb82928077000c01d80b7000e562a01dc1c3001e0014001807f0bde035c044819b0036018c03a80a7031600ec47080b509d900ee001807f044a006c2f795952dda01f2007c00500fe0894302801b00c6007400781ed02be056c225807502a6006c0af801d0002044c01d8bcd045232e201dc07f00c6007400d8717009e0222007c005000601fc11285ef01ae018c00785de804f009c06f400f801e01d40a88037800602dc041400f807e000c03f85ef01ae00143aa805b0112066c00d958d0316025416a4005838601fc11285ef00b6035c044819b00c601840028217032e003c01d84e4801f01fc00d80890336089400180051772025403185ef01ae016c0cb8217003a003c14e80990149003e0e1801b00fe02240cd8225000600145dc809500c617bc06b805b032e003cb53808d038d003e03f80630bde035c02d8197042e0184112801d006a07bc206811b038a0ec41594005838601fc0308003044a17bc02d80d70112066c00d801d000a0e5c01b848b001e072c0e383cb008e162c20884ed0af20bac3508203297a49c40b6400580fe025c001801b00c60074003800503da02640af871700df026c0374071838628ba037c07f00c6007400d871700060894302914b02be144c03f8063003a001c0268109077a107c3a784f7200e3a0483780cd08d6202a002c07f00c2000c112808903360074003800505d601bc049806d09ca01c415990db01a63ffa049c1c3000601fc2f7805b044a001c31f8589034a023603d8a4e80df025c00280030036001c037407183861d5417d82030d424ea4046406f8136266405b8172800b01fc00d8063003a029c38b4003838601fc2f7805b01ae02240cd801b000e01940388141000a0cec0358093012e02ac0308003013601bc1888410800701fc2f78063042e2c2c0cb80030746055a055c1c300fe024c00d80630bde035c64d845b044a02ac04b8005067605040038001013611b40018ebd07e1000e03f85ef000e069400180208127001403f801b028217bc06b8007012e024c2d986630322026e000846d22ca101c80d40938386006c002833b00fe01c42f7805b0112066c031801d02360e1c03c8459048a13b407680b30e2e026c951400580fe17bc06b801b015e16d4002801123f900160e1807f015e02240cd8093006e0014527409380fe17bc06b85b500b6024a05acc9b08b502ce0e1807f0512089431580650bde035c00e800709ce0f1c1f081a50042570c122864101da5b1c4868903290e0714183821502a902be0e1807100fe08942f7805b0112066c0039137015e018405980b5082102ce0e1807f015e0a240039137044a02240cd80b324ae02d61f280d91f9102ce0e1807f015e0a242f7806b2b86293a057c07f0bde450c00082250c56006c0a080d700c6007433b80ab229601e42db97250a160d148a440ab80fe018c00e809e814f0c0c01f409f99364fea04dc2a100ea041204ac1c305a22f92044c1c30112001c0d0801b00fe17bc11280d70116032c2da959a811701fc2f78007075e17f491240898386155400381a100fe006c2f780950449006e0e1800700fe074409f849300361a9c0cf84df01760d2c12981310bde018c11280792a4e52f200dc08900fe001c05d834b0262074412985ef070e089406b803500360062044c07f0bde016a041c00702e501fe0038023029605cc19089cc80fb001c0c64079800e218a01ac007006901c600383ee80d7069c2474067806214aa030c0070ba901160ad804480bf0074090405d803a2e0202dc007126901660ba820080af025c6de402580621d2a00fc025086500760e180c50062007400a85ed0046007c3a5848d03a50156066889080a7070c01884e91c96046a028c2390045013e07380af22ca01d40278001022632c467589131539013e0a580d32035013604d86f080973a447158e9a807718ac101826f24ad00e69c9921d00ce00fa01bc007033e09a2017c007054d007e00a80312466155c3a64019800e4a743448018802b00c400a802f006e007c045803b00fa017401c4045928a052201bc031002a00bc01b804383a610b40114037883200bc00a8031011100be01793c1004500be01b802f00c24c1401c803d829605ca01bc1e1000e1114018816b055e0ac400a803727924cd43a185490dae541c0118007029606ac1f64037802a00c4003803d088900be00a8031005e00dc01ec1e102e2068402780230202121c9cd4037888a03d2017c031000e00f200ac1bd03821cf439b802300621c7c03b80151ede3c3c34e802f1dde0c9c060402180f601e4010403386023242016d769049900ae36a820280530b6c09940278ae2061a009c02921f200a4024801b00460e4c00090f101b23edc0a180130206219c01340298036008c1c9838d073200040158029005a00da014c023000226644b18028805706ec0da8023071a0e4c000802b0066446485e8043212d00ce0dd81b500460e34015801b008a00cc02580d91f59012e000805501b2100ca738f7904423f9a022c0230002) (q (ReplayFast.packedGroup 6 0x1c039806f1896560414a8d2f029e4614658400b801208c45a282330013011c00680010016002401796e3007900260058029007a13ec14a803f05da0024b1b400b808e003c0088001000a04e4036802f02ea01640278913060a0bc446d80330fd61fbc4bb8a2d098a46443d1801b012250ac00591b70c6a08ac37181d103c61b5401f832f02310046007808f009e0c1417887eb12ee464400d863502fa54e401d93f300ad003e0318046801b08b4021400b800212a415e4003815a000a003c001086a1144020916a800b1c7c0004003968a08c4023400182b60004695800102b200040018005026200540028171006201d40ad80070296053408e80170072179c0978025057606a40058087260a176c00f806b01f60d3a005c01500620b9472a87fa800b251403a815b000a0034038800a800b0014038894500ea056c005cd2f008e34242c788911a5900160ce8005006201d40ad85f100160abc033825f0dfe1b2c08d83f9001e03846fd801300f600b2007c0490ff6045c2448021079203fa005c4eb1896342400583a5008d002e1708d0909f218140fb8d2c800b01d40ad8aa8800700140ad800100ea000c554800b17663422005cd091a5a02840568b448007056c00080751552056c000800b000601a4696400b800a056c07380012a96002cb3480ef089e01146978b45001e0a54658400f89f60ba404086ad29b9002e00287a72322552c3ae815b01ce00040228b45029e34bc7c293f31962002c5eb400582b60004023400388460042000c03500a60004119800300ea00da001c045079a0014001803c800b0b6c09a822d009e0bc428b896f13ae0c1422b89910ca215cc3f6869d02ca0c3a000c035000208cc116805c800300d4029800300ea056c00280e7001e5584119801b0002009c27a804a8003006c9da86db00ca5584185807505ba08a400c803f02261ebc4bb8001031e5f84015401985da00fa007c233006a014c00180750036006400782290132014200cc01b006a014c001807505e21e3c00c801d013200aa00ecbf1005e154414a8136803300d4029815b000600140738513027600fa002c075128a00140e482330036003c178801912ee009a00cc1c9003600fc03a89450392003c27b82dd0a2e0bc41249637144625dc22b88d10fda01342cf86e90c96464c3b18613105d003e00e84f500b500164a280050466006c017800f004e09ac02a400f806e2354027400580da52ac0968bb3003205ea001c07502b61054007800500be08cc00d806d006e09ac0014005801e01d40ad8415020a02dc119822d000a006c530809d1f1d003e0388419082a01d4018815b2a0e01a400780150022052c0a680170072041409787fb003e091a029c23300ad0116ab0894500620824007807711fe01147ae4035846600d2011c30b02e24ed40f88065032a120c00340118046039c9e082bf041e0042012c0312526014c4c983c501fd005e00a8031002e12340124003800608fa014c003005101ce00182b680e3070c051406f800602a2036c0030bb901ae0e1896c80d3070c11740658006075a031c00302d10186001923080b7000c67e40558006387a028c003185d013e0018df2809b000c462404b800633ea023c0031a51010e0018b80807f000c672403d800637c201dc003182100de0018ad8806b000c6f7403380063782017c003190d00ae0018a7a804f000c57a401d80062bda00dc0031b2500663228517077a01541334017808601a2008c2bf094a44fa007c1c300a100265118e492efe1fb4356860501221ea473c9544800f04c4011400380fe17bc00380030012089406b8061002201b403a830702960f0c00781d10262067c08b8019016e13744ed8020801f001c004800300220c1c1e18075001e076c01e401182b6007400782b30006052c003900301a643c2007c00900fe17bc06b8003000e06640a5811f022a4f0c06381d90f32008403585ce801301d40e1800f0012000c0a6814b00fe17bc003801102fe005c05b8897006a048c11280d7010a2874457863b08b6025c2fc819b009613b200bc007000601fc2f7800f002205fc004814b002e070c0fc8171000601fc2f78007012e031c8fe80e90aaa11ec2768eb71ca2102474d40178386000c03f806503f2052c2f78063000e01ac0588097009609f423d855500f1004603f95950449003e001814b01050026003807f033e07442f78063044a022c1a58078800b042c11684ea8007070c03f85ef00c600740038677003602240cd80d700b6000c0028017001200440178075112e0f2c9a381a5006e06ec007819100f2326c9ad85950a9216cc019875503da13b40ee80e501d65f7c93380e7005609240134033838601fc2f78063001e01e40028191006e005c02d8003079601d444b822501ae02240cd801d0bbe5c9447084ed01ca056c00e80a70559003e002807f0bde001c0018009005e004400d80d7268e069401b81b5003a018c112807500c2003c0ad8071042204340528033017a057c04b88970c86181401d8001022602fc039841f1fa500ee0af851300fe018c00e804d021203741738970806f001400b807f0bde016c00183cb00ea035c1128089033600dc030800f038601fc2f7830700e208540e280470b165a9c27683870d5207ba01bc00500ea064401d81ed006d00ee002807f0bde) (ReplayFast.packedGroup 2 0x15b00ea00045548001046600da000c009000208cc0014001801208cc69680092d7a3424000800500125b8c0058007034e312c00680e7001e34bc3708d17029e10a48b0806122c9003e0028022801b04c4003c00500020024b71800b0952)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37255 : (runProg 6 (evenMask 217) (s37255,get4 s37255 0) p37255).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h28 h42 h64 h72 h76 h79 h80 h84 h94 h103 h106 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s37255 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,(R Z7121 u28 28),(R u1 Z3 1)⟩,⟨(R u24 Z1149 24),(R (R Z4651 u42 42) u106 106),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1975,(R Z5560 u103 103),Z1975,Z1975⟩,⟨(R u113 Z2726 113),Z5856,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z218,Z3863,(R (R Z7387 u64 64) u128 128),Z218⟩,⟨Z1388,Z5114,Z1388,Z1388⟩,⟨Z2224,(R Z5631 u103 103),Z2224,Z2224⟩,⟨(R u24 Z2847 24),Z6569,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R Z506 u76 76),Z4357,(R (R (R Z7729 u28 28) u64 64) u128 128),(R Z506 u76 76)⟩,⟨(R u93 Z1590 93),Z5420,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2359 109),Z5707,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3034,Z6793,Z3034,Z3034⟩⟩,⟨⟨(R u84 Z922 84),Z4518,(R (R Z7845 u64 64) u128 128),(R u84 Z922 84)⟩,⟨Z1837,(R (R Z5490 u42 42) u106 106),Z1837,Z1837⟩,⟨(R u113 Z2550 113),(R (R (R Z5789 u42 42) u103 103) u106 106),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3263,Z6907,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3697,Z7185,(R u65 Z34 65)⟩,⟨(R Z1199 u88 88),Z4679,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2035,Z5576,Z2035,Z2035⟩,⟨Z2769,Z5872,Z2769,Z2769⟩⟩,⟨⟨Z267,Z3885,(R (R Z7556 u64 64) u128 128),Z267⟩,⟨(R u84 Z1441 84),Z5133,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u12 Z2249 12),Z5647,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u113 Z2927 113),Z6644,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z558,(R (R Z4396 u42 42) u106 106),(R (R Z7753 u64 64) u128 128),Z558⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5438,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R Z5730 u103 103),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3054,(R Z6831 u28 28),Z3054,Z3054⟩⟩,⟨⟨(R u84 Z971 84),Z4544,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1858,Z5506,Z1858,Z1858⟩,⟨(R u49 Z2587 49),Z5805,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3433,(R (R Z6931 u64 64) u128 128),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3761,Z7265,(R u65 Z68 65)⟩,⟨(R u93 Z1292 93),Z4714,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2073,Z5594,Z2073,Z2073⟩,⟨Z2786,(R (R Z6099 u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨(R u8 Z304 8),(R (R Z4164 u42 42) u106 106),Z7616,(R u8 Z304 8)⟩,⟨(R u29 Z1475 29),Z5161,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2293 u76 76),Z5666,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2973,Z6714,Z2973,Z2973⟩⟩,⟨⟨(R Z695 u16 16),Z4429,Z7785,(R Z695 u16 16)⟩,⟨Z1783,Z5455,Z1783,Z1783⟩,⟨(R Z2482 u128 128),Z5746,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3098,Z6853,Z3098,Z3098⟩⟩,⟨⟨(R u84 Z1035 84),Z4578,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u45 Z1886 45),Z5523,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2628,(R (R (R Z5821 u42 42) u103 103) u106 106),Z2628,Z2628⟩,⟨Z3500,Z7001,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3813,(R Z7345 u28 28),(R u65 Z118 65)⟩,⟨Z1347,(R (R Z5095 u42 42) u106 106),Z1347,Z1347⟩,⟨Z2197,Z5614,Z2197,Z2197⟩,⟨Z2818,Z6384,Z2818,Z2818⟩⟩,⟨⟨(R u65 Z434 65),Z4328,(R Z7700 u28 28),(R u65 Z434 65)⟩,⟨(R u29 Z1506 29),Z5178,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2318 109),(R Z5686 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3005,Z6756,Z3005,Z3005⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4484 u103 103),(R (R Z7814 u64 64) u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1821,(R (R Z5474 u42 42) u106 106),Z1821,Z1821⟩,⟨(R u113 Z2518 113),(R (R Z5770 u42 42) u106 106),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3181 u64 64),Z6872,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u24 Z1096 24),Z4620,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1956,Z5540,Z1956,Z1956⟩,⟨Z2666,(R (R Z5839 u42 42) u106 106),Z2666,Z2666⟩,⟨Z3589,Z7025,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3652,Z7138,(R u65 Z21 65)⟩,⟨Z1161,(R (R Z4659 u42 42) u106 106),Z1161,Z1161⟩,⟨Z1987,(R Z5564 u103 103),Z1987,Z1987⟩,⟨Z2742,Z5860,Z2742,Z2742⟩⟩,⟨⟨(R u65 Z232 65),Z3873,(R Z7515 u28 28),(R u65 Z232 65)⟩,⟨Z1395,(R Z5119 u103 103),Z1395,Z1395⟩,⟨Z2231,(R (R Z5635 u42 42) u106 106),Z2231,Z2231⟩,⟨Z2867,Z6588,Z2867,Z2867⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4364,Z7734,(R (R Z511 u76 76) u106 106)⟩,⟨(R u93 Z1594 93),Z5425,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2381 u106 106),(R (R Z5718 u42 42) u106 106),(R Z2381 u106 106),(R Z2381 u106 106)⟩,⟨Z3041,Z6802,Z3041,Z3041⟩⟩,⟨⟨Z926,(R Z4524 u103 103),Z926,Z926⟩,⟨Z1846,Z5494,Z1846,Z1846⟩,⟨(R u113 Z2554 113),(R Z5793 u103 103),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3325,Z6911,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3724,(R Z7238 u28 28),(R u1 Z40 1)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z4686,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R u8 Z2040 8),Z5580,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2773,(R (R Z6028 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨Z290,Z4134,(R Z7579 u28 28),Z290⟩,⟨(R u84 Z1448 84),(R (R Z5141 u42 42) u106 106),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2259,Z5651,Z2259,Z2259⟩,⟨(R u113 Z2939 113),Z6656,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u12 Z574 12),Z4404,(R (R Z7765 u64 64) u128 128),(R u12 Z574 12)⟩,⟨(R Z1736 u42 42),Z5442,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2456 u64 64),(R (R Z5734 u42 42) u106 106),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R (R Z6838 u28 28) u64 64) u128 128),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z981,Z4548,Z981,Z981⟩,⟨Z1862,Z5510,Z1862,Z1862⟩,⟨(R u49 Z2591 49),Z5809,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3452,(R (R Z6958 u64 64) u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z87,Z3765,Z7275,Z87⟩,⟨Z1307,Z4724,Z1307,Z1307⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5600 u103 103),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2797,Z6140,Z2797,Z2797⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4175,(R (R Z7629 u64 64) u128 128),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1489 93),(R (R (R Z5165 u42 42) u103 103) u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2299 45),(R Z5672 u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2985,Z6726,Z2985,Z2985⟩⟩,⟨⟨(R (R Z722 u77 77) u94 94),(R (R Z4441 u42 42) u106 106),(R (R Z7795 u64 64) u128 128),(R (R Z722 u77 77) u94 94)⟩,⟨Z1791,Z5459,Z1791,Z1791⟩,⟨(R u113 Z2506 113),Z5750,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3102,Z6857,Z3102,Z3102⟩⟩,⟨⟨(R u84 Z1039 84),Z4586,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u109 Z1917 109),Z5527,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2650 u20 20),(R Z5826 u103 103),(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3536,(R (R Z7008 u64 64) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3823,Z7354,(R u65 Z128 65)⟩,⟨(R Z1354 u94 94),Z5099,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2204,Z5619,Z2204,Z2204⟩,⟨Z2831,(R Z6521 u28 28),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z447 65),Z4336,(R Z7706 u28 28),(R u65 Z447 65)⟩,⟨(R u29 Z1510 29),Z5182,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2323 109),(R (R Z5691 u42 42) u106 106),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3012,Z6760,Z3012,Z3012⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4492,Z7821,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1825,Z5478,Z1825,Z1825⟩,⟨Z2522,Z5774,Z2522,Z2522⟩,⟨(R (R Z3208 u94 94) u128 128),Z6878,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R u24 Z1111 24),(R Z4625 u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1963,Z5546,Z1963,Z1963⟩,⟨(R u84 Z2670 84),(R (R Z5844 u42 42) u106 106),(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3613,(R (R Z7036 u64 64) u128 128),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3675,(R (R Z7151 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1190,(R (R Z4664 u42 42) u106 106),Z1190,Z1190⟩,⟨Z2000,(R (R Z5568 u42 42) u106 106),Z2000,Z2000⟩,⟨Z2750,Z5864,Z2750,Z2750⟩⟩,⟨⟨Z247,Z3877,Z7534,Z247⟩,⟨Z1406,Z5123,Z1406,Z1406⟩,⟨Z2237,Z5639,Z2237,Z2237⟩,⟨(R Z2887 u128 128),(R (R Z6600 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u12 Z520 12),Z4369,Z7741,(R u12 Z520 12)⟩,⟨(R u80 Z1638 80),Z5429,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 Z2385 45),Z5722,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3045,Z6810,Z3045,Z3045⟩⟩,⟨⟨Z954,(R (R Z4528 u42 42) u106 106),Z954,Z954⟩,⟨Z1850,Z5498,Z1850,Z1850⟩,⟨(R u113 Z2558 113),(R (R Z5797 u42 42) u106 106),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3333,Z6918,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R Z7245 u28 28),(R u1 Z44 1)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z4696,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨(R u8 Z2046 8),Z5584,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2778,Z6064,Z2778,Z2778⟩⟩,⟨⟨(R Z294 u72 72),Z4144,Z7590,(R Z294 u72 72)⟩,⟨(R u84 Z1457 84),Z5147,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R Z2263 u42 42),(R (R Z5656 u42 42) u106 106),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z2950,(R (R Z6688 u64 64) u128 128),Z2950,Z2950⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4408,Z7771,(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R Z1759 u106 106),(R Z5446 u103 103),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5738,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3081,Z6842,Z3081,Z3081⟩⟩,⟨⟨(R u84 Z1018 84),Z4555,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1866,(R (R Z5514 u42 42) u106 106),Z1866,Z1866⟩,⟨(R u113 Z2605 113),Z5813,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3458,(R Z6984 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3773,Z7281,(R u1 Z100 1)⟩,⟨(R Z1330 u28 28),Z4731,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u45 Z2096 45),Z5604,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2804,(R (R Z6168 u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨(R u8 Z360 8),Z4182,(R Z7690 u28 28),(R u8 Z360 8)⟩,⟨(R u93 Z1495 93),(R Z5169 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2305 45),Z5676,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2994,Z6740,Z2994,Z2994⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z4446,Z7800,(R u80 (R u79 Z758 79) 80)⟩,⟨(R Z1812 u103 103),Z5463,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2510 113),(R (R Z5754 u42 42) u106 106),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6861,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4593 u42 42) u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1937,Z5531,Z1937,Z1937⟩,⟨(R Z2654 u20 20),(R Z5830 u103 103),(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨Z3564,Z7012,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z141,Z3845,(R (R Z7369 u64 64) u128 128),Z141⟩,⟨(R Z1359 u94 94),Z5106,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2211,Z5623,Z2211,Z2211⟩,⟨(R Z2837 u103 103),Z6544,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4344 u42 42) u106 106),(R (R (R Z7711 u28 28) u64 64) u128 128),(R u12 Z460 12)⟩,⟨(R u29 Z1557 29),Z5186,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2331 45),Z5697,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3023,(R Z6768 u28 28),Z3023,Z3023⟩⟩,⟨⟨Z883,Z4500,(R (R Z7829 u64 64) u128 128),Z883⟩,⟨Z1829,(R Z5482 u103 103),Z1829,Z1829⟩,⟨(R u49 Z2526 49),Z5781,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3233 u64 64),(R (R Z6883 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z1131,(R Z4632 u103 103),Z1131,Z1131⟩,⟨Z1967,Z5550,Z1967,Z1967⟩,⟨(R u84 Z2674 84),(R (R Z5848 u42 42) u106 106),(R u84 Z2674 84),(R u84 Z2674 84)⟩,⟨Z3618,Z7059,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3682,(R (R Z7166 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R Z1195 u88 88),(R (R Z4669 u42 42) u106 106),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2030,Z5572,Z2030,Z2030⟩,⟨Z2762,Z5868,Z2762,Z2762⟩⟩,⟨⟨(R u8 Z258 8),Z3881,Z7547,(R u8 Z258 8)⟩,⟨Z1410,Z5127,Z1410,Z1410⟩,⟨Z2241,Z5643,Z2241,Z2241⟩,⟨(R (R Z2891 u88 88) u128 128),Z6624,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z554,Z4382,(R (R Z7747 u64 64) u128 128),Z554⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5434,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2409 109),(R Z5726 u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3049,Z6816,Z3049,Z3049⟩⟩,⟨⟨(R u84 Z967 84),Z4535,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1854,Z5502,Z1854,Z1854⟩,⟨(R u49 Z2577 49),(R (R Z5801 u42 42) u106 106),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3361,Z6924,Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,Z7255,(R u65 Z64 65)⟩,⟨(R u29 Z1255 29),Z4703,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2051,(R Z5590 u103 103),Z2051,Z2051⟩,⟨Z2782,Z6084,Z2782,Z2782⟩⟩,⟨⟨Z298,Z4156,Z7605,Z298⟩,⟨(R u29 Z1471 29),(R Z5157 u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2285,Z5660,Z2285,Z2285⟩,⟨Z2961,Z6704,Z2961,Z2961⟩⟩,⟨⟨Z671,Z4418,Z7776,Z671⟩,⟨(R Z1763 u106 106),Z5450,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u80 Z2470 80),Z5742,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3088,Z6848,Z3088,Z3088⟩⟩,⟨⟨(R u84 Z1025 84),(R (R Z4563 u42 42) u106 106),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1870,Z5518,Z1870,Z1870⟩,⟨(R u113 Z2615 113),(R (R (R Z5817 u42 42) u103 103) u106 106),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3493,Z6994,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3795,(R (R Z7319 u64 64) u128 128),(R u1 Z104 1)⟩,⟨Z1337,Z5091,Z1337,Z1337⟩,⟨(R u109 Z2128 109),Z5608,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2809,Z6268,Z2809,Z2809⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4318,(R (R (R Z7696 u28 28) u64 64) u128 128),(R u24 (R u8 Z369 8) 24)⟩,⟨(R u29 Z1502 29),(R (R Z5174 u42 42) u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2313 109),(R (R (R Z5680 u42 42) u103 103) u106 106),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z2998 u106 106),Z6750,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u80 (R u79 Z807 79) 80),Z4466,Z7806,(R u80 (R u79 Z807 79) 80)⟩,⟨(R Z1817 u103 103),Z5469,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2514 113),(R Z5764 u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6866,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u93 Z1082 93),Z4607,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1948,Z5536,Z1948,Z1948⟩,⟨Z2662,(R Z5835 u103 103),Z2662,Z2662⟩,⟨Z3574,Z7017,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3857,Z7381,(R u84 Z177 84)⟩,⟨(R Z1382 u28 28),Z5110,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2218,(R Z5627 u103 103),Z2218,Z2218⟩,⟨Z2841,Z6564,Z2841,Z2841⟩⟩,⟨⟨(R u12 Z473 12),Z4351,(R (R (R Z7717 u28 28) u64 64) u128 128),(R u12 Z473 12)⟩,⟨(R u93 Z1580 93),Z5190,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2338 45),Z5701,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3030,Z6773,Z3030,Z3030⟩⟩,⟨⟨(R Z907 u20 20),Z4510,(R (R Z7836 u64 64) u128 128),(R Z907 u20 20)⟩,⟨Z1833,(R Z5486 u103 103),Z1833,Z1833⟩,⟨(R u49 Z2530 49),Z5785,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3258 u128 128),(R (R Z6900 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R Z1145 u88 88) u94 94),(R Z4643 u103 103),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z1971,Z5556,Z1971,Z1971⟩,⟨(R u113 Z2713 113),(R (R Z5852 u42 42) u106 106),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3633,(R (R Z7094 u64 64) u128 128),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3644,(R (R (R Z7127 u28 28) u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u24 Z1154 24),(R (R Z4652 u42 42) u106 106),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1976,(R Z5561 u103 103),Z1976,Z1976⟩,⟨Z2731,Z5857,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z221 65),Z3864,(R (R Z7394 u64 64) u128 128),(R u65 Z221 65)⟩,⟨Z1390,Z5115,Z1390,Z1390⟩,⟨Z2225,(R (R Z5632 u42 42) u106 106),Z2225,Z2225⟩,⟨Z2852,Z6572,Z2852,Z2852⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4358,(R (R (R Z7731 u28 28) u64 64) u128 128),(R (R Z507 u76 76) u106 106)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5422,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u109 Z2363 109),(R (R Z5710 u42 42) u106 106),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3035,Z6797,Z3035,Z3035⟩⟩,⟨⟨(R u84 Z923 84),Z4520,(R (R Z7848 u64 64) u128 128),(R u84 Z923 84)⟩,⟨Z1838,(R (R Z5491 u42 42) u106 106),Z1838,Z1838⟩,⟨(R u113 Z2551 113),(R Z5790 u103 103),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3318,Z6908,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,(R (R Z7187 u64 64) u128 128),(R u1 Z36 1)⟩,⟨(R u24 Z1203 24),Z4680,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u8 Z2037 8),Z5577,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2770,Z5976,Z2770,Z2770⟩⟩,⟨⟨Z281,Z3886,(R (R Z7563 u64 64) u128 128),Z281⟩,⟨Z1443,Z5135,Z1443,Z1443⟩,⟨Z2250,Z5648,Z2250,Z2250⟩,⟨(R u113 Z2928 113),Z6648,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z562 u76 76),Z4399,Z7757,(R Z562 u76 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5439,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R Z5731 u103 103),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3055,(R Z6832 u28 28),Z3055,Z3055⟩⟩,⟨⟨(R u84 Z972 84),Z4545,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1859,Z5507,Z1859,Z1859⟩,⟨(R u49 Z2588 49),Z5806,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3434,Z6950,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,Z7269,(R u65 Z69 65)⟩,⟨(R u93 Z1293 93),Z4716,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2078 u72 72) u103 103),Z5596,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2787,(R (R Z6100 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u8 Z310 8),Z4168,(R (R Z7617 u64 64) u128 128),(R u8 Z310 8)⟩,⟨(R u29 Z1476 29),Z5162,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R Z2294 u76 76) u106 106),Z5668,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z2976,Z6715,Z2976,Z2976⟩⟩,⟨⟨(R u80 Z708 80),Z4431,(R (R Z7786 u64 64) u128 128),(R u80 Z708 80)⟩,⟨Z1786,(R Z5456 u103 103),Z1786,Z1786⟩,⟨(R u49 Z2490 49),Z5747,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3099 u128 128),Z6854,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R u84 Z1036 84) u88 88),Z4580,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1894,(R Z5524 u103 103),Z1894,Z1894⟩,⟨Z2634,(R (R (R Z5822 u42 42) u103 103) u106 106),Z2634,Z2634⟩,⟨Z3503,Z7002,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3816,(R Z7347 u28 28),(R u65 Z125 65)⟩,⟨Z1348,Z5096,Z1348,Z1348⟩,⟨Z2198,Z5615,Z2198,Z2198⟩,⟨Z2820,(R (R Z6400 u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨(R u65 Z440 65),Z4332,(R Z7703 u28 28),(R u65 Z440 65)⟩,⟨(R u29 Z1507 29),Z5179,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2319 109),(R (R Z5688 u42 42) u106 106),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3006,Z6757,Z3006,Z3006⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4487 u42 42) u106 106),(R (R Z7816 u64 64) u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1822,Z5475,Z1822,Z1822⟩,⟨(R u113 Z2519 113),(R (R Z5771 u42 42) u106 106),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3182 u64 64),(R (R Z6873 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1102,(R (R (R Z4621 u42 42) u103 103) u106 106),Z1102,Z1102⟩,⟨Z1957,Z5541,Z1957,Z1957⟩,⟨(R u84 Z2667 84),(R (R Z5840 u42 42) u106 106),(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3591,(R (R Z7026 u64 64) u128 128),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,Z7143,(R u65 Z22 65)⟩,⟨Z1167,(R (R Z4660 u42 42) u106 106),Z1167,Z1167⟩,⟨Z1996,(R Z5565 u103 103),Z1996,Z1996⟩,⟨Z2743,Z5861,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z233 65),Z3874,(R (R (R Z7521 u28 28) u64 64) u128 128),(R u65 Z233 65)⟩,⟨Z1396,(R (R Z5120 u42 42) u106 106),Z1396,Z1396⟩,⟨Z2232,(R (R Z5636 u42 42) u106 106),Z2232,Z2232⟩,⟨Z2869,Z6592,Z2869,Z2869⟩⟩,⟨⟨Z512,Z4365,Z7735,Z512⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5426,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨Z2382,Z5719,Z2382,Z2382⟩,⟨Z3042,Z6803,Z3042,Z3042⟩⟩,⟨⟨Z927,(R (R Z4525 u42 42) u106 106),Z927,Z927⟩,⟨Z1847,Z5495,Z1847,Z1847⟩,⟨(R u113 Z2555 113),(R Z5794 u103 103),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3327,Z6914,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3726,(R Z7239 u28 28),(R u1 Z41 1)⟩,⟨(R u24 (R u8 Z1211 8) 24),Z4688,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨(R u8 Z2043 8),Z5581,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2774,Z6032,Z2774,Z2774⟩⟩,⟨⟨Z291,Z4136,(R Z7580 u28 28),Z291⟩,⟨(R u84 Z1450 84),Z5142,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u12 Z2260 12),Z5652,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2942,(R (R Z6672 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u12 Z580 12),Z4405,(R (R Z7767 u64 64) u128 128),(R u12 Z580 12)⟩,⟨(R Z1737 u42 42),Z5443,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2457 u16 16),(R (R Z5735 u42 42) u106 106),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3076 u28 28),Z6839,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z982,Z4550,Z982,Z982⟩,⟨Z1863,Z5511,Z1863,Z1863⟩,⟨(R u113 Z2602 113),Z5810,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3454,Z6963,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z88,Z3767,Z7276,Z88⟩,⟨Z1327,Z4726,Z1327,Z1327⟩,⟨(R Z2082 u72 72),(R (R Z5601 u42 42) u106 106),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2801,Z6144,Z2801,Z2801⟩⟩,⟨⟨(R u8 Z354 8),Z4176,(R (R Z7632 u64 64) u128 128),(R u8 Z354 8)⟩,⟨(R u93 Z1490 93),(R Z5166 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2300 45),(R (R Z5673 u42 42) u106 106),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2987,Z6729,Z2987,Z2987⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R (R Z4442 u42 42) u106 106),(R (R Z7796 u64 64) u128 128),(R u80 (R u79 Z755 79) 80)⟩,⟨Z1799,Z5460,Z1799,Z1799⟩,⟨(R u113 Z2507 113),Z5751,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3103 u128 128),Z6858,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R (R u84 Z1040 84) u88 88),Z4588,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R Z1920 u103 103),Z5528,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2651 u20 20),(R Z5827 u103 103),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3545,Z7009,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3824,Z7360,(R u65 Z129 65)⟩,⟨(R Z1355 u94 94),Z5100,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2205,Z5620,Z2205,Z2205⟩,⟨(R Z2834 u103 103),(R (R (R Z6532 u28 28) u64 64) u128 128),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4340 u103 103),(R Z7707 u28 28),(R u65 Z452 65)⟩,⟨Z1553,Z5183,Z1553,Z1553⟩,⟨(R u109 Z2325 109),(R (R Z5692 u42 42) u106 106),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3016,Z6761,Z3016,Z3016⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4494,(R (R Z7822 u64 64) u128 128),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1826,Z5479,Z1826,Z1826⟩,⟨(R u49 Z2523 49),Z5776,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3209 u94 94),Z6879,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z1114,(R Z4626 u103 103),Z1114,Z1114⟩,⟨Z1964,Z5547,Z1964,Z1964⟩,⟨Z2671,(R (R Z5845 u42 42) u106 106),Z2671,Z2671⟩,⟨Z3614,Z7049,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3677,Z7156,(R u65 Z26 65)⟩,⟨Z1192,(R (R Z4666 u42 42) u106 106),Z1192,Z1192⟩,⟨Z2001,(R (R Z5569 u42 42) u106 106),Z2001,Z2001⟩,⟨Z2751,Z5865,Z2751,Z2751⟩⟩,⟨⟨(R u8 Z249 8),Z3878,Z7536,(R u8 Z249 8)⟩,⟨Z1407,Z5124,Z1407,Z1407⟩,⟨Z2238,Z5640,Z2238,Z2238⟩,⟨(R (R Z2888 u88 88) u128 128),Z6612,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u12 Z522 12),Z4372,Z7742,(R u12 Z522 12)⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),Z5430,(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,⟨(R u45 Z2393 45),Z5723,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3046,Z6811,Z3046,Z3046⟩⟩,⟨⟨(R Z957 u20 20),Z4531,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1851,Z5499,Z1851,Z1851⟩,⟨Z2574,(R (R Z5798 u42 42) u106 106),Z2574,Z2574⟩,⟨Z3335,(R Z6921 u28 28),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3738,(R (R (R Z7247 u28 28) u64 64) u128 128),(R u1 Z45 1)⟩,⟨(R u24 (R u8 Z1221 8) 24),Z4699,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨(R u8 Z2048 8),Z5585,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2779,Z6068,Z2779,Z2779⟩⟩,⟨⟨(R Z295 u72 72),Z4146,(R (R Z7596 u64 64) u128 128),(R Z295 u72 72)⟩,⟨(R Z1462 u76 76),Z5148,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2273,Z5657,Z2273,Z2273⟩,⟨Z2953,Z6692,Z2953,Z2953⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4413,Z7772,(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R Z1760 u106 106),(R (R Z5447 u42 42) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5739,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3082,Z6843,Z3082,Z3082⟩⟩,⟨⟨(R u84 Z1019 84),Z4556,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1867,Z5515,Z1867,Z1867⟩,⟨(R u113 Z2612 113),Z5814,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3488,(R Z6985 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3774,(R (R Z7282 u64 64) u128 128),(R u1 Z101 1)⟩,⟨(R Z1333 u28 28),Z4732,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R Z2107 u42 42),Z5605,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2805,(R (R Z6232 u64 64) u128 128),Z2805,Z2805⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4184,(R Z7691 u28 28),(R u24 (R u8 Z363 8) 24)⟩,⟨(R u93 Z1497 93),(R Z5170 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2306 45),Z5677,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z2995 u106 106),Z6743,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u80 (R u79 Z759 79) 80),Z4451,Z7801,(R u80 (R u79 Z759 79) 80)⟩,⟨(R Z1813 u103 103),Z5464,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2511 113),Z5757,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z6862 u64 64) u128 128),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4594 u42 42) u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1940,Z5533,Z1940,Z1940⟩,⟨Z2659,(R Z5831 u103 103),Z2659,Z2659⟩,⟨Z3566,Z7014,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3847,Z7370,(R u12 (R u8 Z146 8) 12)⟩,⟨Z1360,(R Z5107 u103 103),Z1360,Z1360⟩,⟨Z2212,Z5624,Z2212,Z2212⟩,⟨(R Z2838 u103 103),Z6552,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u12 Z462 12),Z4345,(R Z7712 u28 28),(R u12 Z462 12)⟩,⟨(R u29 Z1564 29),Z5187,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2332 45),Z5698,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3026,Z6769,Z3026,Z3026⟩⟩,⟨⟨(R Z904 u20 20),Z4502,(R (R Z7831 u64 64) u128 128),(R Z904 u20 20)⟩,⟨Z1830,(R Z5483 u103 103),Z1830,Z1830⟩,⟨(R u49 Z2527 49),Z5782,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3234 u64 64),Z6884,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1140,(R Z4636 u103 103),Z1140,Z1140⟩,⟨Z1968,(R Z5551 u103 103),Z1968,Z1968⟩,⟨Z2675,(R (R Z5849 u42 42) u106 106),Z2675,Z2675⟩,⟨Z3619,Z7061,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3684,(R (R Z7172 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R Z1196 u88 88),(R (R Z4670 u42 42) u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2032,Z5573,Z2032,Z2032⟩,⟨Z2763,Z5869,Z2763,Z2763⟩⟩,⟨⟨(R u8 Z261 8),Z3882,Z7550,(R u8 Z261 8)⟩,⟨Z1411,Z5129,Z1411,Z1411⟩,⟨Z2242,Z5644,Z2242,Z2242⟩,⟨(R (R Z2892 u88 88) u128 128),(R (R Z6628 u64 64) u128 128),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u79 Z555 79),Z4386,Z7748,(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5435 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2411 109),(R Z5727 u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3050,(R (R Z6817 u64 64) u128 128),Z3050,Z3050⟩⟩,⟨⟨(R u84 Z968 84),Z4536,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1855,Z5503,Z1855,Z1855⟩,⟨(R u49 Z2578 49),Z5802,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3370,Z6925,Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3758,(R (R Z7256 u64 64) u128 128),(R u65 Z65 65)⟩,⟨(R u93 Z1281 93),Z4704,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2067,(R (R Z5591 u42 42) u106 106),Z2067,Z2067⟩,⟨Z2783,Z6088,Z2783,Z2783⟩⟩,⟨⟨(R Z299 u72 72),(R Z4160 u103 103),Z7607,(R Z299 u72 72)⟩,⟨(R u29 Z1472 29),(R (R Z5158 u42 42) u106 106),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z2290 u76 76) u106 106),Z5661,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z2964,(R (R Z6708 u64 64) u128 128),Z2964,Z2964⟩⟩,⟨⟨(R Z692 u16 16),Z4420,Z7779,(R Z692 u16 16)⟩,⟨Z1765,Z5451,Z1765,Z1765⟩,⟨(R u80 Z2474 80),Z5743,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3092,Z6849,Z3092,Z3092⟩⟩,⟨⟨(R u84 Z1029 84),(R (R Z4564 u42 42) u106 106),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1871,Z5519,Z1871,Z1871⟩,⟨(R u113 Z2616 113),(R (R (R Z5818 u42 42) u103 103) u106 106),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3495,Z6995,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3797,(R (R Z7331 u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z1341,Z5092,Z1341,Z1341⟩,⟨(R Z2133 u106 106),(R Z5609 u103 103),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2810,Z6280,Z2810,Z2810⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4320,(R Z7697 u28 28),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u29 Z1503 29),(R (R Z5175 u42 42) u106 106),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2314 109),(R Z5682 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2999,Z6751,Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),Z4468,(R (R Z7807 u64 64) u128 128),(R u80 (R u79 Z813 79) 80)⟩,⟨Z1818,Z5470,Z1818,Z1818⟩,⟨(R u113 Z2515 113),(R Z5767 u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6867,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u93 Z1083 93),Z4608,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1951,Z5537,Z1951,Z1951⟩,⟨(R u84 Z2663 84),(R Z5836 u103 103),(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3575,Z7020,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3858,(R (R Z7382 u64 64) u128 128),(R u84 Z183 84)⟩,⟨(R Z1383 u28 28),Z5111,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2219,(R Z5628 u103 103),Z2219,Z2219⟩,⟨Z2843,(R (R Z6565 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R Z484 u42 42),Z4352,(R Z7721 u28 28),(R Z484 u42 42)⟩,⟨(R u93 Z1581 93),Z5191,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2339 45),Z5703,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3031,Z6774,Z3031,Z3031⟩⟩,⟨⟨Z908,Z4512,(R (R Z7839 u64 64) u128 128),Z908⟩,⟨Z1834,(R Z5487 u103 103),Z1834,Z1834⟩,⟨(R u49 Z2531 49),Z5786,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3259 u128 128),Z6901,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z1146 u94 94),(R Z4644 u103 103),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1972,Z5557,Z1972,Z1972⟩,⟨(R u113 Z2714 113),Z5853,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3637,(R (R Z7106 u64 64) u128 128),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3649,(R (R Z7136 u64 64) u128 128),(R u65 Z19 65)⟩,⟨(R u24 Z1155 24),(R (R Z4655 u42 42) u106 106),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1983,(R Z5562 u103 103),Z1983,Z1983⟩,⟨Z2734,Z5858,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z226 65),Z3866,(R (R Z7500 u64 64) u128 128),(R u65 Z226 65)⟩,⟨Z1393,Z5117,Z1393,Z1393⟩,⟨Z2229,(R (R Z5633 u42 42) u106 106),Z2229,Z2229⟩,⟨(R u24 Z2853 24),Z6576,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4360,(R (R (R Z7732 u28 28) u64 64) u128 128),(R (R Z508 u76 76) u106 106)⟩,⟨(R u93 Z1592 93),(R Z5423 u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2364 109),Z5714,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3037,Z6799,Z3037,Z3037⟩⟩,⟨⟨(R u84 Z924 84),(R Z4522 u103 103),(R (R Z7851 u64 64) u128 128),(R u84 Z924 84)⟩,⟨Z1840,(R (R Z5492 u42 42) u106 106),Z1840,Z1840⟩,⟨(R u113 Z2552 113),(R Z5791 u103 103),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3319,Z6909,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,(R (R Z7214 u64 64) u128 128),(R u1 Z38 1)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z4682,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z2038,Z5578,Z2038,Z2038⟩,⟨Z2771,Z6004,Z2771,Z2771⟩⟩,⟨⟨Z282,Z3963,(R (R Z7565 u64 64) u128 128),Z282⟩,⟨(R u84 Z1444 84),Z5137,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u12 Z2251 12),Z5649,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u113 Z2933 113),(R (R Z6651 u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z567 12),Z4400,(R (R Z7758 u64 64) u128 128),(R u12 Z567 12)⟩,⟨Z1712,Z5440,Z1712,Z1712⟩,⟨Z2435,(R (R Z5732 u42 42) u106 106),Z2435,Z2435⟩,⟨Z3060,(R Z6833 u28 28),Z3060,Z3060⟩⟩,⟨⟨Z979,Z4546,Z979,Z979⟩,⟨Z1860,Z5508,Z1860,Z1860⟩,⟨(R u49 Z2589 49),Z5807,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3439,Z6952,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R (R Z7271 u64 64) u128 128),(R u65 Z70 65)⟩,⟨(R u93 Z1299 93),Z4720,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2079 u72 72) u103 103),Z5597,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2795,Z6132,Z2795,Z2795⟩⟩,⟨⟨(R u79 Z340 79),Z4173,Z7618,(R u79 Z340 79)⟩,⟨(R u29 Z1477 29),Z5163,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2297 45),Z5670,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2979,Z6723,Z2979,Z2979⟩⟩,⟨⟨(R u80 Z710 80),Z4436,(R (R Z7790 u64 64) u128 128),(R u80 Z710 80)⟩,⟨Z1788,(R (R Z5457 u42 42) u106 106),Z1788,Z1788⟩,⟨(R u49 Z2496 49),Z5748,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3100 u128 128),(R (R Z6855 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R (R u84 Z1037 84) u88 88),Z4583,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u109 Z1905 109),(R (R Z5525 u42 42) u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2645,(R Z5824 u103 103),Z2645,Z2645⟩,⟨Z3505,Z7004,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3820,(R Z7348 u28 28),(R u65 Z126 65)⟩,⟨Z1349,Z5097,Z1349,Z1349⟩,⟨Z2199,(R Z5617 u103 103),Z2199,Z2199⟩,⟨Z2822,(R (R Z6448 u64 64) u128 128),Z2822,Z2822⟩⟩,⟨⟨(R u65 Z441 65),Z4333,(R (R (R Z7704 u28 28) u64 64) u128 128),(R u65 Z441 65)⟩,⟨(R u29 Z1508 29),Z5180,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2320 109),(R (R Z5689 u42 42) u106 106),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3009,Z6758,Z3009,Z3009⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4488 u42 42) u106 106),(R (R Z7817 u64 64) u128 128),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1823,Z5476,Z1823,Z1823⟩,⟨(R u113 Z2520 113),(R (R Z5772 u42 42) u106 106),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R (R Z3206 u94 94) u128 128),Z6875,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u24 Z1107 24),(R (R (R Z4623 u42 42) u103 103) u106 106),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1960,(R Z5543 u103 103),Z1960,Z1960⟩,⟨Z2668,(R (R Z5842 u42 42) u106 106),Z2668,Z2668⟩,⟨Z3593,(R (R Z7030 u64 64) u128 128),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3671,(R (R Z7144 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1174,(R (R Z4662 u42 42) u106 106),Z1174,Z1174⟩,⟨Z1998,(R (R Z5566 u42 42) u106 106),Z1998,Z1998⟩,⟨Z2748,Z5862,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z239 65),Z3875,Z7525,(R u65 Z239 65)⟩,⟨Z1401,Z5121,Z1401,Z1401⟩,⟨Z2235,(R (R Z5637 u42 42) u106 106),Z2235,Z2235⟩,⟨Z2872,Z6596,Z2872,Z2872⟩⟩,⟨⟨(R u12 Z515 12),Z4366,Z7739,(R u12 Z515 12)⟩,⟨Z1606,Z5427,Z1606,Z1606⟩,⟨(R u45 Z2383 45),Z5720,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3043,Z6804,Z3043,Z3043⟩⟩,⟨⟨Z934,(R (R Z4526 u42 42) u106 106),Z934,Z934⟩,⟨Z1848,Z5496,Z1848,Z1848⟩,⟨(R u113 Z2556 113),(R Z5795 u103 103),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3328,Z6915,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3729,(R Z7240 u28 28),(R u1 Z42 1)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z4692,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2044,Z5582,Z2044,Z2044⟩,⟨Z2775,Z6040,Z2775,Z2775⟩⟩,⟨⟨Z292,Z4138,(R (R (R Z7587 u28 28) u64 64) u128 128),Z292⟩,⟨Z1452,Z5144,Z1452,Z1452⟩,⟨(R u12 Z2261 12),Z5654,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z2946,Z6676,Z2946,Z2946⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4406,Z7769,(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1750,Z5444,Z1750,Z1750⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5736 u42 42) u106 106),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R (R Z3077 u28 28) u64 64),Z6840,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z988,Z4551,Z988,Z988⟩,⟨Z1864,Z5512,Z1864,Z1864⟩,⟨(R u113 Z2603 113),Z5811,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3455,(R (R Z6970 u64 64) u128 128),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3769,(R (R Z7277 u64 64) u128 128),(R u1 Z91 1)⟩,⟨(R Z1328 u28 28),Z4728,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2083,Z5602,Z2083,Z2083⟩,⟨Z2802,Z6156,Z2802,Z2802⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4178,(R Z7688 u28 28),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u93 Z1492 93),(R Z5167 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2303 45),Z5674,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2990,(R (R Z6730 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R (R Z4443 u42 42) u106 106),Z7797,(R u80 (R u79 Z756 79) 80)⟩,⟨Z1800,Z5461,Z1800,Z1800⟩,⟨(R u113 Z2508 113),Z5752,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3104 u128 128),Z6859,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R (R u84 Z1041 84) u88 88),(R Z4591 u103 103),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1924,Z5529,Z1924,Z1924⟩,⟨(R Z2652 u20 20),(R Z5828 u103 103),(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3547,Z7010,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R (R Z7361 u64 64) u128 128),(R u65 Z130 65)⟩,⟨(R Z1356 u94 94),Z5101,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2209,Z5621,Z2209,Z2209⟩,⟨Z2835,Z6536,Z2835,Z2835⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4342 u42 42) u106 106),(R Z7709 u28 28),(R Z455 u77 77)⟩,⟨(R u29 Z1554 29),Z5184,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5694,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3017,Z6762,Z3017,Z3017⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4495,(R (R Z7826 u64 64) u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1827,Z5480,Z1827,Z1827⟩,⟨(R u49 Z2524 49),Z5778,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3211,(R (R Z6880 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z1127,(R Z4627 u103 103),Z1127,Z1127⟩,⟨Z1965,Z5548,Z1965,Z1965⟩,⟨(R u84 Z2672 84),(R (R Z5846 u42 42) u106 106),(R u84 Z2672 84),(R u84 Z2672 84)⟩,⟨Z3615,Z7050,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3679,(R (R Z7157 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z1193,(R (R Z4667 u42 42) u106 106),Z1193,Z1193⟩,⟨Z2002,(R (R Z5570 u42 42) u106 106),Z2002,Z2002⟩,⟨Z2754,Z5866,Z2754,Z2754⟩⟩,⟨⟨(R u8 Z250 8),Z3879,(R (R Z7538 u64 64) u128 128),(R u8 Z250 8)⟩,⟨Z1408,Z5125,Z1408,Z1408⟩,⟨Z2239,Z5641,Z2239,Z2239⟩,⟨(R Z2889 u88 88),Z6616,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u79 Z550 79),Z4378,Z7743,(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5432,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2394 45),Z5724,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3047,Z6813,Z3047,Z3047⟩⟩,⟨⟨(R Z959 u20 20),Z4532,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1852,Z5500,Z1852,Z1852⟩,⟨Z2575,(R (R Z5799 u42 42) u106 106),Z2575,Z2575⟩,⟨Z3337,Z6922,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3739,Z7249,(R u65 Z62 65)⟩,⟨(R u24 (R Z1223 u20 20) 24),Z4701,(R u24 (R Z1223 u20 20) 24),(R u24 (R Z1223 u20 20) 24)⟩,⟨(R u8 Z2049 8),Z5586,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2780,Z6072,Z2780,Z2780⟩⟩,⟨⟨(R Z296 u72 72),Z4148,Z7597,(R Z296 u72 72)⟩,⟨(R u29 Z1468 29),(R (R Z5150 u42 42) u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2274,Z5658,Z2274,Z2274⟩,⟨Z2957,Z6696,Z2957,Z2957⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4414,Z7774,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1761,Z5448,Z1761,Z1761⟩,⟨Z2466,Z5740,Z2466,Z2466⟩,⟨Z3086,Z6846,Z3086,Z3086⟩⟩,⟨⟨(R u84 Z1023 84),(R Z4560 u103 103),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1868,Z5516,Z1868,Z1868⟩,⟨(R u113 Z2613 113),Z5815,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3489,(R Z6990 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3793,(R (R Z7291 u64 64) u128 128),(R u1 Z102 1)⟩,⟨Z1335,Z5088,Z1335,Z1335⟩,⟨(R u109 Z2121 109),Z5606,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2806,Z6256,Z2806,Z2806⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4188,(R Z7693 u28 28),(R u24 (R u8 Z365 8) 24)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u94 94),(R (R Z5172 u42 42) u106 106),(R (R u93 (R Z1499 u77 77) 93) u94 94),(R (R u93 (R Z1499 u77 77) 93) u94 94)⟩,⟨(R u45 Z2309 45),Z5678,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z2996 u106 106),Z6746,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4456,(R (R Z7802 u64 64) u128 128),(R u79 (R Z776 u77 77) 79)⟩,⟨(R Z1814 u103 103),(R (R Z5466 u42 42) u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2512 113),Z5758,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6863,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4595 u42 42) u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1943,(R Z5534 u103 103),Z1943,Z1943⟩,⟨Z2660,(R Z5833 u103 103),Z2660,Z2660⟩,⟨Z3569,(R (R Z7015 u64 64) u128 128),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3854,Z7375,(R u12 (R u8 Z152 8) 12)⟩,⟨Z1380,(R (R Z5108 u42 42) u106 106),Z1380,Z1380⟩,⟨Z2214,(R (R (R Z5625 u42 42) u103 103) u106 106),Z2214,Z2214⟩,⟨(R Z2839 u103 103),Z6556,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u12 Z470 12),Z4349,(R Z7714 u28 28),(R u12 Z470 12)⟩,⟨(R u29 Z1566 29),Z5188,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2333 45),Z5699,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3028,Z6771,Z3028,Z3028⟩⟩,⟨⟨(R Z905 u20 20),Z4504,(R (R Z7832 u64 64) u128 128),(R Z905 u20 20)⟩,⟨Z1831,(R Z5484 u103 103),Z1831,Z1831⟩,⟨(R u49 Z2528 49),Z5783,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3235 u64 64),Z6887,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z1142 u88 88) u94 94),(R Z4639 u103 103),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z1969,(R (R Z5552 u42 42) u106 106),Z1969,Z1969⟩,⟨(R u49 Z2682 49),(R (R Z5850 u42 42) u106 106),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3620,Z7066,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3689,Z7180,(R u65 Z31 65)⟩,⟨(R Z1197 u88 88),(R (R Z4671 u42 42) u106 106),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2033,Z5574,Z2033,Z2033⟩,⟨Z2764,Z5870,Z2764,Z2764⟩⟩,⟨⟨(R u8 Z262 8),Z3883,(R (R Z7551 u64 64) u128 128),(R u8 Z262 8)⟩,⟨Z1412,(R (R Z5131 u42 42) u106 106),Z1412,Z1412⟩,⟨Z2247,Z5645,Z2247,Z2247⟩,⟨(R u49 Z2895 49),Z6636,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4392 u103 103),Z7749,(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5436 u42 42) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R Z5728 u103 103),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3051,(R Z6829 u28 28),Z3051,Z3051⟩⟩,⟨⟨(R u84 Z969 84),Z4538,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1856,Z5504,Z1856,Z1856⟩,⟨(R u49 Z2579 49),Z5803,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3395,Z6926,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,Z7263,(R u65 Z66 65)⟩,⟨(R u93 Z1286 93),Z4707,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2068,Z5592,Z2068,Z2068⟩,⟨Z2784,Z6092,Z2784,Z2784⟩⟩,⟨⟨Z300,(R (R Z4162 u42 42) u106 106),(R (R Z7611 u64 64) u128 128),Z300⟩,⟨(R u29 Z1473 29),Z5159,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2291 u76 76) u106 106),Z5662,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R Z2967 u42 42),(R (R Z6712 u64 64) u128 128),(R Z2967 u42 42),(R Z2967 u42 42)⟩⟩,⟨⟨(R Z693 u16 16),Z4424,Z7780,(R Z693 u16 16)⟩,⟨Z1770,Z5452,Z1770,Z1770⟩,⟨(R u80 Z2476 80),Z5744,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3093,Z6850,Z3093,Z3093⟩⟩,⟨⟨(R u84 Z1030 84),Z4575,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u45 Z1873 45),Z5520,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2617 113),(R (R (R Z5819 u42 42) u103 103) u106 106),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3496,Z6999,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,(R Z7343 u28 28),(R u65 Z116 65)⟩,⟨Z1342,Z5093,Z1342,Z1342⟩,⟨Z2189,(R (R Z5610 u42 42) u106 106),Z2189,Z2189⟩,⟨Z2815,Z6288,Z2815,Z2815⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4324,(R Z7698 u28 28),(R (R u8 Z375 8) u16 16)⟩,⟨(R u29 Z1504 29),(R (R Z5176 u42 42) u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2315 109),(R Z5683 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3002,Z6754,Z3002,Z3002⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4472,Z7808,(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1819,Z5472,Z1819,Z1819⟩,⟨(R u113 Z2516 113),(R (R Z5768 u42 42) u106 106),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3158,(R (R Z6868 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z1091,Z4612,Z1091,Z1091⟩,⟨Z1953,Z5538,Z1953,Z1953⟩,⟨(R u84 Z2664 84),(R Z5837 u103 103),(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3577,(R (R Z7021 u64 64) u128 128),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3860,Z7383,(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1384 u28 28),Z5112,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2220,(R Z5629 u103 103),Z2220,Z2220⟩,⟨(R u24 Z2844 24),(R (R Z6567 u64 64) u128 128),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z491,Z4354,(R (R (R Z7722 u28 28) u64 64) u128 128),Z491⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5418,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u109 Z2357 109),Z5704,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3032,Z6777,Z3032,Z3032⟩⟩,⟨⟨(R u84 Z920 84),Z4514,(R (R Z7841 u64 64) u128 128),(R u84 Z920 84)⟩,⟨Z1835,(R (R Z5488 u42 42) u106 106),Z1835,Z1835⟩,⟨(R u49 Z2532 49),Z5787,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3260 u128 128),Z6903,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R Z1147 u88 88) u94 94),(R Z4647 u103 103),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z1973,Z5558,Z1973,Z1973⟩,⟨(R u113 Z2719 113),Z5854,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3639,(R Z7118 u28 28),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3651,Z7137,(R u65 Z20 65)⟩,⟨(R u24 Z1158 24),(R (R Z4656 u42 42) u106 106),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1984,(R Z5563 u103 103),Z1984,Z1984⟩,⟨Z2736,Z5859,Z2736,Z2736⟩⟩,⟨⟨(R u65 Z227 65),Z3868,(R Z7513 u28 28),(R u65 Z227 65)⟩,⟨Z1394,Z5118,Z1394,Z1394⟩,⟨Z2230,(R (R Z5634 u42 42) u106 106),Z2230,Z2230⟩,⟨(R u24 Z2859 24),Z6584,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4362,Z7733,(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R Z5424 u42 42) u106 106),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u109 Z2365 109),(R Z5717 u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3038,Z6801,Z3038,Z3038⟩⟩,⟨⟨(R u84 Z925 84),(R Z4523 u103 103),(R (R Z7852 u64 64) u128 128),(R u84 Z925 84)⟩,⟨Z1845,(R (R Z5493 u42 42) u106 106),Z1845,Z1845⟩,⟨(R u113 Z2553 113),(R Z5792 u103 103),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3320,Z6910,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3722,(R (R Z7226 u64 64) u128 128),(R u1 Z39 1)⟩,⟨(R u24 Z1205 24),Z4684,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u8 Z2039 8),Z5579,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2772,Z6012,Z2772,Z2772⟩⟩,⟨⟨Z283,Z4132,(R Z7578 u28 28),Z283⟩,⟨Z1446,Z5139,Z1446,Z1446⟩,⟨(R u12 Z2252 12),Z5650,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u113 Z2934 113),(R (R Z6652 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z569 12),Z4403,(R (R Z7762 u64 64) u128 128),(R u12 Z569 12)⟩,⟨Z1735,Z5441,Z1735,Z1735⟩,⟨Z2440,(R (R Z5733 u42 42) u106 106),Z2440,Z2440⟩,⟨Z3066,(R Z6837 u28 28),Z3066,Z3066⟩⟩,⟨⟨Z980,Z4547,Z980,Z980⟩,⟨Z1861,Z5509,Z1861,Z1861⟩,⟨(R u49 Z2590 49),Z5808,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3451,Z6953,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3764,Z7272,(R u65 Z71 65)⟩,⟨Z1304,Z4722,Z1304,Z1304⟩,⟨(R (R Z2080 u72 72) u103 103),Z5599,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2796,Z6136,Z2796,Z2796⟩⟩,⟨⟨(R u79 Z343 79),Z4174,(R (R Z7622 u64 64) u128 128),(R u79 Z343 79)⟩,⟨(R u29 Z1483 29),Z5164,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2298 45),Z5671,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2983,Z6724,Z2983,Z2983⟩⟩,⟨⟨(R u80 Z712 80),(R Z4440 u103 103),(R (R Z7793 u64 64) u128 128),(R u80 Z712 80)⟩,⟨Z1789,Z5458,Z1789,Z1789⟩,⟨(R u49 Z2505 49),Z5749,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3101 u128 128),Z6856,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R u84 Z1038 84) u88 88),Z4584,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u109 Z1906 109),Z5526,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2649,(R Z5825 u103 103),Z2649,Z2649⟩,⟨Z3506,Z7007,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3821,(R (R (R Z7352 u28 28) u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z1353,Z5098,Z1353,Z1353⟩,⟨Z2203,(R (R Z5618 u42 42) u106 106),Z2203,Z2203⟩,⟨Z2828,(R Z6500 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z446 65),Z4334,(R Z7705 u28 28),(R u65 Z446 65)⟩,⟨(R u29 Z1509 29),Z5181,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2322 109),(R (R Z5690 u42 42) u106 106),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3011,Z6759,Z3011,Z3011⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4490,Z7818,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1824,Z5477,Z1824,Z1824⟩,⟨(R u113 Z2521 113),(R (R Z5773 u42 42) u106 106),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R (R Z3207 u94 94) u128 128),(R (R Z6877 u64 64) u128 128),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R u24 Z1108 24),(R (R (R Z4624 u42 42) u103 103) u106 106),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1962,(R (R Z5544 u42 42) u106 106),Z1962,Z1962⟩,⟨(R u84 Z2669 84),(R (R Z5843 u42 42) u106 106),(R u84 Z2669 84),(R u84 Z2669 84)⟩,⟨Z3595,(R (R Z7033 u64 64) u128 128),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,Z7147,(R u65 Z24 65)⟩,⟨Z1186,(R (R Z4663 u42 42) u106 106),Z1186,Z1186⟩,⟨Z1999,(R (R Z5567 u42 42) u106 106),Z1999,Z1999⟩,⟨Z2749,Z5863,Z2749,Z2749⟩⟩,⟨⟨(R Z244 u77 77),Z3876,(R (R Z7530 u64 64) u128 128),(R Z244 u77 77)⟩,⟨Z1402,Z5122,Z1402,Z1402⟩,⟨Z2236,Z5638,Z2236,Z2236⟩,⟨Z2878,(R (R Z6599 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u12 Z516 12),Z4368,(R (R Z7740 u64 64) u128 128),(R u12 Z516 12)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5428,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u45 Z2384 45),Z5721,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3044,(R (R Z6805 u64 64) u128 128),Z3044,Z3044⟩⟩,⟨⟨Z936,(R (R Z4527 u42 42) u106 106),Z936,Z936⟩,⟨Z1849,Z5497,Z1849,Z1849⟩,⟨(R u113 Z2557 113),(R (R Z5796 u42 42) u106 106),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3331,(R (R Z6916 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,(R Z7242 u28 28),(R u1 Z43 1)⟩,⟨(R u24 Z1216 24),Z4695,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u8 Z2045 8),Z5583,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2776,Z6048,Z2776,Z2776⟩⟩,⟨⟨Z293,Z4140,Z7589,Z293⟩,⟨(R u84 Z1454 84),Z5145,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u12 Z2262 12),(R Z5655 u103 103),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z2947,Z6680,Z2947,Z2947⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4407,Z7770,(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨Z1751,Z5445,Z1751,Z1751⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5737 u42 42) u106 106),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3080,Z6841,Z3080,Z3080⟩⟩,⟨⟨(R u84 Z1017 84),Z4552,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1865,(R Z5513 u103 103),Z1865,Z1865⟩,⟨(R u113 Z2604 113),Z5812,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3456,(R Z6983 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3771,Z7278,(R u1 Z92 1)⟩,⟨(R Z1329 u28 28),Z4730,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u45 Z2095 45),Z5603,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2803,Z6164,Z2803,Z2803⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4180,(R Z7689 u28 28),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u93 Z1493 93),(R Z5168 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2304 45),Z5675,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z2993 u106 106),Z6734,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u80 (R u79 Z757 79) 80),(R (R Z4444 u42 42) u106 106),Z7798,(R u80 (R u79 Z757 79) 80)⟩,⟨Z1811,Z5462,Z1811,Z1811⟩,⟨(R u113 Z2509 113),(R Z5753 u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6860,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1042,(R Z4592 u103 103),Z1042,Z1042⟩,⟨Z1936,Z5530,Z1936,Z1936⟩,⟨(R Z2653 u20 20),(R Z5829 u103 103),(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨Z3563,Z7011,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z139,Z3842,Z7362,Z139⟩,⟨(R Z1358 u94 94),Z5103,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2210,Z5622,Z2210,Z2210⟩,⟨(R Z2836 u103 103),Z6540,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z459,(R (R Z4343 u42 42) u106 106),(R Z7710 u28 28),Z459⟩,⟨(R u29 Z1555 29),Z5185,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2329,Z5695,Z2329,Z2329⟩,⟨Z3018,(R (R Z6763 u64 64) u128 128),Z3018,Z3018⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4496,Z7827,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1828,(R (R (R Z5481 u42 42) u103 103) u106 106),Z1828,Z1828⟩,⟨(R u49 Z2525 49),Z5780,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3232 u64 64),(R (R Z6882 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1128,(R Z4628 u103 103),Z1128,Z1128⟩,⟨Z1966,Z5549,Z1966,Z1966⟩,⟨(R u84 Z2673 84),(R (R Z5847 u42 42) u106 106),(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3616,(R (R Z7052 u64 64) u128 128),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3680,(R (R Z7162 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1194,(R (R Z4668 u42 42) u106 106),Z1194,Z1194⟩,⟨Z2003,(R (R Z5571 u42 42) u106 106),Z2003,Z2003⟩,⟨Z2757,Z5867,Z2757,Z2757⟩⟩,⟨⟨(R u8 Z251 8),Z3880,(R (R Z7545 u64 64) u128 128),(R u8 Z251 8)⟩,⟨Z1409,Z5126,Z1409,Z1409⟩,⟨Z2240,Z5642,Z2240,Z2240⟩,⟨(R (R Z2890 u88 88) u128 128),Z6620,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u79 Z551 79),Z4381,Z7744,(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5433,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2396 45),(R (R (R Z5725 u42 42) u103 103) u106 106),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3048,Z6815,Z3048,Z3048⟩⟩,⟨⟨(R Z960 u20 20),Z4534,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1853,Z5501,Z1853,Z1853⟩,⟨(R u49 Z2576 49),(R (R Z5800 u42 42) u106 106),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3339,Z6923,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3741,Z7250,(R u65 Z63 65)⟩,⟨Z1254,Z4702,Z1254,Z1254⟩,⟨(R u8 Z2050 8),Z5589,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2781,Z6076,Z2781,Z2781⟩⟩,⟨⟨(R Z297 u72 72),Z4152,(R (R Z7604 u64 64) u128 128),(R Z297 u72 72)⟩,⟨(R u29 Z1469 29),Z5154,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2276,Z5659,Z2276,Z2276⟩,⟨Z2959,(R (R Z6700 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4416,(R (R Z7775 u64 64) u128 128),(R u45 (R u29 Z638 29) 45)⟩,⟨(R Z1762 u106 106),Z5449,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u80 Z2468 80),Z5741,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3087,(R (R Z6847 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u84 Z1024 84),(R (R Z4562 u42 42) u106 106),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1869,Z5517,Z1869,Z1869⟩,⟨(R u113 Z2614 113),Z5816,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3491,(R (R (R Z6991 u28 28) u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3794,(R Z7309 u28 28),(R u1 Z103 1)⟩,⟨Z1336,Z5090,Z1336,Z1336⟩,⟨(R u109 Z2122 109),Z5607,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2807,Z6260,Z2807,Z2807⟩⟩,⟨⟨(R u8 Z366 8),Z4313,(R Z7695 u28 28),(R u8 Z366 8)⟩,⟨(R u29 Z1501 29),(R (R Z5173 u42 42) u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2312 45),Z5679,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z2997 u106 106),(R (R Z6747 u64 64) u128 128),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u80 (R u79 Z806 79) 80),Z4464,Z7803,(R u80 (R u79 Z806 79) 80)⟩,⟨Z1815,Z5468,Z1815,Z1815⟩,⟨(R u113 Z2513 113),(R (R (R Z5761 u42 42) u103 103) u106 106),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6864,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4596 u42 42) u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1946,(R (R Z5535 u42 42) u106 106),Z1946,Z1946⟩,⟨(R u84 Z2661 84),(R Z5834 u103 103),(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3572,Z7016,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3855,(R (R Z7376 u64 64) u128 128),(R u12 (R u8 Z159 8) 12)⟩,⟨(R Z1381 u28 28),Z5109,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2217,(R Z5626 u103 103),Z2217,Z2217⟩,⟨Z2840,Z6560,Z2840,Z2840⟩⟩,⟨⟨(R u12 Z471 12),Z4350,(R Z7715 u28 28),(R u12 Z471 12)⟩,⟨(R u29 Z1568 29),Z5189,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2337 45),Z5700,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3029,Z6772,Z3029,Z3029⟩⟩,⟨⟨(R Z906 u20 20),Z4508,Z7834,(R Z906 u20 20)⟩,⟨Z1832,(R Z5485 u103 103),Z1832,Z1832⟩,⟨(R u49 Z2529 49),Z5784,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3237,Z6893,Z3237,Z3237⟩⟩,⟨⟨(R (R Z1143 u88 88) u94 94),(R Z4640 u103 103),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1970,Z5554,Z1970,Z1970⟩,⟨(R u113 Z2708 113),(R (R Z5851 u42 42) u106 106),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3632,(R (R Z7067 u64 64) u128 128),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3690,Z7182,(R u65 Z32 65)⟩,⟨(R Z1198 u88 88),(R (R Z4672 u42 42) u106 106),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u8 Z2034 8),Z5575,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2768,Z5871,Z2768,Z2768⟩⟩,⟨⟨(R u8 Z263 8),Z3884,Z7552,(R u8 Z263 8)⟩,⟨Z1440,Z5132,Z1440,Z1440⟩,⟨Z2248,Z5646,Z2248,Z2248⟩,⟨(R u113 Z2921 113),Z6640,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4395 u42 42) u106 106),Z7752,(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5437,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2420 109),(R Z5729 u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3052,(R Z6830 u28 28),Z3052,Z3052⟩⟩,⟨⟨(R u84 Z970 84),Z4540,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1857,Z5505,Z1857,Z1857⟩,⟨(R u49 Z2586 49),Z5804,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3417,Z6930,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3760,(R (R Z7264 u64 64) u128 128),(R u65 Z67 65)⟩,⟨(R u93 Z1287 93),Z4712,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2070,Z5593,Z2070,Z2070⟩,⟨Z2785,Z6096,Z2785,Z2785⟩⟩,⟨⟨(R u8 Z303 8),(R (R Z4163 u42 42) u106 106),Z7612,(R u8 Z303 8)⟩,⟨(R u29 Z1474 29),Z5160,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z5665 u42 42) u106 106),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R Z2970 u42 42),Z6713,(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R Z694 u16 16),Z4428,(R (R Z7781 u64 64) u128 128),(R Z694 u16 16)⟩,⟨Z1782,Z5453,Z1782,Z1782⟩,⟨(R u80 Z2479 80),Z5745,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3094,Z6851,Z3094,Z3094⟩⟩,⟨⟨(R u84 Z1031 84),Z4576,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u45 Z1885 45),Z5521,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2626,(R (R (R Z5820 u42 42) u103 103) u106 106),Z2626,Z2626⟩,⟨Z3498,(R (R Z7000 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,(R Z7344 u28 28),(R u65 Z117 65)⟩,⟨Z1343,(R Z5094 u103 103),Z1343,Z1343⟩,⟨Z2196,Z5612,Z2196,Z2196⟩,⟨Z2817,(R (R Z6292 u64 64) u128 128),Z2817,Z2817⟩⟩,⟨⟨(R u1 Z408 1),Z4326,(R Z7699 u28 28),(R u1 Z408 1)⟩,⟨(R u29 Z1505 29),(R (R Z5177 u42 42) u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2316 109),(R Z5685 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3003,Z6755,Z3003,Z3003⟩⟩,⟨⟨Z830,Z4476,(R (R Z7811 u64 64) u128 128),Z830⟩,⟨Z1820,(R Z5473 u103 103),Z1820,Z1820⟩,⟨(R u113 Z2517 113),(R (R Z5769 u42 42) u106 106),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3180 u64 64),Z6869,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z1095,Z4616,Z1095,Z1095⟩,⟨Z1954,Z5539,Z1954,Z1954⟩,⟨Z2665,(R (R Z5838 u42 42) u106 106),Z2665,Z2665⟩,⟨Z3578,Z7022,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3861,Z7386,(R u1 Z195 1)⟩,⟨(R Z1385 u28 28),Z5113,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2223,(R Z5630 u103 103),Z2223,Z2223⟩,⟨Z2846,(R (R Z6568 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨Z502,Z4356,(R (R (R Z7726 u28 28) u64 64) u128 128),Z502⟩,⟨(R u93 Z1583 93),Z5419,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2358 109),Z5705,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3033,(R (R Z6778 u64 64) u128 128),Z3033,Z3033⟩⟩,⟨⟨(R u84 Z921 84),Z4516,(R (R Z7842 u64 64) u128 128),(R u84 Z921 84)⟩,⟨Z1836,(R (R Z5489 u42 42) u106 106),Z1836,Z1836⟩,⟨(R u113 Z2549 113),Z5788,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3261 u128 128),Z6904,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z1148,(R Z4648 u103 103),Z1148,Z1148⟩,⟨Z1974,(R (R (R Z5559 u42 42) u103 103) u106 106),Z1974,Z1974⟩,⟨(R u113 Z2720 113),Z5855,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3641,(R Z7119 u28 28),Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37255 ok37255)
