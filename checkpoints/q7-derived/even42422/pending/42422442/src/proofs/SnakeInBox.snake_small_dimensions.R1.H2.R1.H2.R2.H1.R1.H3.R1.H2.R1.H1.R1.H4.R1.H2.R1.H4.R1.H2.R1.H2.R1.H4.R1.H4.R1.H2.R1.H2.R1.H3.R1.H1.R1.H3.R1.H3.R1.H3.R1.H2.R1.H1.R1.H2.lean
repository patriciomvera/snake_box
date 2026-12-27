import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s36193 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3195139) (lf 90119) (lf 90119)) (node (lf 15637881009) (lf 918829992434565166) (lf 15637881009) (lf 15637881009)) (node (lf 7822338331541218279556) (lf 1130512367516958732) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6376054815) (lf 8781587005880947834894) (lf 6376054815) (lf 6376054815))) (node (node (lf 4899020805) (lf 3211569) (lf 4899020805) (lf 4899020805)) (node (lf 131404458746023) (lf 139648580960286) (lf 131404458746023) (lf 131404458746023)) (node (lf 13758980235) (lf 1107975678689460260) (lf 13758980235) (lf 13758980235)) (node (lf 15906676901) (lf 9076861016248450646038) (lf 15906676901) (lf 15906676901))) (node (node (lf 1220629) (lf 3162467) (lf 1220629) (lf 1220629)) (node (lf 135802505339063) (lf 14362001486) (lf 135802505339063) (lf 135802505339063)) (node (lf 15034097864) (lf 1130517868967493702) (lf 15034097864) (lf 15034097864)) (node (lf 1135037413527748780) (lf 1071957878195994672) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 122606218043535) (lf 13422362691) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564735) (lf 7379562419573154644020) (lf 1564735) (lf 1564735)) (node (lf 9076798002144061472918) (lf 936849886690279432) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523800631) (lf 8781587036667273412678) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1597587) (lf 3440907) (lf 1597587) (lf 1597587)) (node (lf 11745452171) (lf 963875879145463872) (lf 11745452171) (lf 11745452171)) (node (lf 1035937878814244998) (lf 101165472792590) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 193520556802128) (lf 936849887495585812) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 13624270987) (lf 3408193) (lf 13624270987) (lf 13624270987)) (node (lf 12953460911) (lf 109962840309806) (lf 12953460911) (lf 12953460911)) (node (lf 130305886871749) (lf 101166882185264) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638257863) (lf 882806693040783396) (lf 15638257863) (lf 15638257863))) (node (node (lf 1237015) (lf 3277173) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 1135001672419213340) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12544308438262509879316) (lf 1130534362313244752) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1144045712696983726) (lf 8707908134668730171440) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1466531) (lf 15033720928) (lf 1466531) (lf 1466531)) (node (lf 12819292319) (lf 9372081002112122585152) (lf 12819292319) (lf 12819292319)) (node (lf 778315) (lf 8707800026287440527368) (lf 778315) (lf 778315)) (node (lf 1144050110474928310) (lf 8781713142954398154832) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 13221568645) (lf 3375389) (lf 13221568645) (lf 13221568645)) (node (lf 95119232770189) (lf 138549404860494) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455614661) (lf 101165472841748) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892581) (lf 1098997066267262996) (lf 1892581) (lf 1892581))) (node (node (lf 918828891447050372) (lf 3162443) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11363716799950764785684) (lf 138550545711156) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 8707854107422429315212) (lf 1130537658700693552) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1925227) (lf 972891879727824932) (lf 1925227) (lf 1925227))) (node (node (lf 118209782210711) (lf 3441021) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548459) (lf 6420241643651337650206) (lf 1548459) (lf 1548459)) (node (lf 9003002018649834406036) (lf 1099005862830047336) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577896691) (lf 127557845844072) (lf 16577896691) (lf 16577896691))) (node (node (lf 1368103) (lf 107215269134364) (lf 1368103) (lf 1368103)) (node (lf 12953559225) (lf 698140414741495816) (lf 12953559225) (lf 12953559225)) (node (lf 1826971) (lf 7674638245168773726220) (lf 1826971) (lf 1826971)) (lf 14020088513050675347548))) (node (node (node (lf 2617434119) (lf 3326245) (lf 2617434119) (lf 2617434119)) (node (lf 1433647) (lf 14227767324) (lf 1433647) (lf 1433647)) (node (lf 128107668971721) (lf 1130531059885998102) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315726437) (lf 936849887629803542) (lf 7315726437) (lf 7315726437))) (node (node (lf 783713206178758790) (lf 3490135) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424759956) (lf 138551351017536) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1712209) (lf 1130512371275055172) (lf 1712209) (lf 1712209)) (node (lf 8389501005) (lf 8707745999584586399782) (lf 8389501005) (lf 8389501005))) (node (node (lf 221195) (lf 10603749406) (lf 221195) (lf 221195)) (node (lf 4362575917) (lf 819749695416352812) (lf 4362575917) (lf 4362575917)) (node (lf 122610110881991) (lf 8707502788712033533960) (lf 122610110881991) (lf 122610110881991)) (node (lf 139104664576213) (lf 8560226106682844512324) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11879637157) (lf 1134996726899245086) (lf 11879637157) (lf 11879637157)) (node (lf 1613893) (lf 1071941932593037320) (lf 1613893) (lf 1613893)) (node (lf 6241755165) (lf 7305649321597894688782) (lf 6241755165) (lf 6241755165)) (lf 17114783967)))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 1138821) (lf 1138821)) (node (lf 1044936280432230564) (lf 864790095440904244) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1630279) (lf 1044920335097200652) (lf 1630279) (lf 1630279)) (node (lf 15101321431) (lf 9076861011850404134926) (lf 15101321431) (lf 15101321431))) (node (node (lf 109960357789828) (lf 3359031) (lf 109960357789828) (lf 109960357789828)) (node (lf 8781442908838841073806) (lf 105564659515436) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 42336231399437) (lf 882796796832153638) (lf 42336231399437) (lf 42336231399437)) (node (lf 1892455) (lf 7305658340891777351716) (lf 1892455) (lf 1892455))) (node (node (lf 5704491029) (lf 3359083) (lf 5704491029) (lf 5704491029)) (node (lf 100617327796375) (lf 123159530176596) (lf 100617327796375) (lf 100617327796375)) (node (lf 5704933395) (lf 1130531063107223622) (lf 5704933395) (lf 5704933395)) (node (lf 8523735087) (lf 7674737344151785357360) (lf 8523735087) (lf 8523735087))) (node (node (lf 1835166) (lf 13690830915) (lf 1835166) (lf 1835166)) (node (lf 8523358271) (lf 7822320306140008218676) (lf 8523358271) (lf 8523358271)) (node (lf 123709622509769) (lf 7305793433487435923464) (lf 123709622509769) (lf 123709622509769)) (node (lf 113039213249465437307715638) (lf 1062968272603676742) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 1409359877) (lf 3244301) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 918844288233209928) (lf 1417261) (lf 1417261)) (node (lf 44535120453701) (lf 1130517865209397262) (lf 44535120453701) (lf 44535120453701)) (node (lf 15101305049) (lf 1098979474081218580) (lf 15101305049) (lf 15101305049))) (node (node (lf 24740957888523) (lf 3547567) (lf 24740957888523) (lf 24740957888523)) (node (lf 3691421747) (lf 117659421818926) (lf 3691421747) (lf 3691421747)) (node (lf 130306155323589) (lf 891809493645049904) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911015) (lf 1044936279626416164) (lf 16040911015) (lf 16040911015))) (node (node (lf 5838725143) (lf 3375481) (lf 5838725143) (lf 5838725143)) (node (lf 12953526453) (lf 1135002771930857500) (lf 12953526453) (lf 12953526453)) (node (lf 134704470319301) (lf 1130538760359821392) (lf 134704470319301) (lf 134704470319301)) (node (lf 7449944145) (lf 9076870037741356564528) (lf 7449944145) (lf 7449944145))) (node (node (lf 10773348923200854310916) (lf 16912769148) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 17114325151) (lf 9372081006510169096264) (lf 17114325151) (lf 17114325151)) (node (lf 1007699) (lf 1044953869933412360) (lf 1007699) (lf 1007699)) (node (lf 25233899636) (lf 1071984269159415912) (lf 25233899636) (lf 25233899636)))) (node (node (node (lf 11074183301) (lf 3490077) (lf 11074183301) (lf 11074183301)) (node (lf 130304812916909) (lf 1135023665269669972) (lf 130304812916909) (lf 130304812916909)) (node (lf 119311039013063) (lf 1044920335634071572) (lf 119311039013063) (lf 119311039013063)) (node (lf 1876131) (lf 9076897043945958047764) (lf 1876131) (lf 1876131))) (node (node (lf 1171471) (lf 3359055) (lf 1171471) (lf 1171471)) (node (lf 99517816152213) (lf 112162400469046) (lf 99517816152213) (lf 99517816152213)) (node (lf 61028331806735) (lf 108864000450630) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040960235) (lf 9002947946860493013028) (lf 16040960235) (lf 16040960235))) (node (node (lf 963870386419851410) (lf 3359103) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564843) (lf 783713201815928862) (lf 1564843) (lf 1564843)) (node (lf 1761367) (lf 1130534364192292972) (lf 1761367) (lf 1761367)) (node (lf 16577880243) (lf 135254427238518) (lf 16577880243) (lf 16577880243))) (node (node (lf 10847144907794593103878) (lf 13086867484) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12953526449) (lf 1130500272620437512) (lf 12953526449) (lf 12953526449)) (node (lf 2056395) (lf 8707745985290935238668) (lf 2056395) (lf 2056395)) (lf 114852565098911132447113276))) (node (node (node (lf 10134560903) (lf 3260711) (lf 10134560903) (lf 10134560903)) (node (lf 61026184060943) (lf 17046683676) (lf 61026184060943) (lf 61026184060943)) (node (lf 8560262142083443769540) (lf 792723704772952100) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7852630117) (lf 7674728322658879438870) (lf 7852630117) (lf 7852630117))) (node (node (lf 95668115988614) (lf 3440987) (lf 95668115988614) (lf 95668115988614)) (node (lf 1499191) (lf 116561655005256) (lf 1499191) (lf 1499191)) (node (lf 53331750412361) (lf 138003206406212) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127639757) (lf 972891879862042662) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10478020865789331144716) (lf 11678277678) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094074909) (lf 8265060173910305767468) (lf 4094074909) (lf 4094074909)) (node (lf 119311441649815) (lf 9002677715489687502856) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664461493) (lf 9076734940747651481668) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12416589991) (lf 810742501865848876) (lf 12416589991) (lf 12416589991)) (node (lf 97926681079912863791333380) (lf 1107970729612066824) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16980386013) (lf 8781388847497343172622) (lf 16980386013) (lf 16980386013)) (lf 9408965512754617893054)))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 1138823) (lf 1138823)) (node (lf 1044936280432214152) (lf 1135006073083625524) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 98530627489893313900199942) (lf 1130534357749841932) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 14967038111) (lf 7231862348601457147924) (lf 14967038111) (lf 14967038111))) (node (node (lf 5033271307) (lf 3506487) (lf 5033271307) (lf 5033271307)) (node (lf 1450033) (lf 116559775957036) (lf 1450033) (lf 1450033)) (node (lf 59928551661581) (lf 118758397141030) (lf 59928551661581) (lf 59928551661581)) (node (lf 7047274535) (lf 828759099465662500) (lf 7047274535) (lf 7047274535))) (node (node (lf 83418980840616371454885892) (lf 3375473) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 135802505322663) (lf 138552827412566) (lf 135802505322663) (lf 135802505322663)) (node (lf 16309215443) (lf 1098987171132375110) (lf 16309215443) (lf 16309215443)) (node (lf 69826438094895) (lf 8707800048277673082928) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1835200) (lf 1597518) (lf 1835200) (lf 1835200)) (node (lf 4228243487) (lf 1135006070466002996) (lf 4228243487) (lf 4228243487)) (node (lf 123159866687700) (lf 8707745983091911983112) (lf 123159866687700) (lf 123159866687700)) (node (lf 140204310323415) (lf 1044953874765250640) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 2483134469) (lf 3244303) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 963882476215304259) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120453641) (lf 1062934733740933134) (lf 44535120453641) (lf 44535120453641)) (node (lf 15101272273) (lf 8707745989688981749780) (lf 15101272273) (lf 15101272273))) (node (node (lf 42334217805837) (lf 3293509) (lf 42334217805837) (lf 42334217805837)) (node (lf 16308936883) (lf 100067638165556) (lf 16308936883) (lf 16308936883)) (node (lf 130306155323533) (lf 118759068229680) (lf 130306155323533) (lf 130306155323533)) (node (lf 9076870068535266164902) (lf 7305793448880598712356) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 47832446984211) (lf 3473785) (lf 47832446984211) (lf 47832446984211)) (node (lf 1007677) (lf 1144014369366392860) (lf 1007677) (lf 1007677)) (node (lf 134704738771141) (lf 138004548747372) (lf 134704738771141) (lf 134704738771141)) (node (lf 7315726385) (lf 936857586492899398) (lf 7315726385) (lf 7315726385))) (node (node (lf 11611185285) (lf 17046683715) (lf 11611185285) (lf 11611185285)) (node (lf 175926223028284) (lf 85221547401228) (lf 175926223028284) (lf 175926223028284)) (node (lf 1827037) (lf 8781713103371979554824) (lf 1827037) (lf 1827037)) (node (lf 1040507) (lf 1108015265201700972) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1105927) (lf 3440927) (lf 1105927) (lf 1105927)) (node (lf 130303739076749) (lf 11543085084) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502125705) (lf 738675561106538518) (lf 119310502125705) (lf 119310502125705)) (node (lf 1892515) (lf 7305649325995941199894) (lf 1892515) (lf 1892515))) (node (node (lf 43433863667727) (lf 3375445) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702859493557) (lf 123157516910646) (lf 134702859493557) (lf 134702859493557)) (node (lf 52232104501263) (lf 16846094520) (lf 52232104501263) (lf 52232104501263)) (node (lf 16040943787) (lf 1108004266595762212) (lf 16040943787) (lf 16040943787))) (node (node (lf 1543675913) (lf 3473791) (lf 1543675913) (lf 1543675913)) (node (lf 1466523) (lf 7822320294045380313118) (lf 1466523) (lf 1466523)) (node (lf 12618104422856248672326) (lf 1108015261108060268) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8389566579) (lf 1099008063799459948) (lf 8389566579) (lf 8389566579))) (node (node (lf 11745419399) (lf 138551552344092) (lf 11745419399) (lf 11745419399)) (node (lf 565315) (lf 936833943771676680) (lf 565315) (lf 565315)) (node (lf 6510321749) (lf 1062968268711362572) (lf 6510321749) (lf 6510321749)) (lf 16980484285))) (node (node (node (lf 11208351879) (lf 3309867) (lf 11208351879) (lf 11208351879)) (node (lf 61026049777679) (lf 100066161770526) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262142083443769480) (lf 1130512369127571492) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7852564517) (lf 8707800033984021921814) (lf 7852564517) (lf 7852564517))) (node (node (lf 5570207763) (lf 3318163) (lf 5570207763) (lf 5570207763)) (node (lf 65424633159703) (lf 139651399532616) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510223437) (lf 1130533261996294212) (lf 6510223437) (lf 6510223437)) (node (lf 139104127590573) (lf 1062968270456193062) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1302559) (lf 12080144436) (lf 1302559) (lf 1302559)) (node (lf 8389107741) (lf 7896026214343152943150) (lf 8389107741) (lf 8389107741)) (node (lf 135804116164759) (lf 7674584199774221926408) (lf 135804116164759) (lf 135804116164759)) (node (lf 1135041812513980596) (lf 1098997069488488516) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 15637880999) (lf 918828892922937388) (lf 15637880999) (lf 15637880999)) (node (lf 125907840344261) (lf 1130484879725854732) (lf 125907840344261) (lf 125907840344261)) (node (lf 1135030266232471756) (lf 7674638246268285353998) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 16980385985)))) (node (node (node (node (lf 1204363) (lf 3211529) (lf 1204363) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 1144014371850010678) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 127008023060679) (lf 698140415144149006) (lf 127008023060679) (lf 127008023060679)) (node (lf 1585320401457348688) (lf 7674593213570546450452) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 9597722763) (lf 3473723) (lf 9597722763) (lf 9597722763)) (node (lf 4362477613) (lf 139649520484396) (lf 4362477613) (lf 4362477613)) (node (lf 100344827939109294114897932) (lf 1062940781927301158) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7986798631) (lf 972874287541518372) (lf 7986798631) (lf 7986798631))) (node (node (lf 116558232961156) (lf 3482023) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076653869361651925158) (lf 139654889193596) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1744981) (lf 1044949473161969744) (lf 1744981) (lf 1744981)) (node (lf 1144045712696983726) (lf 1044953872617766960) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 417827) (lf 14362001443) (lf 417827) (lf 417827)) (node (lf 12953575599) (lf 7527172407557188288576) (lf 12953575599) (lf 12953575599)) (node (lf 778333) (lf 8560181037701221892104) (lf 778333) (lf 778333)) (node (lf 1144050111280365782) (lf 1108004269548552272) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 4630814725) (lf 3408153) (lf 4630814725) (lf 4630814725)) (node (lf 90673421238059478307651620) (lf 1144026463994478659) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729259970569) (lf 1107970730014720014) (lf 57729259970569) (lf 57729259970569)) (node (lf 827459) (lf 8707800032884510294036) (lf 827459) (lf 827459))) (node (node (lf 112711552835723) (lf 3227975) (lf 112711552835723) (lf 112711552835723)) (node (lf 8929043885775664726162) (lf 12080234548) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898132676) (lf 1062946279485440048) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 860233) (lf 7674737337554715590692) (lf 860233) (lf 860233))) (node (node (lf 118208171532435) (lf 3219847) (lf 118208171532435) (lf 118208171532435)) (node (lf 417835) (lf 1144024264971190300) (lf 417835) (lf 417835)) (node (lf 121510330671253) (lf 1062977065811017832) (lf 121510330671253) (lf 121510330671253)) (node (lf 1657385143260282928) (lf 1062963873617641552) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 99517413499013) (lf 107214061027356) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575609) (lf 135250333098102) (lf 12953575609) (lf 12953575609)) (node (lf 1810587) (lf 828752500785184780) (lf 1810587) (lf 1810587)) (node (lf 2089211) (lf 9076870070726705397868) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4764803079) (lf 3195173) (lf 4764803079) (lf 4764803079)) (node (lf 8707655931444491223180) (lf 12885426204) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912455598217) (lf 891797948437413910) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990851) (lf 828759098526138390) (lf 1990851) (lf 1990851))) (node (node (lf 9961593105864873598986) (lf 3359063) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 103915996881045) (lf 112163071557696) (lf 103915996881045) (lf 103915996881045)) (node (lf 100949364581849158054887438) (lf 130854233006190) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8389501035) (lf 7674638259462424887334) (lf 8389501035) (lf 8389501035))) (node (node (lf 18790645768) (lf 1335324) (lf 18790645768) (lf 18790645768)) (node (lf 2056347) (lf 7527055302971760164908) (lf 2056347) (lf 2056347)) (node (lf 103367511432038389123694614) (lf 1130537662861443182) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8389566517) (lf 972886384317087812) (lf 8389566517) (lf 8389566517))) (node (node (lf 15503515783) (lf 810737553727979550) (lf 15503515783) (lf 15503515783)) (node (lf 1614019) (lf 1044920334828765192) (lf 1614019) (lf 1614019)) (node (lf 6241820749) (lf 6125057700878335901710) (lf 6241820749) (lf 6241820749)) (lf 14093884496544902529086))) (node (node (node (lf 13356032135) (lf 3359023) (lf 13356032135) (lf 13356032135)) (node (lf 131403519221903) (lf 10603839518) (lf 131403519221903) (lf 131403519221903)) (node (lf 7181279307) (lf 1044925283906158628) (lf 7181279307) (lf 7181279307)) (node (lf 15638241477) (lf 1098997066401480726) (lf 15638241477) (lf 15638241477))) (node (node (lf 12013723795) (lf 3473761) (lf 12013723795) (lf 12013723795)) (node (lf 11437512780695877238806) (lf 123158993305676) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123159329734856) (lf 1130537660042870852) (lf 123159329734856) (lf 123159329734856)) (node (lf 1135037413930598572) (lf 882806693846089776) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10671546511) (lf 12886237248) (lf 10671546511) (lf 10671546511)) (node (lf 12685058221) (lf 963865983540903982) (lf 12685058221) (lf 12685058221)) (node (lf 9076798002144061571270) (lf 8707610875103090622472) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135041811574325428) (lf 9076861041537218084932) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 12416491657) (lf 954857689941966892) (lf 12416491657) (lf 12416491657)) (node (lf 125908377247941) (lf 792718755963994124) (lf 125908377247941) (lf 125908377247941)) (node (lf 8523620447) (lf 972885281181564942) (lf 8523620447) (lf 8523620447)) (lf 17047486656))))) (node (node (node (node (node (lf 155659) (lf 3219847) (lf 155659) (lf 155659)) (node (lf 15637815433) (lf 918841538044854318) (lf 15637815433) (lf 15637815433)) (node (lf 8412634141899923931268) (lf 936833944040112140) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8523604047) (lf 1044953870336065550) (lf 8523604047) (lf 8523604047))) (node (node (lf 1188989884648439812) (lf 3244337) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 131403384938639) (lf 95669054717996) (lf 131403384938639) (lf 131403384938639)) (node (lf 15772246155) (lf 792724804284579878) (lf 15772246155) (lf 15772246155)) (node (lf 16443547845) (lf 9076870023447705403414) (lf 16443547845) (lf 16443547845))) (node (node (lf 1946329107) (lf 3195235) (lf 1946329107) (lf 1946329107)) (node (lf 101717107859607) (lf 15033172046) (lf 101717107859607) (lf 101717107859607)) (node (lf 123159329734856) (lf 118760544624710) (lf 123159329734856) (lf 123159329734856)) (node (lf 1957999) (lf 1107986675215024176) (lf 1957999) (lf 1957999))) (node (node (lf 8191210140077751713934) (lf 13423370312) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592311) (lf 7822284277342989189172) (lf 4362592311) (lf 4362592311)) (node (lf 9076798001593970114710) (lf 118759604944904) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986798679) (lf 9002947965552190685254) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 7158066364012550996100) (lf 3457291) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15772016811) (lf 1135012670153392192) (lf 15772016811) (lf 15772016811)) (node (lf 8486466154191170060422) (lf 882790748645785614) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15101321433) (lf 118759605043220) (lf 15101321433) (lf 15101321433))) (node (node (lf 13624500363) (lf 3440961) (lf 13624500363) (lf 13624500363)) (node (lf 12953460909) (lf 112161863598126) (lf 12953460909) (lf 12953460909)) (node (lf 112713566560397) (lf 138001058758704) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638257831) (lf 891813892295540772) (lf 15638257831) (lf 15638257831))) (node (node (lf 2080563219) (lf 3252619) (lf 2080563219) (lf 2080563219)) (node (lf 106115288719541) (lf 819750793317302300) (lf 106115288719541) (lf 106115288719541)) (node (lf 102762974726246480931749908) (lf 1098992668690514000) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7449976937) (lf 8781695110963702595632) (lf 7449976937) (lf 7449976937))) (node (node (lf 1351717) (lf 15033172035) (lf 1351717) (lf 1351717)) (node (lf 17114325175) (lf 963880277192065096) (lf 17114325175) (lf 17114325175)) (node (lf 1007711) (lf 8781587002582412951560) (lf 1007711) (lf 1007711)) (node (lf 7986913385) (lf 9076861048134287851600) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 10000375941) (lf 3391773) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125925) (lf 138551552344142) (lf 130303739125925) (lf 130303739125925)) (node (lf 119310502125765) (lf 882790749048438804) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925349) (lf 8707908119275567382548) (lf 1925349) (lf 1925349))) (node (node (lf 112161729912970) (lf 3391821) (lf 112161729912970) (lf 112161729912970)) (node (lf 11363716799950764670996) (lf 139650057355316) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 8707854109071898083468) (lf 1107982275759226928) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449976939) (lf 8560226089090658467876) (lf 7449976939) (lf 7449976939))) (node (node (lf 118209782145159) (lf 3473789) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548443) (lf 7379472335485979164702) (lf 1548443) (lf 1548443)) (node (lf 9002984002601856041108) (lf 1108013062084804712) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443662547) (lf 129756869099628) (lf 16443662547) (lf 16443662547))) (node (node (lf 56628540203047) (lf 109964249595932) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953559217) (lf 738675560167014408) (lf 12953559217) (lf 12953559217)) (node (lf 1728715) (lf 972874285930905612) (lf 1728715) (lf 1728715)) (lf 14020088513050675347516))) (node (node (node (lf 4764917767) (lf 3162407) (lf 4764917767) (lf 4764917767)) (node (lf 26941189349415) (lf 14362001436) (lf 26941189349415) (lf 26941189349415)) (node (lf 119311039013001) (lf 1062934734277804054) (lf 119311039013001) (lf 119311039013001)) (node (lf 7852597349) (lf 118759605059606) (lf 7852597349) (lf 7852597349))) (node (node (lf 86871016292486) (lf 3539287) (lf 86871016292486) (lf 86871016292486)) (node (lf 9002839869819446395028) (lf 139650862661696) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 44535523156041) (lf 936856485035114564) (lf 44535523156041) (lf 44535523156041)) (node (lf 8389500973) (lf 7674737338654227218470) (lf 8389500973) (lf 8389500973))) (node (node (lf 1302683) (lf 11544059948) (lf 1302683) (lf 1302683)) (node (lf 4362575901) (lf 7527172396562072010796) (lf 4362575901) (lf 4362575901)) (node (lf 135804653084887) (lf 7231790284410349322248) (lf 135804653084887) (lf 135804653084887)) (node (lf 139104664576181) (lf 8707800059272789360708) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12416508069) (lf 1144003926154002462) (lf 12416508069) (lf 12416508069)) (node (lf 46734412161093) (lf 1130534357481406472) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369885) (lf 7674584203072756809742) (lf 8389369885) (lf 8389369885)) (lf 17114783935)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 1044931881714614408) (lf 918841538447507508) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 47834058006599) (lf 1130531059214909452) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114603743) (lf 7674521155976508391444) (lf 17114603743) (lf 17114603743))) (node (node (lf 1138699) (lf 3408183) (lf 1138699) (lf 1138699)) (node (lf 8781505959783715651726) (lf 109962706092076) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928820162629) (lf 891803996086911014) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449944167) (lf 7674593222366639472676) (lf 7449944167) (lf 7449944167))) (node (node (lf 5704687637) (lf 3391851) (lf 5704687637) (lf 5704687637)) (node (lf 135801968418983) (lf 138552693194836) (lf 135801968418983) (lf 135801968418983)) (node (lf 14430150867) (lf 1062958374113345606) (lf 14430150867) (lf 14430150867)) (node (lf 7449731119) (lf 972886382974910512) (lf 7449731119) (lf 7449731119))) (node (node (lf 15033958558) (lf 13691805772) (lf 15033958558) (lf 15033958558)) (node (lf 4228309039) (lf 7896107282434980642868) (lf 4228309039) (lf 4228309039)) (node (lf 123709622493385) (lf 7674728314962298044424) (lf 123709622493385) (lf 123709622493385)) (node (lf 140204310421719) (lf 1071975471858434118) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 2483101701) (lf 3293453) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131685) (lf 1135017070347386952) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729259987013) (lf 118757658837006) (lf 57729259987013) (lf 57729259987013)) (node (lf 15101305049) (lf 1107986673335975956) (lf 15101305049) (lf 15101305049))) (node (node (lf 42333143932939) (lf 3178821) (lf 42333143932939) (lf 42333143932939)) (node (lf 7717969971) (lf 123156980039726) (lf 7717969971) (lf 7717969971)) (node (lf 114912724033677) (lf 1130512369932877872) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577781959) (lf 1062950678135930916) (lf 16577781959) (lf 16577781959))) (node (node (lf 5838659591) (lf 3408249) (lf 5838659591) (lf 5838659591)) (node (lf 105565532897460) (lf 1144009971319816220) (lf 105565532897460) (lf 105565532897460)) (node (lf 117112149942421) (lf 127557845606504) (lf 117112149942421) (lf 117112149942421)) (node (lf 7449944113) (lf 936856486981271620) (lf 7449944113) (lf 7449944113))) (node (node (lf 10773348927598900822020) (lf 16912449603) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1581121) (lf 963882476215320652) (lf 1581121) (lf 1581121)) (node (lf 1007691) (lf 1062968268442927112) (lf 1007691) (lf 1007691)) (node (lf 25233899624) (lf 1099005866923688040) (lf 25233899624) (lf 25233899624)))) (node (node (node (lf 13221666949) (lf 3522845) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577741) (lf 1144052854756982908) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107132035271) (lf 1130531059751780372) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925351) (lf 6125057705276382412822) (lf 1925351) (lf 1925351))) (node (node (lf 25840603750411) (lf 3408207) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702322573477) (lf 12214452278) (lf 134702322573477) (lf 134702322573477)) (node (lf 61028197556295) (lf 114361558589520) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906726091) (lf 9076734923155465437220) (lf 15906726091) (lf 15906726091))) (node (node (lf 963870385950048390) (lf 3383707) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564827) (lf 7379508364282998194206) (lf 1564827) (lf 1564827)) (node (lf 65426781003847) (lf 1099008061853302892) (lf 65426781003847) (lf 65426781003847)) (node (lf 16309182643) (lf 1062977067757174888) (lf 16309182643) (lf 16309182643))) (node (node (lf 10847144912192639614982) (lf 116559171977244) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1581241) (lf 101165472743432) (lf 1581241) (lf 1581241)) (node (lf 1663131) (lf 972891878117212172) (lf 1663131) (lf 1663131)) (lf 16980549869))) (node (node (node (lf 11208302727) (lf 3309863) (lf 11208302727) (lf 11208302727)) (node (lf 25841409253391) (lf 94568603549726) (lf 25841409253391) (lf 25841409253391)) (node (lf 7969930299079227113608) (lf 101166076878884) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315693637) (lf 972885281718435862) (lf 7315693637) (lf 7315693637))) (node (node (lf 783713206178758790) (lf 3473755) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 30239992635415) (lf 117661166649416) (lf 30239992635415) (lf 30239992635415)) (node (lf 5436465225) (lf 1044942876092203076) (lf 5436465225) (lf 5436465225)) (node (lf 139104127639725) (lf 8781587019075087368230) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10478164980977407000588) (lf 11677491246) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8389107765) (lf 9298077842039919706156) (lf 8389107765) (lf 8389107765)) (node (lf 135804250415255) (lf 6124994647185017716744) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664330421) (lf 1044953873959944260) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 11879637129) (lf 819749701120606252) (lf 11879637129) (lf 11879637129)) (node (lf 97926681115941660810297348) (lf 1130538755527983112) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14832804045) (lf 9076536752677232869390) (lf 14832804045) (lf 14832804045)) (lf 17114833121)))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 1144013269854871604) (lf 1400875) (lf 1400875)) (node (lf 98531217785703672605851654) (lf 1130537656284774412) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17114587295) (lf 7305649324896429572116) (lf 17114587295) (lf 17114587295))) (node (node (lf 2885804043) (lf 3522871) (lf 2885804043) (lf 2885804043)) (node (lf 35737416622125) (lf 117659287601196) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827939109294114947140) (lf 138003206160422) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449927751) (lf 7231916400593078714404) (lf 7449927751) (lf 7449927751))) (node (node (lf 117110136283283) (lf 3408241) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802505322647) (lf 139652339056726) (lf 135802505322647) (lf 135802505322647)) (node (lf 14430134419) (lf 1107994370387132486) (lf 14430134419) (lf 14430134419)) (node (lf 140203773485231) (lf 8781587024572645507120) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 303139) (lf 14228414548) (lf 303139) (lf 303139)) (node (lf 8523341871) (lf 9298113875234985246772) (lf 8523341871) (lf 8523341871)) (node (lf 119311374647496) (lf 9002893888271801679880) (lf 119311374647496) (lf 119311374647496)) (node (lf 140204310323383) (lf 1062968273274765392) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 4630618117) (lf 3195157) (lf 4630618117) (lf 4630618117)) (node (lf 59926672416805) (lf 963882483530252364) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259986953) (lf 1071941932995690510) (lf 57729259986953) (lf 57729259986953)) (node (lf 1843417) (lf 9002893894868871446548) (lf 1843417) (lf 1843417))) (node (node (lf 9887652997285959254020) (lf 3342661) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12282388627) (lf 105565196386356) (lf 12282388627) (lf 12282388627)) (node (lf 130306960629957) (lf 138003206242352) (lf 130306960629957) (lf 130306960629957)) (node (lf 1908841) (lf 7674728330355460833316) (lf 1908841) (lf 1908841))) (node (node (lf 47832447049751) (lf 3506553) (lf 47832447049751) (lf 47832447049751)) (node (lf 516147) (lf 954868679756480540) (lf 516147) (lf 516147)) (node (lf 119311307415701) (lf 130856380489838) (lf 119311307415701) (lf 119311307415701)) (node (lf 7315529777) (lf 118760544862278) (lf 7315529777) (lf 7315529777))) (node (node (lf 15369347237) (lf 17047249022) (lf 15369347237) (lf 15369347237)) (node (lf 1441187619047702576) (lf 90170356359204) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1810643) (lf 9076861008551869251592) (lf 1810643) (lf 1810643)) (node (lf 1007731) (lf 1108019663248212084) (lf 1007731) (lf 1007731)))) (node (node (node (lf 1006706695) (lf 3473695) (lf 1006706695) (lf 1006706695)) (node (lf 130304812884109) (lf 11677319196) (lf 130304812884109) (lf 130304812884109)) (node (lf 128106595147913) (lf 747682760361295894) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990891) (lf 7674584207470803320854) (lf 1990891) (lf 1990891))) (node (node (lf 9961448981879698046982) (lf 3391829) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 101716973625493) (lf 138550679928886) (lf 101716973625493) (lf 101716973625493)) (node (lf 61028197523471) (lf 127555698122856) (lf 61028197523471) (lf 61028197523471)) (node (lf 15772246187) (lf 8707908128071660404772) (lf 15772246187) (lf 15772246187))) (node (node (lf 153933104447496) (lf 3506559) (lf 153933104447496) (lf 153933104447496)) (node (lf 2056371) (lf 9298059819944828796958) (lf 2056371) (lf 2056371)) (node (lf 12618104422856248672278) (lf 1108015258960576620) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7852679253) (lf 1108015263054217324) (lf 7852679253) (lf 7852679253))) (node (node (lf 15503581351) (lf 139646432993308) (lf 15503581351) (lf 15503581351)) (node (lf 581699) (lf 118756382826504) (lf 581699) (lf 581699)) (node (lf 6510321741) (lf 8707908114877520871436) (lf 6510321741) (lf 6510321741)) (lf 9335178535360133824700))) (node (node (node (lf 13355835527) (lf 3375405) (lf 13355835527) (lf 13355835527)) (node (lf 91277957943850287122169894) (lf 105563719991326) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8560262142083443753096) (lf 936838892849070116) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 6778560549) (lf 9002947939163911618582) (lf 6778560549) (lf 6778560549))) (node (node (lf 10134659219) (lf 3375457) (lf 10134659219) (lf 10134659219)) (node (lf 11437260579116744491030) (lf 13690847308) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6510223433) (lf 1071964473856475204) (lf 6510223433) (lf 6510223433)) (node (lf 130307497500845) (lf 1098997067475222566) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10551960965571011592206) (lf 13087703092) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953559221) (lf 9297978763947629002798) (lf 12953559221) (lf 12953559221)) (node (lf 135804653068487) (lf 7305658325498614562824) (lf 135804653068487) (lf 135804653068487)) (node (lf 1135041812513849524) (lf 1108004268743245892) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 15637733513) (lf 918841537910636588) (lf 15637733513) (lf 15637733513)) (node (lf 112713432342661) (lf 698140415009931276) (lf 112713432342661) (lf 112713432342661)) (node (lf 1826911) (lf 882806691564388366) (lf 1826911) (lf 1826911)) (lf 17047716064)))) (node (node (node (node (lf 1335435) (lf 3227913) (lf 1335435) (lf 1335435)) (node (lf 11745468587) (lf 1144014369366499382) (lf 11745468587) (lf 11745468587)) (node (lf 118210990497927) (lf 738675560569667598) (lf 118210990497927) (lf 118210990497927)) (node (lf 193520556818524) (lf 9002758786880050085908) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 11476770955) (lf 3522875) (lf 11476770955) (lf 11476770955)) (node (lf 1369129474381430828) (lf 98967723868206) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 114912724082885) (lf 1071947981182058534) (lf 114912724082885) (lf 114912724082885)) (node (lf 6912794663) (lf 8560081973902582349860) (lf 6912794663) (lf 6912794663))) (node (node (lf 116560313360530) (lf 3424627) (lf 116560313360530) (lf 116560313360530)) (node (lf 9076653869361651925142) (lf 783720896249823260) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327135043605) (lf 1130531063778312272) (lf 64327135043605) (lf 64327135043605)) (node (lf 131407344877742) (lf 1062968271127281712) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1351843) (lf 14362632278) (lf 1351843) (lf 1351843)) (node (lf 12953575583) (lf 900825483825446976) (lf 12953575583) (lf 12953575583)) (node (lf 761939) (lf 9002902895471056437256) (lf 761939) (lf 761939)) (node (lf 1144050111280365750) (lf 8707908152260916215888) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 9463472261) (lf 3424537) (lf 9463472261) (lf 9463472261)) (node (lf 90673421238059478307651596) (lf 116561319460942) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729796874249) (lf 747682760227078164) (lf 57729796874249) (lf 57729796874249)) (node (lf 827427) (lf 9076734914359372414996) (lf 827427) (lf 827427))) (node (node (lf 112711552835717) (lf 3293511) (lf 112711552835717) (lf 112711552835717)) (node (lf 1482805) (lf 116560312827956) (lf 1482805) (lf 1482805)) (node (lf 8117504253868195217548) (lf 1071953478740197424) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15638257865) (lf 972886382169604132) (lf 15638257865) (lf 15638257865))) (node (node (lf 118209782145171) (lf 3375485) (lf 118209782145171) (lf 118209782145171)) (node (lf 94905178124558540946620442) (lf 139646433083420) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 134704470204565) (lf 1130533264412213352) (lf 134704470204565) (lf 134704470204565)) (node (lf 1990771) (lf 1071971072872398928) (lf 1990771) (lf 1990771))) (node (node (lf 125906229502117) (lf 98966985670684) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575601) (lf 698134917183275016) (lf 12953575601) (lf 12953575601)) (node (lf 1827027) (lf 7305649320498383061004) (lf 1827027) (lf 1827027)) (node (lf 2056435) (lf 9076897092324469669996) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1543626759) (lf 3227941) (lf 1543626759) (lf 1543626759)) (node (lf 8707709976289488486540) (lf 13422362652) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107668906181) (lf 936833944711200790) (lf 128107668906181) (lf 128107668906181)) (node (lf 1990819) (lf 7674638250666331865110) (lf 1990819) (lf 1990819))) (node (node (lf 9961593105864873598982) (lf 3408215) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 134702322458773) (lf 12885540928) (lf 134702322458773) (lf 134702322458773)) (node (lf 100949364644900102929465358) (lf 134152767889524) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315742797) (lf 972874287675736102) (lf 7315742797) (lf 7315742797))) (node (node (lf 1269787) (lf 548892) (lf 1269787) (lf 1269787)) (node (lf 9224227824150015983770) (lf 783720898397323308) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 119311441748167) (lf 1108016360619688046) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852433461) (lf 8560181070686570725444) (lf 7852433461) (lf 7852433461))) (node (node (lf 100617059360903) (lf 819744752982736926) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630403) (lf 1130531058946473992) (lf 1630403) (lf 1630403)) (node (lf 8389369941) (lf 6493992582353198022670) (lf 8389369941) (lf 8389369941)) (lf 14093884496544902398014))) (node (node (node (lf 7305658333200028598407) (lf 3457327) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 96218744414351) (lf 116558836432926) (lf 96218744414351) (lf 96218744414351)) (node (lf 5302214667) (lf 1062939682415673380) (lf 5302214667) (lf 5302214667)) (node (lf 15638241445) (lf 1108004265656238102) (lf 15638241445) (lf 15638241445))) (node (node (lf 14161207443) (lf 3490145) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503480342) (lf 138552156323916) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123159329734856) (lf 1107993270875504708) (lf 123159329734856) (lf 123159329734856)) (node (lf 1067481769849749676) (lf 936849889374634032) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12819095703) (lf 12885450816) (lf 12819095703) (lf 12819095703)) (node (lf 16980091061) (lf 1144009971320078382) (lf 16980091061) (lf 16980091061)) (node (lf 8191327264458147414166) (lf 7674638242969750470664) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023543) (lf 972891882009526342) (lf 2023543) (lf 2023543))) (node (node (lf 15637880997) (lf 954870334929666092) (lf 15637880997) (lf 15637880997)) (node (lf 117111747289221) (lf 101165472776204) (lf 117111747289221) (lf 117111747289221)) (node (lf 6510338079) (lf 8707745986390446866446) (lf 6510338079) (lf 6510338079)) (lf 16913268928))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3227907) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637880969) (lf 95668451000366) (lf 15637880969) (lf 15637880969)) (node (lf 8412670170696942895236) (lf 118757658820620) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6375989279) (lf 1062968268845580302) (lf 6375989279) (lf 6375989279))) (node (node (lf 13490004103) (lf 3391797) (lf 13490004103) (lf 13490004103)) (node (lf 7010555477762724118670) (lf 98967589650476) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1053954476615417994) (lf 1130500274633703462) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16443547813) (lf 6494001601647080685604) (lf 16443547813) (lf 16443547813))) (node (node (lf 46731190509587) (lf 3309923) (lf 46731190509587) (lf 46731190509587)) (node (lf 135802102669479) (lf 16912449614) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728595) (lf 138003206422598) (lf 1728595) (lf 1728595)) (node (lf 7449960495) (lf 7674728336952530599984) (lf 7449960495) (lf 7449960495))) (node (node (lf 15101075615) (lf 13690830883) (lf 15101075615) (lf 15101075615)) (node (lf 4362592303) (lf 9298023803242437673012) (lf 4362592303) (lf 4362592303)) (node (lf 123709622509781) (lf 1062950676256882696) (lf 123709622509781) (lf 123709622509781)) (node (lf 7986667575) (lf 9076734941847163109446) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1089541) (lf 3178765) (lf 1089541) (lf 1089541)) (node (lf 15771984011) (lf 1144019866924638272) (lf 15771984011) (lf 15771984011)) (node (lf 1035945575395639430) (lf 891797947900542990) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15101321425) (lf 1062950677062189076) (lf 15101321425) (lf 15101321425))) (node (node (lf 7453250302387237781643) (lf 3506497) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105564995961004) (lf 11677581358) (lf 105564995961004) (lf 105564995961004)) (node (lf 130305886871693) (lf 882802294390292528) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577847527) (lf 936849888569327652) (lf 16577847527) (lf 16577847527))) (node (node (lf 3691175955) (lf 3277175) (lf 3691175955) (lf 3691175955)) (node (lf 12416639157) (lf 95662746484764) (lf 12416639157) (lf 12416639157)) (node (lf 119311307530437) (lf 1130537660848177232) (lf 119311307530437) (lf 119311307530437)) (node (lf 7449976913) (lf 8781713125362212110384) (lf 7449976913) (lf 7449976913))) (node (node (lf 10773132750418740527108) (lf 15033983072) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12819226783) (lf 1135017065582280776) (lf 12819226783) (lf 12819226783)) (node (lf 778267) (lf 9002947931467330224136) (lf 778267) (lf 778267)) (node (lf 206716105818216) (lf 9076870055333542608976) (lf 206716105818216) (lf 206716105818216)))) (node (node (node (lf 11074117765) (lf 3440925) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 139646433083459) (lf 97318390243469) (lf 97318390243469)) (node (lf 128106595147973) (lf 936833944576983060) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990885) (lf 9003074038853966594068) (lf 1990885) (lf 1990885))) (node (node (lf 918828891447050372) (lf 3457357) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101716973740197) (lf 105565330604086) (lf 101716973740197) (lf 101716973740197)) (node (lf 61028331806791) (lf 1130538758212337712) (lf 61028331806791) (lf 61028331806791)) (node (lf 7315742795) (lf 8707800041680603316260) (lf 7315742795) (lf 7315742795))) (node (node (lf 819742003734659206) (lf 3506557) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 2056381) (lf 7527046288075924013086) (lf 2056381) (lf 2056381)) (node (lf 9003002017000365523092) (lf 1130538761970434152) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662515) (lf 130856380727406) (lf 16443662515) (lf 16443662515))) (node (node (lf 10846928735012479320070) (lf 112163272884252) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1581245) (lf 747682759421771784) (lf 1581245) (lf 1581245)) (node (lf 2056403) (lf 882806691430170636) (lf 2056403) (lf 2056403)) (lf 14020088513050675216444))) (node (node (node (lf 4765048839) (lf 3211559) (lf 4765048839) (lf 4765048839)) (node (lf 26941189316623) (lf 15033171996) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107132035209) (lf 1071941933532561430) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047258181) (lf 1062950677196406806) (lf 7047258181) (lf 7047258181))) (node (node (lf 95667109314694) (lf 3359067) (lf 95667109314694) (lf 95667109314694)) (node (lf 9002857884217955877012) (lf 112163608428616) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53331750412365) (lf 1130517868833275972) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315497005) (lf 972886382303821862) (lf 7315497005) (lf 7315497005))) (node (node (lf 1269907) (lf 11543273516) (lf 1269907) (lf 1269907)) (node (lf 8389140541) (lf 900814488709169196) (lf 8389140541) (lf 8389140541)) (node (lf 122610110881943) (lf 7305577260705321746440) (lf 122610110881943) (lf 122610110881943)) (node (lf 134706483601589) (lf 8781587035567761784900) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 11208532105) (lf 783720904101576748) (lf 11208532105) (lf 11208532105)) (node (lf 97926681115943860034904130) (lf 1098963530357309448) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15101305045) (lf 972867688995258382) (lf 15101305045) (lf 15101305045)) (lf 17114718431)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 1044936279761125512) (lf 954862087988478004) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 56630687948871) (lf 1062934733606715404) (lf 56630687948871) (lf 56630687948871)) (node (lf 15101321375) (lf 6493992585651732906004) (lf 15101321375) (lf 15101321375))) (node (node (lf 1006739467) (lf 3424567) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959783715618958) (lf 112161729380396) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535388872717) (lf 936839992360697894) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986815079) (lf 972868789983297572) (lf 7986815079) (lf 7986815079))) (node (node (lf 46731190509573) (lf 3457387) (lf 46731190509573) (lf 46731190509573)) (node (lf 135801968418967) (lf 139652204838996) (lf 135801968418967) (lf 135801968418967)) (node (lf 16309199059) (lf 1130533262130511942) (lf 16309199059) (lf 16309199059)) (node (lf 61030076637231) (lf 972891880533131312) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 15033958558) (lf 1335374) (lf 15033958558) (lf 15033958558)) (node (lf 4228309023) (lf 9298059832039456702516) (lf 4228309023) (lf 4228309023)) (node (lf 1008925627905638600) (lf 972885280778911752) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 140204310421687) (lf 1098997069622706246) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 4630585349) (lf 3162383) (lf 4630585349) (lf 4630585349)) (node (lf 24741897609229) (lf 112163272900684) (lf 24741897609229) (lf 24741897609229)) (node (lf 40136939708425) (lf 1044920335231418382) (lf 40136939708425) (lf 40136939708425)) (node (lf 1843421) (lf 7305793440084505690132) (lf 1843421) (lf 1843421))) (node (node (lf 24740957888517) (lf 3195205) (lf 24740957888517) (lf 24740957888517)) (node (lf 12282405043) (lf 138550143057966) (lf 12282405043) (lf 12282405043)) (node (lf 130306960662733) (lf 936845489918836784) (lf 130306960662733) (lf 130306960662733)) (node (lf 16577781927) (lf 1071957877390688292) (lf 16577781927) (lf 16577781927))) (node (node (lf 5838921751) (lf 3424633) (lf 5838921751) (lf 5838921751)) (node (lf 516157) (lf 900818886352863260) (lf 516157) (lf 516157)) (node (lf 121510599237829) (lf 138004280311912) (lf 121510599237829) (lf 121510599237829)) (node (lf 7449747505) (lf 118760410644548) (lf 7449747505) (lf 7449747505))) (node (node (lf 88255274414894044026257412) (lf 16913031292) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1441187619047702576) (lf 1144030862041055310) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 614427) (lf 1071975467697684488) (lf 614427) (lf 614427)) (node (lf 25233883240) (lf 1108013066178445416) (lf 25233883240) (lf 25233883240)))) (node (node (node (lf 13221798021) (lf 3359007) (lf 13221798021) (lf 13221798021)) (node (lf 103915460010125) (lf 1144052856904466556) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912455614601) (lf 1062934734143586324) (lf 114912455614601) (lf 114912455614601)) (node (lf 1990887) (lf 6493992586751244533782) (lf 1990887) (lf 1990887))) (node (node (lf 43432789794827) (lf 3457359) (lf 43432789794827) (lf 43432789794827)) (node (lf 134702322573461) (lf 116560447045686) (lf 134702322573461) (lf 134702322573461)) (node (lf 43435743043599) (lf 138002669437008) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906726059) (lf 1044953871812460580) (lf 15906726059) (lf 15906726059))) (node (node (lf 963870386419851398) (lf 3408255) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 2056383) (lf 7379517371482252951582) (lf 2056383) (lf 2056383)) (node (lf 47834326425623) (lf 1130537662727225452) (lf 47834326425623) (lf 47834326425623)) (node (lf 9224480056519836713138) (lf 1071984267011932264) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88859811120685952352403462) (lf 116553870237724) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1581233) (lf 882790748243132424) (lf 1581233) (lf 1581233)) (node (lf 9224371956932425629850) (lf 8707800028486463782924) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 16980549821))) (node (node (node (lf 13355786375) (lf 3326247) (lf 13355786375) (lf 13355786375)) (node (lf 61026049810471) (lf 95668115193886) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560226109437932765320) (lf 882795697320525860) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315693605) (lf 8707745990788493377558) (lf 7315693605) (lf 7315693605))) (node (node (lf 1543675923) (lf 3490139) (lf 1543675923) (lf 1543675923)) (node (lf 65424633258023) (lf 123158724870216) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510223439) (lf 1130531062973005892) (lf 6510223439) (lf 6510223439)) (node (lf 130307900154029) (lf 9076734924254977064998) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10478164998020038606868) (lf 13087653934) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4094009373) (lf 1144008871808450604) (lf 4094009373) (lf 4094009373)) (node (lf 135804116164807) (lf 7305586267904576503816) (lf 135804116164807) (lf 135804116164807)) (node (lf 134705544077493) (lf 1062968272469459012) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 15637815463) (lf 878307491996762156) (lf 15637815463) (lf 15637815463)) (node (lf 97926681115943859833552900) (lf 698136016963354636) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16980353237) (lf 7674593210272011567118) (lf 16980353237) (lf 16980353237)) (lf 17114833089)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 3154485291) (lf 900819991971561526) (lf 3154485291) (lf 3154485291)) (node (lf 98531217821732469624815622) (lf 1107970729880502284) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1843297) (lf 7674584206371291693076) (lf 1843297) (lf 1843297))) (node (node (lf 5033287691) (lf 3359035) (lf 5033287691) (lf 5033287691)) (node (lf 3288719405) (lf 123156845821996) (lf 3288719405) (lf 3288719405)) (node (lf 100344827885064449117683724) (lf 1044926383417786406) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449927719) (lf 7305703376888051138596) (lf 7449927719) (lf 7449927719))) (node (node (lf 117110136283269) (lf 3441009) (lf 117110136283269) (lf 117110136283269)) (node (lf 135801968320663) (lf 138553498501216) (lf 135801968320663) (lf 135801968320663)) (node (lf 16309182611) (lf 118761215713360) (lf 16309182611) (lf 16309182611)) (node (lf 140203773452463) (lf 9002947953457562779696) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 319523) (lf 14227767363) (lf 319523) (lf 319523)) (node (lf 8523341855) (lf 9372080995515052818484) (lf 8523341855) (lf 8523341855)) (node (lf 123159866687688) (lf 7674737322161552801800) (lf 123159866687688) (lf 123159866687688)) (node (lf 140204310192311) (lf 1071975472529522768) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 2483200005) (lf 3277079) (lf 2483200005) (lf 2483200005)) (node (lf 59926672416781) (lf 1008918479804039244) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729796874309) (lf 1130534357884059662) (lf 57729796874309) (lf 57729796874309)) (node (lf 1843409) (lf 7674737328758622568468) (lf 1843409) (lf 1843409))) (node (node (lf 9887797112474035109892) (lf 3162439) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 16308953267) (lf 109963242962996) (lf 16308953267) (lf 16308953267)) (node (lf 121509793800333) (lf 1044931880975925296) (lf 121509793800333) (lf 121509793800333)) (node (lf 860263) (lf 972885282657959972) (lf 860263) (lf 860263))) (node (node (lf 84023517546408279781031942) (lf 3539321) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 516139) (lf 918844280247222300) (lf 516139) (lf 516139)) (node (lf 134704738771093) (lf 138004682965102) (lf 134704738771093) (lf 134704738771093)) (node (lf 7047094321) (lf 118761215950928) (lf 7047094321) (lf 7047094321))) (node (node (lf 12148056197) (lf 107213926793244) (lf 12148056197) (lf 12148056197)) (node (lf 175926223028272) (lf 129752774959212) (lf 175926223028272) (lf 175926223028272)) (node (lf 1810635) (lf 6051171644292049518604) (lf 1810635) (lf 1810635)) (node (lf 1007723) (lf 8781713156148537688168) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1543577607) (lf 3490079) (lf 1543577607) (lf 1543577607)) (node (lf 6936768500368374268044) (lf 12080021532) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119311039013061) (lf 792718756635082774) (lf 119311039013061) (lf 119311039013061)) (node (lf 1925315) (lf 972867689532129302) (lf 1925315) (lf 1925315))) (node (node (lf 9961593097067773902854) (lf 3424597) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 134702591025317) (lf 139650191573046) (lf 134702591025317) (lf 134702591025317)) (node (lf 100949364644900102929465414) (lf 138004280049768) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9224444023324234301610) (lf 9076861023945032040484) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 18790662164) (lf 3539327) (lf 18790662164) (lf 18790662164)) (node (lf 1400987) (lf 9371846796239801221150) (lf 1400987) (lf 1400987)) (node (lf 12618104419007622332438) (lf 1130538762238869612) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 64329148440629) (lf 1108016362565845102) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 12282290311) (lf 774708756708950046) (lf 12282290311) (lf 12282290311)) (node (lf 614467) (lf 118757658787848) (lf 614467) (lf 614467)) (node (lf 8389402717) (lf 9076861010750892507148) (lf 8389402717) (lf 8389402717)) (lf 2089087))) (node (node (node (lf 11208417415) (lf 3391789) (lf 11208417415) (lf 11208417415)) (node (lf 91277957943850287122169870) (lf 109961766567966) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1663051) (lf 1130517866685792292) (lf 1663051) (lf 1663051)) (node (lf 15906709733) (lf 9076734915458884042774) (lf 15906709733) (lf 15906709733))) (node (node (lf 12013707411) (lf 3408225) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 116561923440716) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12396644407632502292552) (lf 1130534361507938372) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 139104127393965) (lf 8707908129171172032550) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10551960982613777399830) (lf 12215148598) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559213) (lf 9371765740242601426990) (lf 12953559213) (lf 12953559213)) (node (lf 122609976533143) (lf 7674593206973476683784) (lf 122609976533143) (lf 122609976533143)) (node (lf 1103514964915290292) (lf 8707908145663846449220) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12416589989) (lf 94568939372588) (lf 12416589989) (lf 12416589989)) (node (lf 125908377215173) (lf 738675560435449868) (lf 125908377215173) (lf 125908377215173)) (node (lf 6510338135) (lf 936849887092932622) (lf 6510338135) (lf 6510338135)) (lf 17047716032)))) (node (node (node (node (lf 1597579) (lf 3293449) (lf 1597579) (lf 1597579)) (node (lf 11611234443) (lf 918841539252813888) (lf 11611234443) (lf 11611234443)) (node (lf 1035945575462789314) (lf 747682759824424974) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1585320401457348688) (lf 7674638249566820237332) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 13624254603) (lf 3350935) (lf 13624254603) (lf 13624254603)) (node (lf 11879702701) (lf 100067235512366) (lf 11879702701) (lf 11879702701)) (node (lf 130306155323595) (lf 1098969578946330662) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040927463) (lf 8781442902787499622436) (lf 16040927463) (lf 16040927463))) (node (node (lf 954862087049461892) (lf 3178869) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076626847213796245654) (lf 810742494416699420) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12544308438262509879364) (lf 1062963871671484496) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 139654017663150) (lf 1071975470382039088) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1368227) (lf 14362001475) (lf 1368227) (lf 1368227)) (node (lf 17114341567) (lf 1144019866924728384) (lf 17114341567) (lf 17114341567)) (node (lf 761931) (lf 972891877848776712) (lf 761931) (lf 761931)) (node (lf 1144050111280234678) (lf 8781695128555888640080) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 10000343173) (lf 3490073) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292621) (lf 117660831105102) (lf 97318390292621) (lf 97318390292621)) (node (lf 12101532530700077023300) (lf 792718756500865044) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 843843) (lf 1044953870738718740) (lf 843843) (lf 843843))) (node (node (lf 94567463469188) (lf 3342663) (lf 94567463469188) (lf 94567463469188)) (node (lf 64324987412517) (lf 117659824472116) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707800064226900869260) (lf 1130534360165761072) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15638241481) (lf 8560181053094384680996) (lf 15638241481) (lf 15638241481))) (node (node (lf 100615985488007) (lf 3391869) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564861) (lf 1135023662652096540) (lf 1564861) (lf 1564861)) (node (lf 9003002018649834406084) (lf 1071984265065775208) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986913395) (lf 1098992670636671056) (lf 7986913395) (lf 7986913395))) (node (node (lf 125906229436549) (lf 105564055535644) (lf 125906229436549) (lf 125906229436549)) (node (lf 1581247) (lf 698136016694919176) (lf 1581247) (lf 1581247)) (node (lf 1827019) (lf 7674584201973245181964) (lf 1827019) (lf 1827019)) (lf 2056427))) (node (node (node (lf 2617368583) (lf 3260709) (lf 2617368583) (lf 2617368583)) (node (lf 8707709974640019669132) (lf 13690830876) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119310502109321) (lf 118757658902550) (lf 119310502109321) (lf 119310502109321)) (node (lf 8929278100447367282850) (lf 972874286601994262) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 96217938911371) (lf 3424599) (lf 96217938911371) (lf 96217938911371)) (node (lf 6936804533563976614036) (lf 116561118134336) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 100949364644900102929432590) (lf 135252279517302) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68726792478765) (lf 936849888703545382) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 237595) (lf 1597468) (lf 237595) (lf 237595)) (node (lf 1548349) (lf 9371729710346070769708) (lf 1548349) (lf 1548349)) (node (lf 135804250415315) (lf 1130538762373087342) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727329169461) (lf 9002902928456405270596) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 127005875364007) (lf 918841536971112478) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663171) (lf 1062934733338279944) (lf 1663171) (lf 1663171)) (node (lf 6241820701) (lf 828752500919402510) (lf 6241820701) (lf 6241820701)) (lf 14093884496544365527102))) (node (node (node (lf 1122313) (lf 3506479) (lf 1122313) (lf 1122313)) (node (lf 131403384971431) (lf 117658348077086) (lf 131403384971431) (lf 131403384971431)) (node (lf 99740291179273090748661770) (lf 1071946881670430756) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16443613413) (lf 8707908120375079010326) (lf 16443613413) (lf 16443613413))) (node (node (lf 14161436819) (lf 3514795) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957911) (lf 139651667968076) (lf 101717107957911) (lf 101717107957911)) (node (lf 14027423944) (lf 1130538759554515012) (lf 14027423944) (lf 14027423944)) (node (lf 1135037413930401964) (lf 118759605272624) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 14966579343) (lf 13422362659) (lf 14966579343) (lf 14966579343)) (node (lf 16980091053) (lf 9298113871936450363438) (lf 16980091053) (lf 16980091053)) (node (lf 9076798002144061571222) (lf 972874285662470152) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986896983) (lf 8560226107782356140102) (lf 7986896983) (lf 7986896983))) (node (node (lf 15637717129) (lf 963864889196724268) (lf 15637717129) (lf 15637717129)) (node (lf 125907840311429) (lf 882790748511567884) (lf 125907840311429) (lf 125907840311429)) (node (lf 6376054863) (lf 972886380693209102) (lf 6376054863) (lf 6376054863)) (lf 3162371))))) (node (node (node (node (node (lf 1106053) (lf 3293443) (lf 1106053) (lf 1106053)) (node (lf 828759099600830600) (lf 107214061289518) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8412670172895966150788) (lf 138003205947404) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8523603999) (lf 1071975468100337678) (lf 8523603999) (lf 8523603999))) (node (node (lf 13490004101) (lf 3424565) (lf 13490004101) (lf 13490004101)) (node (lf 8781505959783715651750) (lf 100067101294636) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1679437) (lf 101166211096614) (lf 1679437) (lf 1679437)) (node (lf 15369543845) (lf 828753601907441700) (lf 15369543845) (lf 15369543845))) (node (node (lf 3557007381) (lf 3342691) (lf 3557007381) (lf 3557007381)) (node (lf 135802102669463) (lf 17046683726) (lf 135802102669463) (lf 135802102669463)) (node (lf 5839167571) (lf 1044943975603830854) (lf 5839167571) (lf 5839167571)) (node (lf 8523735119) (lf 972885283463266352) (lf 8523735119) (lf 8523735119))) (node (node (lf 1573022) (lf 13691543628) (lf 1573022) (lf 1573022)) (node (lf 4362592287) (lf 7527172400960118521908) (lf 4362592287) (lf 4362592287)) (node (lf 119311441764553) (lf 1071957875511640072) (lf 119311441764553) (lf 119311441764553)) (node (lf 69826975031351) (lf 1044953874094161990) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 872488965) (lf 3195149) (lf 872488965) (lf 872488965)) (node (lf 8633859947400709554314) (lf 918844280247222307) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1646665) (lf 936833944174329870) (lf 1646665) (lf 1646665)) (node (lf 1843423) (lf 1071957876316946452) (lf 1843423) (lf 1843423))) (node (node (lf 1155085) (lf 3522881) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 116559910174766) (lf 1466419) (lf 1466419)) (node (lf 121510062301381) (lf 1130511270421233712) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040911047) (lf 118759605174308) (lf 16040911047) (lf 16040911047))) (node (node (lf 3691241495) (lf 3342711) (lf 3691241495) (lf 3691241495)) (node (lf 12953526455) (lf 954858784151683100) (lf 12953526455) (lf 12953526455)) (node (lf 119311307530389) (lf 1107999867945271376) (lf 119311307530389) (lf 119311307530389)) (node (lf 7449976881) (lf 9076861030542101807152) (lf 7449976881) (lf 7449976881))) (node (node (lf 10773348927599370608674) (lf 16912449571) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 17114325167) (lf 9371900862525073948744) (lf 17114325167) (lf 17114325167)) (node (lf 680011) (lf 9076734907762302648328) (lf 680011) (lf 680011)) (node (lf 206716105818216) (lf 1062977069904658536) (lf 206716105818216) (lf 206716105818216)))) (node (node (node (lf 13221601413) (lf 3473693) (lf 13221601413) (lf 13221601413)) (node (lf 103915728511117) (lf 1008922877850550356) (lf 103915728511117) (lf 103915728511117)) (node (lf 110514274869385) (lf 118757658886164) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876163) (lf 9076861015148939018260) (lf 1876163) (lf 1876163))) (node (node (lf 112161729912964) (lf 3490125) (lf 112161729912964) (lf 112161729912964)) (node (lf 101716973740181) (lf 109963377180726) (lf 101716973740181) (lf 101716973740181)) (node (lf 44535523106831) (lf 107764488822852) (lf 44535523106831) (lf 44535523106831)) (node (lf 109412288176133265261412394) (lf 8781587017975575740452) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 963857191810515078) (lf 3539325) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564851) (lf 7379481342685233922078) (lf 1564851) (lf 1564851)) (node (lf 9003002018649834291348) (lf 1071986464089030764) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577880275) (lf 134154915610740) (lf 16577880275) (lf 16577880275))) (node (node (lf 10847144912193109418018) (lf 5235040284) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12953526449) (lf 792718755695558664) (lf 12953526449) (lf 12953526449)) (node (lf 1728667) (lf 1071957875780075532) (lf 1728667) (lf 1728667)) (lf 14020088513050138345532))) (node (node (node (lf 9597689991) (lf 3227943) (lf 9597689991) (lf 9597689991)) (node (lf 61026184060967) (lf 16912449564) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107668906121) (lf 747687708499165220) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047258149) (lf 1107986673470193686) (lf 7047258149) (lf 7047258149))) (node (node (lf 95668115988618) (lf 3391835) (lf 95668115988618) (lf 95668115988618)) (node (lf 9002857885867424645268) (lf 13422411848) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5436465229) (lf 118760410406980) (lf 5436465229) (lf 5436465229)) (node (lf 68726792233005) (lf 8560181054193896308774) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1269899) (lf 13087637548) (lf 1269899) (lf 1269899)) (node (lf 4094074925) (lf 7822338316140471222316) (lf 4094074925) (lf 4094074925)) (node (lf 135804250415303) (lf 7674512142180183867400) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664461525) (lf 9002947964452679057476) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 15637733541) (lf 878297596391964716) (lf 15637733541) (lf 15637733541)) (node (lf 97926090784102505085681668) (lf 1130537656016338952) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101305037) (lf 8560027918612425900046) (lf 15101305037) (lf 15101305037)) (lf 17114718399)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 1044936280432230536) (lf 963869287243235380) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 47834057990151) (lf 1071941932861472780) (lf 47834057990151) (lf 47834057990151)) (node (lf 17114587351) (lf 828752501322055700) (lf 17114587351) (lf 17114587351))) (node (node (lf 2885787659) (lf 3473719) (lf 2885787659) (lf 2885787659)) (node (lf 8781505959233624260750) (lf 11543363628) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162573) (lf 1130517866820010022) (lf 59928820162573) (lf 59928820162573)) (node (lf 7047274567) (lf 8560036937906308562980) (lf 7047274567) (lf 7047274567))) (node (node (lf 46732801187861) (lf 3285391) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642742935) (lf 123159664394326) (lf 105015642742935) (lf 105015642742935)) (node (lf 14295916691) (lf 1071965573368102982) (lf 14295916691) (lf 14295916691)) (node (lf 69826438291535) (lf 8560226095687728234544) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 15033958558) (lf 639043) (lf 15033958558) (lf 15033958558)) (node (lf 8523341879) (lf 7896125296833490157620) (lf 8523341879) (lf 8523341879)) (node (lf 1008925627905638600) (lf 8560172030501967134728) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 135805995245751) (lf 9076861042636729712710) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1409392645) (lf 3211535) (lf 1409392645) (lf 1409392645)) (node (lf 33538393350181) (lf 954875284275494988) (lf 33538393350181) (lf 33538393350181)) (node (lf 57729796874311) (lf 1130531059349127182) (lf 57729796874311) (lf 57729796874311)) (node (lf 15101272273) (lf 7674728321559367811092) (lf 15101272273) (lf 15101272273))) (node (node (lf 42333143932933) (lf 3227973) (lf 42333143932933) (lf 42333143932933)) (node (lf 12148170899) (lf 139649654702126) (lf 12148170899) (lf 12148170899)) (node (lf 121510062301325) (lf 1130517867491098672) (lf 121510062301325) (lf 121510062301325)) (node (lf 15503777959) (lf 1107986674409717796) (lf 15503777959) (lf 15503777959))) (node (node (lf 30238650327059) (lf 3449251) (lf 30238650327059) (lf 30238650327059)) (node (lf 499763) (lf 100060793061404) (lf 499763) (lf 499763)) (node (lf 121510599237781) (lf 129756868862060) (lf 121510599237781) (lf 121510599237781)) (node (lf 7315726417) (lf 1071964475802632260) (lf 7315726417) (lf 7315726417))) (node (node (lf 12148121765) (lf 17046986878) (lf 12148121765) (lf 12148121765)) (node (lf 1441187619047702576) (lf 85221278965768) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 104576584825608356753915930) (lf 8707908112678497615880) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1024123) (lf 1071986468182671468) (lf 1024123) (lf 1024123)))) (node (node (node (lf 7231862348606289805445) (lf 3408159) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130304812884133) (lf 10603446300) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668906183) (lf 1071941933398343700) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892547) (lf 828752501456273430) (lf 1892547) (lf 1892547))) (node (node (lf 43433863536651) (lf 3178833) (lf 43433863536651) (lf 43433863536651)) (node (lf 103916265447573) (lf 117659958689846) (lf 103916265447573) (lf 103916265447573)) (node (lf 61029271330887) (lf 14497022107) (lf 61029271330887) (lf 61029271330887)) (node (lf 16040943819) (lf 1062968270321975332) (lf 16040943819) (lf 16040943819))) (node (node (lf 7896026205551422750854) (lf 3441023) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1466539) (lf 900806792127774750) (lf 1466539) (lf 1466539)) (node (lf 65426780905495) (lf 1108015258624950299) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007157) (lf 1071986466035187820) (lf 2007157) (lf 2007157))) (node (node (lf 12282355879) (lf 117653516083228) (lf 12282355879) (lf 12282355879)) (node (lf 1597507) (lf 891797947497889800) (lf 1597507) (lf 1597507)) (node (lf 1810525) (lf 1044953870201847820) (lf 1810525) (lf 1810525)) (lf 16980484317))) (node (node (node (lf 10134610055) (lf 3162411) (lf 10134610055) (lf 10134610055)) (node (lf 34637770711055) (lf 98966650126366) (lf 34637770711055) (lf 34637770711055)) (node (lf 8560262138234951729288) (lf 891802896575283236) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7852564549) (lf 972891878788300822) (lf 7852564549) (lf 7852564549))) (node (node (lf 3422724115) (lf 3539291) (lf 3422724115) (lf 3422724115)) (node (lf 34638307581975) (lf 138551887888456) (lf 34638307581975) (lf 34638307581975)) (node (lf 5436448841) (lf 1062957274601717828) (lf 5436448841) (lf 5436448841)) (node (lf 139104127590605) (lf 1044953871946678310) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10478164998020038606860) (lf 12080930868) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8389107757) (lf 819750794927980590) (lf 8389107757) (lf 8389107757)) (node (lf 118211661586583) (lf 828752500516749320) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135041812513980628) (lf 1071975471724216388) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12416508041) (lf 918828887084204067) (lf 12416508041) (lf 12416508041)) (node (lf 117111747322053) (lf 698139315498287116) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980353229) (lf 7231916388498450808846) (lf 16980353229) (lf 16980353229)) (lf 17114603713)))) (node (node (node (node (lf 1597575) (lf 3178761) (lf 1597575) (lf 1597575)) (node (lf 7181033515) (lf 1135007172595253302) (lf 7181033515) (lf 7181033515)) (node (lf 98531217821735768159698950) (lf 1130538755796418572) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1585320401457348688) (lf 9002749779680795328532) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 80396297311661228071944203) (lf 3391803) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 4362477615) (lf 138550008840236) (lf 4362477615) (lf 4362477615)) (node (lf 100344827939109294114947084) (lf 1130531060959739942) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7986798663) (lf 7674638258362913259556) (lf 7986798663) (lf 7986798663))) (node (node (lf 98966046916740) (lf 3457393) (lf 98966046916740) (lf 98966046916740)) (node (lf 7010591510958326464662) (lf 139653010145376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8929188018558074372242) (lf 138003206504528) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139654017663206) (lf 9076734929752535203888) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 352291) (lf 14228676692) (lf 352291) (lf 352291)) (node (lf 12953575607) (lf 954863182198456374) (lf 12953575607) (lf 12953575607)) (node (lf 123159866671304) (lf 972886380290555912) (lf 123159866671304) (lf 123159866671304)) (node (lf 135805189939383) (lf 1098997070293794896) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 4630683653) (lf 3375385) (lf 4630683653) (lf 4630683653)) (node (lf 59926403915789) (lf 1135019269370642508) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120437257) (lf 1098963530759962638) (lf 44535120437257) (lf 44535120437257)) (node (lf 843877) (lf 972891878654083092) (lf 843877) (lf 843877))) (node (node (lf 9887797121270128132100) (lf 3211591) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16308920467) (lf 112162266251316) (lf 16308920467) (lf 16308920467)) (node (lf 130305886822541) (lf 1130531061630828592) (lf 130305886822541) (lf 130305886822541)) (node (lf 860261) (lf 8560172045895129923620) (lf 860261) (lf 860261))) (node (node (lf 100615985488019) (lf 3187075) (lf 100615985488019) (lf 100615985488019)) (node (lf 516123) (lf 1135017065582231580) (lf 516123) (lf 516123)) (node (lf 134705007206597) (lf 135254427000950) (lf 134705007206597) (lf 134705007206597)) (node (lf 1657385143260479568) (lf 1044949475108126800) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 15369412773) (lf 95668450738204) (lf 15369412773) (lf 15369412773)) (node (lf 175926223011888) (lf 130852286586990) (lf 175926223011888) (lf 175926223011888)) (node (lf 2056413) (lf 6493920523659648335884) (lf 2056413) (lf 2056413)) (node (lf 2072827) (lf 9076861061328427384936) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2617319431) (lf 3178789) (lf 2617319431) (lf 2617319431)) (node (lf 8707709976289488486564) (lf 12214255644) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107132035269) (lf 882790749182656534) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925283) (lf 7305658333195195957270) (lf 1925283) (lf 1925283))) (node (node (lf 9961593105863866925062) (lf 3539285) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 134702591025301) (lf 109964048269376) (lf 134702591025301) (lf 134702591025301)) (node (lf 100948774286038799349235726) (lf 129754721378412) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1941613) (lf 828759099599880230) (lf 1941613) (lf 1941613))) (node (node (lf 18790662152) (lf 112163272884259) (lf 18790662152) (lf 18790662152)) (node (lf 2056363) (lf 6715398563727063498796) (lf 2056363) (lf 2056363)) (node (lf 12618104422856248573974) (lf 1099009161364930670) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389566549) (lf 7674737355146901635140) (lf 8389566549) (lf 8389566549))) (node (node (lf 15503646887) (lf 878296495940796446) (lf 15503646887) (lf 15503646887)) (node (lf 680003) (lf 118756383612936) (lf 680003) (lf 680003)) (node (lf 6510321693) (lf 6051207674188580175886) (lf 6510321693) (lf 6510321693)) (lf 14093884496544902529118))) (node (node (node (lf 13355901063) (lf 3457325) (lf 13355901063) (lf 13355901063)) (node (lf 97318524477583) (lf 112160789856286) (lf 97318524477583) (lf 97318524477583)) (node (lf 5302231115) (lf 118758262923300) (lf 5302231115) (lf 5302231115)) (node (lf 16443580645) (lf 1044953870872936470) (lf 16443580645) (lf 16443580645))) (node (node (lf 14161191059) (lf 3440993) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 117661435084876) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709085556937) (lf 1098986071620747332) (lf 123709085556937) (lf 123709085556937)) (node (lf 1135037413930598604) (lf 9076861025044543668262) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10551960982613777399822) (lf 12214362166) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16980123837) (lf 900815588220796974) (lf 16980123837) (lf 16980123837)) (node (lf 135804116066455) (lf 972868788104249352) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298262528114529304756) (lf 8781713136357328388164) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 11879620745) (lf 107213927071788) (lf 11879620745) (lf 11879620745)) (node (lf 117111478853765) (lf 747682759690207244) (lf 117111478853765) (lf 117111478853765)) (node (lf 6510338127) (lf 7674728318260832927758) (lf 6510338127) (lf 6510338127)) (lf 139654889996480)))) (node (node (node (node (lf 1335443) (lf 3326217) (lf 1335443) (lf 1335443)) (node (lf 15772000427) (lf 954868679756505152) (lf 15772000427) (lf 15772000427)) (node (lf 963880284776317062) (lf 792718756098211854) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 193520556818512) (lf 9002803822876323872788) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 11476787339) (lf 3375425) (lf 11476787339) (lf 11476787339)) (node (lf 106114751783085) (lf 105564793733166) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912724082829) (lf 1107976778201088038) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577798375) (lf 9076590807967389319204) (lf 16577798375) (lf 16577798375))) (node (node (lf 116560313360516) (lf 3195253) (lf 116560313360516) (lf 116560313360516)) (node (lf 9076653869361651826838) (lf 918828887084204060) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12544200348022960848916) (lf 1071971070926241872) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 139654017630382) (lf 1108004267401068592) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1400995) (lf 14362894422) (lf 1400995) (lf 1400995)) (node (lf 12819292335) (lf 9298113881832055013440) (lf 12819292335) (lf 12819292335)) (node (lf 778323) (lf 8560226073697495678984) (lf 778323) (lf 778323)) (node (lf 1112522164304265398) (lf 9076843033735778336848) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 11074084997) (lf 3522841) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577771) (lf 123158389325902) (lf 130304007577771) (lf 130304007577771)) (node (lf 12101424440460528091144) (lf 792714906532446228) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 106994141370981130044981282) (lf 1071975468502990868) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112159649513604) (lf 3457353) (lf 112159649513604) (lf 112159649513604)) (node (lf 64324987297813) (lf 123157382692916) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707854109071898132620) (lf 1098975076504469552) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 128108541542600) (lf 9076689887159191650340) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 118208171532423) (lf 3416479) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548467) (lf 1144052852273938460) (lf 1548467) (lf 1548467)) (node (lf 8117540287063797563540) (lf 1130534363923857512) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 111830139851395719213236274) (lf 1107999869891428432) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 8412526040113556504708) (lf 105557613084700) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953559225) (lf 698139315229851656) (lf 12953559225) (lf 12953559225)) (node (lf 2056415) (lf 972867688861040652) (lf 2056415) (lf 2056415)) (lf 2072701))) (node (node (node (lf 4764852231) (lf 3309861) (lf 4764852231) (lf 4764852231)) (node (lf 8707709976289488437388) (lf 639004) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128106595131529) (lf 1044920335768289302) (lf 128106595131529) (lf 128106595131529)) (node (lf 1876069) (lf 9076590800270807924758) (lf 1876069) (lf 1876069))) (node (node (lf 96217938911367) (lf 3473751) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857885867424759972) (lf 117660629778496) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 100949364644899552838074382) (lf 891820488761327684) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315693645) (lf 7674728331454972461094) (lf 7315693645) (lf 7315693645))) (node (node (lf 253979) (lf 10940039198) (lf 253979) (lf 253979)) (node (lf 4362575925) (lf 7527082324569524437036) (lf 4362575925) (lf 4362575925)) (node (lf 119311441748119) (lf 8707493781512778776584) (lf 119311441748119) (lf 119311441748119)) (node (lf 112434676543674628493180980) (lf 972891881875308612) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 8486322024707295297670) (lf 107212987547678) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728707) (lf 1130533257969762312) (lf 1728707) (lf 1728707)) (node (lf 8389369933) (lf 7231862345302922264590) (lf 8389369933) (lf 8389369933)) (lf 17114783983))) (node (node (node (lf 4899020807) (lf 3178801) (lf 4899020807) (lf 4899020807)) (node (lf 105015105872015) (lf 138549069316126) (lf 105015105872015) (lf 105015105872015)) (node (lf 15772262603) (lf 1098968479434702884) (lf 15772262603) (lf 15772262603)) (node (lf 15906676933) (lf 9076843001849941131286) (lf 15906676933) (lf 15906676933))) (node (node (lf 7748434236364146507923) (lf 3539297) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669491) (lf 14227767374) (lf 135802102669491) (lf 135802102669491)) (node (lf 15034097868) (lf 936857584546742342) (lf 15034097868) (lf 15034097868)) (node (lf 9298226494919463764140) (lf 1044936280431722544) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14966841503) (lf 13423108168) (lf 14966841503) (lf 14966841503)) (node (lf 1135012671898681516) (lf 7822239241346715402292) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 9076770979996205891734) (lf 882806691161735176) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800663) (lf 8707800060372300988486) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416589961) (lf 1135014320024813612) (lf 12416589961) (lf 12416589961)) (node (lf 8412670172896167502018) (lf 891797947766325260) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8523604055) (lf 972891878251429902) (lf 8523604055) (lf 8523604055)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p36193 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dce07981168e031de432287728dfb1c0432186fca29313dc2f384c290ef246443b4b9f8eb21d6c5cf51478d0e06fa8a2c315060e08228a1c52b0b99450604c80bca27f1d043b8513d85ca0caa89dc30105fe0d6a89cc39f062d44de32d8022a26b3cdc79d87231e7144ce7ca8f910e463e4a898c2cd022d06a60c98031046e06a2897c09901c144b60798099004544ae3dc87b70fed1e863a087748f3b1e7432687a09e1f3c4478987231e1d44a60ce91278d5a077a24cc39909314496072821d01320972891c3d90bca179c203489b867622a444d512185ee447e4a7888d925e223288ec6a50fbe1e6a88dc25704be087405f51198f361e6418a857aa22f026405f511582ce02fa889c50d0e99247e49c891ea2230264071510f833e087401150ef80b243ba886c2610e35442e00a865ca2131a6c209c3d30825441e1e980650829217633881ad0ebe2174490c90f12414416156835aa2070d0c1aa8254a203012c08c50ff833a1aa432e4ee780ae016477350fd8e3e205a87dc43121e143e61328aa4a1ef43dc5608757157543de3ac875b161543d6041885990b243ce49c88189107248c44150f1a1ba43ac04148cfa19e233a877c3d3082643b604188b521d724dc40b4d298f4634a2874c21b0509439e2638ae6a1cb1474871c94111ab24bc46a49138f5e244a870c3d908ba010420250df8cba1eec3a385cca1bb0f4c0ca8863116a072c3c28414a1b7116c35f50d9832640cc0d6493d870a0eba405c93d1016435e47a861aa1ab0d8c1d8492d92821ea4406c80d1259434e2ea87c0a1a30f441f450cf926e22d2866c5b90b9612ea865c19303511f0e3d787c2a19301a404450c7850a1c6a862c69d0d7d42fe3dd90bea1870f44332843507d1430638d821b06b542fe3a185cca17b086c04f80e0818f03cc08c40c38186002406350bb8bd60fbc25d50b982be0e340938174a16f057c1c880d102ed42461c29090a16b1d9c3b0865ca1671ec43bf87d6a1630dbc37387c6a15f18741d990ad91f623f4452449984360a7c1454495892a167424c50ab8bbe1b84489411b8236002c08f480380961002400c00510062002854c6cf0909429e2b885cc884b01dc21250a58c3a1f74851cfcb11e520ee497883aa13318c42b49098884b0f6c2bb86ab084942861d387e8a13f19e41ff509d8cce06a2837c3db20dd14de2b384228a5314a429b85cca13705e40a3801901c542662248594a12f0ad41ad50958bd612fa849c2ad063142461b283b2a11f15a4212508d8c66063a845c0f3029542261e690878c6a063a3f4c7b90fd142161ec819b009a008a841c50b0b9942062229070906724e44194c35986a30cc2e6507f8d0e013420148b191e222c283ec179028a41ee00c80e0a0f324e442c507782f2039a83ac7410f3d41ce22590718d4241a2837c5690892108a7ecc0f506b521860bc8fd89013202443040a582ce0292836c0a101c541ae1ed841ea0d30f6c21050678f961fea832c6a720c71abc143505987b64162828c1b100452136828884ca0c31c0c1454853901e214a82fc6810df51f063d787c09fb3038c00c8144919b3f64466505d8d921c5a82dc7b903be1aa435687e8a0b31abc2105057833a077a82ac0f90289414e0798144a0a3252c479504f8bd614fa826c3db0849412e81b861ca0930f6c3578424a08f067435781dea08b179c27b84baa087142c2a25041915e20a649188289193252c464503f8e821dba81ec5e7097540ee49c88ac91b3252c46c5039908623d2407c80f119921d649f8874a06f3f4c47a48e191fa238246ec80d11b940d647088fd112140ce45888f110bd40c62f784c0a05f0dd48054887910e24bc422502d82c6059c071502b852e2a82814c75906d61f12813c6c90df124464888738a04b221c4978940a0471a9438b502184360a1a80fc69f0d7d407610d86f30366095a80dc64d0ca61c5a80cc6410c861c5a80bc8111289405605386d720152526352879a922325244a58910969b0e545a64917901e245a7f6c36d1fd9404e7e5893aa0231ec430187070fad40061b49000a01f0d3c147500d833e06841ad50098f62180c1c4870720120ec2805c21b04b53f163d88fc4a01321243ee4fc58e0e3f12803c863126e22aa802c4810b99400e3db837d0dea1f4a7eec7af1fb9205640a888905ed40063d785e30eb21f127efc3831fbd3ffe7f283b09ffb2284421c93f108521be7f283ae8fff1ffc43782189ff706bc7fcc37904a9221649f88849fef0f741ef85cc9feb141c2904ff38a0e154a7f8c1010e9e15027f7c07708413fb62f186e30f8d3fae1568fe8966f0d941b18b369fd3086c1bc835a9fcf05742f1816c9fcb3f4c4504fe395ce034453a4fe1902a23642a94fdf85520bda7eec5e30f893f6e3418404914f215c38fc93710c51c7642483b481d31c74325871e81cf039c00880e89027204c45349018ffe240431f4fd99232254243dc91910f521e64a588789faf142c2a04fd5836a0832489c7390f8e244c7e9c93f12793f4644f8fcf929621327e6c95310ab23f442a4fcb929625227e4c0a704b53f1e1bc82569f8b0e2430187dd1f870ecc424c9491296227a408c81110910ede27685f70c390ed61db832d07693f060ae85d706c605b27dfc15f0bf60e1c0ba462188fe12e230fc6210b32187a7dec3830769) (ReplayFast.packedGroup 6 0x419a31cc8f1103a020a2b9c0792091047e6b881511c2a0154148814d0d6608442b9846d0a66462c2c4804b0a66047c19481908ae705348c38573005a459475983d90a66200c25b87311d8915ce0a68eb90d1e0f4c219854921da1052296c14d0d1e0f4c21991870a92105445b8939115a18ec44a44218cfa1b242a3414d9d86053435083db0c72109c29684211ae114b6761814d0d420f6c31c84271fde20c429682f112463b2a2b6c5730ad9240e03b9156906318e47618ea504023a5c8f186791d660f4433a8ec50cee3b2432f852d00ae06540a686a1084e20c40398de304ca0714432886d12722274481892712463b2c34c873d0c7e1b0c763841d0a921e243ea90188a4f149c2e651f38d4242961ed90a49fdf3fbc72951e38c72109c761814d234f1a8435f492392463b02878c3db00ee15dc21149239d86053435083db124618e2296cec3029a1a841ed8639084e14b4745442180da1082852c4270841248e213914a9063053431c842720e23b0a296c079084114962fc90a4829b3b0c0a691e31ae110161d58186829b14b40288007002e3ae431c84271d8631d4639842d1d823acc33c873b0806101470a85eb0a4a053434486a30d3a3a2c76381951d4a469c74b826702a20724729886700de248c6f1883109a6035c0468dbd094643c20a6c14d1d7147c621386be8a5b3ae47528ec1234e14b28dac9371059469e1008ec28a5b3b0c1028d711d8618e42168eb30e7638548d386a31d163a5c0a88e530d1201640ca869d1d8e099c0e48867124620c433c8427236a011c6de852d02e205e46f1808d01a514b631c84271d2e35c42168eb31d8619e48d3869d1d8e1cec70a81511ca646d4005864b18ea31cc0a3855f112a00241ec852d07f6121487851b587b231d46398403080a17ac29290f109421c9c76251a79ae205367618639084e10b40a68eb2a1e345e487885cc8e7719e439d51a182f2051a8cdd1e71c291cee299873a912b18cc2cb48639296225419d46399d8618e44318ea500e6378c0368d7100ee394c03c8e8b00a2005c760919b089e1a848d0881d11e221ac8cc869922963b2a8cfc6a12369218e7618ea5040a3b0c31c8eb9234e3a2c34d8d711d4a467c431919aa3df0de4172486380de378c0288863233306548cc519f9ae2394c760919f234e3ae4745805101061a6c1e9881f103a227447888bd10d6105409691aaa34b19d48e0463b8c7646928f6c69309a6104a8f5c6530e3547a61bd82dca3cf00f404445478f961bda2a1c5430b66151a8f2c37504a918e631c8d711d86478e1028ea4a3c30f6420251df8826477606b91dba2b222e28ecc6430e35475e2e185bd0af1475601d8088a37f0f6402391be8c7714cc29a863b1d65474e1948186858f0b3c163835aa2af1a841ed9156a3a318ac2978596a2af113c8ab51cf82f2038a8e6c64f0ca2008a8e5c3d305e2458c8d59183a30622ea8e4c1792221470e1ed8675008e11148dfc4b7080512d625a84a30b9946d633c91be8adb15b42e651b184c20392878c6230b2914de1ed869f089e14da386c043017d18e676186390e1918ee3378ec88c7346d431c43118f961fd2185c30b06220d6a31cc6371d7201648788eb91d82016431c919f0106469c745863b1d2e0804752463b8c7618dc40e88f110d6072413091c28c733b143358eb307b218e435091b08c7318e475c50f18d461a7c7458ecb1d82467c87846399d8a19ac75986691d9218e431b8ec100b2467c22d85310106207c44e88bd082a15242c951c79272240c31f423d8132039204dc043013608f405e51c5879a063a386cec3236a1c328e1c26723763b1a8e0c6c90df546fe22286bea37b0f4401683eaa3771b2438d51b985d2052a386c70d1d85467611486fa8e770f648ce470d9d723a940f88e8b23721a6c0ca80592376072413083d3010643bc40c881f102e24e444e8937120622f486e8ecb0d3e465c329873b0c7e1c3438d8ec6a3770164431c863126e205c04191b9a33e3b022c0c5810ded46de2b5908aa36b46b476051b384460d6a8d8c445084143ce87988aca35f065434c82f1039546b635083db089e10828cec04b233946ae0ca869b039546a63ef8ec6a34f07c475251a58a3214cc1f58eb2a33f00940168029233d468e34e871aa343020c0a88025005a467e70a8eb30a660f6433c919d88b610128cdc2011d2d466613281c8a32f0f4c0ca869b0396105417485490f3d465613080eaa32722ec8c181c8a323010c063513d874244f28c7c007002e1a0c2988404a31b14cc08c518b8c661642123c247047a0d6a8c4c56b230f18cc2ca51858a6a0b5c08e518391e221aa8c0c5bd097145fe35287df223a45f63298718a2f7092c25b80c0a2f315942af85cca2ef099c0e451758df21606329876e8aff15fc2dd8580a2e701e482c51718a1615f28b7c7410d0619728b6c6830a6243827edc3d91fb545ae0219116a2d30bc48a85167878e061a8b2c02b004e36f28b1c6970a9e10528b0c8f110390c7e355806d08450c7618e8347063d45460ca9150a2bf065413281c922bb034c8adc86722b3248c41851578ad2108a8aac00b000e05128a9c007028d45463488061039510761ed841ca29f01cc21042e7836a0454171c2e7067e0b8a8a6c6110af9452e2b3841c8ef3115c0a6c6790d7d05260a680130291)) (q (ReplayFast.packedGroup 6 0x10a475b50b78d360994846d08d1d8142ce33f8402a163411c34d8265211942ae80c90c4a153406c493509f8d3a41726f4c4c7098a37a284ec0d722b6072284dcebb085e3b32846c8bd10da072275acebb08523ad283ece950e6a3af282dc2e9029140a63578422a03b1a842114fed80ca465a761c69921f535c63569118929701748af485d8326217249fc7af2155158e021856292731a9476149378d2635c2497c06f20f921860378860924b067482d430787b20c1a18ac0750629246e02988309233015c8cc490f87b245ba486c0652395242e1e99162921303d489849078f463d02482c193213923f63d790b091f717fc85948f18cf2436a0b6c15d02d905de0af81768f931ebc3e441a78326069a0d6c193035906960c981a48357064c0d5416f82ba05ba0b4c15d02d105ae0ae816a87cb0f441f243e787a20f9a1f6c3d107d905d60af817482e7057c0b941cd832a07320e2c195038910561e98414839306540e441c7832a071a3ecc7b10fb11f6e3d887da8faf1ec43eb48ef853a4072476c7af1fd922a63d790288f8b1ebc3e2441187a6104220bc3d3082d1f1e3d787c68fbb1ec43ee48939152224a425c8a9109520fe454883e90e323f443848c791fa23ea44ec8fd118d20f647e883c903f227440f480791e2201a45dc8f1117520ae478882a91d32464474480592322012462c919118922fe48c88be8e7f24bc39f48e7927e239a411c93f1045208649f8820918724fc46146c792961b1a44bc94b112d22264a5888891d7243c49248279272209a23ec93708f91ff649b87fc8e7f246c39f46c792121b1a474c90d0d8d239e48586c68c7f241c31f48e5920a18fa2d7c8ef0b5d230647485ae913323ac2d7489791ca16ba438c8ed0b5d208e47385ae88fb230423e433b91320cea410c897067508664388218812f208404b48059046025a002c80500091ff63fe8004900f201c002507f8f9619f48ba506f8ca61be2823c69b00ca131c20950038d4e10727eec05f23d93b2e03291aa9d930f6c8a74ec78336451a762c7bb222506a633681a89d8301948844eb987ba42a2759c605216d200e1ec88029d4b0f6484f4e9780ee41ba07fc16501fd1d363dd874c844f067c113448587ba12120dfc19b037d10061ec8400880f0f6420346d58f7a1b52211c3db08450ae60d082b88a2f0f7c28b418382c6060a3e9c7b70fa53a2e1b88fdc88070f6420143ff87b20ffa729c6ab21e1385603c90469bc70f6483f4c738bde400a41ac05f00ca3762183c4ab0805097e1a78349063104d612f8eb9060e0194745805f1bc6047c09a8069106a21840a081cf01cd20d608f825f1d720c1c02f8de3213604d220fc50b0af1097e08f81351d8211448474135826a3a9212cc2590682097a09ac11f03de04d218fc44720d104d67298e8b1d4a04d4760414d8d5641a209ac11f00c20c1c036814d08a20c7c76582f122a221a44878835083e466c076813502e222561e5908c883f047c228806d07b6152420f463b80da41a22b1c117003202f21f4c6a720d10c7e22883db0ace0c7a183c11f029a3ae42b18307084e10ac7608eb322da3b243d1863a860f3b0475283071d2e07fc08f43078ac63a948c28e152326053475c868f07a6047c1838ecb0f463b248b68eb3006e46dc745872b21ba3b1c49b88ab07d21cc424384211d89207636486f6860f3a942b1814d0ad60c1c3ce872b2351158e0a68eb9023e31cc44a8ea51d822074213842b1d6601048b68ec90f463b2c31983cb0b2a158c044818f00ce060c1a3833d22792076752811f103a452a44ac8951d2e047c0ff8ea4912b3ae40a6881d084e10ac44a8ec0903b394c8db8e8b1d72472c40e8ecaa36f46dc7524313862605ec0a251bf8cfe46fa7f5c39f1fd50c560798314a3a30aec08e51b783de047a8c9c11f029a198c3328ec922da3aca44aceb30a66225240ec14d0e563b1c352881c90db227443651898fbe1e728c2c11f007a053403480f3230a3b243d18ecb060e46da18ac315029545de01e90c8a2af120425f514b83fe3a5a8a1c0670111449e00480e4924f1a94493509b80d2426a875c09f01c9423e2b49186a0cf1aac8a548d3927e234a824cffd0759047e08f8ec09fdf0f340c84ec3a2fa1e6229cc5392285047e752811f1d2e36f61e4863303210fae1e883ea839706540e54d71832a47b4138919298eb1a948dd49278fbe1e62491c075033a0c5489348b5832a45da456c44320d120c63489198905b01cc826411f823e3b0240ec14d0e621cac7628ec70acb1b243ef871683bf1b2c2e6411f85220534359820b023e394c03a81df07b61abc847452da1d620b20efc291029a1acc108811f1ca6082c6b88eb907a61a3c21980590a5a11b40ef85490b0e105445a8937102e20c470a83bf8096031a0efc059029a10cc1818075033a31d4639814b0292006400580f301f205c470a8831103e205c0bd8179113a24dc6f188bd105a47b476386a903be098413e80d306b602341df8dbd06563fa405e452d80b20534219868f07a60c0c03a819d103a152420a88b5126e205c4188e1501e6159402c8c7518e647448bc8ff70a5a00948b2809d004520c602c814d086600a4041481d95d62b1c3c2863ba3123b2a08fc291029a1acc108820b023e01e435790690ae616242b38ecb0f461cc47648ec50796) (q (ReplayFast.packedGroup 6 0x8047a951fb82f23a028fcc69500ae47de13891f5810643f40e4408b81163a028f6c44b1d91478e01a8db302a23a044818fb0a3bb00d40a88db2a3a3054474051b1806a36cc0a88f5305a6391a858c44508053aae01a8db3084e10c421690b09d3b049c565408b82a2391a01acfb1011600d47c7806d08a2475201acf53006a1a3c74e40359ea600d474ec2051f6d00d6045803b1f623d4c7558f271d3a004403580671dee3824418886520f21cd47d1846303f23b548d8842b1ef212ac20080c10a6608a47238035120946c67d88eab1e4e3a740358ef700ce382441887351f46118c43588bb00a210542a491a89d3b022c01d80891f623aac79384632361022e7a98fb11d563c9c6ea8e9d1d0207e410281ef1daa3edc77b823100621a44030890510ae1c7c8cc8e0900ce4744213845101163e3a8e8cf5303de3bdc7558f271d3a3a0403082051f6e1a440fc8ed51baa00c4118890510ae1c7c8cc8e0900ce072413091cba24e02228dcc7fd236f209405b4e9d9baa3d4c7558f2703f208140f78ed51f6e3bdc33386912326215c38f88311c123a748d8c7351f453a767d884631d3a42647c751ab885237628d4c6310b29464e018823121953a7603280691d563c9c0448009004a00fc01d8ed51baa08c48658e9d10ad462e3178500a30b22cc40481aaa2f7019434d88b4a2eb3bdc88cc1f11ea54376213909aa0831cac82050b789563e8a858cfa31ef219e418350a9807e022284dc673219640cc1f5508d82461ff2575caeb025229d283ec1ab1da941061f48fb89d7f18bc2814ebd8c6a1402757c27904793aae0ff8f52898700e41f581ab0a32474225ec4bd0b6a130a754c7df21513a8e38f8e9f1d9600648dc408b8d3601940ca83d30e3e433c74f8ecb082a022c09887fc9d431a6c0328267098a423274fc69b00ca3a7638f91b103913a6e1418e558d52415a726ce4d1ca93a461d0831a8a5f14543a480fe8a4f14bc29341eb8576046a05ac0b503e602d40f7813503d63a447544e958c36208c47a4e918e6a3a42749c05f1fba09a48ee41eb83d602d2747c2ad05b9036e111865c81b3036c00080d89d0f09a45524e858c961bda727c66b011a00cc11a80b720824342467c615031513d676088cf09e9392e30a8fee9c270e8c1ad424b8c2a062206ac6a7209902d605a842701aa114c10182051d0e377409a8e911bb23a8a06ac0b5084e04d406a824b1bce3a3c74d8dd91d7a11447664e0f8bca14fa6ecc05d2161375e2f285cc8497035409a8e4b026a02d406a8e0f1bae384c05a81350e6a016c2138e95098e243449b91131bb2092c74e4e0f81aa04d47078e4b8e6a376a707c135016a03546eb84271c96383c709c7351d09383e09a9185026a109c34880851c1e0ba4845814902e2446474a8e991c1a411c22e88b71d2640ec332803707d614648c54e0f884e444c83e4dd980ba3afc8588e9e9baf114439a8e9881ab07fc6ee80d5016a04d46eb81ff1d0d375e02d81ff084e375c75184c7121a24dc8898eaf1d5a092e174918881ab07fc6ee81ff1c9e07fc05a8085010e109c06a8dd91c263aa474381351d463a8426390470cca444c45b82e92076052c00c80f30e5e383c755803704963a9e86884870181384e6ec80d503fe02d475481ff010a021c21381351d463a1c263911305d2052c00c917b0e5e3aaa6f5c5e7097103560ff80b5084e04d46ec8ea31d0e03546dc4de18d92243a06ac05d011a131c823911311720ba48ac814902e203526ecc1ff016a375e2288ea6816b02d46eb81ef1bb9375e09a909b016a01ac81481ef21ce3a8a311c11301fd0c0601990dc816b02d418082051bb90c0605a909b026a0c043114ba38cde0faa311c2050c46131c743805f216e3a42311c2051c263a8a180c203016b2e8c6ec9193041202d46eb909b1d1237844868deb1bae2bac8ba81290602379453a85950c46060a8cdc12d0829464e5d19192a32f14cc8f0519383fe37725d1ce89213604d45d18ae7230b131c83e4e51811a252a725ce51098e392a5d1ce89016a04d40ff91851746131c7514ba383fe426c5d1812d1d46444c743518583fe393a8bacaeb025a2b1a8b7c33d0641001600280d6a2db01048b1c6790805426e8c3909aa2bf0ab416f515b84ca427284dc1351d4e3a24102909aa29f22ec8a5c129082d3b46020806d011139362a78ed09c97392c02e8e51216e3932878c63721a100168ac8004a1b714fc2e184baa03b0a647e24eb581da00bc04688009d6314ec7ed4e8980da41aa709c06d2039377e30981829b7712040524c7198de31c42e64db5891a434205ac0692192002c0a582e9028e05c405a901d007604d410181f3040a377c6da84c71bb936d66f08dbb1d2a36d47444ddf95ce01a405a901d2192010409a91871d6936d6046805d04ca43c205ad0c900760104012800b00d204d40a582e9229602d46f38de11b6a377c86e88ab0e3e3b2c6ec873503d6376a05ad14b026a01a486480410076002c0a590db007a439c0128ebd1b763ac4709808d091a43744578829016a041c55a83251d45452e034906aa1b741ac86d8ebd086a3ac28a3c09d09463ae2418c05d106144f634881c8a2631a9c211511980ba09940e4915b01b5444e7609109a3063b2a87dc6750d7d43c6069915b0389249e3a08926a1bb123486150db885e) (ReplayFast.packedGroup 6 0x218c439823a895722b477b80cf00963ec429980f11baa38243439227232e478424384ab1f1e109c7d18dd9098e3c9c72584f481e33ec40788fb7019e012c88c8eb11f76198c4568ef70d2200d46d98e0900a6022c29991e10c82190c3438ed522b62194886d10d0391456e01a8db3004e41e40f5c1eb035544664568ef7006a36cc704842723f6205c8678fb108aa110c7d190471f1d40d632691ea81e34864067cf531c8e3ec401a8db302a2033a077c68722b5033e70491191f6e00d46d9802900a622b477b91e30106205c38f913d032a1a440e5826f019e3e3c04586a71d0201dc2b4904c819f00a40298083102e433c40c83d321de105426880cf100203b407880ef05ee40d42a951e3806a36cc045843b08663e8c7c786a71d2e474288cc0351b6600a44568ef71c12014c045869d23c63e3c34d82011e4e46644359161010610c42168fa30ef23de231cc86b084e18e2456c8ad22323eda261cf790ce6130a912c35b23531d1415c48ad81161aa48d48f8f00f222b483484491f6122b601a8db3115a3de4016808b0d5246a47c78079214a199470480530106206481d83eb0a3241e4359904d20d211cc2b48e81006a36cc0a88e471ea6046c0f182bb20f922b604586a923523e3c03c88aca083410439a84411f45465e2219196a35300d46d98fb1245e3de491280351b6610cc3478e0900a6020c40b90cf082a152487784c71f4611548d4522f9f621a3c01a8db308663824029802d0cca020c8778819102e131c81d90cf1f460fac20a85190a9248b63178590a45715d4826522580564892914c6672325489e343804d080d48969108ed49d73027475c508990423ee645083b08997089c1ad408b9f72132c7db872b1e4e022c2c7cef7094f07a47a9408b806a36cc7dc8057094e022c6ea91f71c123ee42658fb70e523e8c2c790891d0147ee01391c980a6020a8c2c569088640a2844c1792111163e25380351b66022c6ea802700aa020c7a9858f1daa00d46d98fb900aa205c38f81f503c63c9c45a8ef6a2b701348f0458f806a36cc253808b1baa009c7dc84cb1f6e199c3948fa30b1e206481d8fb10c5e13fc280848708aa43447bc458f894e00d46d9808b1baa01542b0c0270105129e2b084a71d0115862658fb7006a36cc21d8fa3086646147c744a7884e132c7db80351b6610ec7d184331f1e3ec421c8f791aaa35440a88e470a6618c4401858f0936129c1e4c5610ab6173204dc49b0b99022e2658fb7006a36cc04d8427087610cc21c8fa31f1e3ec47bc80470956487c20086410a663a5c045409b89963edc04d8ed522b63ee48e491fb1032205c83c871f120a08a43958f2707923d4a8e4c0351b66014402a80531d02472470451fba2b6464601a80831b65461684c8fb09fdf010c8c887730a320aec8c283ea8137456c01a8db3013638240298083013638247dc84cb1f6e48943958f268137026c7238fef1f1e01cc8d8d111048b00d46d9815123f5026e122809b1e4d09167dc84cb0e563eda04dcd551aa2091404d856305b20b248d8835b1d020eec0bd8186a44b00d46d9805309963edc7dc88170e3e078477b82712279456e7f78f8f09963edc7dc80351b6600ac0168ed51ef21a1c90f915aa4473bdc910c1e31ea522b64568fb0a43f1104183520385a6045a7f7cfef004a011c0228f791daa3ee42658fb7006a36cc02c86650e523e8c90188b121a23ec4243863109fd480e2658fb71f721cac793886b10be24147a9822907930f2415281e904c244f477b4fef806a36cc7dc84cb1f6e1a2c7f78e0909a643bc7dc84cb1f6e480c8ad521d8cca485a901c0351b6600ac0168ed51ef21a1c18384551f613fbe04c80351b663ee42658fb71fde00b47bc80bf0956456e3948fa29fdf3fbc7bc92031f46456c7d85203806a36cc7dc84cb1f6e1a2c901515b88aa18c425584fa9fdf00d46d980591f72132c7db868b1f62456c45590cf082613143958fa31e4e18c47f7515b8132132c7db866521a2121c05f453580de473a265c535006a36cc8ad8f8f099610b42188fb11ef23e8c39d8e47006a36cc0a88e8102f2486e318818889973ee48ad8f8f0d2600d46d9805923fa3c9c2658f790cf2446477b82671d4207247d1886b08ae45841838083004e3752267c04b1d610c1e023830689973ee48ad8f8f0d2600d46d9805923fa3c9c6a78d53005a43bc04184cb099e131440c8817207641e438f90cf116a105477b81e71daa19cc8c9921787d643442ec8507092e231444c521380ae45d245ac6951169456e8fe8f271f7214d48f6872d1f4514d68fe8f271f7200d46d98e091ea614d438f921103e23bda755c043017914d67a99215006a36cc8fe8f2700a63ee440b882510ae020c7558dd5011a14d472391e31f1e1a4c26981f122b63bda29aceab1baa109c01a8db3242e3de421b8fa31f6218c42cb85351f7619bc8c99212a42f485433c804b03f6100c76a8487046202da755d2151d563e3c8f18e4703f63b5490b8f7924331cec7d852179d563e3c8f18e470ce606ac86582bb0452158a90ac0351b6600ac909c1fb1da9484634a8918a41f19dc35f520d80ee41c2905c487241319cc86851ed8d4247b28fbc695004e47da903c6731b694816349802724071314877520188fe1b528ffc2ad06353aae01a8db31d5610b40238f78a3fb)))) (q (q (ReplayFast.packedGroup 6 0x44e2918c80711c948be1c4907b8bfe41ea911c3890fb541f6301907ca443251c6aa521986d61d743e252158986154a909c605072a41f28fec1af05b947ae35186bea3c71c243ee51dd855a0b828e8c5bd097d46c633f91e090e321c44a2486f90de1f128d0c1d5062d464630388988eab176c3d487550f8945d61d7911f9fca1f1a249c5c3097d0f061e0849285ef0bdc88f87daa2b711dc2494dd586d637543e251478d06100a88ccfcb0fb9235e42588d6a16f204c49a507d8e0e1f7283dc77f0fb541061b885e30dae1f1a812c7cb04ad3ede0d782de9f63142c2bd4b2d91522cb27d1c74f05c13e3e23b84da9ea704041714f2780e2008a77bc8c70c2d3b563c088990eae354a488c9110fb92d1e1c98395168d3b061ca87db1f9a05da74fc6ab08393a0646684d49caf1c443ee4e47820e05b26ead025058136ce3ee88cd09b535ce1a782569adb0d2412b4d6b8bb61d5c3e24d558eae3a2a6a9c7a91a9f20344a7451d91aa1472468c7870fb5227609682f691330e3c439c7810fb5201615e88628eab20344a0473f918a211a261c8e112a511ee355863a878322744a2433b928220343d642ef890a1732175c943118a125a122c255043e1bda117c04b216508ae33e87710ca61bda0c0c1cf0509033e03b906a812f025c067806500c635aa067c0971ae601846b6409780aa015c02c8e56811719cc8c940358116033c1228097115a3e3c01a869b22e900d67608e9f11321d5404580cf012e22b47c783c1048a032401a8db31a9e354c0c08e811ef23c9c7dd8f5303e23bdc041819307a6206440b90790e3e433c8658ecb08261054117822b05de0bac098833b100211ec4024181848a21cc04580cf012e22b47c78fa3102e1c7c39f881920f240ec76a8e4701e601bc7608e9f11321d541e08245006a36cc6aa8d511f76375404c804301d6060426180430cf2451c4684fa39d3e1d548204f79a3fa091276ac8990eaa033c1e08245006a36cc74f8f5304023c9c8ee8e8100de3b047dd91b11ba93b0604b808b048a1a7432f86be9d3f022c0678097115a3e3c01a8db308623ec48c58fa29133226412248d18a7247823aac245242a3d4a04bc245012e116c7d8473f8782033c045826105063bdc291c69b0391129e44b88d10a45025e1228873006a36cc7bc802d07a2091421383c101161a7406780c91a9e354c7db8f8f094e01c40378ef71d02065434d907b1032205c81d90790e3e433c76581c91d8210547a9813105d60984131854d1f6207ec400871b08c23b5423d86c11f4619cc8e3920707d606ac3aa873f012d129e7bc8fb71f1e00d46d9802d084e0f0406784a71daa19cc7dd8dd5013241ec40b80cf1d3e022a83dc42720830f048c84fbba1ea464a74fce9f01ca0a0c77b44a7894e0912704c26105d215247044fb7848a113c7d848999daa129e0fd8f528783091401a92131b65091601a8db3094e3b541228057244509161228f8f0782391c04586a7019e01cc01a8db3209a22647d843c19ea63edc2538ed503ea3c9c1228f8f01161a9c0678073214a00d46d983c122c241047bc802d01050f067db84a71daa078c77b869105a609147c7886b227a072c13082e90656022c3538d551aa203a438d87e70ca61b441e0835b1d5f03d415c4245806a36cc122802d1ef200a472384a71daa3d4c169811b0a663ec2122c0351b663edc219868f2322205c38f90cf048a1052751c0711d3538260bc806f20f6053a6dec06f234109162a484a71daa36f47048e812442033c77b8ecb05d2052484582449c1304b47a98ecb03c63bda6dec0cf00e201bc77b8e810b1f04b476544a7819e00d40d184a700e208342c7820a9747199c0158819102e41e438f8905035644f41b382151745163e6de8fb0848b091472344a7806a36cc7db858f1f1e10cc3478059019e3abc6ea8eb1094e3bdc70488570e3e433c76584150a9204b47518e80894f00d46d9805908663ac42538f269d6300ac87a92289d5f00d40d180cf1d5e022a2c7c1a3019e022c01a80730b1e3754757c0991d5e082c14180e48b1f3edc04586a7019e01cc85280351b6600ac0d1858f052248a4108820b10be3a6c8b0830301060154740458f81161a9c0678073214a00d46d9802b1e4e163c42f91611ea607a477b8e4b80ae020a2c7cf270b1e38267db80351b6600ac48282290116033c79382790346070410683c705492e8e3488057227a072c154838b04ea21ec19d48ad80e60fa244cc56923a113d628d8ba2895740ec02b8195005a199440083eb21a211ec2ec84db101e2262078c68708aa0c1a067cf53095600d46d98e0900a603c47bc802d0106205c38f88ad1dee13d48cc81cb1e4e0ba47258fb70cca033c1e3832a819f3d4c25580351b66382402980f11ef200b4041881920f2033c15d82d320f9392e4568ef7006a36cc7048053095603c47bc802d0106205c38f84f5233221ce8fe8f2689eb3d4c25580351b66382402980f11ef200b4041881920f240ec06788ad1dee18dc34883eb1f6e14640fd81eb1da912ae01a8db301e23de47d884371f46109c8c5426f825e2002078c0cf115a3bdc01a8db31c12014c6a78d5301e237547d8873b0a663edc2558ed5005609ac0418427087642dc401426b8cce00ac34880531032205c83c871f120a06ac48d913d03960aa41b3826b04de) (ReplayFast.packedGroup 6 0x421402481b503f613049598b5f18824aee0838b1ea567124466350f3846a00941a1835504b616e4633805721e61f4c63f92bb0d3a01f42e585b925664af43bc84c0a57b2dac3bc87590eae013c5af811516cd4ace3998134a1e708d433b92bb25661a743bc86bf18da109c33590d121e6020a95dc69d0922123c636877902694ae628d8b66a56f059c0b192b5850603aa27cc63509f14a9e0f392a69c9f124472752b386860d5412d85cb0b7212fc09a92b1891e2a32957d2af009a01045e152af979a00fc63652ad89222a32065c3550696032c955d02d05154aa662b8cc718a30c0c8aa49f182ca058c0a88c6b18a20c0c0a240cb8bb20d0c1aa825b13e21c9c06552a783e231aa843c163210d4a8602b88b493ef2fbc0a88bf281974a4463e866d181e00942e585b90352216c42f8829116227dc020804b17c2313c95084bf1a3e123c06552a182ca058c0a88cd91a663194318814516b30c9c0c540cb8b9617042dc85c702ce058c5ac8b45016e032c949c0eb186927de60780250b9616e40b184c119e612445ac8b1f168a43441f689f717c200f40848c4e93ef172c2e085b90b8e10b421b8439016e343c68f8d3d019647b461a49f18bb20d0c1aa825b0b9605942dc8167210a0124260872719e6303c6278491046a2c7c0da810716bd26e60f18cc68bb305940b385d913e2066c84292a1004627dc4dc82350e4e303a4dcc5b90b9613041aa834b181a351c94982871932099c50180b113714a4e0f3928f8e5634e24fbc34306aa096c4f8816702ca066c4b3802293e317641a1835504b605941a5816713e24a3c4fb8287033a008c948896693ef4a440b38163252627dc6a3826901c230c24fbd29302ce058c075816502ce4a940ce802307b227da948d2a725223032947c9f10bb20d0c1aa825b0b9605941a585b902ce13041ec8023033a0a1c4fa92a525264a9c9478c0ca54f08c411a8c7aa54b4a94134826519354a962e585c10b72171c60e8267186927d60b3816301d527c62ec834306aa096c2e58165069616e40b3816319722fe465d8c6913e208dc26083d9004606741438c83252609c4465c0eb183d17661a1835504b6172c0b285b902ce058c2ec8cb917f24a84634823713e213041ec8023033a19444ea8c83119606a465488570d36019438f81c904c203ac4fa80d1183d27c6634823702ca059c4f8848f092232b465283d900460674324840308b2115c10552a197f232e42e581650b72059c0cd908500461304652849113154a5e644826518454a3e5fb8bed17ea099411992928bb317641a1835504b64a3c0b28167252e08cc11a8bf503364a8401152a3898e4a32950d02d0caa193c94fc3550696431a94cd0fd01054a5e1a1835504b64a3c2ec92970b72172c260902d25314a761c383b093e305940b389f113e6008a94dd29b091e122c5fe529b98061244671529986aa05941a5816702c60a1494989f7004627d44ea929913e127de0b189f713e6275c94cc0d1184612445f6529786860d5412d816502ce0f6494ac9630045465638d89e7a05a0a122ecc16502ce30342ec8023033631ec118834306aa096c4b148cba0d2111c222820a8bb30d0c1aa825b251e3264606870302ce058c1ec83db19de342c019869b00ca176463d82310ce6432c46588568bb332641ed8d0b00ca1a6c1ec8cef0066059c0b185d91a7207f45ee842d0106205c465c71f233246522eccc9907b6342c032869b07b233bc0198bb506aa056c1a5842b0cca4a5445888bb07d643441808413082a176424485070bfa208c46584db0192099414289b90162279a94ac0650d36059c0b1886b106246560e4919518614a3e0b28167033a008c9478c0d252a31ec0f18cd6a52b08c44b3528f8b72172c1ec84c1251e08cc4f99295252e1cc460452978b72172c1ec84c1046627cc94a81f117f54a56119866d07b60f6435483430b7200c42488cdf0e6233ac37089ff0fa6483c0f98427179a01647dd528fa51e08d44b3528fa51e2fd2949c16502ce279c4f28022a52308cc5fa528f83c62fea946d02d17d905ce0948172a51702c40b7528987be0f6c2bd528789ca174c058816f0e7e49b2942c67f0cfa14f2941c1410af90bce1c182f307624a0644688a2a4ff1ef436785cca4fb175c723527b827204fc01152798bf21ec40ae85d7104549de2bf85830a16165a93ac50b0b0e14fa939c1d7041549c6110828aa4df0f641ee84b8a4db174c24b47638ec61da432e526b8bf221cc851861aa4d319343208774a4cf11cc23586a1209921ce1c78872a4cb213430f5263883211a2930c5c30b7a15f27bec84d0c35367e7b08d9f085a3df292fc6cb09091b9e2ef82eb0dcd0a361b0829324bd0a261468349051123f62e9904b11f9497e10a823aa4bb073c18e525b839e496612f828692230a6437284e71221495e2ec8822a4ab1dfc7f9525390921f6a928c5d51151493e28980fea46b48d44a0524d8e12492e1ca86070fb93e8e0808fa2a2fb19348be52498bbe1f1a923c7470a2d4916181807520a53abe3a48eae925b24b474552438f52353c3ed50618192418243ec27510aa21f2920c7090fb148fe0e7828690e717e4439523d842a0a5411d46e78dce177c3e4523b8bbe23f224bc477092d24461c487070c06244291cc59f0a4148de30587e8a46b2354290523383b6)) (q (ReplayFast.packedGroup 6 0x118423390cd009e19860d886fa88fb30f420b8ca500022fe465d8661007e2f1c3628cad086e481423e8ca88d8b19d423086be8cc3105c0008675009e119c35f45d9840a328220bc0010cea01040258cb108b61afc61e8bc706aa0d2c0b381630d121a7435186a11976320c1438ca900ae054462a81a50a9245541748ecb10d622ec20b84d3119506960b28163028d00062ec806319722fe40d28ca5196201346348237009630f40208bc7004a06a442d885f105245843308cb50d8a32b4247843b016e000404146c5996a31a40d4885f22c22f1c36281ad195201642198082835b3a5c0d646c5978e05940b1815124e6051462a4661809a31a465c8bf90352215c38f804b187a01045e3816308fa23c465486a319063b2c0a882e922aa315223ec903035b054462a41a580c62fe465c85d90cd612440d2823718d232c401f8bc7004a06b486888ab0e3e012461e803f178e05940b1815118aa32848aa814703c60ba42b48c831d9632a20d6c427087210b423e8cb4834b16e42e583e10982018c5fc8cb9092217641a1835504b606940248ca1035a30f416a92bb16bd06b661e83e10b72171c65f8545257106962dc85cb07c213040318bf91972124433585d9004a0d0c1aa825b18d206940278ca1035a045416b8b670fa62dac65f447da0e232a20d6c4910cd6046c28c83ed116620240d441a598d22c7c012803d187a041c0d6885f11621b141f640638bb20d0c1aa825b0b9616e40318c0d034a1304677847d17ba00fc9488661104a26e468e84631a5d26e62468a8c904b20944dc89efa53634ba4dccd0b1a3a10a42638b648cc3018c1a1835504b617640d28cef08fa2f7401f92910b72172c2608c0d0cc20fa42268a8d091a3472330c0631a8e19849474825a05a30c2330c0630bb211f45ee803f18f606946778c0d004a47cc045885f116234bc903929b1a3911f681680630bb206946778025181a11f469c84390cca30c402991fb1032205c697903b0e3e433c18083eb1062347428c8c990e56351c330862f0d1a342c20a85490b211a3622483e88cc31a343478d511a16159c224902888fb33bc23e8c7b0a1307ec66b447d8116217c8b085091a7211f46858059085a020a284c08b10be458421c91fb01061cac61880571a8e27d41418c9888fb022c42f88b122c247cc8fd9207186247b468e41a5804a0134020804b252231ec5ee8c4d034a34bc0a88c6308fa34e448288570e3e05940b19155028e335c17485690606342c7658c9888fb00940a88c6302c6240c6858059010610c468e915519ae18c45ac41a5981a206483c90cb034a48a433882bb1a72352c697853124d223c2031c5d906860d5412d866100c611f42e385b9008200f429f85cb098226e411a850909222d9c62386c582122c7a284c04119cd11f6031866117a9032e04680b680c70d0c1aa825b0bb219844dc82350b9616e46918063097e4ac45e840638cc20d0c1aa825b0bb2032c6918baf137208d401285cb02b616e40b184e1254e0f841e8866b092213044f78b1f168a18c48168b69177a17ec2eb8619011a393c47980b7084e209441483e9115e2f3c1f680630ffa142444b86c5099a11f2953c34306aa096c2ec80cb0cc2348c4dc8235004a4abc5e68193009606a422a83e9179e0f4c031902d177a0234953406382ce017c0318bbd239e2f02953d2ad177d348e4dc85cb0b7201042608d232537058c90d4d23808208d494d8a8c93732eec3988c09040a2fea330c0cb0cc226e45ff86a71a4641a42248c049a4719843998c029373198406585d9205a2fb43988c090d3a26e42168bfd11e230124dcc0250e62302402c80831032205c83c871f1372079c5fb869b233126e65fa866d2522432c5fa4661819617641a1835504b6348c953866113721cc495ed02d185926e602c83d3046a00940468731137233ac026804b18f231240c981a9255b215c42d87fd1052040c05949b9885a393a330c0250cc21cc468346618b9616e43539069084e11042608661205a08d49568c228cc3014c7278ceb0cc2099489e90fd23f519860298ceb191219847dd89b918d94a9e69192bf091e1cc468c50f3884e10ec4568d069a4708d406585d9004a0d0c1aa825b0b9616e41a890f30346064c336919310ae4a9c96084bf257a0f4c02c8fbb085a10c46718d2300960b9462282bf163a2d7c05581030ff94af62e585b9097e19b48c9885b1052215c0c98235004a0d0c1aa825b2586109c95e8025151a29444b2848f253602ac02587fd0206311295ec00100a602dc24792bca58719b48c9885f22c2216c41482351f7647ec00080b7091e4a6c6138cff088a22b2960d0f30cda464c42f916101961764012816702c641cc9608fbb23f6016402b92b5984a4ad464552c1a54e1a7421392c1085a4b0c3bc8ce6a58716e434e85cb11e2130475f52c18b720d0c3e9866d2326217c4588235004a0d5412d8d111a06172c2dc88f10982337c24883ed16d71d5c5b552a78cda464c42d88290d3a08d401292a7016e00047dd8427241d4afe11a834306aa096c2e585b9097e2a32959cd0308623452953c66d004a123c95392b3084e115c2228fbb00b233fa95ecc27115a33fa959c69d241d4a9e248866d0d3a4a6c907842708963eec02c8cdea1e7032c11a85d906860d5412d85cb02ca16e40b392a721e6) (q (ReplayFast.packedGroup 6 0x418c7644147829e05940b385470b1a19848428c7f004e051c81485d90d1e01640418819102e40ec8678d4b233a15243958cf30cca0fac28c922ca053051c0a7858d205246763958d329d2f014c02a8c2b1d2e30622ecc72b1a1d051e2c6816702ca1984842814709f2151c0a78c7f004e000434085d90d1a46743548c8b00ae40b40418c25102e473638f891aa33b199436480270e3615946898e9b103240ec86884870f461bdc3e58d109d37009c8fd8083184a015c1418c8a8bb319840a3816702ca42143598d030bb20fa26adc487233913e6673868d19bd051e2a3858d0cc231fc013816702ca421434780590106205c8678d4b0a9213e40b281631d5233ec485814718ad13e62a3858d0cc231fc013868f00b2020c40b90cf1a96152440c903b0812059c0b290850d6619941f590d10a32121c916846f09f131fe0b38165210a000436b8c0517fa00b48e68c0f0d1a31fc5ff868f00b243b46a54c7f805a13843468c7f17fd19862c684e1029e151c00086d706aa0d0c12a872b0cc230145fa8c0f00561a345ff868f00b2020c40b90cf1a9631fc5fe8c818cfe356a63fc0590d1e2ec40ad90ef010617f440c902d20762fb4266921c8cc3053c395834306aa09542c685470002009c3308e9b0d1e0164758808318ee31f440c88172076433c6a58549230e1154636866507d6146483f8ea918fe1e8c6404661829e19849538c76a55f416410552738a620ffa330c68d205116360a7858d0e6a300a2c6c14f0a8e1acc0b28167004e49cc842866108da1cd468a8cff19c61a3c02c86650c66020c40c88172076433c1f58d4b0a3215242c646618b9616e40b3816524e6421425d80010d02066c1ed8023255e1b2433052b984c227d2957c14f0e6a1cac68f5273829e151c9578e9b257248a439592a710be458439a92731a3d4ae60a792b18e6a04d2957c0270d1e01648778eb1026a131c956d02d18353a6e35985cb0b8216e42e38c711d621cac02b805300aa343c6458c2518b23a6c1818210a26f131c89b52a79d621cac02b80531a66324495b8c2aa523310c947c1eb02a2315a939c02723f6020c02b805503d6314c95b8c18a05340b4224814f06aa0d0c1a5835105162a8495286af20ae40a474b85670636078c193825515ae0a4c54545478a8e49165f091cd8e56053a749c08d09a63a4a2a3c001239a2f345ea8bbb029e2dac364816702c61a345e7868f23da2fa42a3927301d62ef402f9244a4e74914032805f178a0a0c5de524582ca058c4858415178222de2a481468a8f00cc33288b7207641e486892290f46121c5e18be50d02151a8f6c6a50ac947360a7800106aa05941a18167210a09543958be10d9219fc37d84a916d71cd45e845d980021a040cd86c902ca16e41a885c702ce176423780230d4e012432e85650a7e2dac3a65137a05a308a6adc4a92381320660a8c811d621cac02b80531ab6327c95b8c38a1f743ec35486a5193d43ee6ad86ad1935352e02c841499bb33642b28cdc9a4715945f44b458d9243fa465c635031117661ec83db08dd105e6528cad035b19fc5b2414f882e32d446585d9196200041aa8343029e2d145e38439087610cc6528cad1952013402584a904aa30f40d68c4d8c961bea5a2c041194a10d494d8cac83d705940b18569028d053e20b8cb511961e840128cb117f2172c2dc814f008200fc01e929b194a31a461e8cad09760c0424688b3101206ac08380871669053e20b8cb511961e842ec8025196200045e3814f010607ac65047a18cca199c652804d18d107ae40c9079207600946268cc3168a1e8465281eb009230f427a8cbf0e820b543ba41eb804a31a40f5804e8f430094026804b18d230f40d582bb057e1e8465f4b45a0f240ec012851907d632940268c69168a06aa626c819207600943d18cbf16d6146429883eb19492dae3e58355068641fc38081b904a9053e0b2816300b2015c02a8ca9190631542b4814f060632822ecc8cb004a32c420b8cb517f200040b1865f0c8219fc340867d194a2dac5e3804f0872313428c83eb1166207c650808300ae01542ec4c4d996a2f1c21c8c69189a217c0f54c4da2c222c49038cad0106016402a8ca91d2e31525b5ccbf18d232941a185b906a2171c01e8c3d0a8a0b9428d82bf1575232e65888cb253632c25b4c16502ce196489b4b678cfe11545b2c4a908052d162998531187a0afc65f48cb882e059c0b288cb0046066c0ce8163112a0822465ccad082e32d45fc80010b960d541a185b907b20f6c3238655194a12ec21a848d145211b437d825503f2328220bcbf90b9605942dc8167082e232c01183d9194a2d1465684bb16b312344c54b45882e209400086c51961232e20b8825000232c43628cb106860d540cd82550cae105c00086750b9616e446588f189761bea465c19b18d20d0c1a8873b08b630f48f08531197e0b9415f896e904b05940b391cc882f105c65845d998aa4914641447d8f961bf220bc417194a2fe41aa834b08fa1a7435186a11976320c1438ca9104a17645e3482580ca059c0b1842d23ee232a23ec417194a00940008bf906aa0d0c23e803d00922f1c12a8c69104a32ec4788b1f8d8a32b2478c437240a481c65488b31206207c62a80550105209633a85cb0b721b2487d86fb08c212ea23ec417000219d423e86c921f6) (ReplayFast.packedGroup 6 0xd0c2dc816718a22fdc02b873b0a8e12ec23e8083102e1c7c45a8d11181d27de04190fd11691cee62880e31806071c21b8bfd180a1cec48189f698a3071c8f98c509aaf000433a835502ca0d0c0b38d1098a3053c07181c7000219d41ed85cb06aa05941a185b902ce151c25d8c511a231b2437d825503364142628c02718a2015c04188170e3e22d48d68d3298a32c740b3816507b6066c0118049187730ec0a88c531206324258ec027163a32346448c67175f022c8199206963b009c02b80831032205c83c871f116a31f40458cf28a8f42040e3c0e3028e053c0b2816718122f6468c8c95175e015c013848d086e020c40c881720761c7c86886371232072495c8c2c81c7051c0a780e3038e302469e8bd9004e2c746288d57192a015c45a886510d641e48b08083084e151c6168d11104a012c0248ceb011631e26abc3db02ca059c0ce86af0046012c0248ceb18f2022c42f9161257a344685291fa98a32c740a381c702ca059c6288d11210a4aba688c14f028e071c5ec8b1d01c631442a38c09185a34f46248ceb1a22416464a4d1187a202340298027032a22d44328d2b100242640768c5e98a311246954b1d828e071c07183550696341c9558b1c986f0594024920296bf314462f4b1d828e071c5ec80e31a7a30240a7816702c630dc0ce8b1d19d610b46884b1d829e3024000835502ca0d0c0b383d90cfe4214254802304aa012c58e8b5f1a55344674980eb18592d7e22a9272963b312463c8231032601641e9802706860d446a082e50ce20afc8c98b5f163a040c42b80ab0ff930de0718147038e34f43498bd900b2053c604802702ca059c64a8267039221ac8b08083085a2ebe675908504152c6e5fb8c9b19163a4c60e41c781c640b40a7835506960a2c0b381650686071c12a819b0362079c01192a512d927d641286be8b1b0a1c4fa447d804e00b45fe41c781c60d541a592ab01c600042c681c708fa2c6c33a814f13ea47ac9528aa120e2462c8984b1b800216342e590450d8122de45b8297052a2a22360c163031111f6000858d0cea038c0a7835502ca0d2c2dc85c702ce1bec32a86570c96008c23e86c10d8a14f40f881fb050e013c4fa92a516360ca408d4b1b829e22de5418299153d1b06000847d02ce059433a86fb0caa195c01180250c9616340e380e306aa0d2c36081e700920a1c35f842708c2112c4fa8b1b1032205c81d90cf175e22dc6734baf9a22355c7ee8c369637020c02c8cc8916f13d462346c1800216e41a1847d02ce059433a86fb0caa195c011858d06a2171c02782df116e118436048b780021de633a86fb0c961afa360c53d023511f623e80008b1b19d425486fb0c961de20e3c14f01c600045dd8bcd20522f8433a8bc3116e163424386fb0d82071c3ffc1f11795071e5e186730462064c1e88be1175e0d540ad834b02c62f1414382670d2a022c5a08b1b10ae216c055871f1202220c14d87ff038e0aac1c38363211122de5e186890d461a845e28bcf04ce019404588a70391163604586730066217c45891f121a1038e0a780010d9222dc640858d0cea4704243916503ce038c5dd8bc3179a08c4045803110b620a406592b71779038e00086c90cea45940f3869d1d3647c407151319a0610b46734e9b8056009c5fa40e382ce058c000867523821b248b280e303ce121c640814f1d3601648988c6d17fa08c40418c231032209c06551319d36016400086c90cea47048b281e7090e44c42308083103240ec868867318ed44c60008ee78cea431274dc0010cea470424386c920e61a746408cdf17fe3a6c45990d10ce646746374e9b903e3a6c8fd89f51849163600088b71902051c0a78c0917b233ac013858d18f2022c339885f22c23b9c7dd91fb00ae30b495b8c949dcf109c21683e91a0d16365ec86810b1a44c434486a70d523b9c64a8083102e40b484651318d9244c48ca8053256e30b28cac6812382121c36486f9190233ac04188192076434433787cb1a81423638f8919185922de0008147029e0d541a18255211a465460482290d02163469580270d1a341c02c88b70d1220940248c4902a2020c62f8817034a433c2a48d4a916f1a346838027245a350c34b805902ca058c0418817219e242c6a588b718bd48b63468d07245a0eac3ef862f0ff148b602c8027010646ec40d826111060a6a8cec1e722614656000834306aa09540f386c922cb1a74898c35506964652846c14706860d5412a8bd9205307ec5e5458d82ce0594842842707d216348628bd88b1b109c2c6842d218a341a2c6c427218a33aa0a3c00106aa05941a18167028e1634814908d210a0954640508d884e0fa48318439086613e2831cbcf08562f32814c0010b1a1b240a38427029e0d540b2834306a2171c0b38c7f07b219fc842825520522eec5e18bd1046200c4914842f10b62f3c5ea88290d4e22b48988bbd0ace032c4b184870cba0ffc37f87610e9940a61a1835502ce05940a38c7f210a09542c68427029e058c21d84331a2a300c8b2813519fe064c1189229115a44c442b8c270ad22594535808d00a6423462d4c7f98fe10e421d8ce298ff2f4421a8bcc8cc30544622458d828e109c0a7858d248a10cc2ec86b3255d16360a3814f0b1a1cac5f0458d82ce0594842814f08721cac679454786aa0d2c0b3816301d6))))) (q (q (q (ReplayFast.packedGroup 6 0x984073414f9fc62a82071c0e302c6232a0a3cce71a5610ac68140eb8cfe010422c8b6481c7038c075814703de332a0a3c5cb0b72038c075819d140a12ec0a7835502ca0d0c1a8816711e207cc0f781e504aa28041ed8023007a021c16e8a03137210d40a38c4314a2041c54249b999d626e463c4a018e6a33ac63c8d07091a00cc1188673219610a44f2d03321a123c607180eb03de2fea41acc03046204d20a3c8f117f903ae81680ea820b172c2e085b90b8e2ffc1188c7081d70d0c1aa814704aa03ac071814f00020d2c1428835020a4a940e384e3046226dc914885f11622794180929693cb258c50249b7985a099464a44e398ce099460d41c78d92468a082c14f106a0d2c1aa8285038e0d0c0a3825501c6041432889e5136e08c40588c6f14020c7c866410581d60d2c1aa8285038e038c2e581650b72059c50284bb020a138c0114a0582ca059c1ec8041004520d61a58355050a071c07580e3029e2ffc5fb8bed04ca0f6c0b2816709c625a401144e38b9616e402084bb15462a9427180871541071e075814f06aa0d2c8168285038e2fdc5f684c721f1071e1a58355205a0a142e581c70686051c12a80eb01c6053c2dc8a05144e12ec5038835137308c44dc483598ce20d460d869b098e023413291de944f0d2c1aa828502ca059c02088250046195c4b4871b254928160b281670852281c02088250046195c38d92a513ca28141188de8940f31b46118c890462131c1328b5a94072b9452d80b1151516361aa834b0b1923c61188c6c838f19541a18355028e095400086470b9616e41ec88f0828f03ac071814f0002172c1aa8165069616e40b3819b210a00fc25d8825004604148168285028e071c8dd92a4838f280c503848d098e308a0a3cbf717da131c1328a06820b0f6c5ff8b5919bd03ae8168c8d1806038c0a7835502ca0d0c1a58167050a309c132896d12d2008c01f8255026a08c454140e3829e0d541a5816702c6038c0e38a2719fe041468f8bf5050e32340758267184e134c552410580021b240a7814701c6071c082869d0e360d541a589e717eb053c0a380e3038e041451381f119952cd634d90ee947f44dc66f4a27944e2cd45fa84e7147d2fd60b281671d36421423e4a3f966a071c51f8bff0862000487786890d261a5c6078565182928fe0a7814701c6071c0828a27091a2fd424380010cea053c1aa81650686059c39684f119e61b2434e91a50e2e1bdc12a87eb033628fc8284bf5966a009c0a780e3144e121c0a381c7020a00041aa81650686059c8428255234a1cb42778c7d1a1e016487786371f752cd65138487029e051c07181c7020a00041aa81650686059c5dd848d179a421412a91a50e75289e000814f028e038c0e381050b9605942dc8167144e2cd45e1908509761cec34e819b0cea2fd436487170dee0d442e384ed0f9615943f5874d146a19725fad1a502ce05940cd8a2d20a12cd6513834306aa068c12a8bbb029e08c40e38bcf166a2f842628a8e966b0d0c1aa81a304aa053c000814701c6071c08286750d3a469486686bf08b62f52513c001029e051c07181c7020a19d4513842708621cb48628d0e944f053c0718147038e04145138bff00b205940b38b3517ea421423e8bfd0106206481d90d10c6e4a8c8774b3580b2000433a814f06aa0d0c0d1802b04aa020c40c88172076433c9048bfd0e5a303c8d28d1117ee411c9464a27829e051c07181c7020a00042e58355068616e40138b3503462ebc12a8a270976337c8d2920519e5289e5138b3506860d540d18255151a0f641a18355034609540b28167252a0d0c1aa81a304aa0fcc5454b35829e038c0a381c7020a00042e58355068617042dc85c7166a09546388059004e19d4902808318fa205c8d290cf21012cd60a780e3028e071c0828b3520b307ec6644b35804e016487680e3029e051c0e38b350209321e2e583550b820d2c2dc85c702ce058c1439292966b079c0fd8c87208e40b46104a27829e038c0008147038e04141188a271032205c867905903f62cd466450598b9617042dc85c718e231ac0f89058a1034334688905998ce411c9564d1187b21a740b28167033a008c1f986be966b481481d8229004e172c0b285c10b72171c0b390850976469467990d10c6e43bc2638a29a05a30d2513c14f01c6051c0e381050ac2016402b8c8b03e233222a3cc7d03f63362082c5cb02ca16e40b38c0917b23464683802708620f4c02c85471a2208c463c819b210a12ec2368ceb166a289c51480a90046012462481051aaf20640414105a076200408283e69a2330245ec8d191a0e151c02c8431004e020c40c882701964af22a3c0590862009c0b28167091a33ac8428c791f7618dc27390ee838f051c0e3854717b234440b3816507b60674011804b1892054462f91851a5534460a7814701c6151c5ec81c719d6059c0b283db033a008c0128c091a322ebc63c81e319a52ebe21b8bae8a8f071c071800106aa0d0c33a85470d92079c12a86fb233e43322a3c1c703e2151a628cce7086e34522a3c0e31996053c3968cd8838f038c0e383db0b9605942dc81670a8e314484284bb1aad314600081c70a8e1b2407186750b960d541a185b904aa467c47845478a8e038c5e8814f0e771cb45f04547829e038c0e380010cea0f6c2e5835502ca) (ReplayFast.packedGroup 6 0x1dc028800700fa00041078661117230dc5d18cbb194a320c60f8cb517f210e48fb4ba3974634bc619872b185934be4dc88170e3e335c48d92111a79335e64a8c578e56326a61bc44119dd2e8e000842719de335c21c8c57186e0544621466180fa038c03c820f069601cc1aa828500ee001c6978ba3084e01f40008cd7087631fc62d91b11a2a14cc3304cd798be30dc0a88c48974701cc03b807900a2335c6048c5f185a32544db8ba299af001c028807900ee01cc097816319ae4a945368aa1154a106c5548d390252306269cc9b90992205c8e68c9a825f309c62d8c03191a26e4013808d04ca04ba4dcc08323f626e2697c34b01c601cc1aa8079050a01dc0008c83183e32d45fc8c55195a009c21d91f923f632ec40b86c90d4e1c7c8b48cc31a3b1f7c38c4d0ba0961f1a677c4a91bc5335e45c8000997332341328c2699332c6c6414c7b8f2a0c82631c4b1222930c60b281670caa195c0114b798b8204842e3858306960d541428cad183e32a46418cbb19862f04138854f16f13036352871a97bb109c0414bb584c21c7c0e44ba3804e47ec046812f825e205a5b8d0fd0389229e45390ca940b00e44f7d209116620248654001800227bc68e4a0386aa0d0c0b380bf0186011412b481f82ca059c0ce8079004507b622290c4800307b40008c0d09c20d541a1881f04ed225601d80be903f058c8b38cd68a13058c44a43018ce600e487a90ca84ef095c2e585b902ce030c05e8047097107b62848d3919ae07d439a8cb88003029c5028c31140607b40008c9883db07b413b85091a7109de5b88bdd004e015c0418817219e1c7c40c903b03da2814618816502ce1a4418081cb19de4214039806f1a16466c63141ed96e22f740138a05176a056c63d81ed1a7210ec13b8c9900ae1ca40418eb1174509de5028c31014e00060b3816300e2000413b80e083db31ec0f68cef14060d54053834304ba207a501cb711b6a2f7240fc4e10b9616e405384bf1406116c69741ed96e22f740138437175e481c65c88b303da207c7258c9896e328148148c30940b13842e585b9014e12fc0b281671aa22f745b884c9098e351c68583db0d4e01b4502906919de12340438987004528160368041140a111c324840296e335445ee84e10b9616e405384bf06aa0d0c7bc8cef16e209746f1845d1a5d3de62468af29aa313842e585b9014e12fc1aa83431aa23de4071825b00f242046854f7999ae07a46a8cdb523f643f46a84db5886210ec21b8d0b1a72467c6774d51811a014c64c863d1a8e3544631802723f6205c0978265197236d48a88d390402335a6dac26105d20bc48bf8f789aa332640138053214a47ec40c88172076433c8238d0b1aa21c7c0e582e92139354631b86910d3234e46a88e53088a36d467750a5886210ec6858d39120634ba84ec817219e05940b190471a1601dc0a2463d84e21a54264909c825f06548da871f03920714069863d025e1ff2844c265154542062638b70a0c7181c0bb5033886243ca814c06720593f8e6568d1f116a323274ec5e306e21f1a727ccad098a32a26f4cfd10761348e65a84331951344621c8ce697eb30b42178c2497d32d945e0c4c9098e343a5ddc4c9181d2dc652f8a8f01622bca5b2c5cb0b8216e42e38c27186a13146124b5782523172503c165231923c60b181868353181c8c88fcd217100c6503902901c600c45de807116ae01445ee8bbb00e62f3c5e2869b178606a442b871f11e12d5e50380e300622ef40398071178a01bc5e3835506962d945f0828704ce1cb45ab8bd10d3e1b145ea4b65940e1a7433a80e300622ef40378bc100e22f140398bcf0d7e109c4868d22940f038c0188bbd1776281c130873a940f2ef40388bc717b2281c1074b5797822f145e785c106960d442e38be90642160c2a782f116e1281e5de8071178a01440398bcf0d3607243988bdd10ca41e49148bc30d02001c0b18a070452474c0df4a07977a01c45e2805100e62f3c34d81c910ce220c14d87350756421c5e8473b82c6039a018cbc701c600c45e78079178a09941a580c906aa0a145dd83430e76096c5ee823515051cee0188bcf140e1a845e380e300f20d2c0648355050a2d5c22591bb0e762f425abca070cea00c48d38bce940f038c0188bcf178e01e41a580c906aa0a145ec873117ba1cac5f088b98d4e46ea018c0e302c62d9403a8bc103aa2d5c5b28bc7117209a45f086a904c22f5420483d317760234071800706aa0d0c1a8803103c6079c5ec8a070d0e2d9c22a91e1231e096c29982e1037d281e2048bcd20c6281a018c0e300ea2f045dd8bc700a2001c5e1823100622fd45df8bcb02ca07c408c8bd90a3214cc831909b17992fd6018819301da1ff442b92290ffe2f625acc489112d22e65ea929b01c62d9445c81db00ea2f040b18b5797a2131c5a0ce9d14f122e65ac80e316ca01d45e08bbb011a01440b18b4101ae456445c8b5717c21a4c8a58b4896af2d9435491bb178e2eec1aa834304b62f7411a8b5a96832f5431881630316038c5b280751782134c5f086a917762f1c1aa834302c646ec12d8bdd046a2d040938b57064e2f2a5b2cbd501922f1c1aa834b178a0a141328163031218c45accbd1144f131c5524a07a376393c5ee4a0182c6486c60249b982ca00a474d920317dd23c60b181c91197)) (q (ReplayFast.packedGroup 6 0x32240cd891b004601cc33048cb82ca059c02880570046066c63348b381ae0f6c40f807d0346082a2ecd11500f5134606b83db00f601f40008167004a00b40158029103e056c25b91bf018a110c1288c7682b731b4621868104a206fc169820e81af01ec06b85d902b600940168735119600020adc07d0002059c0ad8735017e318c05e89050452094445984d1023d24162438e930e751ece02887b29013094405e415b8002001c0ad80c3090e202481d8e930e6a1cea0adc045008e001c05385cb0b8216e42e38229101240ec83c890518e2056c63648099aae1ece0b3816300b2015c02992b48327042c0d5415b8cca0f440ad80590d1e020c8778817219e105448c87b30f6a2ecc0c989008bb300040b38ca900b214240418819207641e42ec868b018a011c02187a1194a30f41f584f50a3241fc65f468b890e12c425b8cad218632922ecc001045209444828c688a13059c28444d19012241206bc07b01ae1a2c2ec80a70002056c0b380590d1e43bc0418819102e40ec83c90cf082a1cac5db89b9123233cc26884b7120a08a406249198bfa199439a891921a126e65db85fd014e056c023804519e631f433292090e6a246623b92169197445439dc4b1096e338a345c001004a00b4015872b09a3059c67984d118f919860b38c2309a2306a06bc0d700f600040b381310d1614260128508826301c481640d786aa0d2c14380d700ae04c46548cbb126e1cec60f4509805a00ac6528c6909a312dc255c251018909ae003902c8263035c02b835506960a1c03d80a702b61cac5db8131000e0094022808318fa09ac64341318002318c3958d0f0b9617042dc85c702c6347c6ec80e71869035e62b8c8280f7038c03d807101ae04c466b8c828263038c03d807101ae00043308131095613440138de117f1134634880e300a2020c40b871f227a13441338ca90e1643ba268cd330a123362255c0e300a232d46048c951a7a009c4fb413181c6001c64081311aa2341a098c4331231035e33080e3000e000406b81311902351c48c8d06826301ec00086c901c601bc038866100a213440988bff191631640138083102e1c7c89e916904c23034689413181c60144330807b00e201bc00086c901ae13440038a010d1e03240b18027010643bc40c88170e3e433c0988c53119644f2098c68f082a17f41e984e100021b24381815b121615344dc913d1d9609840988c0d177234dc2558b6719f526e6381800121f6159464f44d19a0e302464a8c5f004e1a6c48680831a86205c5da8c0c81af000436480e300f601bc038866109a226e406b8d07192a317c4868c0d1a85035e330807b09a2038c028800701ae21ac8b0808308fa009c0148bef140e301206bc66100f613444dc80010d92038c0378071181a035c6458c5922d2344a06bc0e300f601bc038805101ae009c0418817219e2f0439a8c8d18b624346934bc198aa242c66149b981c601c402882611372341c6458cff178244f24dcc0e300a226e46048c95004e1a6c8fa49b981c601444dc8bc1227a1cd46414bc181c6014443591610106009c39a8bf89373300c6468027253244f2268d0331a3210cc67f40d798122fcc5fb8c150866243203dc66101c601440008d2300f6341c6548c2517fe023448c91fb102e1c7c8da88311916134406b82691372343a5d8cd1d16370d442e387cb0e9913466128ca917fe000448c91fb102e1c7c4188c8b01c6014426889b981c63de400049198876246467f44d197fe30940008d0f178233fc48c91f709a22c6a48cc427087233bc66f44d183c6332203dc0011a461a0433080e300a2001c48c84330d1e01ec2688027010643bc40b90cf1762307c4dc872b186526e603a8c190e0626e25d8c0e300ea000426989b91ef231924dcc0511216070487d800103c63372268c68f086600040ad8bb117da26e440c88172076433c2098415099a13442638c0518062d9c23e921d17f926e64dc8bfa80f710cc0718007000201ec23e802717f22fb45fb8dd918062d9c602407b80fa038c03d868f086601440b18083102e1c7c86784150a9240a482d8c1c987331d461c502988661a3c07180510106205c86784150a921c7c40c903b06960d54142807d00f6001c0b18fdd2052320c82dd05b1d9540a6347843321de131c000883116363234364871b21f61e8c64e8c910f962d9c37b8c89090e3a4e33290d09233038c0288007000232d46048c2d004e354404188170e3e3a4c62f8075192a1a6c48c4e93996a30b460480e30cc201f40908e9300f534763648d1c9d2700040038d511d2634f47bcc6a90d9236d60e8871a9a471984071805100020d541a58e9b1902020c40c90791b6a348c758c1d1050936d66838ca9020a24146374d2381c601f410581d900a23a6c00086611902020c40b90cf1a4636d469c868b1d6237863958c0e9b6b46ec0004d2381c601f410581d900ea014474d80010cc232040418817219e206483c8015196a31e46048c2d18be022c7dd8e93121633ac3388d3d1a8637846a04c81a206038c0038d23190210cc6a8cd4708623462640cd07087610e467f8cdf190217626a3c433085a34ac5b38cea9a73306c7ee8c7c8d17348c6548c1f196a32ec3458d2f89a643ba330c0e300fa01e4330820a97471a5445a81c904e2307a330c34b01c601cc1aa8079050a) (q (ReplayFast.packedGroup 6 0x1634656800101ae14dc6548417098e43bc3498565197504c603d8cb1034a116c652802d0b1a32b400080d70a6e32a420b805906aa0d2c5b48c310106205c38f90cf1fda320c0988c1f1fba131c65d84110e3615240c0879e834b01ec658845b194a00b42c6800101ae14dc654841719861a5c0d28cbb1233393c87741a58a6e32a402c800101ae105c658858d195a01ec22d8ca5005a24140d28cc30d2e1b2487784c70e360a0c60f41a599861a5c0b281631906243462a81a50a9210540a288bd05d221b4765490599861a5c02c808321de205c26390cf183e01bc5e048b98d3a15922c6c07b0b1a1184658458d800201ec06b81ad194a00b429b8ca9082e01641aa834b02c6163424380831032205c81d90cf1dce482465d8c691fba079c60f86c5850e039a2c6cebf196106b622b81ac882f109c2168431082d14de658858d084e14dc0398c1f07b6035c40f8c8300ae01ec35080011dce32ec3628bf9011a18f458f46c58d42470c6528437163d163629b8073183e0f6c06b881f1906015c03d80011962113c7738cbb23ee2fe428491f88a6f0f6c06b881f00f61a84000816502ce008c1358cb119060d2c1a885371206113c661832118aa0bc450a426b8cea47c206bc07b0002001c071804701ae3294135842d086e32a46568cb10d421b12135c0d700f609ac0f88ca084d7035c1358ca9000e038c012807b0002320c2c68cbb23f2198460f458d8d42001c071800d001e19d4364891884d7001c07180d7001a003c000807b0cea016465081f11236320c65d858d126e307a06bc02500f6000406b88b9120a09ac4dc81f11992336461086931a5d279e40c881720f2433c20986370d26432c63e49b9800e1984071490580f622e4351800701c6003c00086750d92241487f48b99172035c00380e3001a003c000807b0cea246c00380e3008e3224645842d004a326c2c686931a5e307245cc0d7000e038c023807b0002070402b88b9226226e42c692a513ce205c38f88b503921a6c68749e7804a020a4dcc00701c600340078675123522e606b800701c60034007800100f619d413581eb1172246e364869d12331974482c4f51197159458d48b983820094003858d0d1a30946138ea118651a3602b81c10106205c38f90cf116a3f8c8238d0e83d7001c071846103d509ae00380e3008e109c0f5826b085a10dc67f426b99be10c467141eb896213f206bc00701c601ec000826b03d646b43508043008e001c06b804718a2015c02280250002020c40c881720761c7c45a868d21a231dc6998487060208a48d2468d808a000431b8673039231f4130800d001e19d4364865d176213d637b80bb0df1035e06b8c4284d701ec13584f503e2333a345c10b0212295227cc00720e113d600391ac84d701ec00380e3008630ea0f5c6a10cea064e22586be81af4a3c673407b80fa000403d80d7084e46fc0c98433087231fc6888cdf1166001c02192908327035c03d8001084e46fc67584371a32318c695842d1a0e001c0218c4902a207ac62f40d780f6035c65a84f919d600b40c98c950d1a341c27a869b00ae020c135908d102d13d606b8193192a015c03d84f919d600b403e80010d16020c63c88190d0209440df903b041e0b4c16a8c4909ea3502346c0d70326325402b807b196a13e4675802d0002059c346800700e61a2c616808318f2206440b825120761c7c06291990f43121c878468d87b6035c03d816502ce1a3463c873b83360114011468d80f6064c06b8c9500ae13e4675802d0106206483c903b0ce61a2c1f581ab0086042c624419381ae01ec0b1868d07b6207c0c98cd300aa2d7a0c9c0d700f613e4675868d07b6207c0228c790ce6010c6248079005a020c40c903b20f2064c1f5468d8002059c683868d18f2094402280bc8d1b016427c8ceb0d16010c624867300b200b400081630106206440b8cd3207641e486783eb09ea06ac28c8d41057619f43ba87411a86242c5af468b89f233ac2ecc673005a059c0418301103208a481d8ea689f30004268c04702b712dc88a40d780f601f4000816701ae0f6c26884f9004a00b40158029103e1cec0ad80c51196094408f44f989a2035c03d868b0d1a176445c868d07b6102440f804709f2338a2ecc07b01ae1a2c1ed87a1103e011c02185d88f4301ec06b84d10d161a3400087a11196347c3958cac8f43322481680570f42020a465c67f243d1e8665292a50f411a36000873b000e4452345c4d101ae01ec000868d0d16001c028807318c632b44658c8c8d171a3406b88b90d15232e6139299123522e600083550696279c45c468b8d1a134403d807d0d1632b44598045041522ce63180008d1740b4952868b00a6020c3d0c8170e3e44f466b468b8e561a2a346c07b01ae0f6c40f804300f213443d08c3d188a1cac627868d188d1e8606b807b0cca13443d08819207641e41f5807907b6207c022866503251e86357807902ce020c0a880530f424adc345872b239e31523d0c0531d2e309a345c5cb0b8216e42e38a2889a31cd42684193832627c22ecc1631886054495444d180f613442ec8007008e01140218c69194a1e8461e8661183e014c0418819207641e40c983ea8cc3058c88845d989a2035c1ed807b000205940b3881f0bb2121c25b88b31196020c40c881720761c7c34590c318da) (ReplayFast.packedGroup 6 0x146c4588be50cfa1f2c0974193810a038a08fccb91959020e03d811f08ce116c5e68bcf178e118421380010cea064c5e280830d921a740d281fb178600e40d68857115604c46ad9208835b1a6c032871f2219069603d84671795064e03d811f08ce1ffa097c0390ce648241f584870a32160208fc0010cea47ac0008ee7000219d403d835506960a1c08f812f000e01440c98067254a06940d681eb86aa0d0c54181fd04a906b60fe8aa5154213ac94d8834834b0004097800700f619d408f80510326318c8df806702b7056c2e585c10b72171c64d8cf31a3e343c8d58c3482b74a941aa834b050e056a0c9c07b0002059c0188be1178a46fc45a8bcd010621942589079018a08a41288bc3026300e433990ca825f01ec0008675023e038c8df812f007607ac041412f800219d44fa411f86aa0d2c1438bc71952320c20b80d701c600ec4fa40d79952019465d816300ce01a460f8ba318aa134c138886b229e2d22041cbcf17a22f845e68bc508523a8203dc001010601ec06b86a304d5035e000807b0106109c773800101ae020c08f807b034a06b4098812f04ce064a0d6cc8b085a10c46448b671919069689881ad2565064e00080d70106047c097835506960a1c94d815b82c6039c5528be916ca134c67f412f9a1e10b42188cf31a3e2d9c699411f80f6020c00086750d4247c2045c0730cc1020e000807b0cea04bc04186a10325020e000807b01ae04bc0d281ad023e04c433a8cdf1166038c00b801500a2020c40c881720761c7c0458071191622d468786c90d3a1c5c32e871b0a6e098437b87a10391022e2e0811f0b72172c2e3800100f6035c09781ad19be22cc5ff8131034a038c0288083103241e40458c71102e1c7c2088d0f1746079c645412f823e04c41378cff0d1a09bc08f800100f604bc0ad81e718de1a8c0ce80d70cea1b241808cdf07b212dc32e85470ded0c063d985d882b7047c137807b20b209bc08f8c8b00ae04bc06b800118de17640ad8cde84df04bc180866107b6035c40f826f00ae014c60e426f86960f6c06b881f06aa0a14098816702ca0c04011819b186204bc03d800123861a8438d826e860304bc03d800123860f6c06b881f02620d541a5816700a201cc1428301254a09bc12881fb018a121c663802d0106206440b903b0e3e0f9c23e851920fd11f601690d10c6e19bc0e48c9c86031a848dd426f84de1cb46718fe3005a4a62137c16718fa33cc0158301010608a440c80c52076482a097c11f0262035c000807b0cea0d541a580e3002e04bc2b2847d103e01cc858826f050a440c8d292a5163a2a945dd8bec88fb035c098811f01c604bc2b28051002a005c000807b0cea2ffc0138083102e1c7c23e8071191622d468786c90d3a1b1223ec355069630942088d0f17d20a2c743426f81ae04c408f80e3025e15940288017000201ec33a83550696207c03b807321620a1423e8083103207ec5fd835106960c5c0b188b91912314c60e83d1091a02344c28a7704de2b2245cccc718421234844412f80a2005c67f881f00ee01cc0978cca8acb433403d8565233e047c098807b00023b9c3464565a19a038c028811f026201ec000844517fe009c04188170e3e1a3434e841100e201bc6458c590aca46bc689468d8e5a343a08fc07b023e009c3468e9b03f62fea346c00101ae047c015802d0d1a056c63646c58e2e1bdc29b865c8d1b000406b84ab82ce20220d2c02b005a059c0d6847d18da12c4255411f81ae00040d28c63023e069402c84090262035c03d868d03ce1b140418817219e34e445c8b6517d23f7468f48b980b2020c40c903b0002059c87789e70d2608a40628487096e482467946c582c601c4888468d86aa0d2c0b1828701ce105c20490ef16ca2fa43468c8c823f0694000807b0cea1b2434e86c50dee1be424384b1096e08a4128811f000212dc258869d0d921c6c13088cb03a222e2465c001096e01640418301102e322438f8522823f016403e811f18da020c40c881720761c7c868863721de131c38d8c1b04c20a0c2918c668d8b00040d280d70d8922e602c8083103241e420490cb060218dc6718a3f21dd1b160b380bf0b1f1bd405e458d802e442a2a3c69d119514de3ef8b1a834b038c000807b034a104403780710d3a1b2402c8083102e433c38f871b0e2e09842918c5312161f7c64f44118d3a1b241aa834b218e1a743648db501c506962088059026201ec0d285370c6e1a4c6078fbb0a8d14de2e585c10b72171c8778537186a131c68f84611a6514de26284d3184e118461541a580b2020c40b871f01c601c40d28537098a22d46468461192114de02c8083102e433c0718071082e1054037871f1936163c63244178d261a6c64d4411800201ec77380590106205c38f81310cea10448f5840919324a94291441181c60d541a5816300e21b120d2cb3521de1a4c64d413181ae01ec00085371952105c2c68cad034a104465d813101c622e44824131800204c40d280d70a6e32a420b91bf194a14260008167017e02f4243822904a231a433989ee882300040d2858d01ae14dc65484170d2624620d2c0270a122fe2098c58d195a000406b85371952105c03d8cb108b6329401681310d3e2414412413180f632c422d8ca506aa0d2c0b181a50262104460f80710d8a15940004411805a)))) (q (q (ReplayFast.packedGroup 6 0xdc45ff816c97a3037c5e84c038f2a0c6a3aac7570ea92ffe80b8e8a908f21dc4234bfd819209ba5fdc3ef24e92fe63b782e097ef181485c4bf5870e37a42554bf387663f440bb4bef8d92095a5f6c379069e0b2412a492392462494038826e97d319048ec4be59d46249403a818297c304b40aa40db869e0d041aa80da97b30d3c1a082de97a303740114bcf81be07441474bcd85621d325e5c2af00452f1e1bc8fe9201a0ac432e4bc58bd60fbc4f8853c90fb3acc1c8887c89c701ac2714bc38eae1ea25e0c35b044e17325dfc74f05c92ef641d8156963b1e4c58e4bbb83a2037c144422788fe12041134bb984420a3a5dbc3a70f721e4c3c680dba01a036c1ad4bb5808a45025d9c8a11fa60c025d8c3831ffe0c025d7cffd07692e8e158835a96f31914320879e936f26dc1724b7780ea24925b5c21d01c92da68928b6900e611c25b4c06722492d96023840696bf00640a54b57896213fa5a6c06704dd2d26239846900da413259ac61307521fa258fc7150cb92c763c6865c9637143429e4aeb843e480251fc3831ffd28a640983b0944f3a2c080874f0a8528561c38176940f1c4c9004a0587420d6a500c13313ef18040ba49f5928e204c1da49f18b8612e24f7c6e12491279e0db821093731c0c13949b7869e09724c2c2ad1d2124f60d782108a4b1ec4292463d80ba18f249bc36d250d246e1c991e2923317d47f941ed8cf207b2485c02b175d2416272926c82e718040b948e98c0e3b02473c3691c8d23461bc8fb6919700e484d47b580ba4662363c7b50d8d22e63da88e891671ed44734219832e0862330c29d0cc120d61b685d88b03181c2c04509871e142217dc37105f5148e032852280c70a44031481f8bb64862404c04b232d1ffe1ed906684d71a041354193859a064a3d9c3db103d1e8622f916c8e770134763468d872a3f3c7e5868c8d8b484c85183b68d1b181c2c081750ef604842be4661874e1c540e990208c6f174c278861c8bb3178494545b98bae0da430d903924f907560ea8067041516061ca87da8acb0dc42f188431fa605b47d18e8a8a8f176c084837102d914de0e791388a1317fc46844f98bfe0e243bf92530769138e033828889a717d42eb861a89a3301c60285cc89571804094817488fb0a5c49e445d871e2d3222ac61b21461f6a0c0c39f0301105e1a7833f035e095a208c2870516026479343eb86f235cc16f430186ca35aa17dc5e302dd0be6038912884df0ea46ef426b808a09440df41eb894212cc2e641ad85f60ccc17c419381ea46a20adc0572279051e034908a823f05940b3873a820b159c3ce40eb8d92035e3538716810718bc3f9407b800e41a2018c07b0062020c5ea408b9a06339c2148d1481070fac000816502ce035c0718c63222a12dc041819d00460f6c0f981928107035c07181632222035c07183eb000212ac0418427222a12dc0d6816706aa05941a582850116138c4b4896d0045022e041842700020fac06b80e318c612ac88a8487096e059c05e8229035a022c0a7845304d633aa06bc085010700c465880310106038c1a5806b06aa019c142810501ae01b42e085c700d215ec0008163136e03ac5758c5304ca3062075c14701d6047c2178d02820b01b42e085c700d215ec0b18aa916ae29b206bc08301c601b42e085c7006201a42bd80011dce035c0fe810481af0d2c035835500ce0a140368ca91906105c06b410581c601b4033834b00d60d5414292a503d62a845548aa508160412041c3eb006200042e085c718c612ac8df8083104a01b4035806700d215ec05a808b028e1a7434f815b16f23172045c167017a08a488a8487000212ac0d6814f0601020e00083eb237e020c0458088832744540008167017a08a424384ab0062051c0d6826f18f233ac0a7c6731409022e1f591150002059c05e86ed0956318c018806d00d6019c0a3929f02b606b2041c3eb000246fc63181f3040a18ec0c98ee700ce056c65040318062020c0368451032500c6041807b178e00c4224844f17a21cd45ec4031811601ec0188001237e020c0978bd9253631fa097c675234d022e03d8031010600040978bd9011613e45de929b17a22f1c1ed83550696207c5e2828504ca3b9c5f084c916ed04be03d929b029d020e94d812f00f6020c0a7cb6b178d04be09781932536020c0978411029e1cd467f414f825e020c94d8411069601ac1aa8067050a17042e58069000216e42e3814f184e307460c842f1d42243461c8c34829f04bc041929b08220d2c035835500ce0a14034805102c6053c1e98001085610bc6718c8d18b619fc87091bf032a20c42998c0310ca3ad4622441180ce32a46568c1f085e439a041d29b0106341c03d8bd9196a04bc1aa834b1a32064c035806708222fd414289b7144d064e8ea80e2825f020c0b28167084e04bc22e846307d6064c65a8d071a32104422a8c95033a008c8168c2d098e264222ac4111bb24af2208c06b00ce32546ec8c2c87d7001c01d80e283270fac00081671012064a1f5c193084e09bc0d6430199be338c6448dd9184509be0b380bf090e02f4114826b0cca2814958426b8e6a338a0d6cc69194a00e428441a580ca24da097c08300f60004018812f09a211b2097c07b0062109c22a8bcd000212c463180c3004a010c0228229177e2f0c098909b10be) (q (ReplayFast.packedGroup 6 0x163432e51698d0206fa186c30d06b5456633a8208a227109c889430d861a45627f1c3831fc5459e01d9116996b002465a40e18032004c070458d8b1a0074070516585720d6a8acc0f922a31d2415c4d4f9a9e1eaa8a7c61122e130ee7e784aa84db3f2c3d88c3b04d9452e1b287c6a27b19c486550df8d56437a89cc10b1fe944de10a8367104144c603e815699b319043408cd899af0e5466b907a984f0e7c0e783950c0e14dc6138318a2532ebc473512198a24a040d650e78362439a886c37d06b5442e05090f38bd6130487984bea207095436486810ded3b9e1b48ee71fb943f600d801501c143ee2e690f98142121287ac01900260392879c3ef0a0143c63218770a1df17ac2e684a30a8943b63a28770910f221c47350e781760952870c74b0a260ae260fc29f07320dd460f50cd856a0c621f5c29d039e0e7c1f550c7853a073c1cf90209a7b0e2469e50c38a2a1d32179c2a905e542c63dd82b706b5429632886570e2d427600c800b017d37563ae85db0216375284dc35f210542367ee9017103d28a61b88a28a11732844735089833606741044ee7821e3b9a842c1b101760962816c12d2059420e1c483b0a103227c7e5907a9fbf1e147ef47a78e461e9a833c7070fad418e3a0879a98870e8c62150618d42197265ac00701c9211e1d08cb48bb348f442385d8a0b71d04934879aa0b30e7c0e782a1064e416442a89530b02492c3bd870324b1416619382a1072a181c72b817501920484823c181069e14da66fccdf108940ce150825e9fdf3fbc7f3425f839e097c92e8179030140b61c787872242142260fc21b1f4625344278c1e907f20fc49a87aaa05319ec12c5015820e05a27f7c84b128e40027f6c82b04313f8e7f18fde9fcf178c4734fe3a5020eb27eec3690bba043c0b64fd18a163f427d1c3710bc6210c7e98fa2983f0e5460f4fd18ef615f27ddc03d022d28061c68a009f6f19043b84fa385f640543e34f79871e41f27a9c0f905713ca6421816c9e4f19dc3b84f1d814e12f2773c88705811f262f183710f920bea5dbc01b001a02fa3f0c7e11fee2eda763c04500860b72760c7070c061dfc7e587d69d7f0e2483e4eb59f321e8c7c84b1f8e262c7a4f2c67313c93a9e00381189d470b8402482de9d4300f41034e9b8a1a1732060c011000e030274bc01d001e02f2748c607072a05d2743c37b0ed617b43e94e57872a418a72ac3fb022a413a727c5eb0982170c2a24e47a2aa02226f0c64f0d4a2ee40114ddf8eae0cea6dac41908e136ce3a78f529ae719ec33b82e29ab70e0c7de87810c06494a44cc3890c060ec442488989aaf1c0c06482889aa3194c325879e9a8f161c2858d4387de413a09ec13d246506f60de82e29a831ab43cf4d3d94521f7269cc1cf041134de0cf819d050d34ce30787e89a5f1a0437c4d278e061f5a691c7bd2365347628585870bd60fbc29e4d198c961be2689c13d026e008a688c6bd0a012e8e3dd8ba29a1f010c02282e293cb27940d54d078bd6420a5fec12117f933fe5a6808898070ea40a08c02913b1e1444e4cfb8a261732679c10102b133ae1b083b290a3214466fc83b02a9337616e868505c131661d08c58940b0ab4502487d842a21f266cc209042201ac82b4227844e0d6a66bc95310aa12aa11dc8470475334e3409026999f050463e4cc987560642136c38b1f9622241368862998f18440c14cc389b6169c2a94cbf9fca3a2a62ac2ad18a909d61c9870904e932ee42088451f96235491c87dc82a701f40a94cb9821231da65ac6110282060a658c6ab0f3521f6385887c995b1ab43cd47c990961f22654c6131fed31e634e8c78994b010c08c4ca19ffa0ec264fc21b053a095a64cc5dd193132763018db2993717741b18c99821205b264ac06700d60a12648c7810f5132363848f289917082410386bb011130d61c58c34991304247fa4c878c9e195438b41b986f206e462d4c278ef604846134c8386e23f9a612c3950c0e30949254c819cc236040a88e2098ff10ac6ca43eb872a0faa63ec2ad062d2d360348b4c98d3029c6344c1986e2178c60c47c9928e1f2260dc5e306e20d3c12b82550dae306a0a2c069028931e634f87e891d31e044744c6f8bc6151c0848c6e98ef0dc47f3884b244131c628b85cc98df235c7fa42c985920d6a636c9451022151a634c81105f531166228c6780d2052a62dc03b04a90fae10d8285204203243818c5b20c506ee0dd83ea98cb3c7478c87231e35318e035912898bf01ac72a4c5d80723fba62dcfcd2495316609e91a098130e9c6044c57874a3fa262ac1410635314e30390b8891f177c24787c698a30e0c1d84c4f82022efa624c12d0f0e06b2623c13f0afd248e30983a91245311615780f305b9310e3ca87e8987b04840ba4c3b8b4a1f6a61cc89f076930d63c0924084db09b43ec47158e2a4282604c7150e262f1a146c28d06c221d46044c338dae1f2c11c81a305bd2f961d38715050e1ab459a492392462f9459a4c318f960b8a616c6031cad28a651489549857106c2bf4c278b0230967e68174984716cc2e184c0984306845e54c1fa49641848314c1d89223caa60dc0a718331f1c80b82fa982b16c48e84c0f8f7a087c1ad4c0991420eca5f9c60117e5301e3a788d085eb029c84a426d867209b417a4c0582ca0abc7f44bff8bc6) (ReplayFast.packedGroup 6 0xba48849106a0c31ef43dd83db20c12fc6013802917e1382638f90cf1d9607247048414a1a3124486852c59a0a33a469a86a725714b0e66892c18f6e1ee431987f29243248443452bf811a18f2666c7b70f721fd2651cccd19454aee3dc871683ef07e40fb92bb19454af63948cab0d4e32f295dc1f903fa333466a52b98f7a1eec0cd83d90d0e197295bc72b1a9133363db87b90e6a333431a87f2a56b3424676842d17b5198e332866319f14ace11990caa56300442424dbf846636fa957c6831dd94ab627886e11a154aae37286e315f54aa634e86a904154a7e0848cdf1931487e3848524a4370e1c2fd90ae90fb034443e51e386de1b8c6854c098f723022426c5fb0baa21328a6c10919063e9681c84d290cf19cc7d240cb8f6a032c4148866a23f11fc25f51078d36441a824d0491f8143664218c82a0cf17ac260502d8bca14f22dac5c30b6a14f2803c6091f613f5e2f5853c9f4b43641f64ae589e62b92753c0131d4d3e7e093838d1ef93bb62f285851fad26de1bc81af136d30f62f18617206e3a2a0efd2850dee1ef40ef4c3b855240b23fcc29919d51d9e1b282990dc6447c67547398e72245c47c459d8b3a1d9c3f0c6150ff11d9e2eb921f24361d9c6398a510b3a296414c8eed07691d9e2eb859d14b2487c2e88a610ed629541af87670ec230f41d4861302c64a7c3db895912ba173c7768c510762295c1c28a53163e1fa461d87cd0fc13bb694f8f9e987b175c2ce8a59149e0e1c94f921f243630f46398a5105323e7c6754c3d8bae167452c8a4f070e4a7c2e88a61243e1dac52a835f1f3e0ec22cec5d7243e16743f68a688b3b175c2e88a611dda18547d2850b200e1dec3c08a570a02161c2ce8a4f028245322cec5d70ba2298430a8eed0a023e942c38a5f0e0e401c3bd929f0b3216749098951101e13542048c3d0afd401e2eb90072022297a803c94f101a175c2e88a611f4a142c90d85cf1dda185428083ef0b0e14f43a787a89f4b175c94f859914c61dfc52f90a320cd3e7e8ce88a49ddb175c52f929f0ba2298490f921b0ba6173c9528a590fda29a4955842707de3e948f1869d01d21a9c35286a904c211a42c38a630efe3e7c7c28f691dda1adc1f290070a45478e2eb921f0fda29a4383929f1f2a175c90f87ed14d21c1c94f85d114c2161c53190a311f53e9653083ef14be1fb4534870706ee4a6c4ac895d23c61ba43e587170cba143429e858714c61dfc7d292a90f394aae2eb8a5f254a296490f87ed14d2174453085cf24360ddc94d929f14b64aac94f86b907963cda955c7070d7e431434f8fa50f02295c954c3271e754a9e4708932a54b0eac8d252a38d421072851d0a30c3d478e8f184bd0c42170c24090b50a8a31cc755529f8bae42b62768a5e98770d3c90d921f24020cfc2e785d114c24a6c1a3895912ba30ec3a4865d0d5a0a1c14890aca4031ba490050ada43e1fb452c90ad0c3d30ee90f90a1166a183c5278a631876187a94dc6ef0ece1f4a61dc8f31f9630ec5349299872a41ea61dcc3b070e1fb452c4c3b987623ca94bc35f076130f64a98855072a17e461e52358bea186a3aec81f0eba48d293ec36902d940ce1939032979f0e945e74a078446281a616c3931859430e1b4927c856f0adc861529586aa00c436b834304b54a4e0158134882334dc2084ec380ca3b0a685c5d51a154a2e1b1928aa163059485841bb8cee06ea88cc5f92232186a211c56908454a466c684351b51133e16f84cf05b94a3e00c8118a51b0db40b7528b994205ba908c67924214a1e4218546a50317e42fd8a80a4e7405c91d526d870e12aa7e4c56505f60d3c7e4525985621d943a650d5870e4352500ca0114d9108e03b8422a4a7004400380bc96cb12dc5b25249844a1b52903d2051b1a481c6d452458b8616d42a0524186da05b291ec37b0fa53bde77b8952a233446447950ada15a0ed291cc0f70231482e0cd920aa45b489c23652218712149290fc5d50bae299a90ece15041d188e2878622a437175c2e98a5ca39b0ac48e6521988723d7a502c1631409485e2b288f4a423011c8f05205a40a3dac2168f86a417067c12b5209a40a3634903c42b1b2d481621984391eb1480e36b80309b9b08cc1188dcca3f749ac56451f98cf2478273dc7851cf547de2b28a7ea3eb20343d551f399722c328f8d26b14ad47ae1bd87630fa511562fc8454a3c717bc25c51df855e0d4c1588c70a3b3066c0ce820ca383066c8e04623855e188a500ca9d14022aa28e9cec7017d47463b682dea39b1d9476251c38baa174c57d4b3d8baa175c2e88b3c983b307479c51c1833a081a8dfc843106946ce7bd8f91086636728d6c3a30fd146ae33f83fe96cb19fc5b251a7868e0cf417250cd87461e348664f7d8bf63df40ba4e138f720ab47094c399f9e30e28d2c6150321468e037807118f92f2e8068bcb06b5468632686410edd21be1b2886e9b870c041b28ffe99bb370c11b8e98909b1874426817697f333745fc519d918e187a8cdc36106ca2a5a5afc01116bd1b9e1b786e6a33320d47fe8cea9f870e247e1907a8bb302c437285d8a32f0e44255430d82c60c340c15195842a09ca8c8c0750af5463e094885109553b9e3ad8ee6a027246c80989eea31b1784473518b8a161a328c2d0130f8d45b633a9026a1fb1a143b8458da1fa))) (q (ReplayFast.packedGroup 6 0x3a2c74e88a902021d3c36b8967136e25ca2f9c5f3091620fc4d288bb85f622d642188f50c3d17ce245883f134a17cc05388b513160dc42f192ad13de1b842d083c0916b0f748798991116a265a2f9c48b0bc61efc32a86470dae3a7437b87f3128a12b43dc88c70c3a17cc2fd85f71fee058c4ef48b58eae17dc61e483f8c6a0f646728ce30fed20e60808c828ea71d5c7b3462f89ee18ba245c9831972265c24587530b1626923bbccb9148d1d4e24585e30eee139424788f50ea6161c65c8a3a8eef122c2f1883911ea32e43bb412b81521b743fe89010256103c3c18556907313841ec884305f6029c7e98e9d10631b5c25e898a8eef186c3a985f70b0e28ea3a9c7770c35122e3a986590f7e191c331876f09c218bc1ec899713161d5c2458cf919ee1fda3a9c4e107b20f6c2348753106224ac41c86b308d601f465c8a4719e60f642a1874f0f5918be2f3862e906313841ec88431fa6123424782fb1d3a029c36b84bd145e28d43488ce919ce1fde313862d1fed1d4e27083d90fee1d4c47a88431fa6123424782fb1d3a029c36b84bd0a8e28ba3fbc4e107b20f6c23486b308d60f7c2f98777251215e4090877b00fa20fc0ab47778bee17d451e448f86e2210c7e9848f05f51d4e2f1861a8e4313b42788a2c891b210c7e98a271905122e246848b18311bfe80b8e9c8d23210c7e98c830a363a2a331c3d907be1794331853f0ccb1d3c0808bfe8cc70f641ef902c8c5f0f741ec926f09761b5c2b0c0a7183114c678f854f1cb90d666e5813504623c321a9c6c90d9a0a2a1a6c64118990c1e38680c3003208a408c851911950b561b786e30baa1f1a169c67d0f9644fa019c66b006509ae29f91470a81098e20c857883ef0dc47ff8e9c82b718543f941058f721edc3f9403380664342065cce91a0a10a468b4083832a1cf4178863f10da0732037c06f03ce020c0f18cd4810701bc0f181e1194501be96181f500de032c6428c930f6e1ee439a8083191d032e0fb92c303ea032c5e4806f020a2f9c3d18beb0f761edc3dc872b17c61fd41938948820b0c1c96140cba5860c1c037815b019610cc96181f5020a1cc4435916100ae15843de87b704c61e8c60982d31a99098e037815b019610cc02b92c303ea0414395873110d645842b088bb220e15243dc826305aa1e743528325256e09ac60842d58f7a1edc01a8c1705a7094469742638f7a1ee438b91091ab90416219830719821e8c1a691091989032e03792c303ea032c65987b90e561cc469a8d0501d634c2078c665087246f2065c06f258607d40cd830701960f6434392b9020a0b540784105820a1cd495e41058f7a17241ac85bf0b6e340469290df1a51032e961815b10d6458403781f5020a032c21d843919c9032e0658ca70e6a3392082d2c3060e056c435916110ca40ec02b806f03ea1ef43db8105084e11246558ce10ac21cc40168e9318023434243868104a21bfa082c663020a10e48de85190c62165a082c7b70f72338467c87a319fa18bc08283270fed056e02b806f258607d40ad8427087610e4219826305a60b561948ccc85a70b4c65380f1195d0b4e41888b505aa03c467082d319e903c6078873a85ab348468088ad185103c60268357068a03c2131ccb3116a4b120add2c30f761edc1a992c303ea01bc16a85310cc6015c45a869103960ba40ad82610e621d4c3d18777005a0f440ad829704c6015c45a869103960654725881922c240ec749872123791dde3dd87b919fa252467a47538f7203a46ac47218f6e1ee43ad87570ea6239423c88b3129a30d45d08329172914c6348805703960ba43dd87b9060e33043d18cc5069a1e6a183c7bb0f6e0d4a16ac06f258607d418392b9069a0b54660434d8f6e1ee43d18cc519661a9465e87f30e5218bc65742d58d0e1eec3db82d50eee14c4659430780ae01bc45a8307069a1cd4690434d869a01ba1a9c2d521f90d360ad82610f7203a2183c057116a4ae4026806f258607ec39883070d4a35245b38d34860f1cc402b88b525720d343538306869b4ae43588c371a910c1e95c815b04c21ee407486b080df4b0c0fd806f07964b22065c02d1c9501be96181fb03ea32dc68d806f0e5a34fa037d2c303ea07ec0fb8d1b0196325c183806f00e61a9c456904d257211cc2c483cb225501be0fd81f71a1201bc95c9109069a3512037c1fb1a121a6c0fb8bdb00ae066c32786a51a8a2434630834d009a01bc7258e09102d01be03780270052302c8968c4a869b34245ed8d1b19da00b47614307992e32dc3de8357069a1ee41428c2f0e4237643538d0881974b0c0fd81f717b6325c0fa8cb706ae0d3421380cb19da4ad421b8d1b1a5a0b4c1438d3f04ce325c1a687b906a642643ff8c61064235141788b750e0e2dba169c7bd06ae0d343dc86a7115a0a1439040cb884e4b0c0fd81f717b6325c0fa8cb706ae0d1434392b901de378c344848725960b4c68484311a5a346c299830719de302c5f88d3b04b608d4065873b185e0c9443042d381de4b0c0fd81f50b6e1714963873b05aa0b4c8478540a5974b0c0fd8c61084e03bc0fd81f717b634b42998151189503c60788b6704b54b26696863103214b1e95c8cb70d4e34fc9638c0b04a21c9c69d52c7a5721a9c69f8cb706ae0d14053825b186e1cb468d51098f761ee43cc879b0a92) (q (ReplayFast.packedGroup 6 0x23d442190c312e6259c1b6816d1932040441489968cb304040b643d9811626941ec84e10c3d19568ce89448c8f0cb483e4631864647fa314c967011626941ec84e10c3e23d47e982d5135912ae1ca84aa8bb30f341e5821087b328f41ec43df86da326211bc3cb1e7108c611b82311e210f661ec808b134a187c47a88431316259c41a895c87bb3c343938f9487b3022c39089a4831b0d5c1ef40c5934a022e319808a81530e3c2924091916a430a031c233029d00864d6803312b900768c2924a801f17644d28a2f001d005e1c387f8801f0f74048818d190e008438187e5001e18a44d287fb0bda17bc30f88f51086005c031801d106a02a47e04063936a27ec0848fc0803b0f643234017938227b441a8a1c801f1ee400b800f003a23947fb80010dba031431880630fd6269430f88ff102619544f686e51439195632a86590dca275a32cc387145a33ac4da4655938a28b44ee4647853212b21eec18d0caa191c37d80210cb20f744d24659990e063432c88e50122233a32cc6550c8e28ec37d43d98dca2712048cc87031a0f643f787ed0c8e19643b786550df226943ef8703012200d430f88f9122e1cdc3d183cb1ea10f6664387df0fde1fb40c686550c8e1be44d287031d2e0f6431880350cde27fc01989b48cdf255c4d682d51286251448b88c70e6e185c4ae898b0f46168405886e68c6319bc4ff86e5146d0f763188a3c87b30f741ec90668dbb003c1ee83d9003a02f4260464f854624f20c6c95d004218cc64386550c9e1c6c0c6801d001e02fc0c8821b0caa191c1ba829f04b61fb437b418d990e1b7401989ad0bde23943f5818c8dbb1fb451545d98c660082256c7390c3d0f7e037825681970404053816a8043022c0c880210116195432780cb07be1c6c64384ad11ca0622256c08b134a27242fb84e1095e12b42f789d123c618bc4da43df806626b406585ef190e2394045818887b70db42ec40cb811613fc010c08b134a195432783db07b21c6c64386dd08d611a40f98a2f0116032c1ed8021002e0f7c0c481910c261f7c2bc903302963e647bd8ee9121a39ba49bc6e5126d19b614f866c947b195432383dd07b23a5c25d84bd147717bc37c4a3586ca27ba519c35f18a118662eb8618945f13b44c84a2d8bae0d8c90d4a2b806626b2513c4f115c9282e2198d8a93e704a47be49dfa37e23d24e1c4e50c3923960b188e49307451413746198c3240e486149578bae174c4e242eb89ce11dc17548e58f7232a20acc1591076228c1d84851a4da04a4428449789ce125a45dc1171c4d22be7f2929c8fef0e243fb486786ca2fd241fcddf06011c8e1b9872290630dec170482987b20f7c3b585ed0a891fde1af908121051dde2a78e788ea7105c46847519ffa05b2391c2ad06460b8237fc36518a11a461568323072e0c5a2c7c8b5106902a60848a2e811718d4054869101160f642f483dd09760074007858e8d23193c05487b70dfe191c1ed83d90d7e11ac10187f7002e003c88a80e2815302a43dc87ef11e21fda317c29f205d02a631780cb0c6a19543278717015228dc5218a4d09ce1c1c6908d1f0fed02a6054895c8c5f032c348895d0c5e26b237fc3d907b61b7431a84688dbb032c4c14691945600cc4e1466f8dc21b8c4f945318a623c2a336c39921d113ee33692b2819713ec065466384623742065c3d907b6032c331920489a3183c2e641038072219a065c3d907b6109c327864724121afc6d44091935a1b8c4b3408b8bce49ba019c033012218cc1ed83d901961fdc31a808a81970f6c1ec86350195024601984270c9e191c1ed84d1012210dc214843509f61afc6cc409189a2040c04889a48cd310e463f409187b2187c47a88431fa6024417d8e9d014e20c2268c1030066109c327864707b60f643348f5709a2362c21986bf1ec119a6019842707b60f6433786691eb610ec2688d888cdf00cc2178431084e0f6433484d11b1d19a601986638c8e109c32786be8207040c4d246258dfe320a2f9c2ad06f247f227dc42709a1122e93988348207122c27083d909f6187c47a88431fa6040a27dc033084e13ea268c017001e0222246c19703322082245c4e1134a103430f440f852e4242095c5e307823a72019c033015204ac3bb40a98c6618b4007801d130618bc05f848b091a103c4c580a9092231b474e448d8256265a207c3dd07be13443128dca8257260c095858b0cc50f3e08b8542825700cc4d2403786e60ab419185648067122c30f8037006602a41ec88f510863f4c348810399060bec7458e9d0202029c3a786d71c9e265a01bc0a9006e23d4048c8431fa60bec2488e9c806f122c30f40338916187c4ab80a90916260c2f1815d0f5e0f3c1ec88f311ea23dc46488d910863f4c348880d19060bec7458e9d145e00dc019866f091a22ac457858710521d4451981030bea28b409580b7011a024426b84db112e1c8c2a587aa881b4a1c47a40a9891620fc4d288bb014e17cc24589830f7e191c1ee865907b223940548a2d21761dbc3a98a3a8153122c41f89a50be6029c47283db07b23d5c4c183710bc60f3c2fb861d11ea210c7e98c831d163a746b588a9020200bc3a786690ea21b5c25e8957145e282c24685871466040c206840f136e27cc05486dd24612396245883f134a187c05880a70bc623d44218fd31906) (ReplayFast.packedGroup 6 0x17041998dd4972b0e0c4534b57997e0ec2506c605148127a63c287a89383058c50643ad9cae355c925422d845a302c5f18b5712f2258c1d6832505a225d44ac8187141a31344d789a900421dac4508b951325201643989ae875b08b46058be316ae19240cf865b0342061c3b8832b0f6e0e843e6835a845b2f8c006801f0036305c6108163186e31844f489a1017a25644b78107022e08b41c489af13822832116c15d12c62f8c0cd8bf1075a36dc7068c3f1c3e227c116880498c3308460b8c0b064a058c5f186570ca2196c4b1895912ea31344d487b706f62834806879b135e0e945f887190f0232344b44c4d8706312e2f18766987b0e840ce81a1028231ea61bcbe32349276e1c3838313b530c62fd85d50c3530be3f589ae985304047764c2197c6061a60bcbe312f109a613882691db127a61af836113d1304e235820508d130463288649033a003400a819b01121afc1054a0d8f720ea480649c18fd60dfa474c8e913822832605d1c121122f8c00680150112119c5f88efc981315ac2ca4c01876242dc3d54bf192f20a644b14bed9e0639641788ed697c70ef45f14beb8eb227625f1c96717c52f9e3c08a1697c70f140cf81a116ae0d6a508cbcb14221d6c5244bcb8eb21d5c5064b57801a005400d80bd01c5278e0cf81a106ea482c901835a93971bd41be920a9383041c4e549bb870e0e244f149338112082a2e0c5c1103d23a6084810b1375220644088e91c6a10dc71648e9885a10c471748819aca358c2148d6690b7393475d47a586d2422a17bc5790af61dec09082f68b83251c409929689eb139c7c744f38362081a208c4f309da2b9a1f2c1cf212503669558a8d0dc22a5a05ac0d906e60d4405a91fc860f17042e385790c661b0206cc9670732216c1cc8373016a0c1c12882e30f96086c5d1867d12ce0f9430a887f09ea301420880bb037203643a786d70fe624f43599111166a1dec8e187a5125624cc7e988c721a6186c2fb8b0489eb0944171867d0f96403460286c909ea27240c4487f851626cc14243e5860e02d41f2887f04a230c243fc39912ce216e20b8fe887cb0e644b38fe907ca105a3e4c4e702550f96183839904360dcc4b380b5180a0944171867d07ca02e405d86ed13ba10444e08c9525510f9605a830704a20b8c33e874f0dae029c1cc89671fd61bdc1a980c907ca06143f7885b0f922c6456988e914fd216e5278a690352295a1f2cb150f922992183c21b1ff5069e37a87f281b31264038866e816b086c4b38373073202d45f6929506b502d610d80b5035e3f1a05ac04312ce0e64602821b08220dcc36b86c900622e8c05a84b70cfe45ac5e540b5816a18d45ab40b584360e645f186f322d60a1433a865f12ce1b5c0188fe9059a09440218c0504520aec1d58261127a07440448119084e036431688e5016a069c183885b11060a6c77c40d997c60e6410d804312ce3014208901907322f8c33a893d031205c44b38c050086046428c821b0de645ac14281d10112109c5f3865f04a208a41d5826104de0f9406c8efc87cb04d462e8f2a81b30aec39a829b110221fc81d9079236a069c6f38eb701b2139c1f24be787322f8c37986750de2259c36b8031008630143198119127a22540c4809d0fe6184c2934be38732259c36b803104360dcc5d18043180a104412886c91382267c34e820897b71324517869d08d12f461458d3713912f2e4cf82849793004400380be978f337c6414bb19bd205d25d3c5e507de41142c585c30a7d2e863d785db10452e564218c9a96eb088c9004b6f8a2604e42be4b678f221e2c2644b45871241ec42480209673319c00590c8963f0d948ba46e784360a1480586e704a92c7636b8e868ea30d8c3a8802095cb040486c4a4d86be178c8454a4790863f4c6418ff10f89229e1b18ca11931072e0158057114e072a521c243049e0d6a51ec69f0e92132251dc107175e05a251bc07320d528be36486a7099128ae2e8861a943b0d945d849ff9fca1bfa20fc609083d27ee365809d0909003e00791ea93db003c61049dd801e2f2a4ebc00f1a2527460078b1e9393003c5e849c5801e30224e0c00f178d036e00780da936b003c58e4411801e10424d9c00f168926b6007927a8ec7003c3b149a5801e443a4cfc00f21fd197600790b48993003c32e4023801e008a263d0690c961212262c4c51c0e131c7c544c5898a13246fe431f80da0c7a4cbc0432281259e96089668ebb176c3ae4991808210022dbc7bb0b6e1edc2e287710e021a0c29f498b8d46081a4b9c6750df125b65d48b3919722e9a4b3ccd10f6e1ee41e587f492bb01b48ea495780824322472c50b0b0a14f20b5c10902d5233e007825b04ae026482848b5873a34ca414c34f06820b72373c00f0d022d1208fc00f023e038a1ecc00b22a5031600790cd163d022e6168fcd1d6500ce1b18c50801f031430a800f032100861b19082801f003c4d987ed0041003e04589a50066262c2e9882907b2003c2fc861d11e63f2c464891b12da126406489910e0e3e3a019c6e712ba022c4d2859d1052058c01989ad0f6e1fb42f789b31fee17e4308861d1322267c76088f29053022c51789a48c630e5c31847398646424a390c5f912351b9e04581888dbb0e4c90f466f87320a7c81046299dee21ca1ecc95d0116269431485d707b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53c6f7437f802a08b4114837e92bf26344af80d112d123a6324865b0ee2003400f8117033623a45088e17029e38ca4acc6d71831244e00a819f033647945f148a58dc613b42ea8912900b177c58f4015879a00540c843bb84f2288c5048fef1379005600a8279079a25e21c0c5d52096207a0c7c3791c2505fe1b28bb30765005600a83bb12f20a441da889f1f9e3f2c0c7817f12be0e041cf89691d6626321c0c01507760a444bc83b5113e3f2c0c7817f12be26847e7897518a630ba0bfc9a10702194432d83a102f605fc1d48959135e1e6c1b188a71f86264c4cd83c78a1616142be418f8c2a063c1d083a9100a25d200ac015078e25e414883b5114a231c61b8015078e25e414883b51142210c10087b712c623c4806496392b2003400f801b06fa0dec4b180bd12de20d47ee89871326045c0838ba712fe1ae43198e3c878718247e8401592b20a44006801b13c20f0c1be837b12f2258c05e896f076a22844528843118e20d47ee8987132630dc3288649001a005400f8117174e276a61bc9a10b3a0edc4c649e1801a007c0d0819b187a30dc4f04c3d92de1edc806800d003e30f408b8c40987b25641b4816312be066c63582bf19b60f343e591c50fd6421c4bc8001135e332c30387251a7930de16f876b023130a61d2866e984306cc64f4c178efe353c83d430f841e00fc1044309861e0c241ad47fd81da016c3fe400580b602340024bf18d520a0c8dd4beb8566493a5f3c00b000e052a3e3c36f053227d43e34bcb9f4a430a5b7c365109e3f3c7e9889f11e6452c1d987330c390a4e71181511b0508c61188dc0851b0a4c1464a4380de290a0b5c5dd02d52bae0b18c568cd310d4334487d852a21f251ec1a11479107e2c2841e95cb18445b74739872e1ce2472c5e511c9292e0218772949317bc94d49fb8cee44fa06dc34901b5129625289fa831b0d140c64a418dda2baa51dc6ad1bc10a361c2828c8ce719cc62e4a2d86a2477a50cc35f1fc50bce1af82f2942f19d466c41bb8cea06ea06dc35701b51d3615a874c9353143c29f437f92c6067c0d0829106fe0dd490586d7006226a41de866e93f3067c0d087b9073a0d6a4d4c9a90522067c0cd837504aa029c90586d7183225621bfc37f12f20a5c4b4466f8f6e44321bfca1712c6067c0cd829114320dfc3378a2313f2212c4a38e9d0dae3f1c7f78a0893f3178c0cf819b05f6239c0538ff9141119be0ce866f13f21ee4852437f8f6e27e41bf4a1992c6195c328819d143219bc95d89f8943326f450bc3ab06fe0eac13c8190941f0e9c1ad426d8f0209b2506c5e12515278e4f18be293fb0a5c38e924c93f30e6414f89e293d70d8c824410f8bba043c3a849e18342066c8f442d785ae0caa4edc6bf011247624e0c37b14090dfe006801b05220dfc5f889cb017d26ee1b18a3a86ff067c0cd829106fe2fc41be825486ff067c0cd837704aa2f8a18cc4ed14590b461b185e102d90b3e3848c2484f318cc13c8959059e26a4168837f033a06840cd8c37189e26ec19e83190f2a26ba4ddc19b137631b44f549bb86c60e0c6288ae516ad0ec61d08cce86ff26a413c89590c92003400f865b13f90b464d4827912b21924006801f0cb627f44d482cf06fe2562167c27912b21924006801f0cb60b3c3b881171dda2f2c16842cf859e1012168c9db114e2922167c95904f20ec416789af138227e44d442cf8712008445388a11fa626ec61f82cf05a23bb460b49bb8ef62f9c52488398282453a1d8c9a904f22564324800d003e196c4fe895904f226a41d888390c120eac4f0850b0afa26ec4fc8c6093770e0c1c489bb028228624f0c27912b21924006801f0cb606840cd81190ede27821d8c3630342066c1d88b5711421d3c4218c8302023bb45e589e193f20b924edc38707120e0c4f08a4b187a285a4eac74f185120e613c895906c6003400f8839141a040408b82cf13aa1e544e08a1713b627840938033176222842cc8f28941b283c52483ab0c92196c776877105a21fd41b187951382285c4ed89e1024e28345d84a0f8bba042445387510706292c3ca8a16907309e44ac8649001a007c32d883913fb1dc408b8eed179520e61b181a1033627643ca89f91382276c1d88b5711421d3c421883905c927e61bc82cf05a23bb46368cb913f127661d587f493ab292c010889f1f96488c3018a4086ff0de46274279984225644d489d513823fbc13c837912dd09e64ac8c21135227544e085e306c60eac3288015003e196c0cd837f17e20ed445088431fa6320c3e281010e9e0b8c11682a5064a1e7c0a58b3504f209ba4eac9d50bc60d8c4ec89470f8a2fac1c38bf52116283a4ecc3631026212c94e8c83020e27624eac19f0336319c64182fb0202029c4fe874f1d16251c40989d5076a0de4148825498cf212c4a38e9d0dae210c450819f033627541da82911f8d27f663389d593fa0e1c4ea8c6d853227d447649fd8bc60d8c1d888a11fa627f45fa876713a92f2e5e588e917fd319e0d0819b23dd31864e0818687cb0c941f24ae58e9e228457282e2989f06840cd8c4d85be199416e49fd91da27f261bc38906c6178c61b4c3f87120d8c0d0819b0bc62d5c6278750986f2d5c6d98750984325644d78b451335305e4d48d55132528fe1b28a3f0f8922be1b288af1151302e81b92348b83) (ReplayFast.packedGroup 6 0x26ae1568325184d0eb658989b50522181c1ca89c715be26ac55e89bd1f9e3f2c1d687db039e1e0456749bd913e426a4d5c9c715be26ac14c8a92935726ac53149b193622c3a4dac9bd157a2c4c5318369137e26c45878a63162626d43f88b10936b307c4da49c78352416456749bd9626298c4d58a9306da26c458789bd16221fc44dfcadf1f8a2c024dec9ab136b2a4c476893b1f96484c580463793be18da4d8c171049526ae1bc821b053a06bc7fd8c9f014e1b5c60c8b110dea2bdc4d5865b15bd26ae1ca8a0c92ff181458042c383460b0a318c84f129a1604748877b024218c24b7c185161d256e35589b487af144401143d585d2248c5f64017802e26c44d5896f12b6175c1eb83d50f5e05744bf8e9493631fb44d8896f0bf2256c2eb83d707aa1ec40ae8e94936b413421289af80e609ba4d6cea30771268e1b181330c022ec24d0c3a30f1a1fa24cec2a91dcd260659a850b0c2609bc4c0857c932b144c00f49938c22067c0c1498f843e087417745b58b6a12ea3e3c6e30f8d26268519212930f183c28583a9033e2cd40c1914f1303160c2c388ac92ff17dc4c748cd87521e5462a44df919a137a00bc017032125ee2ea8c0b115125e63a78c7292ef1dfc3d44971808246c24b7c0171345129e23f802287a331e435f4017802e0f444c043d39fa6210c64189d51d150f464c784eb0c660f441e986b90c6a129a1e3c609078d25ae3b58c7292cb10748358641000e100a4b0c40311c923062f087a48f931aac764451d89ce1352253cf911ef6467c7af43c18dc21f2200bc01709ee138428e83ab07a20f544c484a713621fac4d583650bbe0f02253c98f0c06129a00bc95b0a3a005c460416987de2fec68e81010f963c740b448cf840207fc23948c193561fac4d88021113e3f2c75f898e87831b841e089ee8ac30fbc467874f178a16d436b85612175005e28e8365002e26c41c4896112b6178c46089950bca2d144ce875116ae142c7f848c1918214724b0c51d0b1623044ca401792b6005c4b087b902c614741b2896f132a162c7f7897118da25944b58b5703ee1d3c36b86e1178a26224b5c383070a25dc7f5896a92df326c4258947060114764bd81850a39243e2738c9c8a3b005c4b043c38eae439200bc3c30fd626c41e187f112f6263c90989551026005c3838c2507aa0f4c3038951101e137c068812712d625941f58976894f0f4c1ea898f12f625fc75f87071d010f0e4d5898712f2261c4d083ab0786264c0af896f094e2734319851d19ae04844e7860922e21dec48785809343261c4bd838706ca2ec4313815f13420f541eb8ba10c6604a44cd889f136226748c58994934322844cd45cf913e266a1e1c9930786173c4df8365131b0e1c5d845cf8786264c1d5896f0a3b309438389c68787264c3198151131a0f2c3198129024204040af83c3144a28842e7851d143d173e3048eed0a1645c43a7868d0ef624a43d443c38f5e18cc0af83d707aa0d9494e889f11423f2c44b8ba10b9e177c4ca83c317f6273a1e1ca3914620f0c911499b86ca4a724c9c7af0c66057c1eb83d50bc60dc444b88231082227c49d884f1906326447387c5217204043a78993133604a494e8a1f1dda28824cdce9102ea0e1c51249938202264c7488a130e46286a4c9c151079626361e883d31e663cb42238d82930f261c302898e930f1fbc4bd860b0c660d941c38bf51b862ec44ce89950242049c8b8879512ed129e3d783d107ae0f542ed8757094d243e3d7815f129a243c2f1895a92ff263c273898892f318143038a4492eb1b8474e496f937e1fbc4e9412b8dc204aa460c3d107ae1d5c2ed90e5060114762ed83d107ae0f543d787570a3a23024b4c6111f61258e1b9910492bf1aac18f491385e2072a182c32523b90c0e181830524c120c61568830921f0f541eb882291d30dc468548cf8bd62ffc7458101128a31a486d481f8dd2008a3aec81f0eba25142cf88c7145520162f487d2846337341184763853a060233ec39f05420c9c92d465d872e0a8429b925d039e0d3c3bd8d27050d196e1e580b486330a6418c4657868e403a328c6e110090176132805d0389192633e86cb004500360068a2e8b1b00345b344c9801a2f6a1e7c00d119d031600680c487770034830400f801a003a1dcc00d13ad0dfe0068a3a84f300344e8422d801a27220d0c00d1369067e00689ac833b00343b1419b801a243a05fc00d0cb9008e00684c8803f0034011401580c246ba006c00d002a08b40cf81a1003e0dd490586d7006227e41de866f0fe5007e0c8800d802a066c0cf822d001a0df412a89cb176d006e304904c801b005411682290ca219240ce800d003e196c0cd83bb017e081c10586bf084e09e43b8801a84f306740cd8015017e081c13c83b8817f09e41bf80bf07730ca44bc40bf8c92196c3b8801507763044213837f045a08a4006801f0037006c05f8279022e121c2f3897906ea0ee490589e3096e17142a288e887770054116819f07750dfe00a822d0ca219240ce819f0336082435f846708be0dfc1ddc9131ff60eea1bfc6510c9200540ce819b04121afc213837f176e192432d8771002a08b4114800d003e121c1e788e886ff19443248015033a066c10486bf084e0dfc11682290cae067c32d8fc70dee121c13c8979030a02d42c6895f1bb6)) (q (ReplayFast.packedGroup 6 0x62410e80a50c223fec2e4830d23ad32de423818897d704ec5f54cb381723152657cc730fe532ae82b8bc499532f14350820e8e9b1e3c3a64719942e1b2437b87ed0e312f161078bc5040d329e10782070cf64312651c9a5079d328630881630f721fb459a85f1214d327628989a50b89325e30789251c2a4642022c62f008a095a64acc2f0b05324e00c800b21ea264a647d20d0af132360388067041d321e0d88208990b19047424c7f82f2062263dc3cb2349319e6338f0e98d70d3c10e91d298d3086c52286e71b7606c4858801e86a70e6410d83750c5e1a041a986f698cf31847cd872b1f41318639387311f3931760c483bd198d315e0b28fd898ab06241de8992848b091412c4c51835e2f647fd4c4f831205e48a74c4d80ce472a620ce371b3a0544737468184b61a0412a4c3fa2fa1c645318b12987b42c45314c37a0aa303a2e2c5c521c20d6a617c51121c2303c01142c18552041c1604a2ba0f244f2206c40d145530a608c8c8093e316cc4f84c2787060e1454e4c1f9746008a608c6ab0d3e11c25f6c7df17d928963b68a24972f142c2bc807722e121ce5d68873172d302e350857e97f717bc0074bed948216325f1cd1d0cca351a274cab509d22ae25edc3fb017612f256fc79515bd2f1633d86be976f086c6144045808a445a5d9cab315ba29648468ae087ef0fdc2374bb1808242ca5d7c75b14a92e9e52c8fdd15652e861b2836314cd2e7e58686dd154d2e160b28cfa96df14445314a2394462da605c801e96cf1a2c530810715752d5e27684f115e52c7e54f8eb315b52c4e10f825a941f1ee410d8a0e96230e1c94b42938526398a483cf47120e3d22587ccb5146211aa580c25b04b201244d24af78c82191432182b921812b7e2bf8b35115a09ba567c6cf21f1050e0a1813b003d2af60a88e7295532e7c5c2875717052a4e556808b16091d765828ab90eba2bfa53ec2ad0641298e37986ed0045288e511801e948b086c14e825494771e5c35845218eae148251cc9a500e615fa518c407244e19e433f8b689417106435d8468859301bc16446699b3e19a45058f568ebb042c3ae4a2f898e1732514d27f148128961fc8fd6944726946dd4a218112320250fd173115a408250dc2b3062d284e00c851305dd1c8677b87209423106c2354a09883615ea4fcc829204a0b8a4f5c1af1ff609643e58bd8823b004c003811c8997006407a84ca93c71c1c64e49e1975e326a4efc4f707de162c23549db8eb61eb24ebc5e1225101d603a82848e8f1d1c07d851693ab1bc4375802293a70e7c91f474986161d246a049d18c8a41ba4e7cbc9222127364218fc8939713dc2c58bc49393176c8a549c78f76425a437c63324891ff643791e0802f005c3fe4005802e0012041c017010526fe00b91c68c7f005c31f4901802e2402403c017100d200600b880085cb090417249b58d721eaa4ccc3a5030525be23486ab16911c3e159822c8d2f1c3c3eb869709a922a60d08b34914b0dbc45248539c9e43cc415c3ef0b2a4912327c3290c9d1f1e87a82b88b473e8c47a440f864626d21d6c5d510150c663ab833b1aa90866302870b01a23acc42984f481f320ac1d687eb063229f4415840f15be0ea43dc80f90b4a168c2cc816316220d9453187c704322a4a3e3cb11081e2b7c07c85990f8d21be005851690572c4c07c860316011e961bc81af055a3132207c31914fa06141d6c0f9161e17dc58040f9875a2c3c07c840f0fd62c4a207ca63063229f41d68b0f030a2b7c1b18d3d0e0e2c0207cca6316221ebc18c8a7d02c605742f1837101f22b7c6368a9311522c4c3dc83a90433103c5548fef157a3fac7f48acf054e00cc1c1889f114207dc945886310861b8436c808f0432320c415802f016d103e2f18385052e103c3d28b1f10de228455e86d70e9e210c64182fb020223fe05389b691530e245808a2920f903e618c8a7d075a25ba03ac0f900e9202e40588a891d335ac81b8a2a875b0c6453e816314c616741d687b711d21fb456f836316020edc27688ff102600cc5678999152626fc5548feb0b722af24dfc297070a42ba4ccc299076923a62ce831914fa2c4c58083b70e0e266427688f30a4a02a456f8fcb07262b3c8088aa90ecf1dec819407580ea052a1d6c59d14c62c443b38a9316020eb41db84ed157a23d447488431fa61b5c64182fb1d1626c608080a70e9e26da4ccc4ed0e0e48824bfc373055a0c8c90b484d89da478a1d6c5b914c50c6618c83ad0fd626c218cc97f162221345878a63137e2b7c58083870632271c0bb817500b60dc41148999019a26f47dc49c786e237a24dfc7ef075921365318319162217541148999109a2b7c1c38b6f1f7e05dc580805b0baa0edc06689bd11e921364268aa90baa0c641ba829f1f46435a4dec8431fa626f2426cb01072213b4068884c8ecf2c44371836f1a1613b4580431992fe26fc56f83870ece298c54983ad13321fe444f8fcf02ee05d44e383190fd62c3a18cc017070e1fe445088430532167418c89eb251a03b40568004938f2a4c43e8b00937f1d9c3f683ac8ecf298c5498b11137e2b7c2f183870ecd26fe5498b1114c60eb44df87ef161d26fe4768945118e178c1db8b00875b2c4c1d68aa901162c024dec01706e2178c641816f13de03b401791b8936b0dcc15685650c61) (q (ReplayFast.packedGroup 6 0x2246498577134a328c3f980e90eea095434086eb004607940fe867284af469410f8327014a185412b85f10b2e140c5138f3489e7087c0a091a5064e02941cd816305460dd430a800703ae26cc12b8503144e2ef210fc0a5234a0e6c308816305460dd430a8c7b02f2087c88b84f30d16096c12a86811ff617140378a430daa1bac3e790fa8dab1bdc32987c68d17019c5b544f38c2a469430880a518f60e6c0bc821f04ae13fc5ab8c931851087e10f80871899087e1518ccf146106960d887f31246336c10340a5a34a0e6c30882a306ea18540c18847079604e409f859d043e13cc27f8b57034a1fb407486d50112029408c8b9f13f21a2c71040a58b0e029236ac1630cde1b540d78417174624f410386a313a91b560b1866f0c22060c09f8139108e1dcc15c864d20ae2f1436a8b671c4106963088847079613cc62a839b030604fc0b182a306ea1fcc3dc892306b62b7c0d78ffb082e081c104809d038e0224650846703492b7e1cd81630f720d6c30881830272211c18682b9206a22d2279c2a306ea2b7c62e421fa34a0e6c3088183027e04e41e5884702c60a8c1ba861506ae087c10e89a509e613fc5ab848518b63176667898a98b706c48d282a3010e00ec8bb825913d61f3c17791790a162d9c71b44f38c22060c09c813f134a087442387f319b613ca25cc4b90afd313e2fb8f8e97df38bc0a88e68947b0ca449e4a29843e2fba3bac397138d1c3e05d839904360dd43608cb303121c3c1ad46858fe631cc2f786850eea28a46a38023143e022493b901f03a6083a51dc3cb108e05040228a3d03ba28ea22ec45d20f9011614f821b06ea0112177c7cf0dd60bba477c8ef17d9280e1cc829f06ea12646598183027e31a2336c6d71405076e0ed866c89a31ee42684c4386ea01cc20c89a516261a0461bca410b1a22d2617c6752051300e20c869f0afd2fc62d89180962746ec5894b0f8c1e310a580c58719b12b7e0d88c5a947b27543f9492f925e171461b4a3b8f2e0c720ebc1b10076095412c834f18060c5c3f981d70de2333251cc0e70d571b0428582a306ea18440bc8a390b0e3474627857b0e821aac87a8cb500e6298c6514a39946228f4660927684af1b0428583bd05460dd4308817904ae161c2bd8c4f00e643d465a8ca3134a445c12a8ffb00de290c08b82d322a2150c2228a3a84af05e430886c1077a0a8c1ba8967146228ec51e8257147128f64b3879519aa1fca51dc179077a0a8c1ba85d9041e06c40d981d7222e33344e3825b0616275451cc9810fe528c62288a3b24ed03860708cab225e42f43268ffb22c912e6288879a856b039c25c82b505460dd40a090f5196a15dc3f980e90dea29046518071191a316418e86bd147915de0a0861118861e54601831d069e01c45f883ce89730ad42cb81890546050456f87f30dea421428084b8856b039c1518a31199e24bc36083bd06ea184487a81190aee0ad451c87f318e627e48d4926920c619bc2c189a5185e1af46464a398c220ef41518375124632a410386bb0d7a06bc5f68c948aef2c043f98c7313f2416c51c857696031844491820f040e1aec35e81af185e2fb42be4a318b2e2c022f8c6c1077a0a8c1ba8611028213fc65a911714624b042f886bb0d7a33344e3825b038e31722f8ccb521ea0ef41518375191a32fc07289a50ab6106405083cf138e17344ea85f0946332d487a84ff161e28c4039841908e6269435e83cf138e003462ec9d518b926ce0a08611077a0a8c1ba800b0362176410386bb0d7a33341e789c713aa26cc62ecc430fe530de8a88582977b0a8c0d885d9040e1a8c35f81bb02363202580c451125e15fc51dc2f9041e1a7c5e248cb8a1614fc67080888ce7106451d45b78c3e2ef447b45778b6e4892052c50b0bda14fc3f68ce1011202942be8fb10d56111c831853c814b1b042f6850b0f6e1734670853f077a0dd4052809d132630dc24240a58a1617b429f808905460dd42bb8447014915de2f6850b24ea14f407987cb160114fe020803d0a7d06963f984ff0aee31741ba82a3077a1fcc3078cdb19c2022421386c10a16325c3dc8ce30af245fc465870d149602740d78539026a19cc0d248cb884e1b0428c83bd06ea08a40c48c55197a02740d782e30a5204d446581a59bee3d5c7b281a51dbd338e2298447041206bc0d9824114960d6c87685428aef183c1ba82a3077a336c62e860f19c2022405282a306ea10642bb88b50e322c4e589871a99c301a40368fb099b700ec00381b1124a09648ac824499b302fc20c86bb08dd33562f6878f0f2e27545e287d30616087c05f46d58bda161c28585410a7e1f2c66a84710d7602fc831821f23ae1b5266ace15233e083a4c5c2a3000e06c4655898b0bb133461078c791789333e151800703623312666c34f043e0c6c665c78f00451d36288874c997b184409c89a5197933162ec82070d76415a279c4f3132512e615187f318e617bc37a8fdb097218842e185bd1982160c3c787970046483c0d985d893f306bc4fc4ca98c1e0ef415183750bb2083c49e81b3124a2fb40ec83071929114670a8ca8856b113c2284257863a0c6c35181e7069e0ad44ea8256965b3f4c42182fb165933068b98ca888a3114490e4cbfa45a1762279c92309e532ce05d8cb2997b0c342e28578814b0ef4151837518aa) (ReplayFast.packedGroup 6 0x160e282889685f34a945ab815b0496174c05486eb05f22964355863685f3092c05480450ba6160c2fc861d11e623d47e58843106a0be40a0865c8dd71edc0228a89153217e430e88f311ea3f2c42186c10dce2a1c7bc8a8e8dcf058c42381410dab140c13d869085f30be452b46c194a2239c54246ab8bee17e45ce465d864e197219ac6cb0df508ee1b09199066a08ea351c3890ff11a2e1cf91048d0b0c8c05a46818e160a544524673970a007a336c5f91dee1f5a11dc835016208ea054c0a9154602a433685d714b919be57e8a5d0bf247ec7f7861b12fe2ada336d1a5015219bc5ab86dd0cd919be0548af3073315dc1cc466d95f61fb457e46698e1244621edc711223102a65ab866907b602a43368aac8cd30f6c0228a8287b702a4334866d07b6299a336c655247519a60228a970c3e23d47e9897514a1196e54788fd1609099e30f88f51086099a134ca8711fa2b4a133c83511fa299a132c26504d237c41338dec8be317c424241bd8eda04540de46298226045400f40a996ae02a22e2c19d1799163e52f8835151d160e534858f1531086653480b1153102a62e285d3043217140228629008a187c47988f51192210c334865b0e0e174c054866d0b062a92336c0c9108e2a72334c5d30db918a63148a6907b62a6232dcb25106a2d6a314cb7b165624dc5ae45f18da60d6a132cf131dd6099470045c58fda46921c6c38d1345020e2e989c280c30184041458389ca313a16cc73318c10b061b482c085930b6416445778bee2132281c39712c513ce1b0901c8993011407c4499888e3b42241c21b0ec50f961cf83e4816b0a7c05a42f7871e0bda136c38b04d9114636484c881071a640414445874a2f421dec38507122aba1ccc04515190e0641d815286a703b4002430782122e0a17cc5f90c510bbe5528709160d095e241924881c30824854820e80d71e0452b4045a34a01ac14f865b01c218548d2806b008a095c0c4425b8b0e45c212bc39904360dd40b189c7034e1fcc51d87b70dea0be20d3c1410f2a2602022c24b01c2142c8d2806b07320a7c10d83750c2a058c308804504ae1fcc63d81a70cde31cc3178c9f210a1d848d48193140602e40cf80130d09095e2f581630a160a7c10d837509a2120447790e7130d01168d2861101c2058c285806b07320a7c1ba861504ae1fcc3db85ed0b9a096c24c80dd05de011212dd01b159e3ae43734257a34a01ac5ab861509fe03842ce825b0c3e23d42c383cb02c60dd4507821b04ae126445a8bcf10c23abc8a8800b1441095e2c387ed04360a7c5f287b902c60e641ba87df130204fc09c88610ad22bdc1a986bf014e475412b8b2d15dd096e1e584f283fb00c4336929481c34694035829f0cb6092c8d2806b07320a7c10d83750c2a058c12d87ed0cde038442389c7056628ec873822c81c316740fe85f90c3623cc47a8fcb108603847bc8ab1159a3f7452b425b853e0dd43ae85f709da2cf430d88f510862d9c12d8fa30ce50be6387862e856b294c0458a5e80e33f4c038424195023e7c56a41fd961a2b0c534899d15a90766350857883af1c4455c403d807e00f20dcc70116ce046c87b8e28807b00f441481b881c32bfc5658a5f133a2ae2052d26b155d01c682089cc80d7469430a80a500d601c40eb80e705460dd419380e1010e019c87a8577034e328a0ebc07100d602948d2861501ce0384360808700ce0ef415183750c221a2c87a80e5194602640d382551ff6310c4978a4281c3039c1e580e080e301ac05291a50c2a01c407382a306ea0e5c193817901c2019c0eb808881c31aac15a407180e23134035407192ce01ac05291a505460dd430a83cb077a11444c581d900e20be465588250d46038451e861102f232742c141d9877a0f2c15185f1040e2f143f981af18e628e4934406b8a0601ac0ec80a5234a185404380851446006462a41d9814a01ac8d2861503fa0a8c1e58ccf048203a452081a70fe631cc1c08307035e2fec0ec8cc4860f31cc934830687030fbc58043078e42415a120c3bd0796385415183750c1e2ddc4928ca903b21af40f385c5186d07f6052806b234a1854151837507960ef46678207041e01bc0d986bb03fa03a40d387f3148231cc01190630e8a0904183866906b5090620d844b088a288c25e8241216107f615183750d0101ae30a8cb703fa02948d282a30c2a0e040358c5f18c6022445a81a721090e060fe80a50c2a0e0436a86a30f8d1b561c081fd014a46941518615034e1b54208850118cd1b5615183750d5232cc61f4381a34a0ef463d81fd1c2a029415186150c1e2ddc4928ca903b21baa12dca5514ce0e0453041fd98f602948d282a30c2a096c36a877503fa069c65982588eeb18548d28c7b0eea096a3e3d20f195d1dd61518c8701121c860088c548dab0ef4151860f0daa31e43c88c87116a1a9c044806924ed1b5615186d504121bae35f8cb3185d1b56151837503661a065f688b519662c4a339d27d1581096e8d282a318f60ef42f882070362185405283751966069c12d8669843a31522f8c60f19a11716514871a8a07185465b425784ae176210cc21914da2a943628aae84334a043908b071502086457e44f389fe3cd212bcde30cd10296052824a843f1a6448940a5a34a0a8c1ba861502c60e6c052821f064e13cc88b825700ce)))) (q (q (ReplayFast.packedGroup 6 0x341c4c0848108fe04fc00f871b036a31e410448a5841e329c77e84611df5226e2808efa9093297c53388a514a11f1657f8a91114a2c2a334cad3150e212456545a591e623d446c8fd31232298454888ed16150dbe1c58785025a22742a982a70a0a2f02176c36f07161ebc47487551ad616943bd893b128e226c59a887905da26e22e4c78515a9032e0658a690726167433444ad94ce0b5452842278b92089a1edd26b16c1032e95289050f8a175c065839307b5032e2eb8ae30e1613b41db88f510860dec2eb8329095a2a6415180ca895b0a541ef84ad163a2c323e2c7c507261c442eb91188f8b17dc2eb8b1906e215dc27683b71a162a6447a86d710863f4c17d8c8313621f12482cb070726175c177911891fb04245be48ef8bde1dac743850b03d6410a09bc1370c45233619288cc916b08746dd487189da2a92430d0eb04dd11563bf8454909b00ec8a048498e16229241bc4ed160920d62768b0690632f8c28042f581b60a1a066c6d705e9016e066805b1379129e25e909507f2129a412c33f22dd20569488d9c8fc3012c20147cf800e045a3e3c5e111ce210446485fd09e22ff427a47c1920224743af478786f630ca041c107010605523bac9210ebd1d8e28584d0810713c404188368ebb04a46124753865e20523a2c47f017d1cfe3b58d1c8e73088c8114719a06a2682387c481003d1c16377800e8de3210c45087f8868f0d1c1a782b110fd1b761af8fc28d8f0d8c61a884908f902be0af860706c60e243d880211a7a2284383848d0c0e0d8c2f0838900424a2c4c68751113e02bc0768fcf000a05da360c4e722b51aa61538bbe842f11e438286db042e1b1a0cbc1970332218a346c7070039148628385208d17141c4388d6a84db09b444f466588ee1c1c48745838c0e057c3d885830d19196e2f285408c9f0dc45234497835e3fec6288665105102c62f086e5016220d439f8496819727ac06589f88c3306843f446178c6a3cda2e9c37d0de219dc3e9459b86fa1bc4610458f9ffa0b4228fc121078d13c627888e685f300dc8d240838b363f8201bc51f006e2bec01b8a5d05f2020c07c91c3246a23d47e98e8b0e9e3a7436b88431906040417d80a7136e036217cc037010629742eb858f246a23d442182f88b1f2e3c2dc85f71755147e3f684ff89fe00dc57e45098bf20e3c3c3815b0b36115227fc7210b3a00dc91a88f31f961dfc8088af282b71424096815a89e3041c66f44e5864a31f21cec8e715810e661bc8a04806f4a9401b4337981a1c6c354873886630a8c3a9426786ea06bc122c3231d1d01c61ba81af0646457a01bc071010600dc07c85d30bea186c47a884304cd00de03880368483298441a8a9082d704b40948a70806f00dc04180f90fda174c2fa861b11ea230c27886fd01b2174c30a84ff0cb6456c48283cb07c23072038c071048205ac8d241a5988a081a0b5c16b065202d20b5c0370fda020c01b824b0c2a0f344918613073a0de419481af034a446c1048a1718f21bdc38c8d51166901c601b87b90c2a090415680710d0a2bac0c54071a34a00dc12087210fda0a8c1918379006e1ee415685d30bea186c47a8331066e28146358fd300e2299c3708c070f8101c62e985f50c3623d4469884311e60de4038816b161606bc468876d04890cde8fb8a4e866317d42e989f307320cb49568aac848300dc2e9808301f217d430d88f51086090452c88e7156509063f685d30bea186c47a8fd31086090452a897515810906861897b14cd05ae0ae8507193205ac084824084d308843454037806e1f82133ca89106a296211bc70715b500de01b85d3010629a407c84d311ea210c7e98835153225d411b8b188483147c1988b58846f29a404180f909a623d442188e7158623dc406883b046e2b54096878502ae1eac03e86b30c9d08de04180f914d2134c47a884311ce2b0c11b87b706ea28141918c6b0c2d08de540824107321a14557415b8f0e485201bc03702b617e42e9861b11ea210c11b84e50b1d08de390815b0496174c2fc861b11e63f2c28488f511921d1442183770f6e17e430c8835150a2a1c19182ad140a08dc548876b1d0e0b7c366905e846f234c42185d30a0e04240b592790912147a01bc15b0bf2174c30d88f51fa600dc133823714a1099e421848f106a2a5a01bc7210ba617e430d88f31f9614240ad85d30c3623d4421826904ce1b045288037152d056e2788721066e056a30bc2a313d50cde2fc85d30c2e23cc7e58509119223d436e870f066e2b2a387c5f90ba6185c47988c91f9623d4342870f0c321d1619b8a5e8e1f0cdc55c46dd8bf2185c4798fcb0a1223d4421875d0e8a186436e8a9b06461c3c64c816d173e04043b588308ebb1b7454e47458dba294a390c08301f11c3e196907a866f1ec423b8707202241f426a854b066e208a337c74f13d10e661c889f281531c1c6124083a34a020c1cc808301521c3c2fc87d514ba167433785b923f62bec55b87b70dcd1c3e041870f07332bf457983990fda2bea387c08314ee0e540418b570c3e23cc7e586eba0fa2bca355d03705a918de080876b0e450be64738ab684771b9414c823a81072d5c022861505f206443f6861509fe1bf4041861f11ea210c7e9861d906a08de91d8a668107020c59086e1046d020e54785f7010623d47e98975152d) (ReplayFast.packedGroup 6 0x1fcc1d28cc7024215dc04bc3a502c6084410789e7036a264c110927117461c4c4cf40638c2a140415d803d074a331c8d2837302c61184231856b166a1c4c10789e704fa2e8c4cf402d82c6184415d803d234a1324016806301ba037c1ed87b70dce1fb414d809707963cd204bc1630c220aec01e91a5099200b403180dd01be0f6c30a80970b2d0f6e3db862911dd0b36089801e812f0aec01e91a5099200b403187b70dce17bc3f68373074a058c13084270e7e0a6c30f88f311ee0cdc464883b0bee0b341e583cd07b6113c22d84670d7a1aec04b828304f62dd460f40978192081c04b8bb5097611d426b84db0d26105445e886d03923b721edc0df01ba0dbc03e808713da007c679924e86df037c06e83a502c612e2166c4c9234a00b40bc8063857600f41d286150796018c16684111e690b3666385ef0f6e18440b191790b2e120447781151325018e1e582bb007a1edc37387ed0e7e018c79a829b906a17e42ce861b09da0cda031c3a5198e17bc3db81630ad245e42b5855f090211fc4c983f3010e11b435e86bb0b8a008a016c6150a020dbc8d283cd07960f6c15d803d074a331c09f84e10f6e1b9c3f68373090e1324213873f0c3e0cdc2d2907308ae119422486bb0ba20a6c016806285371f2c3748bd90e2e0a2a016c5f709c2187c47a884311e623247e583db057600f41d291a50bde1fb41b98611090e0eac0b18261247a003c2a28b7508fe49fc69184cd0982141416680a70b3a157414d8029005600b4708455d97ae2f4c74a429b899a472440b881b219e220c6a5855d053517466be8f071d3200b44f245a5a34a0dcc15d803d06de13841d28cc7024211242ec857780fa16da031ce051bf2018c6f2455da51a1a5c53445459eb23e240318eba889317bc3db83a502c606d44c982211b760d6c25882cb24790f6e15d803d074a0dbc66391a50f6e17bc0b1861522f2120423f849d0a02264c007846108c60f2c0e98fd486df46943db87ed06de0dcc15d803d0dce0f2c1e682bb007a037429a8611057600f406f86150a020f6c06e83a502c6112422684b9841e084413d81b513b91126308857b0afe14442898cad061e08b21edcc0320e612e42bd436f857600f430a850108c611842f783cb079a083c1418b750892074c007433791ea210c4798fcb10e60cdc2e8836f07be0f6a224cb750c2a140423084490bde1edc30881630dde12742e685110aba008c0e986b089d345740e6445580ee069221fc2211b7510f62858e54870313b43348a5e826704cc73d436fa4d62cba19bcbad16760f7c5b642679a8e0b3468e424b81a22c12104ceb309da4992052c4ed14f100f61258037807a2a6c104803d006e13fc01b837304ce13245578a530b3a134c052845511ea0ab4191832d1086159464c8aad12d62a9a133c26706e62a0c07c8a530b3a134c1b680a511ea0ab419188430aca0f7c0b68aad0c6e2a9a133c37307021edc02286110736058c5578a8314a616742fc836d014a186c15688f5044e210c683836e806f00dc30a87ed070203e42fa843d087e175491a88f311ea23dc46c884311a63f4c41d880d04ce453417d8c831d3a3a2c05381010dae1d3c4298aa684cf184c3dc83730736058c1338b2709d20cdc59142678a0e1484065810104ce2c8a21fc5f50c261fb43dc83730736058c30a8b290bae134c47988f511ee2364469883b101a10fc2748b73066f0ab40388c0f0eda0cdc45444e98bd6032c5f089e90a0a04043a7818f0b9910fe5be88fd19122f843a7807116e510f607c8aad150616743559234870301145568a830aee2a92052c0a515390dbe64c8aa6841300f49528a9e837719347db403d807a4a940dd82090b3a2acc52a82f90fda2b0426485f5246a103447988f511f22aec46c88431fa622fc64182fb1d163a7408080a70e9e1b5c72783e107de2ae455a84e9081610f421f81510f46155a10ec86d0c7d08260dd803d254a2a1455987ed03af2b042bb8ab8837700f4561859d0726075c88c41a592b6035459a418f8b860dba065c12d0f0a154a04fc1b723a100f606591a507960f3404f804506e60ea43dc816305f206bc01e82ad031e24146078c59043a2cd40d080e50376260a01ec1af0c260ea40b18923034a081c104826f169a00f463c90f5224a26945d18a6286df17ac415854485db299c528868114bd027e17c86130fda0dcc1d487b902c60e043bd83cb079a1f7c2ce82ed0bd6169407c85f5246a23cc46c836f055a140c09b82270b9a14142a9812104de32d48d1809f003d0dbe2ce836e8b4b184c3dc81630c2a23343c88d07109211fc14a858d14a22a5c50b8831094d0bb62ce83730c261ee40b182ed055a233438c850317f203e475392350b4a048443042ed87aa0a5417687c50cd1212630987b902c61854683847f0b1a1db468e841111351f163858f008cd32c1465c8afe85db08545338a6105da295a253c7b91a0e1e2c2c68481094e1db468780bc8703184c3f6837307521ee40b18b3507960f3448289230b3a0e042f587c501f20dbe2fa923511e6222446c8669052a0dbc54346698bea0dbc33447c58752324c474438187aa0a541c043d594a22a4465c8a9687032cd4491870310921f1433483d5021204841c084ed19722c121c0c61f114a0e0447b4905866e1b4428148e9966a184c1d487b902c6)) (q (ReplayFast.packedGroup 6 0x11459d4209808a08245578aa510e22622104c20901162ae410483810992022c3d883910bf6057c48d8709129a25444a98955184a21ec42a881302422a3c629909b052a085489b8acb163e09cc153839703820c9c18b438184121c243ae4209808a0824583437f95a628d4564436f85620264885435988fe163219bc60f0f2a096a190cba715b901168d2802d0fda0c840f283370c3e23d4022829f06ea2b047d18a54866f1fb4016832103af075c54243218fda0c847f790ad066d0bb686381cf018901163f68359008a00dc4bd84c91fde0bb45294359808a00dc190ca67012320dc0484045807a0c841ac804512f603e21acc04501f22f2c5334321864217549288945118e30c41db8a78866f1954928424b84962ab2190ca7f152e2ab443e8b04860f12dc6dd410b860e041c0858b32862b223c448880f11c2330a17cc5a709a90b9e3ef857c85b7176c290415b8bfe056a16ac5dd19110b362ff92548597058c5db42b1817222d20b4c5ed02d10a6e0b28a12846b059426542318c061a5a076c231026902b632b923280eb01d466e82351b7d01d676786631e3500164798fcf1d2223d442185d706da01d494680ad01da3f3c0af87b1072a065c002428ba3ea2452134c3a30641098e71b82bf1f2d086610c8afc848316745348a5f0efe0882113cf3904663bea111c70705dd088627687070cd907962768ab883bb1e043d541d38b96089a002c6c51d22001472b41bd82ce09a20cec24115e9053e0ee8a7c8297188438b402d8c2a00b40c440ff896a0972070c4311f0d036e2d98492812f3e64737854f1ef501d61b685d702d9018e35d86bd004500b601682f8809f319402787270e563e9a027cfaf0e623ea2016c61503220f34027807506e61854082802d0a920aec01e83a502c60ca40318623045a04540da82e7037a20a416e87650ed61fcc06d82790e922cd2031c2bb007a00b403187ed065202d42fa809680c700b42a486150b22013c15d803d02fa0ca405a8163020a01d436a80c906e617d41d287f30f3a0a6c2f7861f11e60cdc464806317460d6c516847508fe136c381828703a61c1401140638bde037c0648163069e088c13d80e1045a4504031923d05c248e42e68475093a135c7748e6f1f32102c48640638bde41fc3b4819d00c603fc16d8c8a80c7170c61184bf23c2116403140e1836a3a8441440db869e0ac413c828680eb05e4027c373005a152415d803d074a05c430a8329054202d4027826f0306411c3f9879d0b7601d4311876b1d0e29241738bcd0dd2008c43f868903a60884144801f017a1a74075820f010a165428084110a623ba46ff8e511b9501d615d803d074a013c0c185b1005a152419482a1208e09bc3ce86150fe602d41b984870b220a6c30f88f51086036c1a782b1050a0a2c2b981d303a21c0c80c853110fe48f4165885b03ca01f403a80e1014e47542eb928d084e053c79a8459029615120f2c85b0a62176435f84271e6a115c2a2814b007227920a5cf730a9e39aa06dc2bb007a0e940c185bf0b6216ec0168549208e09bc3ce86150fe6058c691835b0442052c0e9800f0b8a1bbc06d414b857600f4823829b0c3e23d442186150fe60a2438187170d3a0c3c10780bd00fa01d43e582e1020203842eb816d065a0db42928a9881c3187c4798fcb0b6e04b447d8b3080eb16f460a903108b21402027c329057600f415080b506e600b42a483a502c618540708be716be013c03a80bd1a46027c0a587ed0df243cc2e181e5166a0a2418a86ad20ea0b820f2cea924b209e20a5c09f074a058c3f9879d0f6e1dac1ad82e11d8a044c0a380db0296018c0e98ca717750386150832906e60ab481981cf03020a241108927135901d60168549057600f40908329054202d41b985f5074a2f9c063804f00ea1fb404bcb3d012e186a03ac2bb007a18543f9807503a60a6c144869d0aee083a03ac3a502c6348c0ce82e080c7074c35d820e809f0d3c03a402d8e4203e426491a5057600f430a802d009e018c07085eb0a1618440b187f309a211fc19481791302188c3c8878b094e08b432482e681c30e0430f809791ea210c7e984ad07aa0b541ef8b0a80c700b48d28373057600f430a809700c61fcc2f5850b074a331c0b184d10902264c08a843d07f6410c604876d0eca09e459a4097a34a013c01684c9057600f41d28cc702720dcc308861507961fcc1e6838104c6165c04b8c790d7e19e433a8d73194a12f204bc3a5198e04fc04b80e123aa07941ac83d484c70aec01e86150fe6187c47b883b1e6a0e9466381630ad62cd4131845b0d7a45b413c84bd05622e8c76382211325098e1d28cc7024244c404b404f805a4694131804e84cf161c6a3843d0599098e30a87f30f720aec01e850101be037427083730c22187c19482a10a6a098c133836f0d66112c2bf877b23ea23da133c44d010e26542bd426388c2118c1b740638a160e946638139027e18440b1858704ce347421e8a251a461d94011837f04c5013e8d2802d06e6184426482bb007a0e940b1861507961fcc1e687b900c6013c683843d0902264a027c615057600f43f98501074a13843088163167a187c47a88431fa60f6c22b8c7908ca1af41eb843f132612b40da804f0202320c0b6836d152d0f5e25784b1093e134450383d687b7138415d803d0c2a) (q (ReplayFast.packedGroup 6 0x1f6c4a7880d111a0ba42a4879d079a15240d8838f0f020ba418b889d189227a40968373182e0a9c0e0874f0d660ca41078e67028e0b8219fc8e704150bae2f182ea861f180c0d942f581460d6a13bc8870581097e0968fde823f0e9c13c82f481bf0f341cf8327039e104419f834f05660a1c0c48c7f04be1a943ef80df045a47b418783cf0fe6406438b901f0d9e021c103804d176a0124818811f04ed104663f83270a6d0c2e13d830a81c346cc07084111b2d117e14287390511116e77f872d1e99116679087251e45012e05f804a88af0cac0dc444f80962582226cdc314cd012e472804b1dd9112e377881e876f0c942f9417586e20edc0ba40af93fa02ba0bac6070f62178437083710d1a05d2224d13508923d3c3978f4c889344d422487291e9511263929134881b1bcc2064411885e36a2206c3f12291038621d80e087b7163474f43d7874618621eac5e90ba50ede303901285d71b841758974875b1a0c402435586aa263a1a2c34520f50e466b587571282235416a42cd8efe0b34261901082eb0574370817487030e1c5f9436b8b0a20e21a9c7550ea624a21a2c4c305990d0e302898c867719dc3b743218c82346213bce651c4a05446c2414ba0ba052a08fc62f01b21fc412686e503a900c6071811f06aa0d0c01886d704ed0c5e002820b187606c2182c0450dc20932173c045048231dc0e542db808a18940e542d98dc218920bac37112ea189460c893b005e3f3c0cb817506a605da161c2d918ce1cb439a8fb4853f117c02091e0822b0dec3b581150609053e1cf8797029d00160028ad084a70014555424d800a2be2120c0051611082e0028abe83ab001454a41cb800a29920d9c005160506c60028b1683430014576417d872a181c1e9894d109e16040ba877b0a3d046e1b8836b14a9042e2c58542808f073c863829d008e072c0d8829f06ea0d1494a821b1ff6120c56781d501ba08b41dc8825041606840d9810b023603dc0be8dd70321082e8638047053a0a7c0e781cb0362120c0ea80dd0772209419f853703f247b412c41b18362021c0d041d5808e431c14e829f06ea061a0e5c047218e0a740e5869d185e1afa0e5c047218e0a7414f81cb0906073c105824f03aa24ca105c29d008e09646f181b3218e0a7c0e58375252a086c7fd8483068a2b3c0e78187032205f406e822d0772209489f810b023603dc293902c8397120c8638047053a0a7c19f81b104b2073c642905d039647b413441cb8012001c8e741a185860962085c6a50a5e2fac13c8798808f08a424190c705b60dd41bc8253049a0a740e791670416011c359835d014e042c0d082fb1096251c4ba8fef156d068686382e7108a210c40688a1004243543818afb16322b0453f89db160a2c2c3e381a701f1042e5338a550eb2042c3708a5c82170d7419d87c2808f29643fd91170086011c8b3834506862b3c0e783170fea0ba4305871304f2068408585e51d35042e0858aa90e02090470d8e451ad2385c724866b0d32072a18bd1170086011c8b38703039e1af44569019139e13f43ef8825028203e4559810711022e045cd87c717310b9e80a8ac085b70a748638483039e086c04c8bc9213a445c44a83cf03620b0e40e867504150a7e10d9103201509ce3b682ad064a06dc04f82e306ba1962120c11b15521c04719414d8af605342be42218f221c520a2c3ef1a8e03cc8298145142108263dd87bd0045016e02d817483cb20540f28f91086e3daa0f2c43b2431076e30782e683af0a5c55640a58c02057c3d785db0d15024687182da808b001458a402d8efe1722002c02d000900de4508032800b08248d280050f7e024413981d6800b024456091a5053e17b43db80a50bf208242eb8091006e011430a84ff24d62ac430d81db11e600144648a6f02c6088407c850b108e18442e681e504822ae2110c0910efe088455c429f84120a7c05285f90122103455d429f8412175c05285f9012200dc02286150c3623cc47a8fcb1086234c27f91a505860c5c2648509053d0c5e2eb80a50bf2186c47a884301222a141ef8aba85872e4c5c882a18c8e326214fcc7303b61d3c16a8b7e800b024401b8261000a2a12104c09114a902961508091814a02441044273806e132414f83750b46134a048cfef0121082616185d5014a082413942c3814a299a139c045167e0eb42fb8272814b0c5c2fc80a50b7216748f840a5862e17e42dc80a48483032423a8320814b029418b85f90bda1edc2ce861b11e6232412080f90a160b0c52781630c22211c2e68a5f019211d427683218e0e136a161c037234a416418b4241808a09020edc7b70dea06240b1839f04360dd4317835b017602e4159822d03b6007a052c59d062e17e430d88f31f9602942dc8a571ef2297a052c3170bf218542dc8cc90b3a0c5c2fc861b11ea210c1c084c9062e17e401b832116ce29441b38a6111ea22145d782c301490e065e5859d062e17e430d88f511a629845d79138862f011418b42a1808a2b0a0a9cebf15fd029647b883b11e63f2c15083270cba073c0908153040d00f61938d38806f00dc2fc803d006e0e4c022859d22321c441774037808a029401b831794d21674861884311ea0edc58342098bf2202a01ec03d0b72294a052c045250208245368a811236254c46380a50c3d0826016820884e7) (ReplayFast.packedGroup 6 0x9063d98079003e0284002801b0b9903d607a8a430891085603c806f009a1ecc11c82110a7645cc22181e303ce03943578079209a02842b68906842345cc22181e30d5e0c7c149806f009a1ecc3579173088608e403c8179042a084211cc5e5000908d61278308842315049158210842b142c4164211a0da14a2107cc670e521cbc792401b8d5e01e400d420d84460bbc3858aae837b01040de420b9806498a0f2c761163507560f28473005d074e277802e8397072c22d86168397074c0e58efa83a71cd43958f3a83971ca478041bda1660eb420141b78bd200120dac573105a0a120d9c40b005d06c601680f88347162400241a1830a0012070c47101c200ba066c3890199066e0b185cd0142060a0c8d207005d063e1f1802e831327fc51a417f8aae167c2aa416f8e663cd2066c5ff0efe490a047c5eb0bc60dc44218fd30c9e05bc74e85c3019900be017808f15ad05b675590ee826f050442389690f92453a06fc75718dd023e0d0818503421fc40478a5b01be3f9c57740df956a29d406f81a114b61fbc09b840f15e104de0d087f115dd037e06f8ac714ea06a457840df8fde0682047c1a10fe2037c425894710823f2c0d081370fde05b40bf8189011e2bc20c4ca5b0fde2d2c5aa88ed16862d3c22e907d0d0a2d1a047c0df10823f3c42181a114b612ac0be808f171505b60b68ba882ff04dc06f884314b625b40b68cb916a2023c5c4416d826e037c4218b8d011e2d4a09bc1850341037e425894710823f2c0d08a5b0fde1fc48008ba9030a2d4c9098ba4811f06a43188ac680b7142c0ef402f826e2bc402d8aef005e40ac047838500b62cdc1d988a11fa6296c745817f10860bec0538c8302023a740d080df03122ba206fc08f070a00bc815805b166e0ecc4508fd314b63a7436b8e8b0e9e210c641810105f6029c80088ed01be2d8c4db8b86811f2a84017c13715e2296c02d808f005d02de0b1860b0f7216146838139027e10f4387408f98da2bba02dc7eb034100be09b8af103421fac52d8363005e016c4508aef0bc62a2c53a821b070e0ecc14888af156a3fec0d780a712b23f1a02dca5b15de00bc4be8a7515ce05b4302838700b62852017c261026e06840b18a8b15e21ee43f58a5b166e2bbc0ae87af1fde2ad47f58aeb158e0a9c1c186ff113e228443188431fa60bec6418a351d3a00bc04786d91fda02da0c4c6d70e9e18d4437909482db3f3c2e7413d864a1e9209bc38914b6008444f8fcb20fa2b9a08ac3fb033d041630383951f9e3f2c74887db253204843bd83c701f1037e3288aee818f1d5c1a987a8816b100c957840080e30fd408a4045874e48da01ecfdb0d06066c294847f080500160c48191007a1fb400281cb007a031c02280710202042412080df016a0f2c171876d022902d659a83cb0ef60b8c3a7892c800b072c01e80c7008a01c408081090482037c1e683730c261ee41cd80b503aa23b4371848b12823064126880d014e06d40db8105140e43cc08a8b3507ae163400280f90cde063a08ac7df239a09e2082c1631a5e334c3668d23055e111205acaeb058a02d206fc6130f720e6c0b180df035e0dcc1518c1b06e60f2c16e40df84a60dc43d7837302ba075410a829511da1b8c245893b1282250c1268889101a21dc11c81a301be00141c5810510c603e415381d31a0d04164f486a91139037e1b9824480e3011406381cb007a0b6c1738c8317fe1b5c3718305108a1d3c0ea883b101a01c40028be101f22f8c1b781a10a0226d45ed877b130d031e0e5820b018e3fbc02240c78fda00f608a83cd04a6072c0b68005018e090408281b10fe60ddc2f681bd036640444a7880d027a03e44bb87ab0e9e00f409b87d322d2037c10d8180837b06c43bf80f9027b037c4234137879a094c359803d007e073c193820e807b0f3412986b3007904560e5816d000a031c12081050416041c1b481b1061e1ec41cd816302ba09841c98709123625344a789511fa6203443d9001008a1edc1bb85ed022a03e43bf8977136a305c3a781a10d661f4c1938137027a01240438211041a0a4415181c1232a075209ec1170ee60acc62b831b04261b3463a8821046a0af45218eac826f389c49c8e2a822b0e6c4238c9301d232d41e588ba820b06c41878163055a0dcc19181051236253443a81150aca011208ac32306e60ab43db8e870ed6140c16f8213048607541b682950f0d041609b832306e60ab4129813d020a1fcc0de8115003d031e0b6800503620c3c0e585dd02120b044a6892b1236094c170820b0d0a07543f9924111ae031a170c75b0ece1ea2160c1cb0212177442188d31fa63554022833f018f1edc0e585dd0a320e6c0b185030646031c3a78ff501f2211c1d891a304f643aa063c323055a0ddc3db839b0e463a8c06381190d22261435682c10f32194c0e788d104690b060b188470616324a0b6c1b1061e0e6c0e58781071e1f6c4a6894f12a2210c4428fd3101a203c17080f903661c1c4da81a102da090408483171922324c074875b04160ca47a28f551c4e15ac7538119224e331a0b6c16d0e9e0b04745820b0ed6011218bc5dd02120c5c648875b04150c5e19480b5248207520b6c50b03661c1c308830f1a3a161c12685e112ea11dc273804509aa17b4204854105ee0404197816c85c306c4187838f0f02))))) (q (q (q (ReplayFast.packedGroup 6 0x7c406083d5185e121c27e86410bca2f2483480ed0d7a121c27e86770cf208143208201185e2f2483482e10cf605b409a82290262215c38f81f10cea063c5f48c2106f243da0c7c18f1b2a35d48bd8da2831f094c1ad92a11dc5030633d848709fa063c33c86750cee1904060849103be1fc440287eb01860cf41a090191b820a1c45b41df890e0362076cd7b04a63c22060c19d254641a447280c101da2a420cecf7f04a636820b6c6bd0506074c57986bd033a0a0c27086790cea19dc4f8816d15b6001414186b303be20fc57f41df8bce18cc29e416d8d7a0a0c33a867909c200146f584810b9612f44f88bf1033a259c33b8a5f1fde32e455c8aff06520cc40b6419d8d7a0a0c0ce80050fe22c120cec0050d7a0a0c0e9896709c22b6c33c86750cee0abc57d85e90ba6077c3f58a8d156e297457e86a31142210c7ee82990dba067447280f8855f19e433a86770c822fc44f88deb097a172c2408b0518e6077c929816d157218cc8348aff0eb60aba029c05317b90dbe3f085390637190418d801120d10da60ea836909790db668a82451a550da681e86cb12e50d6e12982811f010d566d68f95048a0a0413d8fa91ede467c7c54353862e3f0a1a7cdab04f63e221a2c4c51f290b861708f831b4a094c7b3433fa0063a7c3f442f585ea1732193c2811ed90c7e09a92930072362a170c2e11eba09ec6c942e185020b8218dc64307f2121218bc36306c22942187cf931efe108c738430b84861eaa184c1b302fd069622a89af03490c1631a8304860f25bc59a4305a30e3dea180c47f12e50bee6be82531e0d0bce78c8f07049e3c2a177c5eb0b690b9e31a81d485c73da47c282531b4d0b866cd824d1b49035e3ef80d685bf18d400242dd8c12341a16dc63300090b0600391e0857b0f4c52841978d6a1e0c3d541779cc63ccc2a78f48821b0af47c640a5800a1fc458c409596160f7c53340919972294200bc6010bc60e1c0af83650f5e355404880a50a0e24ec4a2810d05823f3c0cb881113ee05dc17d8095002e12248db42c98e9a112a048c0911ad507be07082c91dd207bc79a42c988d23dec07082c900ca3e4434782610392219483c82df1e1a3e443988f9323da3e6479a87a31f2e07e43e5813507960b743fa42c99ef601942348f9101c20b8409a86670592215c16f8f0d0e62464c7c98dcb0cfe31d425b881d1f321f2c16d42e181c207e479a42df83fe3cd216ecd150f721cc49148f931b961f943ef84a516ca3e6429482db8f463e5a164d0cf0e3e1a6c14f82c91f2a3b2c2a48ea90f0a3e62164c0650d261c7c86785230e160202162c1d304863e42161c1e115c10b061e18300857b1ddc7d942b38d860182157cf8d1f2e09347b8426b8bca09aa151c42707cd0a7e21384148103109c209402f810200ba14ac439005d0a0e275802e850310dc017427f886a00ba03fc07f005d09f6219802e84f710c40174257885e00ba129c42d005d093e215802e849b10a40174245887600ba121c6b9005d01c60388f86836b41940da423d86ae0d52111c7d5044508d61c4834483cb17b40f2400f836e003a112c5710e8d088633c829e83cf183c11041e18fd600120efc1b7247906fe74492a303a904ee00987ce81eb13742d084d881d745c42858c8e80e339dc2a78fac80df17c42e6404d8c6a038200dc6af0d0e01340f387b303c201bc8b984410276083c03c80f5000a448c00d844300e238540ef840701d61b2c011904d090a1d343c780a30eca498411a81be81d703ac2e641dfa24641340e5802308fe2e1400f8225060e095a0e5c74d0f1e42fc9308481028504ee03886af0e3604ec002801b0d0e0134891806f0f6601c470a80f50d5e01e4368927f209a144c4238a230e76140c0c3413b800a006c343804d22461ecc03886af00f2101c38d927f01d7142c826407181ea01bc02687b322e6110c34380710276101c0e5800d0a1a0014891801b01d61fac0ef41cba2e611040f081e303ce07060e5800482771abc03c84b7094212cc21f8005047a007a038c00500de1a1c02681e70f6607848b981cf0276110c357807903820f84891801b049a101c826850b24fe173438b84750fde1fac0ed80710242090c12282f315a63fbc52b424d8d5e01e4826801b0d0e0134891806f0f6645cc22181e703c2078c07a813b050209f418f824d0e760b2412785cd0ade0a4a127c47f09021c5c4c987ef030d09361588a2313262e14251862f030d091656c8adb15c20f0452c424395822ae452a83c1156d090602980d28277110410740f5a2e611040f081e702760a0c07a820f8586319c107845881eb1abc41680f5244e12cc09d827b04fe01bc02687b322e6110c0f186870d5e0c7c10a82430b76090412281bf049e30f2122c2af0592493a121c4b3094201bc2e6851114c61cec1648292847b413400d8b84827703d491381e300de01343d986af0d0e385409d8211047a1284121856d01ce18444c285cd16de06fa121c6af105908f6343917301ea489c09d82110882110c357882d1c2a1abc03c823d01b6305425f857d08fe332a09dce150d5e090c09d882c848701343d980f5244e01bc8b984410d5e01e400f80990422455c41682158ade15d40f542118bce001207ac2110a5608e4037804d0f6645cc22081e30d0e079c10a828304fe09ec16481bf01ea) (ReplayFast.packedGroup 6 0x113c002435b881a0012085c10b000905f60be800486b320140024331878e0012194c41f00090c7e4728004862f3bb4002430fa2920012182d04500090bee304800485eb161400242f18b160012175c60b00090b9e306800485c71fbc00242e189ee0012164c62d00090afe3158004857b189c00242959e0e0a546be4045808a0012159c3a7040d071e00285e70d3a071c310871a855f01b406a429f83a604120c8c46f03210a1e1738004807300e486e4273800a18cc026c04d000909964ef800484a7014435f42339afa09ec7854231800e458a113c2b11325087e039906c83ef42841ac856c8143028404c9044839300dc30e8104833b0a5c529418fa0fe0b220bac051203d00f60ea803d02db0db45ea40ab820a017c0d0810f14f1017e1b889ef1286245c462893b11923f2c37087af0bc2057423b921309ce1c1c30182eb202208c461684f522b6225c39b84d50156093c2a5805f01a6476c14f410f872a05d2082c005021e2b6408287ef15f904160b68a77031e2bec08281a9159104160828ab7021e2b6452e816d081e29da0c7c10f030a2b62087c10f03922972087cafd021e041455b81e115f6063c52e410f95fa29740b68a7715920e3407c810f03c22bea087ca5d06c605b453b929d11420e1c0028dc307a62bd2082ca5d02da29dc0ce8ad9070e00145268afb020a2bd408787eb15f90416002816d14ee067456c8387149a2bec588889f020a078457e419d800a29747f787f115f506163f8800482db00140c28ad914ba05b456481f715fa06743f58afa83ef001452e818515b20726010889f1f960e24375416d800a061456c816d15fa29741b1889915e505b61c1800514ba1fac57d8a4d156e0e0c52e88a702da2bd20cecfef156e063e636813d151905b60f08afb000a29743f78ad918da2a340b680f9031e04f4564418f98da2a342f1812d070628fc5e381f725161d3c08086d711fd05b600287ef15b20f4c0d388a100662b2201bc091151205b407c8005031e2a643f5819d0a1600142c287eb23362a5c01b8a6b1336227c7e78a8f17ee1814543898d161e04840ed4037800a069c15e8a51006e2a1a0ced19b152e2a446b58947102628742e0929d150e2a144668a6a831f02445448a8f0c061c1c0c5c3171a790246002818f03160244548418b800a05b407c818b000a0674002817d14a105b60b68a89000a1fbc0e4420780a20f420e4ca990392335c53541c982da0684544416d840e2a5c0b6886714d505b60e4820702da2a1454b919b14a20e4454885e3043e25144a38811102600cc23e83b5150e2a0c14883e5039e09cc3c68793023d087e5288a970a9200147458e9d0e9e1b5c06c8a8f034a272c0d982830609081e00287eb03932a645a28a50833b1fbc54c418f8fe22a5a0c5c18514d505b65288005168a3fbc54c87eb152d04c610d8a1f0509037606e8bb882071cac3d5406f85ea01ba076c7b90c261732040c5e722ad01860e49183010101760158bdc80a305b414386790d7a01448b981f300ba03b2028c16d050e017433a8f39050e01740b686790d7a040c098806117d2098480c87d50fbe05b4143805d0cee1af432092a320d248342a480511dba062c43488eb1e7a398479f86990e7a0bc43c4418b83921a6479f4061820605b4143805d0cee1af4320865f03163b249068f3d1dba3cec6fa8e610d8609c40308f350ffe3cfa0c5c05d02da19e435e81319df6080c07641038cf605b4143813500ba19e433a86bd0c820a44103863b0206215c38f818f03160a4408188570e3e04c20c7c6410c762fa4130813182623b720c5c261189a0992098c5231e61040e7958227026103b67958f3104a63602060c33d1ad901fe1ec90c880bb017431a8d1100bb03b40f8820502da19ec33c86750d7a04d418f805d031e13ec42b871f00fd017602e818b02da081433c890301822fbc6c540c180ba10240c5816d0cea1af4320810301820c3c0a88e38818305b40f8805d1206040c0c5867b040a19e418f813501da19dc35e865f09f608cc42f88b101820fb428c85930ace067428d8abc833b3864705821f1c75040e02e818b0cf605b4102813501da19d433b8da11b4a359c11982bf0a36040c060c0c10009017633d816d040a19e418f813501da07c433a86bd0c8a36740c68ee91f2613ec42b871f25423e544568dff00ba1ed41748699223a3e620c6cf5f1b3a094c7bd418b831619ec0b6813501da081433c831f0d7a19d40c784fb10ae1c7c0c6418f833a3d8a0c6c0ed03e208140b686790d7a01fe0c686bd02da081433c80ed03e201fc15992a1031e2fa413081c9038a1a6417482af05c50ace76f82531dc50abe32292a1223a063e1ad8f64831b362c6ca8d75031e148c1308be88317240c35e8641254641a43ff8005078e3a9a076c6790402081435e828702da3c3478286771e2a35ec07689031cb6054470e865f0cea07c478886410ffe3b2495190691e2e04ec0c68ea7065242ac472898103150a1e35e8ebc83bf0bec785418d9db209941598f128183121c0f88201040a05b433d86750d7a13f409a80c1045206340fe8c2f0262215c38f83d503be0a1c157818f17d23084023837506f20caa157c6430c824a8c834920d002212141e4870d18810a1e32186411e1a35ec1298f09254641a495883c883bf1af40b682050402)) (q (ReplayFast.packedGroup 6 0x2b4a205c28313c50776562824303b90be614181b305f21562203c4810109100e30184df0fad10063db89c087ff0af44cc411d874204720b5c1b102d5019e0338069023905160a2814884d701a413543f785c2158208ac50b02290e4e17a839280b70bd402d43b18e060ec209bc2f5026d082e0d1820a87db068c50540a188d202821f3c2390ec503b60b180ec81bb0e9406e43e385ea10f21ecc2f11a850f5611c928487a70844310439585ea0e521c5c2f507150cb611c853c828b0bc40a2416985c205a218ac5fd0629031e063832d0ea90f264fa8a34878f0bd41c5832901e61dcc4fd8fbb07ed0d5e3bf8f9886830b7c7c8410b8a7a042c2878fba866b43dc08642b595ba0ad4530416b81f205ac1e6879d02920b7c173ce5f1cea1cd439687331cfe3a0c84f8034851f0e941738163051e195c1a0835700dd0bee5668781161901ae0358a68856b2d14586411585ce059c08a40d181a229ca133ca6902db0ad452740d181a22a7a087caa7052e2b7203dd1b1064201ea043c4fd02d902160438085003d030e061925303460bec19a85630a1609941338a250832043a1ddc4770a3904a60948109231e0cb494f439b8de20f7a062ccb914f5019614480c508bd018634d806500c10dbe528828d16550db60ea82af08d10cd6021928f01790c7633f82e702c617340f5833480ff01fc193805103e608141b6901f06390db619382050292398c0b580f884fb34ac681827d17a90d3e2878386864f0b7c16d80a085d70bac8d6431b85be0632160c3b51fca2722104c2fb1b6a106c1048672857f08440118a63223d0aee5728186842b0854067429585be083a122c2451e310636235818c848b35f41228f0c85030844104904d0046004c23f8c7084ff0b7c786427b84860f1a138c65321e107b617a828082db07540b680e08357142c05ac1d9016901d612c807482a3084425f414d85f6053203ac075006d052e53d8a7f073629ca09ec44d14c1043e1048166820f043c09e8106821f0414087810703420e7c0a58b0702a22ae452f8389168a229c2f080f915fe1d443b58101062d05461c488c114bd052e0f08106827b06140c3410f89ce0412083c107020a139c5828a7914be04f4087839f05c62c1a09eca35128e204c4cd410783420e7c08284e7160a297c370823b091e189454788a1020e00cc55c813d159504761738182822703cc024801e81a70a9445b81bc816b0bd4143405d8472044c4d4405584221a9c0a5402f90b2017200acb7117b9000600082df005e09ec16d8f928003000416f80151efd00be00082df1b42005616d834e80132a0453f80ab149d000600082df05b63e4c1f083271b550006004824300aa0a5401780b522e63bd40008fa7211e1ffc73e8035002a219483c80d305f6156c17a8151096a03bc7218dd31da62024013865f0c8206ac83482bb0239034e7d3908f1cfa08cc29981511c8502d601791730012090c02a80010d424a8c8388ec9000e47e417a82dd0936128c0f68ef11c0a3ebc7c992bf1ba100be1218f7500231a8412940098486015414a800122e600247ba8ee10d424a8c838920d1d9200446fd84fd1ec60c9c15f84850d9e00ba004c96505f609fc05a8009000e41a4263864107fe14a41b640559a7633c433c83ba805f3ddc13886951cda0154017815101a638c4046870d1b910afe00082bf07910a561218d911b5e19e4350829500f6100a14ac6a10cf22f7c00092a320e245cc76480071af235848f082dd0936128c6d08d5f03da023431e8db084ff0dbc4014233a0d6107432082c0839b0c8431d41278c063b52092c3631a79048e1198f0c81a7034c091812509d1034e0ca8807100221ac41781cd024e034a135c211209e14fc079801e826345cc09842638d3a094a127c389182d093678c8d7d04fa3c2a118c8b7054a0bca117c24f1e6506f614a8f18825f08bc09782df05b608c40de87cb190a18ea0dec12f05be0b6c0de86410cfe18ec0ea41bd825e0b7c16d81bd046305b40ea41bd853e11ec09782df05b608c437b86fb06fa06f475a827e8463192c31d422f85be0b6c11886750ef2407c14f825304523e6464287bf0f963e5c39e824d031a36746f191ab045e4a4c09a851904c62172126c7a1049908c616f82db01422ec4139416d82da08c4838416d87a625944b3850b05f608e40b685cd0636100c3f0800704d50f4e75283ff13221004320807b01c10a0617d82391195095e0d98f7a849b081412b418d831a0a046c6824d1b2d0a060c6827b05023d621e8c2eb05650f3e14b8a6c849f3d041278f2c878f3bbc7d482711c05035e17d85c324c21b3c06b857a87871cd43998fa687830df41ac43b1a2661ca43928fa6813b02f4061809d06e90eb65498b1884d708e4135816d001228ba0b3c21102ce40121cfc10509ce2b6a02dc2fb00b5076617d825302ea07621cdca1d14e10e56285838684ff3e5c7d5827f1ee10e4e1c5895f06610e4612981751815016e11c805a84af3ccc79a824d1e5902860508f5f1eb2095c7b540a181423dec1278f908143093413f8f86800b0284002436b86d600121c6c9cb00090206040800486d30da4002438ba00e0012135c26b00090e1e707800485bb0b7400240b7816e00120dec1bd00090dde81e800486eb37ac00243718cb60012025c04b000902d605a800486db) (q (ReplayFast.packedGroup 6 0x2e41f982db075608a41088447233e082403b807901f20694140835104d2052c00b80658702219c125401787560a5c08781d7002e294a02ac01b0fce0fcc17080550d4e1c6c0328083043e01cc88881508107015400d83f30fce1a9c38d821b1446106c14e81b480cb0694116822680ab0af400d82db0fce1f7c1f982e10f72010c018822d02f21c6c81a857f18f2145c07081670109010e00d82db0fce0fcc17082b11446021415e80e118f21c6c10d829d1d6100b616d800f052e0f3c0998a9c80370b7c00d8b07005a0a0c04182db04863e440088175011e0ca407c402d813e006c583803102c6020c16d800f05c20fbc0f28055005a0194639838d05de150c54c86d70dde1144053899700860a3426280bd155e15cc06e40658036027c170808305b60fbc0f2802d14d2003c1d5876b06222b0c1e9830f00c6029c1e189ba80ab0fbc17087b71a3a0fb43a282dc805b006c04f82db01060fbc00782e11e6a233c609827f00aa0a641ee8a990dea3e4a00dc09f0062020c16d800f00ca1c1c279801b05c20fbc01b81e512d631cc37a8bdb061e0f4c4f880bf07b2045c4848a4b0596082c03180e921ea03e44b7820f023a00b44678f54803700c4032800f09e63afc4a8880f129e237430187070f6e058c041801b01920a0c0188083001e0eac01b896b0dea0ac416f8bdb014a0ffc08e80e906563cea052c121033e0ee407c81b105f1006e14183890036102c07c847505b901960188083001e297c0528a8f0d462284421829906c61edc16d83ab04220d4c07c850b02d207b40d5831d00ca04dc743832a814b003c1b1896b18e62ae43a7909b0fee228445180f9108620340b482430f59020e00780830712029475f87070c06255469e81250316204c1ae835f06ca29541da8a67052e1bd40d78c9f14a5029657f88a714bd027e4ec800e81072c340418b19197229a2041c031161a1edc0b1800f010629a445389e106660e0c14c8ee715aa2a64045cfeb1585020e00783bd114e29a2024ca83154e0e6c5294031880a003a00dc1b31d7e1c1c4a8880f01e9003e16d80c700362b6c063801b14b200c43fa8ae3001e03e43bf9011129a210c469804915ba0f7c16a89791511012600780f90062031c00d8ae30efe40444a788dd011617fc383808302420474064809f0aa210241d0804905c20fbc00282650142304c04281f31435027e2d3854d0805020e01880c700362b8c00780f90efe40444a788dd009229643fa85ff059a020c2a98add156614141f7876b0659023e14182df04ad022e063801b00622b8c5398237001e03e4063801b00621d74571400f818e006c01887f514b2031c00d800f14e600c4571804915b6022c54f83eb151226ac5598367242625344218fdd02d22b72007c2bd018e006c0188ae302c6050442380c915b61c1c3fa87b7001e0cc4683838b0ef611d42048402801f031c00d80490062068c3fa8ae315b61c1c52c884702820e840b18add0212023c00780e9192632d408c8e3e801f0dec15687b7029e3fac691818f001d023e56e81090bba2acc7ee875b1dce0ccc65d404985be0b6c063801b00622b8c56d87070506090c7c882631f2900c6063801b0062061c0f081a7119a2eca018c0c700360b6c1d18adb006207845708a59057a0514121820705060d02018c0c700362b740f08ae101f2037c52c401b85c60b6c01880f900361dfc0d08cd7149e061416f8a7f197229ec047894d202229e2018c2db030a006c1e583cd05be00c41e281a100920294062817d013d03164d5816c814b142c1e683cb030a068453f8a4f028a07b40ec8cc104e501260d0804914fe031452740498342006c3188049013f26ac1d64049855a15944d5826680630af400d82110372142c03283ef1a8e347409d81bb04e20f1c0188717038227ec2298f2704b619f40e58a4b044601246e38f3b1e023cbc6c3890b1d59019612181d91e81006e05282bd14d201940ad839719723fbc4b38b0d15860bd40f6850b06e60ab41f18323035607640b384cf04e6050c00d84e480cb0e5c07c81a1150229a40948b0d030a2c647f78ac306e60ab41918565109e05cc8cb80c9155e0f9404f83cd039e0192063c127018e0b8c16f815b07960b6c79a8283160d056e0c28b1914d205148f940d1832209f404d40c7824e2b8c16180d101f22b143c2812d018e2b7456d8a59028a0c24953830a828b0bc41fb40d1824e2b8c06881a303c22b8452c8cb907ee2b72068c12715c6034412182f515ba0784570831914b1034656d8283024e2b8c0a283a7075203420a2c2bd0486081c1a040d184862b6c54f80e701a21c2c70382631c05049e0938adb0e0e180c562838f0fba25344a78843101a077452c87d50fea0b6c648874f18e600dc1ef8add07de347419680f90a0a056a093c7d5034205ac1738121081e1e040a28185024d05168aa82f50a16051412181d905f6394c7d6414585c2051217dc50b05ea43240ec804c85cf1f540d0816b07960f340c2812707160b9c0f68cc085cf06843ea816b030a049c16f83cd05ce0fbc68e820b20c5049e0938a57081a2b32093c1a914f229ec0938a7e85cf1f540b582fb06620b9c5a09011129a253c421880d082206a453d8bc314fd104652b8acd0a8e2b4a17dc77b06620bea207ca7101522b2a17dc7d505f61e04035840d9972) (ReplayFast.packedGroup 6 0xaf400d87b905b6004c00c80250022010c0058425019e01dc2b787e905d62cd419e83490696391c14380ef042a03fa005c2bd0086004c00d80250032078400783ab0016005c587803d0c7601b423d91a10fd202248f3803f234e115a01ec00b05b6004c01e8024802f009400982db05be06fa005c0250032004c11980190026010c16d801b001e0eac029800b000e0ff40a68073002d014e00c801300860b6c012801123c246c4320863b05be0ec41aa40438036004c01280190fce0fa4003804323c22fa414e81308087009416d801307d201b401ec011050d0096009801b001e0eac012817504c6005a012c2db009a006c00980250082003c1d5801e804b004c1934019857a004c00d82db0032009407592a3040e0cf41a4803d040a07ec1008255018212c425b818c807b0af400d8013004a00641318b3505d60b6c07592a3005b03e416d814902ed009615e800f07560b6c00d80130032009407c803d009a45cc51b80cf034a0cfc80183a3074e00b461c82db04f6280201ec0f905b63a2419383fb2192090c0384025857a0ca45cb83e9002d006615e801300361ee416d800f075600643a08175004a1e4453182df17b6007c01e4025802605d474f832707f6006c16d800f0756007c026401985be004c00d82db001e0eac0ba87e30fbe290400c83fb07f20f6c070801f99fe061a00cc2bd063e0cfc0504013857a006c16d800f07560b8400983ef0032007c01287e312de31e483a879f0a1a0cb2012c01307de0b6c170801b001e0eac012838d065a1bcc2868451002d009600d807905b60b8400983ef0032010c00783ab0036007c07c87e706da071c10d8279053a14340da83d904ca304c0a38176803f007c01240438c8219dc5a44025857a0e8c1f782e114821fa44d083d70f2625bc53186770719007e47883ef05c21ee41088187034a099423481c71fd6042c102867705d90066009801b001e0eac00c81a7030d006600783ab030e0af400783ab0036004c1708d1d1a8e0b5c3dc82db11e2341c285816707de14640f08229090e05c41d4801900861f7c06b8065172e261c00f80b7239e09ac0898771004a40d413080531afe00e46b7405380ba37146f9808d048214b4029405d80720a8c6ee8db9115602348da82408087142c59a8bed07aa19dc22440198a1601740798ae513f6076c16984488027006c00783ab0086006400987b9161e005c3f181e1030e324c6028456802f2cd40c34013857a0b6c170801b001e0eac00b835b00260afc0c3807d0752069463c80a080fb0af4007801b03c20b6c00c8a41002e0d6c1eb83ab00261dbc17082bf008605943dc8ba1030e2cd43308c1121ea309c03e826f02b208940798b6703d626da009c2bd0032006c021801302ca0b6c17087b90c9a14548268081169203840f5820f03fe1122040c2bd0086145432680190036004c0b287b900aa07ac00c801705c20b6c04082011e6a3d0c3928f448103006c0f0825903f606bc0dc4055a09a0b6c17092671826080c79a8efd0e5a3d1200bc2bd0086004c0b2801b05c21ee416d8211002e193428a904d0b9a12d4050818d094a080c1028f4302de3bf200bc2bd001e006c00c8a41008605941d582db05c21ee400b84b500c60c1c0c34017857a03e400c8a410086006c0f0800f075603f4040864107ae01541d383a9002e052a02ac2bd0032010c0b2801b0f721fa41238c7900a90206170802314c60fc44f8405585c20b6c4b78b65041d006602180130016059400c82db00360b840f087b9001e0eac3ef87e700aa020415d80f901aa021404b808301ee03f412385310e6a023c19d8070811f0cd41bc82e513b9020e15e80430026084400783ab05b6006c3dc82e10fbe020415d80d503c21f9c02a81650105021615e801301aa0594170821101f6020e93f84b500c60282040c2bd00361ee40f0804305b61f7c3f3805505c2003c1d5835b0ede0afc13c8c790d4e43d4234808101b615e407c808321ee04340798b671c81020e04183bf136d020e137818681030af40b2801b03c21ee416d8211094207ac5c280f701f603f407c810d148647bc87b4055a06a0adc6028700808700c400d82db00aa1f9c02182e1010206940c68067010602ec5b44083880e0c12040c2db05c2058c00d80550fce1f7c02181e1001e0eac032801f097a0c1422880d7206a05044e28456803f02ec05c801f033e30aa032c35b17d202ec05c822d1325015615e804305b60b8400d87b900aa059c0188b3501022fb41ad86f3017601940cf8a0881030b840d280850319015602182e1003627c437980808087006c1f8804300aa02060398079966a00c202ac0550942006c10880ed0061010e007801b00aa12841d58211008603b40c3404387e2006c03c827904360b6c3f387df00aa1bb40f085c70e861d2c28889c5141e03e487b8249036a010c6de810c80f3006c16d87df00aa128437682110e3640d4353804320ee039c2bf851701d901ce5f6924680ab01540184065803e288c04c8080802f006c0f08229002e003a02ac2bd07e2006c02a8a4107ae07843dc800f0756058c59a910117da491c81f84b5136e115a02ac3f307e20b6c170801b04221f7c02a86530c961b3c50382bf0172007c039803101da311c28b4017802e003c5d0806480e70af4007801b03c20fc41708ba1057e)))) (q (q (ReplayFast.packedGroup 6 0x40968785070604140018a190ca20014001812d0f0a0e0c00b83af113e228c44488d9101a22740d6817f13d21eac15585230d6e1dd200bc00307060cbc44e8013911a228c7de4003800204b43c28383020a0a6400b8013065e0d7c1b28363113a001444588911112230c470883d125205fc0aa815706161eac01480590e6a2f7440c903b104e20cc0788111092a000c05940138f0a00041c18105002616842d385ab0b5a11e406588db11c623647e98893125228d412f889d13d21eac0cb82ab0d6e001424687c08027005c3c2838300261cac6004017800204b43c28383020a1b7c36d87310f5624a444488d9113a06b40bf819905561a6c10e8522802704b43c2912117ea04b43c2838300262274445889111122384494817f0616065c0088061062a17f44a5855302c2024c2d4882080270654000812d0f0a041419c82ab0552004c0bf88db11b23f4c4598929146a27a43d581970d6e240448e875f000b1464002401385520aac19c8195000204b43c281050d36148c432891f0022004c12186b700c226fc2fe88b91286237c4988a351fe61d7c4f4401385161cda008c001020a074c2738060801f1b045824007820e09fa002c4050002001401b800703c2299c45389e10706002e0eb804715a5001e002803702c6001c0058a691632229c3db8333077a3b9c045400b857a0e8400081050712229c00580110305002e0908141046a03e2003c00714d22e5456a40078002001c0828389114e04f40358a570596002c148859b001e28cc52a8417068e0046064866514bd003e44f88a31f96203408187d88017356c52f4007877a229c5348a5714a630d414b871c800b0004082823b14ce0784534891114bd0006007801b001600040f08037053200141f780071616278453340078016000401b86e3000a0fbc0078299058231b4530400585b6006c00082e103c2002c0038369000a00440618d468023000400282e105b6006c00783ab00220dd4009879524c205040c340138016006c01b81e1002600643718ad28027003c1c1801680230af416d8001001e0eac478801b05c20784005800706d2029c002818d03aa00dc3dc82110dae19d48b6828d161e07dc0084007800a0b6c00d800103c2002c00783ab000e1064009830f060a1b5c4e886491a3a061c00b838300321e540a092608033003c005801b006e0a640f08ad305822b3200bc00f0016006c0f0919b006e0a641d988a11086005c6e18c4b14c1005e005801b006e078404a4013801e002c00d83ab0076004c24080bc80270af447887b9042217342b78187109a09ba003c2db0002003c1d5800511e2006c17081e1001600dc2348013014e001c36b84a513a219d41909027051a080c0f983e7161e047c008cc270091001e15e89f107a615e4028858c800b0af4005801b00020b6c17081e1000e00442348005074e31e4009803b00a2080c0f9811f13a20272009c30f06020c12002c2db000e0044000800f0756002c00d803705320a9407c82e108d2071c00987e3002e061c033826f000a039200bc00105c20b6c00884690036003c0058037053203e41d582a5038e001c009869f00d20152009cb3505d605242984011800e0b6c00d800105c20784005800f07560abc229896f1692011419082a5041d001e00082e105b6002c00d81e106d2494c9334001801e0eac16d801b0016000400880170026001c951831a802f142c0f680b4802300440b1803080230b6c00082df001e0eac00d800b006e0a6401882bd04220fe41fd87b90752081c00f804d048a0694152850b022a076c0fb4007857a064406983a7067d000600b800b0036001c01b82db00220e4400c819101c212a40f080010dc6009200cc01b03c2006400b800b006e0094371807b0001009616d800700220e44582828304860d0200cc017000e0b6c0088391050d005e00380110016006c16d801700da12644ae814d184607840e640178022001c00b800b001e0eac15282db072208c44b8804123c22fa414a4017800e0b6c00d80110722079c31d857f002e25c40208089228607443ef828903fe0b7c22440078022006c16d8007002601048f08cff0032003c005803705320b6c00d801300823a2407c8089228600940ff81d1003600b43ef80ad16f100b692e802c804b006c16d84e30fbe14c200cc00f07560b6c00d800b000e004c02091e112e208841528be9009d004e15e8e89064e081c1d4807e800f0af4005801b05b6003c1d5800700260cfc1d3823301a5004e00783ab05b6006c005804d000f0af4951800680230af4005801b05b6003c1d58011019e004c00c8007804a001c15988b7054a077a003c2bd0f72084433c91f924220f443fe8007116e0a94071809b02450096326825280330044067827300270044067801312ae05d419340138022033c0098957064d004e00d826305d62ce2008c00b00360b6c00783ab006e0a64008801300d202248ea8041002e475c16f8376802f003c005803705320b6c0ba82f303fe08ba009c2bd001e0eac16d801b001600dc14c80110f72084400981750ae20344070401385b6004c131804c80270af4007800b006e0a6400d82db075642840f082a5049a077c12980ef24220c8403a4011857a1ee4108842500ee48342b7906907d2079c58787e9166a0a941a58e47048a173424d81bc8017) (q (ReplayFast.packedGroup 6 0x2764006c0070006000408281e1003228d44a28811001a2b3464d8a56801b0004082800703c2006451a89451022003414c8037052e0eac0078c9b14a60004023400f8002011c087400d800e0004082800b87920062003c2db000e002c00183ab001a0784007800101b20a9413086fd1e863e9c0f481ff03ea090c7788dab1d9e015c0e2802b0c71003e148800f14ce005c1c2829d14a5003e0018001020a17841da91291142210c7e982d1146a0dfc08083b7158100360038291001e03e400083ab020a1fd4006803700220df474383590e9e033456189d714d1004600780f9000e0a441d587f5001a00dc009800306221f444ea823f0a1a0dc4080885109f22b5454083a102c6271a006c001020a0d8411d8fc314d1001e000800f01f20414003822905320d84372823b1f863c6c37e81e114d1001e0008007001600341e1834100160f0c39882df1f250036000800f001a1cac39a80111d5200c2008c2df1f2a3e643d184211f2d0036000800f01f2002c097824f1e820a5c01b80130006007c006825103c607e46e78eef1b52009c02b8014801b000409785191d9a00e47b583f505be3e443968fa90d92207401181e10fa2143456a8aaf148a0dc410d916b0301002e16f80130016006c0f8820503f6080412986b30002000c082801f001a00b401782970066004414c802880233bcc0088f96806736740088d76805f09fc76d84e7222500a602c8297005e3a34338802b005100be765801110ca04d49498a2a805b3e3475d8f0b1b2e3b94338802b0532015c014c02f2195003600780f90d66002c009801b003e080433a824f04a60eac8cf832d0a1a018c00686cd00521fd40d2818680531b5c0018001020a07844ea8ad5006e274c11d821906dd007e00180010e9e1f2c3d6822b12560c947e9837e8037000416f81071e69002e359800b05be0004082800f01f23d0c37280370db61b7c37085191e6a1ccc1da88a3003e20340cb400b80020b7c00581071f25002e16f8001001e03e4359824f0a32041437086e50dbe1b6c00d800b006e007e45088a3108620343d687ab0e9e1df41e08001020a269c480891d14ce46343af400b8002041437280370dc2000c1da829700160df40f08aaf03f6327a00dc001020a1b9401b80f90756065c3c18929126a3f3c7e5881324da48bc1da82910e660f747cc91890fbe0bfc49c87f505962a02009c2df0026000400d86bb025d006e34e801f00363cd410083dc8037000400d8104803f00040828f9300371aec0e940138002041c00982df1f22006c7ca91330e560d3413f801f03c2321200fc29d0419006e35381ee8027000408282df0589003e15e80010a16004c00d85790f2e003c15e80130a16000400d85790f2e0eac478801e8037106435081ed010d004e1d588f10026006c00fc00300022b4c1bf8943118a04142ef86e100b60eac0838acb0d820f841ca831f05ae00a200dc0010756004c00d81070a1608e43fa87b9161e0f9c19b83a3034e1c0c3678acf090a1c6c051801f05be3cd200fc2bd02420004083810506060bf4142806f05220d7449f8b05068629fa00dc50b000207b40ec808680270af43db850b04720004007840502c60dac1d08847028217340cd8acf0af6121492f81070da60b7c009831f233e44ca009c7b705be1f3489d8f34801f000c0f08a5715aa0d8c8048aca8007000408282e90706004c007801b003e078401980030f36275401a8e870f0201ac4608ac280070af4174800301f2006c007801f03c2000400982f50a1600b4019803b036e101411e81070f6e058c2e6837d0c96106487c85791ae22524147820d057a04e409f81630f6e0c4c186876b062e0b7c1638f3a80770af428582f504b632c42bd4033857a007c00781b70002000c07c801b0a16078420282f5047a041c3db816306fa193432987612036012c14d8317022e2e8c1d2820d00630b7c7ca402d8002090c09781d91f4d007e00f803680530b7c79c401f800204141c187f9113e3f2c11d800f03c229a475f8a5e8037003c3df800514c200cc44f81e11f96054c586400f80020414007818900330014585400f800204140c4800301f2004c000810514ce178401988a10032230c1ca83e1001d004e00081050dc2004c2f08a670002041400985e10b321b9401b86d705d20df41ac81e10e9e29a40358d532445004e00081050dca00dc37080050dae0e0c009878100360de400f83591d0e1d3c5308033113e228c7e5880d0f4e1f6200fcba111322c1200dc001020a1b841c1801b0002004c08286e5006e1b8400286d707060df41ac801f004b2aec4608a60803f1d3c17483ab065606a400180f9003e0094527827714dd00963b082f505960ae47a98193069e0e4c149401f80020e0c08280251182067400f402594aa1b1c54d401f87060004082835f11820aa41da826d14a5004e00081050706004c00f81e115862304534401f80020414370838300372b044608a6680330004082810114ce163c01940138002041437080050dae000c07c838300262c2c11c850b14ce283405382bd00020414372803706f21b5c0d7823d04b9004e74381e11619000e009838300060a5c00b80050f0a00040968a19020a22740d6832f03320aac0e1847d113e228c10b880d13d21eac35b87c08027000c14b8012802f000432881048007) (ReplayFast.packedGroup 4 0x57c90980a9129a2544090880f077610241c5857b15ba141492b4007857a000408281a10016178400380050faa061400481a919ae2b4c07c800d03462c141d684770162160c04888410d0a0e72006c00503421f5400081850012335c07c800b000e0a7c121800d02420b6c1c88340801b001400081a915a604142f08e91059e13c44278aad1582210c7e986850391002e003818514cd001e00080050faa04143df86e10156177c0048007023600743838a5e800f001400087d50f7e002405581a914ae18c44218fd303921a141334005800204140028007030a2c6437083cb079a29a460c8fef014e086424b8ac2800f0b8c002c00300020414571839f15b611dc0f08ae10f5e177c00280f90bfa002c52c815d0256037c44b83e115ba141400382d880170004082800315c224ec4ba8a58800f040416d8386800b0004082800303c22b8456d8477073e296409582d907c2000c080839502122b72001c001020a001c007800b001a001c00081050f7e00145868003006e244457f4003801a001c3df8005161a000c56687b7001e00041d58105056a298407c85e1015e00843a88a7b113e2d9c0b1884710f210047f580c9042609d4553400f801a001c0018001075604141488299006e07f400787bf0f6e0014566810f161a3fac1c48024801f))) (q (ReplayFast.packedGroup 2 0x2c11e800d129a2544421880f11ce0eec5598409073215ec562817b05ee0a9c037400d857a002c0018007001229cc16d800520223de43bd92831589002e0008105000e000c52c85e102ba001430184770f62141428588230b5e2b744a6884b0541002615e80050c061c1c000810508ee0b6c00387b10006) (q (ReplayFast.packedGroup 1 0x254440784f50776032420483571d520d12004c2bd000e23c400082db05920014001810515b61c1c301800914e629642f0805f01622b8454487b706fa) (ReplayFast.packedGroup 0 0x5000e000c56d870700020e7c00480f90bfe0b7c16d810511f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36193 : (runProg 6 (evenMask 217) (s36193,get4 s36193 0) p36193).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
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
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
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
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h28 h44 h56 h60 h64 h72 h76 h78 h80 h84 h103 h120 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36193 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3319,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1033 84),Z4386,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1760,Z6068,Z1760,Z1760⟩,⟨(R u45 Z2395 45),Z7148,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u12 Z156 12),Z3546,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1192,(R (R Z4783 u8 8) u72 72),Z1192,Z1192⟩,⟨(R u109 Z1906 109),Z6394,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2555 113),Z7390,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z459,Z3765,Z459,Z459⟩,⟨Z1393,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1393,Z1393⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6572,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R Z2786 u120 120),(R Z7639 u28 28),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z768,(R (R Z4011 u8 8) u72 72),Z768,Z768⟩,⟨Z1553,Z5598,Z1553,Z1553⟩,⟨Z2240,(R Z6831 u28 28),Z2240,Z2240⟩,⟨(R u60 Z3006 60),Z7772,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3365,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1082 93),Z4531,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1814 u103 103),(R Z6126 u28 28),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z7240 u28 28),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z3615,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1232 84),(R (R Z4816 u8 8) u72 72),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1956,(R Z6450 u28 28),Z1956,Z1956⟩,⟨(R u113 Z2604 113),(R Z7512 u28 28),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z512,Z3847,Z512,Z512⟩,⟨Z1412,(R Z5100 u78 78),Z1412,Z1412⟩,⟨(R Z2159 u44 44),Z6616,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2839 u103 103),Z7673,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4030 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1591 93),Z5752,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2303 45),Z6858,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3050 u124 124),Z7808,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3451,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1127,(R Z4642 u103 103),Z1127,Z1127⟩,⟨Z1845,(R Z6190 u28 28),Z1845,Z1845⟩,⟨(R u113 Z2506 113),(R Z7275 u44 44),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3661,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1330 u28 28),(R (R Z4836 u8 8) u72 72),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z1975,Z6484,Z1975,Z1975⟩,⟨Z2681,(R Z7539 u44 44),Z2681,Z2681⟩⟩,⟨⟨Z557,Z3876,Z557,Z557⟩,⟨(R u93 Z1486 93),Z5208,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2185,Z6662,Z2185,Z2185⟩,⟨(R u113 Z2921 113),(R (R Z7712 u28 28) u44 44),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z936,(R Z4148 u78 78),Z936,Z936⟩,⟨(R u128 Z1645 128),Z5966,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u109 Z2321 109),Z6974,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3496,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1148,(R (R (R Z4761 u8 8) u72 72) u78 78),Z1148,Z1148⟩,⟨Z1861,Z6272,Z1861,Z1861⟩,⟨(R u49 Z2523 49),(R Z7345 u28 28),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3722,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1356,(R (R Z4857 u8 8) u72 72),Z1356,Z1356⟩,⟨Z2030,Z6536,Z2030,Z2030⟩,⟨(R u56 Z2748 56),Z7592,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z3983 u8 8) u72 72),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1502 29),(R Z5446 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2220,Z6743,Z2220,Z2220⟩,⟨Z2978,Z7742,Z2978,Z2978⟩⟩,⟨⟨(R u84 Z1016 84),Z4246,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1712,Z6014,Z1712,Z1712⟩,⟨(R u45 Z2338 45),Z7086,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3328,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1037 84),Z4426,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1765,Z6078,Z1765,Z1765⟩,⟨(R u109 Z2409 109),Z7165,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3572,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1197,(R (R Z4802 u8 8) u72 72),Z1197,Z1197⟩,⟨Z1931,Z6410,Z1931,Z1931⟩,⟨Z2575,Z7492,Z2575,Z2575⟩⟩,⟨⟨(R u12 Z472 12),Z3801,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1400,(R (R Z4884 u8 8) u72 72),Z1400,Z1400⟩,⟨(R u45 Z2090 45),Z6580,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u56 Z2796 56),Z7652,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R (R Z4015 u8 8) u72 72),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1557 29),Z5610,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2273,Z6839,Z2273,Z2273⟩,⟨Z3025,(R Z7777 u44 44),Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3375,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1095,Z4556,Z1095,Z1095⟩,⟨Z1819,Z6140,Z1819,Z1819⟩,⟨(R u128 Z2473 128),(R Z7245 u28 28),(R u128 Z2473 128),(R u128 Z2473 128)⟩⟩,⟨⟨Z255,Z3620,Z255,Z255⟩,⟨(R u29 Z1255 29),(R (R Z4820 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1962,Z6458,Z1962,Z1962⟩,⟨(R u113 Z2614 113),(R Z7516 u28 28),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u12 Z519 12),Z3858,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u84 Z1450 84),(R Z5113 u78 78),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2170,Z6624,Z2170,Z2170⟩,⟨(R u56 Z2846 56),Z7683,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4042 u8 8) u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1595 93),Z5788,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2307 45),(R Z6863 u44 44),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64),(R Z7819 u44 44),(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64),(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3456,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1136,Z4666,Z1136,Z1136⟩,⟨Z1849,Z6210,Z1849,Z1849⟩,⟨(R u113 Z2510 113),Z7290,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z300,Z3680,Z300,Z300⟩,⟨Z1341,(R (R Z4840 u8 8) u72 72),Z1341,Z1341⟩,⟨Z1987,(R Z6498 u28 28),Z1987,Z1987⟩,⟨(R u113 Z2708 113),Z7543,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z561 u76 76),Z3880,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1490 93),(R Z5227 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2189,Z6676,Z2189,Z2189⟩,⟨(R u113 Z2934 113),(R (R Z7716 u28 28) u44 44),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4160 u78 78) u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u128 Z1650 128),Z5984,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u109 Z2325 109),Z6996,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3183⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3503,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1158,(R (R (R Z4767 u8 8) u72 72) u78 78),Z1158,Z1158⟩,⟨Z1865,Z6354,Z1865,Z1865⟩,⟨(R u49 Z2527 49),Z7354,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3737,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1360,(R (R Z4861 u8 8) u72 72),Z1360,Z1360⟩,⟨Z2035,(R Z6544 u44 44),Z2035,Z2035⟩,⟨Z2768,(R Z7605 u44 44),Z2768,Z2768⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z3994 u8 8) u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1506 29),Z5476,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2224,Z6761,Z2224,Z2224⟩,⟨Z2990,Z7746,Z2990,Z2990⟩⟩,⟨⟨(R u84 Z1020 84),Z4318,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1735,Z6022,Z1735,Z1735⟩,⟨(R u109 Z2358 109),Z7091,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3337,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1041 84),Z4462,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1787,Z6088,Z1787,Z1787⟩,⟨(R u109 Z2421 109),Z7205,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3578,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1201,(R (R Z4806 u8 8) u72 72),Z1201,Z1201⟩,⟨Z1943,(R Z6422 u44 44),Z1943,Z1943⟩,⟨(R u49 Z2579 49),(R Z7501 u28 28),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z484,Z3826,Z484,Z484⟩,⟨Z1404,(R (R Z4892 u8 8) u72 72),Z1404,Z1404⟩,⟨(R u109 Z2121 109),Z6590,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2807,Z7662,Z2807,Z2807⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R (R (R Z4020 u8 8) u72 72) u103 103),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1567 29),(R Z5630 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6843,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3042,(R Z7797 u44 44),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3385,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1107,Z4599,Z1107,Z1107⟩,⟨Z1825,Z6150,Z1825,Z1825⟩,⟨(R u80 Z2479 80),Z7252,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨Z267,Z3639,Z267,Z267⟩,⟨(R u93 Z1287 93),(R (R Z4826 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1966,(R Z6466 u44 44),Z1966,Z1966⟩,⟨Z2626,Z7522,Z2626,Z2626⟩⟩,⟨⟨Z528,Z3862,Z528,Z528⟩,⟨(R u29 Z1472 29),(R Z5137 u78 78),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2176,(R Z6636 u44 44),Z2176,Z2176⟩,⟨(R u56 Z2853 56),(R Z7697 u28 28),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z4047 u8 8) u72 72),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5879,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2313 109),Z6874,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7825 u44 44),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨Z88,Z3463,Z88,Z88⟩,⟨Z1140,(R (R (R Z4753 u8 8) u72 72) u78 78),Z1140,Z1140⟩,⟨Z1853,Z6238,Z1853,Z1853⟩,⟨(R u113 Z2514 113),Z7311,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z320,Z3707,Z320,Z320⟩,⟨Z1346,(R (R Z4844 u8 8) u72 72),Z1346,Z1346⟩,⟨Z1995,(R (R Z6508 u28 28) u44 44),Z1995,Z1995⟩,⟨(R u113 Z2720 113),(R Z7550 u44 44),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u12 Z567 12),Z3884,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1494 93),Z5270,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2210 u44 44),Z6682,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u60 Z2947 60),(R Z7724 u28 28),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u84 Z968 84),(R Z4184 u78 78),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5998,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2330 45),(R Z7017 u44 44),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3524,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1167,(R (R Z4772 u8 8) u72 72),Z1167,Z1167⟩,⟨Z1869,Z6368,Z1869,Z1869⟩,⟨(R u49 Z2531 49),Z7372,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3756,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1380,(R (R Z4867 u8 8) u72 72),Z1380,Z1380⟩,⟨(R u56 Z2044 56),Z6552,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2778,(R Z7613 u44 44),Z2778,Z2778⟩⟩,⟨⟨Z724,(R (R Z3999 u8 8) u72 72),Z724,Z724⟩,⟨(R u29 Z1510 29),Z5526,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2231,Z6798,Z2231,Z2231⟩,⟨(R Z2994 u124 124),(R Z7751 u44 44),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u84 Z1024 84),Z4334,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1750,Z6036,Z1750,Z1750⟩,⟨(R Z2381 u78 78),Z7110,(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3352,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1065,Z4510,Z1065,Z1065⟩,⟨Z1799,Z6106,Z1799,Z1799⟩,⟨(R (R Z2457 u16 16) u44 44),Z7219,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨(R u65 Z221 65),Z3594,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u56 Z1216 56),(R (R Z4812 u8 8) u72 72),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1950,Z6430,Z1950,Z1950⟩,⟨(R u49 Z2590 49),(R Z7505 u44 44),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z3830,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1408,(R (R Z4903 u8 8) u72 72),Z1408,Z1408⟩,⟨Z2136,Z6606,Z2136,Z2136⟩,⟨(R Z2835 u120 120),(R Z7667 u44 44),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4025 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1581 93),Z5708,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2297 45),Z6850,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3046 u124 124),(R Z7801 u44 44),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3433,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1117,Z4619,Z1117,Z1117⟩,⟨Z1834,Z6162,Z1834,Z1834⟩,⟨(R u49 Z2493 49),Z7267,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z283,Z3645,Z283,Z283⟩,⟨Z1304,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1304,Z1304⟩,⟨Z1971,Z6474,Z1971,Z1971⟩,⟨(R u60 (R u56 Z2645 56) 60),Z7531,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z551,Z3868,Z551,Z551⟩,⟨(R u29 Z1477 29),(R Z5156 u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2180,Z6654,Z2180,Z2180⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7707 u28 28),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z926,(R Z4136 u78 78),Z926,Z926⟩,⟨(R u80 Z1638 80),Z5947,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2317 109),(R Z6948 u28 28),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7844,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3489,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1144,(R (R (R Z4757 u8 8) u72 72) u78 78),Z1144,Z1144⟩,⟨Z1857,Z6258,Z1857,Z1857⟩,⟨(R u113 Z2518 113),(R Z7332 u28 28),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z324 u8 8),Z3716,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1350,(R (R Z4850 u8 8) u72 72),Z1350,Z1350⟩,⟨Z2000,(R Z6518 u28 28),Z2000,Z2000⟩,⟨(R u56 Z2736 56),Z7570,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R Z3978 u8 8) u72 72) u78 78),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1498 93),Z5422,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2215,Z6692,Z2215,Z2215⟩,⟨(R u60 Z2959 60),(R Z7734 u44 44),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u84 Z972 84),Z4202,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6006,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2334 45),Z7082,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3536,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1184,(R (R (R Z4776 u8 8) u72 72) u103 103),Z1184,Z1184⟩,⟨(R u45 Z1879 45),Z6378,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2551 113),(R Z7380 u44 44),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3761,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1384 u28 28),(R (R Z4871 u8 8) u72 72),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6560,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R Z2782 u120 120),(R Z7633 u28 28),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4006 u8 8) u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1531 93),(R Z5560 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2236,Z6813,Z2236,Z2236⟩,⟨(R Z2998 u124 124),Z7761,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u84 Z1029 84),Z4342,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1755,Z6054,Z1755,Z1755⟩,⟨(R u45 Z2385 45),(R Z7130 u44 44),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3320,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1034 84),Z4388,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1761,Z6070,Z1761,Z1761⟩,⟨(R u45 Z2396 45),(R Z7152 u44 44),(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3547,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1193,(R (R Z4799 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u109 Z1917 109),Z6402,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2556 113),Z7393,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u12 Z460 12),Z3767,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1394,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1394,Z1394⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z6574 u44 44),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2787,(R Z7641 u28 28),Z2787,Z2787⟩⟩,⟨⟨Z776,(R (R Z4012 u8 8) u72 72),Z776,Z776⟩,⟨(R u29 Z1554 29),Z5601,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2241,(R (R Z6832 u28 28) u44 44),Z2241,Z2241⟩,⟨(R u60 Z3007 60),Z7773,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3366,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1083 93),Z4546,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1815,Z6130,Z1815,Z1815⟩,⟨(R u80 Z2468 80),(R (R Z7241 u28 28) u44 44),(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨(R u65 Z239 65),Z3616,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u84 Z1238 84),(R (R Z4817 u8 8) u72 72),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1957,(R Z6452 u28 28),Z1957,Z1957⟩,⟨(R u113 Z2605 113),(R Z7513 u28 28),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u12 Z513 12),Z3854,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1440,(R Z5103 u78 78),Z1440,Z1440⟩,⟨Z2161,Z6618,Z2161,Z2161⟩,⟨(R u56 Z2841 56),Z7674,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z883,(R (R Z4031 u8 8) u72 72),Z883,Z883⟩,⟨(R u93 Z1592 93),(R Z5762 u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2304 45),Z6859,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u60 Z3054 60),Z7810,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3452,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1128,(R Z4644 u103 103),Z1128,Z1128⟩,⟨Z1846,Z6194,Z1846,Z1846⟩,⟨(R u113 Z2507 113),Z7278,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3672,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R Z1333 u28 28),(R (R Z4837 u8 8) u72 72),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z1976,Z6486,Z1976,Z1976⟩,⟨(R u49 Z2682 49),Z7540,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z558,Z3877,Z558,Z558⟩,⟨(R u93 Z1487 93),Z5212,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2186,Z6666,Z2186,Z2186⟩,⟨(R u113 Z2927 113),(R (R Z7713 u28 28) u44 44),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z954,(R Z4152 u78 78),Z954,Z954⟩,⟨(R u80 Z1646 80),Z5974,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u109 Z2322 109),(R Z6975 u44 44),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3498,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1149,(R (R (R Z4762 u8 8) u72 72) u78 78),Z1149,Z1149⟩,⟨Z1862,Z6274,Z1862,Z1862⟩,⟨(R u49 Z2524 49),(R (R Z7346 u28 28) u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3724,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1357,(R (R Z4858 u8 8) u72 72),Z1357,Z1357⟩,⟨Z2031,Z6538,Z2031,Z2031⟩,⟨(R u56 Z2749 56),Z7597,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z3990 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1503 29),Z5464,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2221,Z6754,Z2221,Z2221⟩,⟨Z2979,Z7743,Z2979,Z2979⟩⟩,⟨⟨(R u84 Z1017 84),Z4250,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1723,Z6016,Z1723,Z1723⟩,⟨(R u45 Z2339 45),Z7087,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3331,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1038 84),Z4436,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1770,Z6080,Z1770,Z1770⟩,⟨(R u109 Z2411 109),Z7180,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z194,Z3574,Z194,Z194⟩,⟨Z1198,(R (R Z4803 u8 8) u72 72),Z1198,Z1198⟩,⟨Z1936,Z6414,Z1936,Z1936⟩,⟨(R u49 Z2576 49),Z7493,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u12 Z475 12),Z3803,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1401,(R (R Z4887 u8 8) u72 72),Z1401,Z1401⟩,⟨(R u109 Z2110 109),Z6582,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u56 Z2797 56),(R Z7653 u44 44),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R Z4016 u8 8) u72 72),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u29 Z1564 29),Z5611,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2279,Z6840,Z2279,Z2279⟩,⟨Z3037,(R Z7778 u44 44),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3378,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1096,Z4584,Z1096,Z1096⟩,⟨Z1821,(R Z6142 u44 44),Z1821,Z1821⟩,⟨(R u80 Z2474 80),(R Z7246 u28 28),(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨Z256,Z3632,Z256,Z256⟩,⟨(R u29 Z1267 29),(R (R Z4821 u8 8) u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1963,Z6460,Z1963,Z1963⟩,⟨(R u113 Z2615 113),(R Z7517 u28 28),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u12 Z521 12),Z3859,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5114 u78 78),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2171,(R Z6630 u44 44),Z2171,Z2171⟩,⟨(R u56 Z2847 56),(R Z7689 u28 28),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4043 u8 8) u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1606,(R Z5790 u103 103),Z1606,Z1606⟩,⟨(R u45 Z2309 45),(R Z6864 u44 44),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R u60 (R (R Z3077 u28 28) u44 44) 60) u64 64),(R Z7820 u44 44),(R (R u60 (R (R Z3077 u28 28) u44 44) 60) u64 64),(R (R u60 (R (R Z3077 u28 28) u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3458,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1137,Z4730,Z1137,Z1137⟩,⟨Z1850,Z6212,Z1850,Z1850⟩,⟨(R u113 Z2511 113),Z7307,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z314,Z3682,Z314,Z314⟩,⟨Z1342,(R (R (R Z4841 u8 8) u72 72) u103 103),Z1342,Z1342⟩,⟨Z1989,(R Z6502 u28 28),Z1989,Z1989⟩,⟨(R u113 Z2713 113),Z7544,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z562 u76 76),Z3881,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1491 93),Z5237,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2203,Z6678,Z2203,Z2203⟩,⟨(R u113 Z2939 113),(R Z7718 u28 28),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z960 u20 20),(R Z4162 u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z5986 u28 28),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u109 Z2326 109),(R Z7009 u44 44),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u128 Z3195 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3505,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1160,(R (R Z4769 u8 8) u72 72),Z1160,Z1160⟩,⟨Z1866,(R Z6358 u28 28),Z1866,Z1866⟩,⟨(R u49 Z2528 49),(R Z7355 u44 44),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3738,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1374,(R (R Z4862 u8 8) u72 72),Z1374,Z1374⟩,⟨(R u56 Z2036 56),Z6546,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z2769,Z7608,Z2769,Z2769⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z3995 u8 8) u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1507 29),Z5479,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2225,Z6766,Z2225,Z2225⟩,⟨Z2991,(R Z7748 u44 44),Z2991,Z2991⟩⟩,⟨⟨(R u84 Z1021 84),Z4322,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1736,Z6024,Z1736,Z1736⟩,⟨(R u109 Z2360 109),Z7093,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3339,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1042,Z4467,Z1042,Z1042⟩,⟨Z1788,Z6092,Z1788,Z1788⟩,⟨(R u109 Z2424 109),Z7206,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3579,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1203,(R (R Z4807 u8 8) u72 72),Z1203,Z1203⟩,⟨Z1945,(R Z6424 u44 44),Z1945,Z1945⟩,⟨(R u49 Z2587 49),Z7502,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z495,Z3827,Z495,Z495⟩,⟨Z1405,(R (R Z4893 u8 8) u72 72),Z1405,Z1405⟩,⟨(R u109 Z2122 109),Z6594,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2828,Z7663,Z2828,Z2828⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4022 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1568 29),Z5636,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6845,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3043,(R Z7798 u44 44),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3413,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1108,Z4600,Z1108,Z1108⟩,⟨Z1828,Z6154,Z1828,Z1828⟩,⟨(R u128 (R u80 Z2480 80) 128),Z7254,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨(R Z268 u8 8),Z3641,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u93 Z1292 93),(R (R Z4827 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1967,(R Z6468 u44 44),Z1967,Z1967⟩,⟨Z2628,Z7523,Z2628,Z2628⟩⟩,⟨⟨Z531,Z3863,Z531,Z531⟩,⟨(R u29 Z1473 29),(R Z5141 u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2177,(R Z6638 u44 44),Z2177,Z2177⟩,⟨(R u56 Z2856 56),(R (R Z7698 u28 28) u44 44),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4048 u8 8) u72 72),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5899,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2314 109),Z6876,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7830 u44 44),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3464,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1141,(R (R (R Z4754 u8 8) u72 72) u78 78),Z1141,Z1141⟩,⟨Z1854,Z6242,Z1854,Z1854⟩,⟨(R u113 Z2515 113),Z7312,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3708,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1347,(R (R Z4847 u8 8) u72 72),Z1347,Z1347⟩,⟨Z1996,(R Z6510 u28 28),Z1996,Z1996⟩,⟨(R u113 Z2726 113),Z7552,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z3885,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1495 93),Z5275,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2212 u44 44),Z6683,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u60 Z2949 60),(R Z7725 u28 28),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u84 Z969 84),(R Z4187 u78 78),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6001 u44 44),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2331 45),Z7022,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3527,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1170,(R (R Z4773 u8 8) u72 72),Z1170,Z1170⟩,⟨Z1870,Z6370,Z1870,Z1870⟩,⟨(R u49 Z2532 49),Z7374,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3758,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1381 u28 28),(R (R (R Z4868 u8 8) u72 72) u103 103),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u56 Z2047 56),Z6554,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2779,(R Z7615 u44 44),Z2779,Z2779⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4000 u8 8) u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1527 93),Z5530,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2232,Z6809,Z2232,Z2232⟩,⟨(R Z2995 u124 124),(R Z7752 u44 44),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u84 Z1025 84),Z4336,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1751,Z6038,Z1751,Z1751⟩,⟨Z2382,(R Z7118 u28 28),Z2382,Z2382⟩,(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3353,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1070 93),Z4511,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1800,Z6114,Z1800,Z1800⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z7224,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),Z3596,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z4813 u8 8) u72 72),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z1951,Z6434,Z1951,Z1951⟩,⟨(R u49 Z2591 49),Z7506,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z3837,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1409,(R Z5088 u78 78),Z1409,Z1409⟩,⟨Z2156,Z6608,Z2156,Z2156⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7668 u44 44),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4026 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1582 93),(R Z5709 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2298 45),Z6853,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3047 u124 124),Z7803,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3434,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1119,(R Z4624 u103 103),Z1119,Z1119⟩,⟨Z1837,Z6182,Z1837,Z1837⟩,⟨(R u49 Z2494 49),Z7270,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z292,Z3649,Z292,Z292⟩,⟨Z1307,(R (R Z4831 u8 8) u72 72),Z1307,Z1307⟩,⟨Z1972,Z6478,Z1972,Z1972⟩,⟨(R u84 Z2664 84),(R Z7532 u44 44),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z554,Z3873,Z554,Z554⟩,⟨(R u29 Z1483 29),(R (R Z5171 u78 78) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2182,Z6656,Z2182,Z2182⟩,⟨Z2893,(R Z7708 u28 28),Z2893,Z2893⟩⟩,⟨⟨Z927,(R Z4138 u78 78),Z927,Z927⟩,⟨(R u80 Z1640 80),Z5954,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u109 Z2318 109),Z6950,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7846,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3491,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1145,(R (R (R Z4758 u8 8) u72 72) u78 78),Z1145,Z1145⟩,⟨Z1858,Z6262,Z1858,Z1858⟩,⟨(R u113 Z2519 113),Z7335,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z325 u8 8),Z3718,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1353,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1353,Z1353⟩,⟨Z2001,(R Z6522 u28 28),Z2001,Z2001⟩,⟨(R u56 Z2737 56),(R Z7571 u44 44),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z618,(R (R (R Z3979 u8 8) u72 72) u78 78),Z618,Z618⟩,⟨(R u93 Z1499 93),(R Z5423 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2217,Z6694,Z2217,Z2217⟩,⟨(R u60 Z2962 60),Z7735,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z979,Z4206,Z979,Z979⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6008,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2335 45),Z7083,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨Z139,Z3540,Z139,Z139⟩,⟨Z1186,(R (R Z4777 u8 8) u72 72),Z1186,Z1186⟩,⟨(R u45 Z1886 45),Z6382,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2552 113),(R Z7381 u44 44),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3762,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1385 u28 28),(R (R Z4874 u8 8) u72 72),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6562,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R Z2783 u120 120),(R Z7635 u28 28),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4007 u8 8) u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1533 93),(R Z5565 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2237,Z6821,Z2237,Z2237⟩,⟨Z2999,(R Z7769 u44 44),Z2999,Z2999⟩⟩,⟨⟨(R u84 Z1030 84),Z4344,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1756,(R Z6058 u28 28),Z1756,Z1756⟩,⟨(R u45 Z2386 45),Z7132,(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3321,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1035 84),(R Z4390 u103 103),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1762,(R Z6074 u44 44),Z1762,Z1762⟩,⟨(R u45 Z2397 45),(R Z7153 u44 44),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u84 Z177 84),Z3564,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1195,(R (R Z4800 u8 8) u72 72),Z1195,Z1195⟩,⟨(R Z1920 u103 103),Z6404,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2557 113),Z7489,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z466,Z3773,Z466,Z466⟩,⟨Z1395,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1395,Z1395⟩,⟨Z2083,(R Z6576 u44 44),Z2083,Z2083⟩,⟨(R u56 Z2791 56),Z7644,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4013 u8 8) u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1555 29),Z5606,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2269,(R Z6834 u28 28),Z2269,Z2269⟩,⟨(R u60 Z3009 60),Z7774,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨Z35,Z3372,Z35,Z35⟩,⟨(R u93 Z1088 93),Z4551,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1817 u103 103),Z6134,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u128 Z2469 128),(R Z7243 u28 28),(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨Z244,Z3618,Z244,Z244⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R (R Z4818 u8 8) u72 72) u103 103),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1960,Z6454,Z1960,Z1960⟩,⟨(R u113 Z2612 113),(R Z7514 u28 28),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u12 Z515 12),Z3855,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u84 Z1441 84),(R (R Z5107 u78 78) u103 103),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2164,Z6620,Z2164,Z2164⟩,⟨(R u56 Z2843 56),Z7678,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4032 u8 8) u72 72),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1593 93),(R Z5766 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2305 45),Z6860,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),Z7813,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3454,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1133,(R Z4647 u103 103),Z1133,Z1133⟩,⟨Z1847,Z6202,Z1847,Z1847⟩,⟨(R u113 Z2508 113),Z7284,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3675,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1335,(R (R Z4838 u8 8) u72 72),Z1335,Z1335⟩,⟨Z1983,Z6488,Z1983,Z1983⟩,⟨(R u49 Z2687 49),Z7541,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z559 u76 76),Z3878,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1488 93),Z5213,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2187,Z6668,Z2187,Z2187⟩,⟨(R u113 Z2928 113),(R (R Z7714 u28 28) u44 44),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z957 u20 20),(R Z4156 u78 78),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5978,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u109 Z2323 109),(R Z6982 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3500,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1154,(R (R (R Z4763 u8 8) u72 72) u78 78),Z1154,Z1154⟩,⟨Z1863,Z6278,Z1863,Z1863⟩,⟨(R u49 Z2525 49),(R Z7348 u28 28),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3733,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1358,(R (R Z4859 u8 8) u72 72),Z1358,Z1358⟩,⟨Z2032,Z6540,Z2032,Z2032⟩,⟨(R u56 Z2750 56),(R Z7598 u44 44),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z3991 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1504 29),(R Z5465 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2222,Z6755,Z2222,Z2222⟩,⟨Z2982,Z7744,Z2982,Z2982⟩⟩,⟨⟨(R u84 Z1018 84),Z4314,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1733,Z6018,Z1733,Z1733⟩,⟨(R u109 Z2356 109),(R Z7088 u44 44),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3333,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1039 84),Z4442,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1782,Z6082,Z1782,Z1782⟩,⟨(R u109 Z2412 109),Z7203,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3575,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1199,(R (R Z4804 u8 8) u72 72),Z1199,Z1199⟩,⟨Z1937,Z6418,Z1937,Z1937⟩,⟨(R u49 Z2577 49),(R Z7494 u44 44),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z477,Z3806,Z477,Z477⟩,⟨Z1402,(R (R Z4888 u8 8) u72 72),Z1402,Z1402⟩,⟨(R u109 Z2115 109),Z6584,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2803,(R Z7660 u44 44),Z2803,Z2803⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R (R (R Z4018 u8 8) u72 72) u103 103),(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u29 Z1565 29),Z5615,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2289 u124 124),(R Z6841 u44 44),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3038,(R Z7779 u44 44),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3382,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1101,(R Z4592 u103 103),Z1101,Z1101⟩,⟨Z1822,Z6146,Z1822,Z1822⟩,⟨(R u128 (R u80 Z2477 80) 128),Z7248,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨Z264,Z3633,Z264,Z264⟩,⟨(R u93 Z1281 93),(R (R Z4824 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1964,Z6462,Z1964,Z1964⟩,⟨(R u113 Z2616 113),(R Z7518 u28 28),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u12 Z522 12),Z3860,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1468 29),(R Z5117 u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2173,(R Z6632 u44 44),Z2173,Z2173⟩,⟨(R u56 Z2850 56),(R (R Z7690 u28 28) u44 44),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z908,(R (R Z4044 u8 8) u72 72),Z908,Z908⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z5822 u103 103),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u45 Z2310 45),(R Z6865 u44 44),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R u60 (R (R Z3078 u28 28) u44 44) 60) u64 64),(R Z7821 u44 44),(R (R u60 (R (R Z3078 u28 28) u44 44) 60) u64 64),(R (R u60 (R (R Z3078 u28 28) u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3460,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1138,Z4732,Z1138,Z1138⟩,⟨Z1851,Z6214,Z1851,Z1851⟩,⟨(R u113 Z2512 113),Z7308,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z315,Z3684,Z315,Z315⟩,⟨Z1343,(R (R Z4842 u8 8) u72 72),Z1343,Z1343⟩,⟨Z1990,(R Z6504 u28 28),Z1990,Z1990⟩,⟨(R u113 Z2714 113),(R Z7546 u44 44),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z563 u76 76),Z3882,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1492 93),Z5248,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2204,Z6680,Z2204,Z2204⟩,⟨Z2942,(R Z7719 u28 28),Z2942,Z2942⟩⟩,⟨⟨Z962,(R Z4163 u78 78),Z962,Z962⟩,⟨(R u128 (R u80 Z1652 80) 128),Z5990,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u109 Z2328 109),Z7011,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u128 Z3197 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3506,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1161,(R (R Z4770 u8 8) u72 72),Z1161,Z1161⟩,⟨Z1867,Z6362,Z1867,Z1867⟩,⟨(R u49 Z2529 49),Z7357,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3739,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1375,(R (R Z4863 u8 8) u72 72),Z1375,Z1375⟩,⟨(R u56 Z2038 56),Z6548,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2770,Z7610,Z2770,Z2770⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z3996 u8 8) u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1508 29),(R Z5487 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2229,Z6770,Z2229,Z2229⟩,⟨Z2992,(R Z7749 u44 44),Z2992,Z2992⟩⟩,⟨⟨(R u84 Z1022 84),Z4328,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1737,Z6030,Z1737,Z1737⟩,⟨(R u109 Z2361 109),Z7099,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3341,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1044 29),Z4474,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1789,Z6094,Z1789,Z1789⟩,⟨Z2435,Z7207,Z2435,Z2435⟩⟩,⟨⟨(R u1 Z207 1),Z3589,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u56 Z1205 56),(R (R Z4808 u8 8) u72 72),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1947,Z6426,Z1947,Z1947⟩,⟨(R u49 Z2588 49),Z7503,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z505,Z3828,Z505,Z505⟩,⟨Z1406,(R (R Z4896 u8 8) u72 72),Z1406,Z1406⟩,⟨(R u109 Z2128 109),(R Z6602 u44 44),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2831,Z7664,Z2831,Z2831⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4023 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1569 29),Z5652,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6848,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3044,(R Z7799 u44 44),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3427,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1111,Z4604,Z1111,Z1111⟩,⟨Z1830,Z6156,Z1830,Z1830⟩,⟨(R u128 (R u80 Z2481 80) 128),Z7257,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨(R Z269 u8 8),Z3642,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u93 Z1293 93),(R (R Z4828 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1968,Z6470,Z1968,Z1968⟩,⟨(R u60 (R u56 Z2633 56) 60),(R Z7524 u44 44),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z538,Z3864,Z538,Z538⟩,⟨(R u29 Z1474 29),(R Z5148 u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2178,(R Z6640 u44 44),Z2178,Z2178⟩,⟨(R u56 Z2859 56),(R (R Z7705 u28 28) u44 44),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u84 Z923 84),(R Z4132 u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5935,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2315 109),Z6887,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7833,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3465,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1142,(R (R (R Z4755 u8 8) u72 72) u78 78),Z1142,Z1142⟩,⟨Z1855,Z6246,Z1855,Z1855⟩,⟨(R u113 Z2516 113),(R Z7313 u44 44),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z322 u8 8),Z3710,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1348,(R (R Z4848 u8 8) u72 72),Z1348,Z1348⟩,⟨Z1998,(R Z6512 u28 28),Z1998,Z1998⟩,⟨Z2731,Z7559,Z2731,Z2731⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z3886,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1496 93),Z5276,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2213 u44 44),Z6684,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z2956,(R Z7728 u28 28),Z2956,Z2956⟩⟩,⟨⟨(R u84 Z970 84),Z4194,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6002 u44 44),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2332 45),Z7029,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3528,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1172,(R (R Z4774 u8 8) u72 72),Z1172,Z1172⟩,⟨Z1871,Z6372,Z1871,Z1871⟩,⟨(R u113 Z2549 113),Z7375,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3759,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1382 u28 28),(R (R Z4869 u8 8) u72 72),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R Z2052 u8 8),Z6556,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2780,Z7618,Z2780,Z2780⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4002 u8 8) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1528 93),Z5531,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2233,Z6810,Z2233,Z2233⟩,⟨(R Z2996 u124 124),Z7754,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u84 Z1026 84),(R Z4338 u103 103),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1752,Z6046,Z1752,Z1752⟩,⟨(R u45 Z2383 45),(R Z7120 u28 28),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3357,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1076 93),Z4520,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1812 u103 103),Z6118,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7230,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z227 65),Z3613,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1228 84),(R (R Z4814 u8 8) u72 72),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1953,Z6438,Z1953,Z1953⟩,⟨(R u113 Z2602 113),Z7508,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z509 u76 76),Z3842,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1410,(R Z5089 u78 78),Z1410,Z1410⟩,⟨(R Z2157 u44 44),Z6610,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7669 u44 44),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4027 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1583 93),(R Z5731 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2299 45),(R Z6856 u44 44),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3048 u124 124),Z7804,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3437,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1124,(R Z4628 u103 103),Z1124,Z1124⟩,⟨(R Z1839 u44 44),Z6186,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2497 49),(R Z7272 u44 44),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3651,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1316,(R (R Z4832 u8 8) u72 72),Z1316,Z1316⟩,⟨Z1973,Z6480,Z1973,Z1973⟩,⟨(R u84 Z2670 84),Z7533,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z555,Z3874,Z555,Z555⟩,⟨(R u93 Z1484 93),(R Z5176 u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2183,Z6658,Z2183,Z2183⟩,⟨(R u49 Z2895 49),(R Z7709 u28 28),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z929,(R Z4146 u78 78),Z929,Z929⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5958,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u109 Z2319 109),Z6951,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3493,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1146,(R (R (R Z4759 u8 8) u72 72) u78 78),Z1146,Z1146⟩,⟨Z1859,(R Z6266 u44 44),Z1859,Z1859⟩,⟨(R u113 Z2521 113),(R Z7336 u44 44),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z340,Z3719,Z340,Z340⟩,⟨Z1354,(R (R Z4852 u8 8) u72 72),Z1354,Z1354⟩,⟨Z2002,(R Z6526 u28 28),Z2002,Z2002⟩,⟨Z2743,(R Z7580 u28 28),Z2743,Z2743⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z3980 u8 8) u72 72) u78 78),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1500,Z5430,Z1500,Z1500⟩,⟨Z2218,Z6696,Z2218,Z2218⟩,⟨Z2965,Z7738,Z2965,Z2965⟩⟩,⟨⟨Z980,Z4220,Z980,Z980⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6010,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2336 45),(R Z7084 u28 28),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨Z141,Z3542,Z141,Z141⟩,⟨Z1187,(R (R Z4778 u8 8) u72 72),Z1187,Z1187⟩,⟨Z1894,Z6386,Z1894,Z1894⟩,⟨(R u113 Z2553 113),Z7383,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3763,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1389,(R (R Z4875 u8 8) u72 72),Z1389,Z1389⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6564,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R Z2784 u120 120),(R (R Z7636 u28 28) u44 44),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4009 u8 8) u72 72),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1535 93),Z5570,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2238,(R Z6822 u44 44),Z2238,Z2238⟩,⟨(R u60 Z3002 60),Z7770,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u84 Z1031 84),Z4346,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1757,Z6062,Z1757,Z1757⟩,⟨(R u45 Z2393 45),(R Z7138 u44 44),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3325,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1036 84),(R Z4392 u103 103),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1763,(R Z6076 u44 44),Z1763,Z1763⟩,⟨(R u45 Z2398 45),(R Z7154 u44 44),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u84 Z183 84),Z3566,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1196,(R (R Z4801 u8 8) u72 72),Z1196,Z1196⟩,⟨Z1924,(R Z6406 u28 28),Z1924,Z1924⟩,⟨(R u113 Z2558 113),(R Z7490 u28 28),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u12 Z471 12),Z3774,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1396,(R (R (R Z4882 u8 8) u72 72) u103 103),Z1396,Z1396⟩,⟨(R u45 Z2084 45),Z6578,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u56 Z2795 56),(R Z7645 u44 44),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R (R Z4014 u8 8) u72 72),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1556 29),Z5608,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2270,(R Z6835 u28 28),Z2270,Z2270⟩,⟨Z3018,(R Z7776 u44 44),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3373,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1091,Z4553,Z1091,Z1091⟩,⟨Z1818,Z6138,Z1818,Z1818⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z7244 u28 28),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩⟩,⟨⟨Z247,Z3619,Z247,Z247⟩,⟨Z1254,(R (R Z4819 u8 8) u72 72),Z1254,Z1254⟩,⟨Z1961,Z6456,Z1961,Z1961⟩,⟨(R u113 Z2613 113),(R (R Z7515 u28 28) u44 44),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u12 Z518 12),Z3857,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u84 Z1444 84),(R Z5108 u78 78),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2166,Z6622,Z2166,Z2166⟩,⟨(R u56 Z2844 56),Z7680,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z4041 u8 8) u72 72),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1594 93),Z5773,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2306 45),Z6861,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),(R Z7818 u44 44),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3455,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1135,Z4656,Z1135,Z1135⟩,⟨Z1848,(R Z6206 u44 44),Z1848,Z1848⟩,⟨(R u113 Z2509 113),Z7285,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3677,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1336,(R (R Z4839 u8 8) u72 72),Z1336,Z1336⟩,⟨Z1984,(R Z6494 u28 28),Z1984,Z1984⟩,⟨Z2705,Z7542,Z2705,Z2705⟩⟩,⟨⟨(R Z560 u76 76),Z3879,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1489 93),Z5225,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2188,Z6674,Z2188,Z2188⟩,⟨(R u113 Z2933 113),(R (R Z7715 u28 28) u44 44),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z958 u20 20),(R (R Z4159 u78 78) u103 103),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u80 Z1649 80),Z5982,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u109 Z2324 109),(R Z6988 u28 28),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3501,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1155,(R (R (R Z4766 u8 8) u72 72) u78 78),Z1155,Z1155⟩,⟨Z1864,Z6350,Z1864,Z1864⟩,⟨(R u49 Z2526 49),(R Z7351 u28 28),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3735,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1359,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1359,Z1359⟩,⟨(R u56 Z2033 56),(R Z6542 u44 44),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z2754,Z7599,Z2754,Z2754⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z3992 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1505 29),Z5474,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2223,Z6756,Z2223,Z2223⟩,⟨Z2989,Z7745,Z2989,Z2989⟩⟩,⟨⟨(R u84 Z1019 84),Z4316,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1734,Z6020,Z1734,Z1734⟩,⟨(R u109 Z2357 109),Z7089,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3335,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1040 84),Z4446,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1783,Z6086,Z1783,Z1783⟩,⟨(R u109 Z2420 109),(R Z7204 u28 28),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3577,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1200,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1200,Z1200⟩,⟨Z1940,Z6420,Z1940,Z1940⟩,⟨(R u49 Z2578 49),Z7495,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z478,Z3823,Z478,Z478⟩,⟨Z1403,(R (R Z4889 u8 8) u72 72),Z1403,Z1403⟩,⟨(R u109 Z2116 109),Z6586,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2804,Z7661,Z2804,Z2804⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R (R Z4019 u8 8) u72 72) u103 103),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1566 29),Z5619,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2290 u76 76),Z6842,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3041,Z7789,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3384,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1106,Z4596,Z1106,Z1106⟩,⟨Z1824,Z6148,Z1824,Z1824⟩,⟨(R u128 Z2478 128),Z7249,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨Z265,Z3635,Z265,Z265⟩,⟨(R u93 Z1286 93),(R (R Z4825 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1965,Z6464,Z1965,Z1965⟩,⟨(R u113 Z2617 113),(R Z7520 u28 28),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z524,Z3861,Z524,Z524⟩,⟨(R u29 Z1469 29),(R (R Z5130 u78 78) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2175,(R Z6634 u44 44),Z2175,Z2175⟩,⟨(R u56 Z2852 56),(R Z7693 u28 28),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4046 u8 8) u72 72),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5875,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u45 Z2312 45),Z6869,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7823 u44 44),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨Z87,Z3462,Z87,Z87⟩,⟨Z1139,(R (R (R Z4751 u8 8) u72 72) u78 78),Z1139,Z1139⟩,⟨Z1852,Z6218,Z1852,Z1852⟩,⟨(R u113 Z2513 113),(R Z7309 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z316,Z3689,Z316,Z316⟩,⟨Z1345,(R (R Z4843 u8 8) u72 72),Z1345,Z1345⟩,⟨Z1994,(R (R Z6506 u28 28) u44 44),Z1994,Z1994⟩,⟨(R u113 Z2719 113),(R Z7547 u44 44),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z564,Z3883,Z564,Z564⟩,⟨(R u93 Z1493 93),(R Z5269 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2209,Z6681,Z2209,Z2209⟩,⟨Z2946,(R Z7723 u28 28),Z2946,Z2946⟩⟩,⟨⟨(R u84 Z967 84),(R Z4167 u78 78),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1659,Z5994,Z1659,Z1659⟩,⟨Z2329,(R Z7016 u44 44),Z2329,Z2329⟩,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3517,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1165,(R (R Z4771 u8 8) u72 72),Z1165,Z1165⟩,⟨Z1868,Z6366,Z1868,Z1868⟩,⟨(R u49 Z2530 49),(R Z7370 u44 44),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3741,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1377,(R (R Z4866 u8 8) u72 72),Z1377,Z1377⟩,⟨(R u56 Z2042 56),Z6550,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2777,(R Z7612 u44 44),Z2777,Z2777⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z3998 u8 8) u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1509 29),(R Z5524 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2230,(R Z6795 u28 28),Z2230,Z2230⟩,⟨(R Z2993 u124 124),(R Z7750 u44 44),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u84 Z1023 84),Z4333,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1749,Z6034,Z1749,Z1749⟩,⟨(R u109 Z2363 109),Z7108,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3351,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1057 29),Z4506,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1791,Z6096,Z1791,Z1791⟩,⟨(R (R Z2456 u44 44) u64 64),Z7212,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨Z218,Z3591,Z218,Z218⟩,⟨(R u56 Z1210 56),(R (R Z4811 u8 8) u72 72),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1948,Z6428,Z1948,Z1948⟩,⟨(R u49 Z2589 49),Z7504,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3829,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1407,(R (R Z4897 u8 8) u72 72),Z1407,Z1407⟩,⟨Z2133,(R Z6604 u44 44),Z2133,Z2133⟩,⟨(R (R Z2834 u103 103) u120 120),Z7665,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4024 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1580 93),(R Z5680 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z6849 u44 44),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3045,(R Z7800 u44 44),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3432,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1114,Z4616,Z1114,Z1114⟩,⟨Z1831,Z6158,Z1831,Z1831⟩,⟨(R u49 Z2490 49),(R Z7265 u44 44),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3644,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1299 93),(R (R Z4829 u8 8) u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1969,Z6472,Z1969,Z1969⟩,⟨(R u60 (R u56 Z2639 56) 60),Z7525,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z550,Z3866,Z550,Z550⟩,⟨(R u29 Z1475 29),(R Z5155 u78 78),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2179,(R Z6646 u44 44),Z2179,Z2179⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7706 u28 28),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u84 Z924 84),(R Z4134 u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5939,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2316 109),Z6905,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7835,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3488,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1143,(R (R (R Z4756 u8 8) u72 72) u78 78),Z1143,Z1143⟩,⟨Z1856,Z6254,Z1856,Z1856⟩,⟨(R u113 Z2517 113),Z7323,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3715,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1349,(R (R Z4849 u8 8) u72 72),Z1349,Z1349⟩,⟨Z1999,(R Z6514 u28 28),Z1999,Z1999⟩,⟨Z2734,(R Z7567 u28 28),Z2734,Z2734⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z3938,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1497 93),Z5419,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2214 u44 44),Z6690,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u60 Z2958 60),Z7733,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u84 Z971 84),Z4196,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6003 u44 44),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2333 45),Z7054,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3531,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1180,(R (R Z4775 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u45 Z1873 45),(R Z6374 u44 44),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2550 113),(R Z7377 u44 44),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3760,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1383 u28 28),(R (R Z4870 u8 8) u72 72),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2067,Z6558,Z2067,Z2067⟩,⟨(R Z2781 u120 120),Z7625,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4003 u8 8) u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1530 93),(R Z5543 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2235,(R Z6811 u44 44),Z2235,Z2235⟩,⟨Z2997,Z7759,Z2997,Z2997⟩⟩,⟨⟨(R u84 Z1027 84),(R Z4340 u103 103),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1753,Z6050,Z1753,Z1753⟩,⟨(R u45 Z2384 45),Z7129,(R u45 Z2384 45),(R u45 Z2384 45)⟩,(R u128 (R Z3313 u124 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3359,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1077 93),Z4527,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1813 u103 103),Z6122,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z7235,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z3614,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1229,(R (R Z4815 u8 8) u72 72),Z1229,Z1229⟩,⟨Z1954,Z6442,Z1954,Z1954⟩,⟨(R u113 Z2603 113),Z7510,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z3843,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1411,(R Z5093 u78 78),Z1411,Z1411⟩,⟨(R Z2158 u44 44),Z6614,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7671 u44 44),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4028 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1590 93),Z5736,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2302 45),Z6857,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3049 u124 124),Z7806,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3439,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1125,(R Z4632 u103 103),Z1125,Z1125⟩,⟨(R Z1840 u44 44),Z6187,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2505 49),(R Z7274 u44 44),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3656,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1327,(R (R Z4833 u8 8) u72 72),Z1327,Z1327⟩,⟨Z1974,Z6482,Z1974,Z1974⟩,⟨(R (R Z2675 u120 120) u124 124),Z7537,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z556,Z3875,Z556,Z556⟩,⟨(R u93 Z1485 93),(R Z5192 u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2184,Z6660,Z2184,Z2184⟩,⟨Z2916,(R Z7710 u28 28),Z2916,Z2916⟩⟩,⟨⟨Z934,(R Z4147 u78 78),Z934,Z934⟩,⟨(R u80 Z1644 80),Z5962,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 Z2320 109),(R Z6952 u44 44),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3495,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1147,(R (R (R (R Z4760 u8 8) u72 72) u78 78) u103 103),Z1147,Z1147⟩,⟨Z1860,Z6270,Z1860,Z1860⟩,⟨Z2522,Z7341,Z2522,Z2522⟩⟩,⟨⟨Z343,Z3721,Z343,Z343⟩,⟨Z1355,(R (R Z4853 u8 8) u72 72),Z1355,Z1355⟩,⟨Z2003,Z6534,Z2003,Z2003⟩,⟨(R u56 Z2746 56),Z7589,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z3982 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1501 29),Z5434,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2219,Z6726,Z2219,Z2219⟩,⟨Z2971,(R Z7741 u44 44),Z2971,Z2971⟩⟩,⟨⟨Z988,(R Z4224 u103 103),Z988,Z988⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6012,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2337 45),Z7085,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u128 Z3242 128)⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3545,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1191,(R (R Z4782 u8 8) u72 72),Z1191,Z1191⟩,⟨(R u109 Z1905 109),Z6390,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2554 113),Z7386,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z455,Z3764,Z455,Z455⟩,⟨Z1390,(R (R (R Z4876 u8 8) u72 72) u103 103),Z1390,Z1390⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6570,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2785,(R Z7637 u28 28),Z2785,Z2785⟩⟩,⟨⟨(R u80 Z760 80),(R (R Z4010 u8 8) u72 72),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R Z1552 u78 78),Z5591,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2239,(R Z6829 u28 28),Z2239,Z2239⟩,⟨(R u60 Z3005 60),Z7771,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u84 Z1032 84),Z4364,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1759,Z6066,Z1759,Z1759⟩,⟨(R u45 Z2394 45),(R Z7145 u44 44),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3318⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36193 ok36193)
