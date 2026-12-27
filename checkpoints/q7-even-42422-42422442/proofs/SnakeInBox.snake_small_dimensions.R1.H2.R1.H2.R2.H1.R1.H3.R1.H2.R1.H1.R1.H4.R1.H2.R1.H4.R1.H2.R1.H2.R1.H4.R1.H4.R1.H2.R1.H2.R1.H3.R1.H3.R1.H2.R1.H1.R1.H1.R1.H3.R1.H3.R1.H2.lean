import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s27572 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228009) (lf 57349) (lf 57349)) (node (lf 97318524510375) (lf 109963242962996) (lf 97318524510375) (lf 97318524510375)) (node (lf 59928820162573) (lf 1130504671069667342) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507192058031) (lf 8560226076996030562318) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 13422895238) (lf 15033720928) (lf 13422895238) (lf 13422895238)) (node (lf 134702322458773) (lf 8264952087519248678956) (lf 134702322458773) (lf 134702322458773)) (node (lf 7986667591) (lf 1130534361642156102) (lf 7986667591) (lf 7986667591)) (node (lf 136905641320661) (lf 7674674287159932289060) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5838921751) (lf 1117002666804314179) (lf 5838921751) (lf 5838921751)) (node (lf 1564851) (lf 864791189248278582) (lf 1564851) (lf 1564851)) (node (lf 778319) (lf 7674584199774221926408) (lf 778319) (lf 778319)) (node (lf 2056435) (lf 9076861042636729712710) (lf 2056435) (lf 2056435))) (node (node (lf 810742502000967812) (lf 7084333437505344225310) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125908377215173) (lf 1080980466318344268) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257831) (lf 7231862344203410636812) (lf 15638257831) (lf 15638257831)) (lf 3309863))) (node (node (node (lf 1597587) (lf 3309943) (lf 1597587) (lf 1597587)) (node (lf 8781505959783715651726) (lf 116561118134336) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535523156041) (lf 1130533258775068692) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584194665) (lf 8560027921910960783380) (lf 7584194665) (lf 7584194665))) (node (node (lf 94567463469188) (lf 810743601377476654) (lf 94567463469188) (lf 94567463469188)) (node (lf 93696104730989123407757334) (lf 1116987273641574444) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568553853078) (lf 1130538762373087342) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023543) (lf 9076626837863919976486) (lf 2023543) (lf 2023543))) (node (node (lf 3825393673) (lf 116553870327875) (lf 3825393673) (lf 3825393673)) (node (lf 16980123837) (lf 8265105215404137693238) (lf 16980123837) (lf 16980123837)) (node (lf 1892581) (lf 8560117987306438590472) (lf 1892581) (lf 1892581)) (lf 7986864191)) (node (node (lf 1035927981061849222) (lf 864777995108745246) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1035945575462789314) (lf 1117024657037197390) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 132506789404873) (lf 8707691942095406694412) (lf 132506789404873) (lf 132506789404873)) (lf 3359035))) (node (node (node (lf 11074117765) (lf 810734798842003486) (lf 11074117765) (lf 11074117765)) (node (lf 105564995961004) (lf 14362001484) (lf 105564995961004) (lf 105564995961004)) (node (lf 15034097864) (lf 1130533259983028262) (lf 15034097864) (lf 15034097864)) (node (lf 132507191877809) (lf 7305649325995941199894) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3288457225) (lf 1116991674574110772) (lf 3288457225) (lf 3288457225)) (node (lf 7010591510958326464662) (lf 8855301942174068244526) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691900407449786155080) (lf 6124958618387998687240) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 9150697582724241866934) (lf 9076861030542101807152) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10551960965571011592206) (lf 1135023667417153620) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 516143) (lf 1080969471202017344) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 9002902895471056437256) (lf 7315726437) (lf 7315726437)) (lf 8389533761)) (node (node (lf 59926403915789) (lf 1080950779504345118) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436416069) (lf 9298276037806919712880) (lf 5436416069) (lf 5436416069)) (node (lf 15906726059) (lf 7305586271203111387150) (lf 15906726059) (lf 15906726059)) (lf 3342661))) (node (node (node (lf 9597689991) (lf 1134993975838007326) (lf 9597689991) (lf 9597689991)) (node (lf 29140480991253) (lf 131955757547606) (lf 29140480991253) (lf 29140480991253)) (node (lf 5704818709) (lf 1130517868027969592) (lf 5704818709) (lf 5704818709)) (node (lf 16577880243) (lf 8781478923887937257494) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161191059) (lf 1080969474624847936) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184567) (lf 8264961099116549947444) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321741) (lf 9076464691784659927048) (lf 6510321741) (lf 6510321741)) (node (lf 8121131065) (lf 8781713129760258621496) (lf 8121131065) (lf 8121131065))) (node (node (lf 319523) (lf 1135043453861691459) (lf 319523) (lf 319523)) (node (lf 869299194305118384) (lf 9298276011418640646208) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443547845) (lf 6789041407241773760524) (lf 16443547845) (lf 16443547845)) (lf 3457297)) (node (node (lf 6936768500368374268044) (lf 116559775957036) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107132035269) (lf 1130538755527983112) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104396091621) (lf 6494001589552452780046) (lf 139104396091621) (lf 139104396091621)) (lf 3244369)))) (node (node (node (node (lf 1138821) (lf 3244397) (lf 1138821) (lf 1138821)) (node (lf 97318524477583) (lf 136351522422836) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344237589254090412032012) (lf 1130533258372415502) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 131957436268718) (lf 9076861011850404134926) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 9597722763) (lf 16107724912) (lf 9597722763) (lf 9597722763)) (node (lf 9002839869819446395028) (lf 9297978762848117375020) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 1130533262801600592) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104933028069) (lf 7674728330355460833316) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 118209782145171) (lf 13086867532) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056371) (lf 8265042165009354391606) (lf 2056371) (lf 2056371)) (node (lf 15101321375) (lf 7305658325498614562824) (lf 15101321375) (lf 15101321375)) (node (lf 8389500989) (lf 9076870070726705397868) (lf 8389500989) (lf 8389500989))) (node (node (lf 8412526040113556504708) (lf 9150368773764572102686) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026930679425286276) (lf 1117015860944044108) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577781959) (lf 8707601870102859120652) (lf 16577781959) (lf 16577781959)) (lf 3457325))) (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (node (lf 35737416622125) (lf 136352327729216) (lf 35737416622125) (lf 35737416622125)) (node (lf 5436465225) (lf 1130504671606538262) (lf 5436465225) (lf 5436465225)) (node (lf 7584194609) (lf 7674638249566820237332) (lf 7584194609) (lf 7584194609))) (node (node (lf 5301985295) (lf 95668451000366) (lf 5301985295) (lf 5301985295)) (node (lf 105015777091751) (lf 9150548925446248644652) (lf 105015777091751) (lf 105015777091751)) (node (lf 712789) (lf 5534653800828964536328) (lf 712789) (lf 712789)) (node (lf 7986896951) (lf 8707691961886615994416) (lf 7986896951) (lf 7986896951))) (node (node (lf 172041) (lf 136347495546947) (lf 172041) (lf 172041)) (node (lf 1548461) (lf 9150666024534118629430) (lf 1548461) (lf 1548461)) (node (lf 1876131) (lf 9076626821371245559816) (lf 1876131) (lf 1876131)) (lf 1024097)) (node (node (lf 11745468587) (lf 9150449838557864919070) (lf 11745468587) (lf 11745468587)) (node (lf 1035945575395639430) (lf 9150548947436481200212) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136904835899593) (lf 8781587004781436207116) (lf 136904835899593) (lf 136904835899593)) (lf 3350935))) (node (node (node (lf 13221798021) (lf 900827138461597726) (lf 13221798021) (lf 13221798021)) (node (lf 131954281685164) (lf 16912449612) (lf 131954281685164) (lf 131954281685164)) (node (lf 131956429430984) (lf 828759092217905179) (lf 131956429430984) (lf 131956429430984)) (node (lf 132506789224625) (lf 6789149499130388987926) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5435924489) (lf 100066497511478) (lf 5435924489) (lf 5435924489)) (node (lf 9076653869361651826838) (lf 95662746730542) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827037) (lf 7305550239107557474312) (lf 1827037) (lf 1827037)) (node (lf 8121147509) (lf 8707746009480191049784) (lf 8121147509) (lf 8121147509))) (node (node (lf 10671546511) (lf 1135024764781297750) (lf 10671546511) (lf 10671546511)) (node (lf 12953575583) (lf 8265096213702441074752) (lf 12953575583) (lf 12953575583)) (node (lf 7852630117) (lf 8781587002582412951560) (lf 7852630117) (lf 7852630117)) (lf 3162371)) (node (node (lf 97318390292645) (lf 8265105202209998159902) (lf 97318390292645) (lf 97318390292645)) (node (lf 4899512329) (lf 1130484879457419272) (lf 4899512329) (lf 4899512329)) (node (lf 9224444023324234301610) (lf 9076473702282449567758) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3260743))) (node (node (node (lf 10134610055) (lf 12080930868) (lf 10134610055) (lf 10134610055)) (node (lf 93091568025198314593337380) (lf 136354475212896) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 117112149942421) (lf 1130537659237564472) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727597867123) (lf 8781541974282720559126) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5704687637) (lf 1116999922857476160) (lf 5704687637) (lf 5704687637)) (node (lf 136351858475188) (lf 8265042163909842763828) (lf 136351858475188) (lf 136351858475188)) (node (lf 16980386013) (lf 6789077433839769534472) (lf 16980386013) (lf 16980386013)) (node (lf 8121032761) (lf 8560181070686570725444) (lf 8121032761) (lf 8121032761))) (node (node (lf 1368227) (lf 105563719991326) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 1117002666804363336) (lf 680003) (lf 680003)) (node (lf 7449944167) (lf 8559928838321111941132) (lf 7449944167) (lf 7449944167)) (lf 3408159)) (node (node (lf 8707709974640019669132) (lf 136350985551916) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044949476249747652) (lf 1130494775330652172) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1135039063399416036) (lf 7305703364793423233038) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3359067)))) (node (node (node (node (lf 1138823) (lf 3309935) (lf 1138823) (lf 1138823)) (node (lf 131403519221903) (lf 117659958689846) (lf 131403519221903) (lf 131403519221903)) (node (lf 61028331806791) (lf 1130493676355878932) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129856946281) (lf 7674521155976508391444) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624270987) (lf 16913031292) (lf 13624270987) (lf 13624270987)) (node (lf 31339772796967) (lf 8265006130714777223212) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116164759) (lf 1130533264412213352) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905641205941) (lf 8707800041680603316260) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 819742003734659206) (lf 131952334995532) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362575917) (lf 963870381587398710) (lf 4362575917) (lf 4362575917)) (node (lf 15101321425) (lf 7231916385199915925512) (lf 15101321425) (lf 15101321425)) (lf 1139548161054703836)) (node (node (lf 10847144912192639614982) (lf 7084369466302363254814) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 47834058006599) (lf 1135043453861691468) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 6789194529629104635916) (lf 1908841) (lf 1908841)) (lf 3522863))) (node (node (node (lf 2483200005) (lf 3473789) (lf 2483200005) (lf 2483200005)) (node (lf 4362477613) (lf 116561655005256) (lf 4362477613) (lf 4362477613)) (node (lf 62127843418185) (lf 1130537656955863062) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129454063665) (lf 8707754996888236507156) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 783713206178758790) (lf 1135002774548742190) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802102669479) (lf 9150666019036560490540) (lf 135802102669479) (lf 135802102669479)) (node (lf 991319) (lf 7231754255613330292744) (lf 991319) (lf 991319)) (node (lf 136905775538359) (lf 8560172052492199690288) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 253979) (lf 1008922875703066708) (lf 253979) (lf 253979)) (node (lf 4362592311) (lf 954868679756578880) (lf 4362592311) (lf 4362592311)) (node (lf 1892515) (lf 8707745983091911983112) (lf 1892515) (lf 1892515)) (lf 991297)) (node (node (lf 15772016811) (lf 7822320294045380313118) (lf 15772016811) (lf 15772016811)) (node (lf 57729259987013) (lf 8855446079352376918102) (lf 57729259987013) (lf 57729259987013)) (node (lf 1080992019110461640) (lf 6051198666989325418510) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3473729))) (node (node (node (lf 2617319431) (lf 954849988058832926) (lf 2617319431) (lf 2617319431)) (node (lf 7717953587) (lf 16643981390) (lf 7717953587) (lf 7717953587)) (node (lf 16309199059) (lf 1130517867491098672) (lf 16309199059) (lf 16309199059)) (node (lf 1085498367919390896) (lf 6789194535126662774806) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1225023080049508360) (lf 900825483422752832) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 3825655861) (lf 1116988373153202222) (lf 3825655861) (lf 3825655861)) (node (lf 1827027) (lf 9076437670186895654920) (lf 1827027) (lf 1827027)) (node (lf 8121147449) (lf 9076689898154307928120) (lf 8121147449) (lf 8121147449))) (node (node (lf 14966579343) (lf 1117015863829921888) (lf 14966579343) (lf 14966579343)) (node (lf 1581121) (lf 8855401031261475225664) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 9003074032256896827400) (lf 6778560549) (lf 6778560549)) (lf 3293443)) (node (node (lf 130303739125901) (lf 9150593953745941037086) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729796874249) (lf 1130504670667014152) (lf 57729796874249) (lf 57729796874249)) (node (lf 68727060930637) (lf 7231862345302922264590) (lf 68727060930637) (lf 68727060930637)) (lf 3391821))) (node (node (node (lf 13355901063) (lf 13422362659) (lf 13355901063) (lf 13355901063)) (node (lf 134702591025331) (lf 138555109113976) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704470204565) (lf 1130531062973005892) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727597867061) (lf 7305658340891777351716) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12147925125) (lf 109956263641155) (lf 12147925125) (lf 12147925125)) (node (lf 499755) (lf 963869282075787316) (lf 499755) (lf 499755)) (node (lf 2072797) (lf 8559964864919107715080) (lf 2072797) (lf 2072797)) (node (lf 136905641238713) (lf 8707800059272789360708) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 29140078338053) (lf 117658348077086) (lf 29140078338053) (lf 29140078338053)) (node (lf 1728707) (lf 9298113886230101524552) (lf 1728707) (lf 1728707)) (node (lf 7449927751) (lf 6051207673089068548108) (lf 7449927751) (lf 7449927751)) (lf 3522847)) (node (node (lf 26941189349391) (lf 116559910174766) (lf 26941189349391) (lf 26941189349391)) (node (lf 1044949476249747592) (lf 1130512367516958732) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1957999) (lf 7305739393590442262542) (lf 1957999) (lf 1957999)) (lf 3539291)))) (node (node (node (node (lf 1204363) (lf 3277173) (lf 1204363) (lf 1204363)) (node (lf 131403384938639) (lf 138550679928886) (lf 131403384938639) (lf 131403384938639)) (node (lf 100948774286038799349235726) (lf 1130511268542185492) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584211049) (lf 6789140490831622602772) (lf 7584211049) (lf 7584211049))) (node (node (lf 5167489035) (lf 900827139401121836) (lf 5167489035) (lf 5167489035)) (node (lf 65424633159703) (lf 954857684640301100) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568553951430) (lf 1130534364192292972) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9298276040563618513108) (lf 9076861023945032040484) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 963870386419851398) (lf 136347495530563) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8389107757) (lf 1008906378532208694) (lf 8389107757) (lf 8389107757)) (node (lf 876645) (lf 8707655911099364409352) (lf 876645) (lf 876645)) (lf 9335178535360133824700)) (node (node (lf 127005338427527) (lf 8264961087021922041886) (lf 127005338427527) (lf 127005338427527)) (node (lf 127008023060679) (lf 1080981565829988430) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282196222757368004680) (lf 7231952416195958210572) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3391797))) (node (node (node (lf 10000343173) (lf 3506559) (lf 10000343173) (lf 10000343173)) (node (lf 106114751783085) (lf 136352864600136) (lf 106114751783085) (lf 106114751783085)) (node (lf 7583965261) (lf 1130511269750145062) (lf 7583965261) (lf 7583965261)) (node (lf 132507192107217) (lf 6125057705276382412822) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 95668115988614) (lf 98961281540148) (lf 95668115988614) (lf 95668115988614)) (node (lf 135801968418967) (lf 864786791201767470) (lf 135801968418967) (lf 135801968418967)) (node (lf 991317) (lf 9076428662987640897544) (lf 991317) (lf 991317)) (node (lf 135805189939383) (lf 9076689893756261417008) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1548429) (lf 1080980471888609364) (lf 1548429) (lf 1548429)) (node (lf 4228309039) (lf 1135012667535753280) (lf 4228309039) (lf 4228309039)) (node (lf 1990851) (lf 7674737322161552801800) (lf 1990851) (lf 1990851)) (lf 8389599345)) (node (node (lf 26941055131685) (lf 1116979577060163614) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120453641) (lf 9298239994716249522262) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925227) (lf 6051207674188580175886) (lf 1925227) (lf 1925227)) (lf 3195205))) (node (node (node (lf 4764852231) (lf 1080950779504255006) (lf 4764852231) (lf 4764852231)) (node (lf 12282388627) (lf 131955623329876) (lf 12282388627) (lf 12282388627)) (node (lf 8929188018558074372242) (lf 1130537658700693552) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577896691) (lf 9076590800270807924758) (lf 16577896691) (lf 16577896691))) (node (node (lf 1204243) (lf 954868685058244672) (lf 1204243) (lf 1204243)) (node (lf 8120639541) (lf 8855401021365870575662) (lf 8120639541) (lf 8120639541)) (node (lf 2056403) (lf 7231790284410349322248) (lf 2056403) (lf 2056403)) (node (lf 8121131113) (lf 9076734934150581715000) (lf 8121131113) (lf 8121131113))) (node (node (lf 15101075615) (lf 1117024659922944112) (lf 15101075615) (lf 15101075615)) (node (lf 12953575609) (lf 9150593972437638709312) (lf 12953575609) (lf 12953575609)) (node (lf 15638241445) (lf 5460875833932270125068) (lf 15638241445) (lf 15638241445)) (lf 3547567)) (node (node (lf 130304812916909) (lf 95669054717996) (lf 130304812916909) (lf 130304812916909)) (node (lf 110514274869385) (lf 1130531058946473992) (lf 110514274869385) (lf 110514274869385)) (node (lf 110016382146554406048989228) (lf 8707601871202370748430) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3359055))) (node (node (node (lf 598025) (lf 1597516) (lf 598025) (lf 598025)) (node (lf 101716973625493) (lf 7822203208151649861676) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098995421161226388) (lf 1130538759554515012) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 112434676557187077582258228) (lf 6789194542823244169252) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 954862087049461892) (lf 954873077803057219) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564861) (lf 8265105214304626065460) (lf 1564861) (lf 1564861)) (node (lf 6510338079) (lf 9076473698983914684424) (lf 6510338079) (lf 6510338079)) (node (lf 1121531563521933496) (lf 8560226107782356140102) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10773348927598900822020) (lf 138549069316126) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926681115943860034904130) (lf 123151745400908) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6912794663) (lf 7674521151578461880332) (lf 6912794663) (lf 6912794663)) (lf 3309861)) (node (node (lf 61026049777679) (lf 136351119769646) (lf 61026049777679) (lf 61026049777679)) (node (lf 128656485138570) (lf 1130534357749841932) (lf 128656485138570) (lf 128656485138570)) (node (lf 7449927759) (lf 9076626824669780443150) (lf 7449927759) (lf 7449927759)) (lf 3195235))))) (node (node (node (node (node (lf 286725) (lf 3309929) (lf 286725) (lf 286725)) (node (lf 97318524510351) (lf 116560312827956) (lf 97318524510351) (lf 97318524510351)) (node (lf 59929625468997) (lf 1130511268139532302) (lf 59929625468997) (lf 59929625468997)) (node (lf 131957436268774) (lf 8781587005880947834894) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 13422895236) (lf 15033172035) (lf 13422895236) (lf 13422895236)) (node (lf 6936804533563976614036) (lf 9297969755648862617644) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839052823) (lf 1130537660177088582) (lf 5839052823) (lf 5839052823)) (node (lf 136905641320629) (lf 8560118002699601379364) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 47832447049751) (lf 1135017070347386952) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564843) (lf 9150449851752004452406) (lf 1564843) (lf 1564843)) (node (lf 6375989279) (lf 8707601867903835865096) (lf 6375989279) (lf 6375989279)) (node (lf 2056427) (lf 9076843033735778336848) (lf 2056427) (lf 2056427))) (node (node (lf 1026919682631049378) (lf 7379481342685233922078) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 117111478853765) (lf 1008923970718318668) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577847527) (lf 7305649320498383061004) (lf 16577847527) (lf 16577847527)) (lf 3326247))) (node (node (node (lf 7158066364012550996100) (lf 3342711) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8781505959783715618958) (lf 117660629778496) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750412365) (lf 1130534358286712852) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722695761) (lf 8707601874500905631764) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1171471) (lf 819750800632234030) (lf 1171471) (lf 1171471)) (node (lf 101717107957927) (lf 1135001672419491884) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 1130538762775740532) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147507) (lf 9076861025044543668262) (lf 8121147507) (lf 8121147507))) (node (node (lf 188425) (lf 117653516173379) (lf 188425) (lf 188425)) (node (lf 12685058221) (lf 8855446061760190873654) (lf 12685058221) (lf 12685058221)) (node (lf 1925349) (lf 8707691939896383438856) (lf 1925349) (lf 1925349)) (lf 1720439936224313406)) (node (node (lf 8486322024707295297670) (lf 7822284265248361283614) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 963880284776317062) (lf 1135039055815114830) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 136904835915977) (lf 8781478918390379118604) (lf 136904835915977) (lf 136904835915977)) (lf 3391803))) (node (node (node (lf 13221601413) (lf 864780749256523806) (lf 13221601413) (lf 13221601413)) (node (lf 131953275027628) (lf 15033172044) (lf 131953275027628) (lf 131953275027628)) (node (lf 16107839688) (lf 1130534359494672422) (lf 16107839688) (lf 16107839688)) (node (lf 132507057856721) (lf 7674584207470803320854) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5435940873) (lf 1135006073083625524) (lf 5435940873) (lf 5435940873)) (node (lf 9076653869361651925158) (lf 9150449847353957941294) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761931) (lf 6493893499862860808200) (lf 761931) (lf 761931)) (node (lf 1117028512710705334) (lf 7305793459875714990136) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10551960982613777399830) (lf 1008923977362178134) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 516127) (lf 1116998268757852224) (lf 516127) (lf 516127)) (node (lf 7852597349) (lf 9076689871766028861448) (lf 7852597349) (lf 7852597349)) (lf 8121098337)) (node (node (lf 90671650296583557193433100) (lf 1116979577060179998) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729796874309) (lf 138002668584987) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943819) (lf 7674521152677973508110) (lf 16040943819) (lf 16040943819)) (lf 3162439))) (node (node (node (lf 10134560903) (lf 11544059948) (lf 10134560903) (lf 10134560903)) (node (lf 31339638464533) (lf 136353804124246) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135043605) (lf 1130531062167699512) (lf 64327135043605) (lf 64327135043605)) (node (lf 16309182643) (lf 9076626829067826954262) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013723795) (lf 1080969471201927232) (lf 12013723795) (lf 12013723795)) (node (lf 136902151184565) (lf 9150404814656219037748) (lf 136902151184565) (lf 136902151184565)) (node (lf 6241820749) (lf 6051207670890045292552) (lf 6241820749) (lf 6241820749)) (node (lf 991337) (lf 9076861034940148318264) (lf 991337) (lf 991337))) (node (node (lf 352291) (lf 1135043458626453624) (lf 352291) (lf 352291)) (node (lf 565315) (lf 109956397891656) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 7231763265011608305676) (lf 16443547813) (lf 16443547813)) (lf 3522833)) (node (node (lf 8707709976289488486564) (lf 117659287601196) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912455598217) (lf 1130481581190922252) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507057823917) (lf 6789149494732342476814) (lf 132507057823917) (lf 132507057823917)) (lf 3375445)))) (node (node (node (node (lf 1204357) (lf 3309933) (lf 1204357) (lf 1204357)) (node (lf 131403519221927) (lf 138550545711156) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827885064449117683724) (lf 1130534357884059662) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 131957436235950) (lf 6051207677487115059220) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 11476770955) (lf 16644333688) (lf 11476770955) (lf 11476770955)) (node (lf 9002857884217955877012) (lf 864785691555921964) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038389123694614) (lf 1130534362313244752) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104933028053) (lf 7674737337554715590692) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 100615985488007) (lf 116553870311491) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056363) (lf 8855337975369133785142) (lf 2056363) (lf 2056363)) (node (lf 14967038111) (lf 7674593206973476683784) (lf 14967038111) (lf 14967038111)) (node (lf 68727329366077) (lf 9076897092324469669996) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1368103) (lf 9297942726354516951070) (lf 1368103) (lf 1368103)) (node (lf 8412670170696942895236) (lf 1135030259721961548) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781927) (lf 8781388846397831544844) (lf 16577781927) (lf 16577781927)) (lf 3359023))) (node (node (node (lf 4630585349) (lf 3375485) (lf 4630585349) (lf 4630585349)) (node (lf 3288719405) (lf 138551351017536) (lf 3288719405) (lf 3288719405)) (node (lf 62128917192783) (lf 1130511268676403222) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722499121) (lf 7305739396888977145876) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 43433863667727) (lf 1008901984982138926) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015777091735) (lf 8855446056262632734764) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510272585) (lf 6124949611188743929864) (lf 6510272585) (lf 6510272585)) (node (lf 7986667575) (lf 8781478938181588418608) (lf 7986667575) (lf 7986667575))) (node (node (lf 466965) (lf 138549404860494) (lf 466965) (lf 466965)) (node (lf 16980091053) (lf 9298239977124063477814) (lf 16980091053) (lf 16980091053)) (node (lf 1925351) (lf 7305793433487435923464) (lf 1925351) (lf 1925351)) (lf 1024065)) (node (node (lf 11611234443) (lf 9298023791147809767454) (lf 11611234443) (lf 11611234443)) (node (lf 1646665) (lf 9150593983432754987092) (lf 1646665) (lf 1646665)) (node (lf 136905372803273) (lf 9076734909961325903884) (lf 136905372803273) (lf 136905372803273)) (lf 3375425))) (node (node (node (lf 1105927) (lf 86866519416862) (lf 1105927) (lf 1105927)) (node (lf 1466419) (lf 14362001486) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 1130504673351368752) (lf 1728595) (lf 1728595)) (node (lf 1085498367919587536) (lf 7305658333195195957270) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5436219405) (lf 1008906383028650038) (lf 5436219405) (lf 5436219405)) (node (lf 9076653868811560468630) (lf 1135002771931103278) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810643) (lf 7674485120582419595272) (lf 1810643) (lf 1810643)) (node (lf 66528440393833) (lf 8781532985775163473976) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12819095703) (lf 1135024762163740739) (lf 12819095703) (lf 12819095703)) (node (lf 12819292335) (lf 8855392024062220468288) (lf 12819292335) (lf 12819292335)) (node (lf 7315693637) (lf 9076734907762302648328) (lf 7315693637) (lf 7315693637)) (lf 3187075)) (node (node (lf 97318390292621) (lf 8855401012569777553438) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729259970569) (lf 1130485978969063432) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 6125057700878335901710) (lf 1941613) (lf 1941613)) (lf 3293511))) (node (node (node (lf 11208351879) (lf 12215148598) (lf 11208351879) (lf 11208351879)) (node (lf 93091568025198314593337364) (lf 138553498501216) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470319253) (lf 1130538758749208632) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727329415253) (lf 8560226081394077073430) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12147925139) (lf 1135012667535679552) (lf 12147925139) (lf 12147925139)) (node (lf 136352328261814) (lf 954862082686812212) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843421) (lf 7231799291609604079624) (lf 1843421) (lf 1843421)) (node (lf 136905775554793) (lf 8707755023276515573828) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1400995) (lf 109961766567966) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 8265096218100487585864) (lf 1614019) (lf 1614019)) (node (lf 7986815079) (lf 9076437672385918910476) (lf 7986815079) (lf 7986815079)) (lf 3440927)) (node (node (lf 8707709976289488437388) (lf 138550008840236) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 936859236700815496) (lf 1130500272888872972) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9298240007368016167084) (lf 7674638246268285353998) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3391835)))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 1204359) (lf 1204359)) (node (lf 96218744414351) (lf 123157516910646) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535523106831) (lf 1130494775867523092) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211053) (lf 8559964871516177481748) (lf 7584211053) (lf 7584211053))) (node (node (lf 13624500363) (lf 783720904101576748) (lf 13624500363) (lf 13624500363)) (node (lf 31339772698647) (lf 8855301941074556616748) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068487) (lf 1130534363923857512) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905641074869) (lf 8781587017975575740452) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 963857191810515078) (lf 131948912148547) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8389140541) (lf 1008906378532192310) (lf 8389140541) (lf 8389140541)) (node (lf 15101305041) (lf 7305703361494888349704) (lf 15101305041) (lf 15101305041)) (lf 1139548161054703804)) (node (node (lf 88859811120685952352403462) (lf 7379517371482252951582) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821735768226848834) (lf 963886874261880910) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 108807751488355205487820872) (lf 7305703363693911605260) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3178801))) (node (node (node (lf 4630683653) (lf 3506557) (lf 4630683653) (lf 4630683653)) (node (lf 7583703085) (lf 117661166649416) (lf 7583703085) (lf 7583703085)) (node (lf 5436448841) (lf 1130517866685792292) (lf 5436448841) (lf 5436448841)) (node (lf 7583965233) (lf 9076689878363098628116) (lf 7583965233) (lf 7583965233))) (node (node (lf 86871016292486) (lf 819754099167117364) (lf 86871016292486) (lf 86871016292486)) (node (lf 135802102669463) (lf 8264952088618760306734) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510256201) (lf 7305541231908302716936) (lf 6510256201) (lf 6510256201)) (node (lf 136905775440087) (lf 8707746005082144538672) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 221195) (lf 1008922871206674499) (lf 221195) (lf 221195)) (node (lf 4362592303) (lf 963875879145537600) (lf 4362592303) (lf 4362592303)) (node (lf 1990891) (lf 8781532959386884407304) (lf 1990891) (lf 1990891)) (lf 925793)) (node (node (lf 15771984011) (lf 954849988058906654) (lf 15771984011) (lf 15771984011)) (node (lf 40136939708425) (lf 9150593984532266614870) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117020816129425608) (lf 6493920524759159963662) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3522881))) (node (node (node (lf 4764803079) (lf 1008895937332641822) (lf 4764803079) (lf 4764803079)) (node (lf 12282405043) (lf 16912449614) (lf 12282405043) (lf 12282405043)) (node (lf 14295916691) (lf 1130531061630828592) (lf 14295916691) (lf 14295916691)) (node (lf 1085498367650955440) (lf 7305703369191469744150) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1225023082331226124) (lf 105558217089088) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 4362543159) (lf 1135002771931119662) (lf 4362543159) (lf 4362543159)) (node (lf 1827019) (lf 5534689829625983565832) (lf 1827019) (lf 1827019)) (node (lf 8121147497) (lf 8560226100085774745656) (lf 8121147497) (lf 8121147497))) (node (node (lf 999903581552427150) (lf 1117015865977405536) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4362543153) (lf 9150548936441364922432) (lf 4362543153) (lf 4362543153)) (node (lf 15906709733) (lf 9076861008551869251592) (lf 15906709733) (lf 15906709733)) (lf 3350935)) (node (node (lf 103915728511141) (lf 9150666011339979096094) (lf 103915728511141) (lf 103915728511141)) (node (lf 7047028745) (lf 1130511267736879112) (lf 7047028745) (lf 7047028745)) (node (lf 68727060930605) (lf 7305649321597894688782) (lf 68727060930605) (lf 68727060930605)) (lf 3457357))) (node (node (node (lf 13356032135) (lf 13423108168) (lf 13356032135) (lf 13356032135)) (node (lf 99517816152213) (lf 7084333445201925619756) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269653364932) (lf 1130533261996294212) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 66528305913909) (lf 7674593222366639472676) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14295408773) (lf 109964249628744) (lf 14295408773) (lf 14295408773)) (node (lf 516147) (lf 1008905279020580916) (lf 516147) (lf 516147)) (node (lf 1826911) (lf 8707538817509052563464) (lf 1826911) (lf 1826911)) (node (lf 136905708437736) (lf 8707908145663846449220) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 55528894341157) (lf 123155906297886) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 9150593976835685220424) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 6124994649384040972300) (lf 7449927719) (lf 7449927719)) (lf 3178789)) (node (node (lf 26941189316623) (lf 117659421818926) (lf 26941189316623) (lf 26941189316623)) (node (lf 1044949476249731208) (lf 1130517865075179532) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7584211023) (lf 7674674275065304383502) (lf 7584211023) (lf 7584211023)) (lf 3318163)))) (node (node (node (node (lf 1335435) (lf 3162487) (lf 1335435) (lf 1335435)) (node (lf 7010555477762724118670) (lf 109964048269376) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100949364644900102929465358) (lf 1130512368053829652) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856913489) (lf 7231862348601457147924) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5167751181) (lf 1008900885470511148) (lf 5167751181) (lf 5167751181)) (node (lf 93694038668630720082395158) (lf 1116987273641558060) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 999917328870719638) (lf 1130537662727225452) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9298276040563618513076) (lf 6789194543922755797030) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1543675913) (lf 136352529055820) (lf 1543675913) (lf 1543675913)) (node (lf 12953559221) (lf 1116992771199713334) (lf 12953559221) (lf 12953559221)) (node (lf 942181) (lf 7231952413996934955016) (lf 942181) (lf 942181)) (lf 974959)) (node (node (lf 819750800901554310) (lf 8855256897381701435422) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 118210990497927) (lf 1117010363385823310) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282196226605860044872) (lf 7305739392490930634764) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3359031))) (node (node (node (lf 11074084997) (lf 3539327) (lf 11074084997) (lf 11074084997)) (node (lf 132503030849709) (lf 138551887888456) (lf 132503030849709) (lf 132503030849709)) (node (lf 7584096337) (lf 1130512369261789222) (lf 7584096337) (lf 7584096337)) (node (lf 132507192107185) (lf 6493992586751244533782) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1006739465) (lf 954862087988478004) (lf 1006739465) (lf 1006739465)) (node (lf 135802505322663) (lf 7822284274044454305838) (lf 135802505322663) (lf 135802505322663)) (node (lf 794697) (lf 5460875831733246869512) (lf 794697) (lf 794697)) (node (lf 1117028513516142806) (lf 8560226095687728234544) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 120958896734348) (lf 1117009266760155220) (lf 120958896734348) (lf 120958896734348)) (node (lf 4228309023) (lf 954868679756595264) (lf 4228309023) (lf 4228309023)) (node (lf 1990819) (lf 8560181037701221892104) (lf 1990819) (lf 1990819)) (lf 8389599329)) (node (node (lf 26941055082509) (lf 1134993975838081054) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047028807) (lf 9150666047623862812768) (lf 7047028807) (lf 7047028807)) (node (lf 7449976939) (lf 6124994650483552600078) (lf 7449976939) (lf 7449976939)) (lf 3227973))) (node (node (node (lf 2617434119) (lf 1116982328389730334) (lf 2617434119) (lf 2617434119)) (node (lf 16308953267) (lf 136353669906516) (lf 16308953267) (lf 16308953267)) (node (lf 1744981) (lf 1130538758212337712) (lf 1744981) (lf 1744981)) (node (lf 16443662547) (lf 7305739397988488773654) (lf 16443662547) (lf 16443662547))) (node (node (lf 1543675923) (lf 954868679756505152) (lf 1543675923) (lf 1543675923)) (node (lf 8120705081) (lf 9150593962542034059310) (lf 8120705081) (lf 8120705081)) (node (lf 2056395) (lf 7674512142180183867400) (lf 2056395) (lf 2056395)) (node (lf 991349) (lf 8707908139066776682552) (lf 991349) (lf 991349))) (node (node (lf 1843393) (lf 1135039058432458864) (lf 1843393) (lf 1843393)) (node (lf 12953575601) (lf 9298167925027583557696) (lf 12953575601) (lf 12953575601)) (node (lf 16443613413) (lf 5534662810227242549260) (lf 16443613413) (lf 16443613413)) (lf 3391755)) (node (node (lf 130304007577741) (lf 105564659515436) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107132035271) (lf 1130533257969762312) (lf 128107132035271) (lf 128107132035271)) (node (lf 139104396091627) (lf 8781388847497343172622) (lf 139104396091627) (lf 139104396091627)) (lf 3408207))) (node (node (node (lf 9195012228) (lf 1597518) (lf 9195012228) (lf 9195012228)) (node (lf 134702591025317) (lf 8264925065921484406828) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002017000365523092) (lf 1130517868967493702) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 112434528969722038816768052) (lf 7674638258362913259556) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1237015) (lf 963880284506996808) (lf 1237015) (lf 1237015)) (node (lf 1548467) (lf 8855401024664405458996) (lf 1548467) (lf 1548467)) (node (lf 6376054863) (lf 6789140484234552836104) (lf 6376054863) (lf 6376054863)) (node (lf 136905708339384) (lf 9076734941847163109446) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 99517413499013) (lf 7379472335485979164702) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926090784102505085681668) (lf 131948912164940) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040927463) (lf 6125057699778824273932) (lf 16040927463) (lf 16040927463)) (lf 3326245)) (node (node (lf 91276186993368266130636814) (lf 138550143057966) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928551710789) (lf 1130537656284774412) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449731119) (lf 8707745986390446866446) (lf 7449731119) (lf 7449731119)) (lf 3309923))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3342697) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131403519221931) (lf 123157382692916) (lf 131403519221931) (lf 131403519221931)) (node (lf 59928551661581) (lf 1130512367651176462) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080995317913796782) (lf 9076734911060837531662) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1006739467) (lf 15033983072) (lf 1006739467) (lf 1006739467)) (node (lf 9002857885867424759972) (lf 7379517379178834346028) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7986667543) (lf 1130538759688732742) (lf 7986667543) (lf 7986667543)) (node (lf 139104664576213) (lf 8707691955289546227748) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 100615985488019) (lf 10939383884) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056383) (lf 900819986133090358) (lf 2056383) (lf 2056383)) (node (lf 778271) (lf 8781388844198808289288) (lf 778271) (lf 778271)) (node (lf 2072701) (lf 9076861048134287851600) (lf 2072701) (lf 2072701))) (node (node (lf 1026915284114751620) (lf 8264925058224903012382) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1026937276696404162) (lf 1080981565829988428) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040911047) (lf 7674584201973245181964) (lf 16040911047) (lf 16040911047)) (lf 3375405))) (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (node (lf 8781505959233624260750) (lf 123158187999296) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434573) (lf 1130537656821645332) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722695729) (lf 9002749779680795328532) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3154370575) (lf 864786796906020910) (lf 3154370575) (lf 3154370575)) (node (lf 101717107957911) (lf 8265096202707324796972) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510272597) (lf 5239505895649074839560) (lf 6510272597) (lf 6510272597)) (node (lf 8121147479) (lf 7674674293757002055728) (lf 8121147479) (lf 8121147479))) (node (node (lf 466967) (lf 131952334995534) (lf 466967) (lf 466967)) (node (lf 1548469) (lf 9150593966940080570422) (lf 1548469) (lf 1548469)) (node (lf 1990885) (lf 8781478916191355863048) (lf 1990885) (lf 1990885)) (lf 1024121)) (node (node (lf 1400875) (lf 7896071241543333707806) (lf 1400875) (lf 1400875)) (node (lf 1035937878814244998) (lf 1135043453861691470) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136905372803301) (lf 9076626823570268815372) (lf 136905372803301) (lf 136905372803301)) (lf 3506491))) (node (node (node (lf 11074183301) (lf 864777994370547742) (lf 11074183301) (lf 11074183301)) (node (lf 1080969475564880044) (lf 16107044940) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16107962577) (lf 1130537658029604902) (lf 16107962577) (lf 16107962577)) (node (lf 132507057856689) (lf 8560027923010472411158) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5436219407) (lf 864791194952532022) (lf 5436219407) (lf 5436219407)) (node (lf 9076653869361651925142) (lf 9298023799943902789678) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778315) (lf 6789041405042750504968) (lf 778315) (lf 778315)) (node (lf 1112522164304265398) (lf 7674728341350577111096) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10551960982613777399822) (lf 1080981565829988387) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575607) (lf 1135012667535769664) (lf 12953575607) (lf 12953575607)) (node (lf 7047258181) (lf 8560226073697495678984) (lf 7047258181) (lf 7047258181)) (lf 8121098305)) (node (node (lf 90673421238059478307651596) (lf 1134993975838097438) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535120437257) (lf 1130480481410842632) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943787) (lf 8559964868217642598414) (lf 16040943787) (lf 16040943787)) (lf 3211591))) (node (node (node (lf 11208302727) (lf 11678277678) (lf 11208302727) (lf 11208302727)) (node (lf 64325255864357) (lf 138552827412566) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726246480931749908) (lf 1130533261190987832) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9224480056519836713138) (lf 9076680872263355498518) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 945853788350218387) (lf 1080971125838446656) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 105565532897460) (lf 8265006135112823734324) (lf 105565532897460) (lf 105565532897460)) (node (lf 8389369933) (lf 6124994647185017716744) (lf 8389369933) (lf 8389369933)) (node (lf 8121032761) (lf 9076870042139403075640) (lf 8121032761) (lf 8121032761))) (node (node (lf 417827) (lf 94568603549726) (lf 417827) (lf 417827)) (node (lf 581699) (lf 954873077803106376) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 7305550241306580729868) (lf 15369543845) (lf 15369543845)) (lf 3424537)) (node (node (lf 8707655931444491223180) (lf 123156845821996) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128106595131529) (lf 1130484879725854732) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104396091565) (lf 7674593210272011567118) (lf 139104396091565) (lf 139104396091565)) (lf 3424599)))) (node (node (node (node (lf 1335429) (lf 3244399) (lf 1335429) (lf 1335429)) (node (lf 105015240155279) (lf 105565330604086) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827939109294114947084) (lf 1130537656418992142) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131407344877742) (lf 6493929535256949604372) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 13624254603) (lf 16644595832) (lf 13624254603) (lf 13624254603)) (node (lf 9002857885867424645268) (lf 864785691690139692) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116164807) (lf 1130537660848177232) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104933028021) (lf 8560181053094384680996) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 118209782210711) (lf 117653516156995) (lf 118209782210711) (lf 118209782210711)) (node (lf 1126004373065187498) (lf 9298059833138968330294) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1843297) (lf 9076545756577952743432) (lf 1843297) (lf 1843297)) (lf 14020088509751603462204)) (node (node (lf 10847144912193109418018) (lf 7896017198347805163550) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1026937276495052932) (lf 1117024657037197388) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15503777959) (lf 9002749775282748817420) (lf 15503777959) (lf 15503777959)) (lf 3457327))) (node (node (node (lf 1409392645) (lf 3391869) (lf 1409392645) (lf 1409392645)) (node (lf 4362477615) (lf 13422395464) (lf 4362477615) (lf 4362477615)) (node (lf 6510223439) (lf 1130517865746268182) (lf 6510223439) (lf 6510223439)) (node (lf 7584161873) (lf 7674674278363839266836) (lf 7584161873) (lf 7584161873))) (node (node (lf 96217938911371) (lf 1080959579020197934) (lf 96217938911371) (lf 96217938911371)) (node (lf 135802505339063) (lf 9150593961442522431532) (lf 135802505339063) (lf 135802505339063)) (node (lf 794711) (lf 6493884492663606050824) (lf 794711) (lf 794711)) (node (lf 113038991888536552793096246) (lf 9076626843361478115376) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 466953) (lf 138546787237955) (lf 466953) (lf 466953)) (node (lf 2072765) (lf 8265042170506912530496) (lf 2072765) (lf 2072765)) (node (lf 1990887) (lf 7674728314962298044424) (lf 1990887) (lf 1990887)) (lf 991345)) (node (node (lf 15772000427) (lf 900806791993557022) (lf 15772000427) (lf 15772000427)) (node (lf 44535120453701) (lf 9150666041026793046100) (lf 44535120453701) (lf 44535120453701)) (node (lf 9150666052579048063176) (lf 9076861010750892507148) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3408193))) (node (node (node (lf 1006706695) (lf 86866653634590) (lf 1006706695) (lf 1006706695)) (node (lf 3691421747) (lf 15033172046) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 1130511270421233712) (lf 5839167571) (lf 5839167571)) (node (lf 1085498367919587504) (lf 8781397859094644441110) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5436219401) (lf 1116992774085738550) (lf 5436219401) (lf 5436219401)) (node (lf 1515577) (lf 1008901980485697582) (lf 1515577) (lf 1515577)) (node (lf 1810635) (lf 8559928836122088685576) (lf 1810635) (lf 1810635)) (node (lf 8121147509) (lf 7674737348549831868472) (lf 8121147509) (lf 8121147509))) (node (node (lf 14966579351) (lf 1080987066810892384) (lf 14966579351) (lf 14966579351)) (node (lf 12819292319) (lf 9298113881832055013440) (lf 12819292319) (lf 12819292319)) (node (lf 7852564549) (lf 8707908112678497615880) (lf 7852564549) (lf 7852564549)) (lf 3195139)) (node (node (lf 130304007577771) (lf 9150548917749667250206) (lf 130304007577771) (lf 130304007577771)) (node (lf 7047094345) (lf 1130494775062216712) (lf 7047094345) (lf 7047094345)) (node (lf 68727060930667) (lf 6493992582353198022670) (lf 68727060930667) (lf 68727060930667)) (lf 3342663))) (node (node (node (lf 13355835527) (lf 12886237248) (lf 13355835527) (lf 13355835527)) (node (lf 101716973740197) (lf 136355548954736) (lf 101716973740197) (lf 101716973740197)) (node (lf 134705007206597) (lf 1130512371275055172) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727329415221) (lf 9076734915458884042774) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14295408787) (lf 1135014321366990912) (lf 14295408787) (lf 14295408787)) (node (lf 136352328261812) (lf 963869282075770932) (lf 136352328261812) (lf 136352328261812)) (node (lf 16980353237) (lf 7305586267904576503816) (lf 16980353237) (lf 16980353237)) (node (lf 136905775554745) (lf 9076689904751377694788) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1466531) (lf 10603823134) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 8855392028460266979400) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 6051198665889813790732) (lf 7047274567) (lf 7047274567)) (lf 3473695)) (node (node (lf 1433647) (lf 105564793733166) (lf 1433647) (lf 1433647)) (node (lf 8560226109437932765320) (lf 1130504670935449612) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1080994218402152620) (lf 8560081961807954444302) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3473755)))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (node (lf 131403384971431) (lf 131953610063926) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028331806735) (lf 1130500273425743892) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856946257) (lf 6125057704176870785044) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 909820592747806859) (lf 810742501865848876) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 65424767508519) (lf 9150449846254446313516) (lf 65424767508519) (lf 65424767508519)) (node (lf 122609976533143) (lf 1130537662458789992) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104664461525) (lf 9002947946860493013028) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 963870386419851410) (lf 131954482479180) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4094074925) (lf 954863182198456374) (lf 4094074925) (lf 4094074925)) (node (lf 123709958095056) (lf 7674638242969750470664) (lf 123709958095056) (lf 123709958095056)) (lf 1139548161054572732)) (node (node (lf 100617059360903) (lf 819741998700740638) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217785703672605851654) (lf 1080980466318344270) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196226605860044900) (lf 7674638245168773726220) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3244337))) (node (node (node (lf 4630814725) (lf 3383707) (lf 4630814725) (lf 4630814725)) (node (lf 7583834161) (lf 123158724870216) (lf 7583834161) (lf 7583834161)) (node (lf 62128917192781) (lf 1130500274633703462) (lf 62128917192781) (lf 62128917192781)) (node (lf 111225344864161882050265136) (lf 8560226080294565445652) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 95667109314694) (lf 864790095440904244) (lf 95667109314694) (lf 95667109314694)) (node (lf 100617327796375) (lf 8264961095818015064110) (lf 100617327796375) (lf 100617327796375)) (node (lf 794709) (lf 7674476113383164837896) (lf 794709) (lf 794709)) (node (lf 136905775440055) (lf 7674737344151785357360) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1220749) (lf 1008922877850550356) (lf 1220749) (lf 1220749)) (node (lf 4362592287) (lf 1008911876090331200) (lf 4362592287) (lf 4362592287)) (node (lf 1925315) (lf 9002893888271801679880) (lf 1925315) (lf 1925315)) (lf 925761)) (node (node (lf 8633859947400709554314) (lf 963857187447865374) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436416071) (lf 9298167937122211463254) (lf 5436416071) (lf 5436416071)) (node (lf 1117024664621465800) (lf 6789068429939049660430) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3547567))) (node (node (node (lf 1543626759) (lf 1008913529518686238) (lf 1543626759) (lf 1543626759)) (node (lf 12148170899) (lf 117661971955796) (lf 12148170899) (lf 12148170899)) (node (lf 16309215443) (lf 1130533260654116912) (lf 16309215443) (lf 16309215443)) (node (lf 1085497268139327664) (lf 7674638250666331865110) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1225023082331226120) (lf 105564055650368) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 8120639543) (lf 8265096203806836424750) (lf 8120639543) (lf 8120639543)) (node (lf 2056415) (lf 6493920521460625080328) (lf 2056415) (lf 2056415)) (node (lf 66528440295481) (lf 8707800052675719594040) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1581215) (lf 1135030262339436640) (lf 1581215) (lf 1581215)) (node (lf 11806208975238779568176) (lf 9298122889031309770816) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443580645) (lf 9003083039456151584776) (lf 16443580645) (lf 16443580645)) (lf 3449251)) (node (node (lf 97318390243469) (lf 9298239963929923944478) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455614661) (lf 1130512367248523272) (lf 114912455614661) (lf 114912455614661)) (node (lf 68726792233005) (lf 7674584203072756809742) (lf 68726792233005) (lf 68726792233005)) (lf 3490125))) (node (node (node (lf 1122313) (lf 13423370312) (lf 1122313) (lf 1122313)) (node (lf 134702322573461) (lf 783720898263105580) (lf 134702322573461) (lf 134702322573461)) (node (lf 990909030104334484) (lf 1130534361507938372) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 68727329169461) (lf 8560036937906308562980) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14295670933) (lf 109956397858883) (lf 14295670933) (lf 14295670933)) (node (lf 417835) (lf 1116991671688085556) (lf 417835) (lf 417835)) (node (lf 6510338127) (lf 8781325793804024987656) (lf 6510338127) (lf 6510338127)) (node (lf 1121531563521933496) (lf 9076843027138708570180) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10773348927599370608674) (lf 131951999451166) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 46734412161093) (lf 9298167929425630068808) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798663) (lf 6493929530858903093260) (lf 7986798663) (lf 7986798663)) (lf 3195173)) (node (node (lf 61026184060967) (lf 123156980039726) (lf 61026184060967) (lf 61026184060967)) (node (lf 5302231115) (lf 1130531059214909452) (lf 5302231115) (lf 5302231115)) (node (lf 7584210991) (lf 8707691943194918322190) (lf 7584210991) (lf 7584210991)) (lf 3514795)))) (node (node (node (node (lf 1597579) (lf 3252619) (lf 1597579) (lf 1597579)) (node (lf 8781505959783715651750) (lf 12885524544) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364644899552838074382) (lf 1130517865612050452) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856913457) (lf 7305649324896429572116) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11610988683) (lf 1116987276527599660) (lf 11610988683) (lf 11610988683)) (node (lf 93696104730989123407855638) (lf 963864884029276204) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951382) (lf 1130538762238869612) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9150688575524852891828) (lf 7305739406784581795878) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 3825393685) (lf 138551552344140) (lf 3825393685) (lf 3825393685)) (node (lf 12953559213) (lf 8265096208204882935862) (lf 12953559213) (lf 12953559213)) (node (lf 827459) (lf 7305739390291907379208) (lf 827459) (lf 827459)) (lf 909375)) (node (node (lf 1035927981531652258) (lf 9150404802561591132190) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 127007083520135) (lf 1117015860944044110) (lf 127007083520135) (lf 127007083520135)) (node (lf 13282196226605860028488) (lf 7674674273965792755724) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3408183))) (node (node (node (lf 13221568645) (lf 10940039198) (lf 13221568645) (lf 13221568645)) (node (lf 132504104607919) (lf 639052) (lf 132504104607919) (lf 132504104607919)) (node (lf 101553901350691461298487368) (lf 1130517866820010022) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 132507192074449) (lf 6789140491931134230550) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3288457229) (lf 1008905283517022260) (lf 3288457229) (lf 3288457229)) (node (lf 135802505322647) (lf 7896071250339426730030) (lf 135802505322647) (lf 135802505322647)) (node (lf 991329) (lf 5534662808028219293704) (lf 991329) (lf 991329)) (node (lf 1117028513516142774) (lf 8781587024572645507120) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 1302559) (lf 1117009268907638868) (lf 1302559) (lf 1302559)) (node (lf 516151) (lf 963875879145553984) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 8707754990291166740488) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 8389599297)) (node (node (lf 59926672416805) (lf 963857187447881758) (lf 59926672416805) (lf 59926672416805)) (node (lf 4899528713) (lf 9298240000213807661152) (lf 4899528713) (lf 4899528713)) (node (lf 16040960235) (lf 6493929531958414721038) (lf 16040960235) (lf 16040960235)) (lf 3260741))) (node (node (node (lf 4764917767) (lf 1116979577060089886) (lf 4764917767) (lf 4764917767)) (node (lf 8929043885775664726162) (lf 138552693194836) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5704933445) (lf 1130511270958104632) (lf 5704933445) (lf 5704933445)) (node (lf 16443662515) (lf 7674674279463350894614) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659219) (lf 1008911880586788928) (lf 10134659219) (lf 10134659219)) (node (lf 106115288719541) (lf 9150666020136072118318) (lf 106115288719541) (lf 106115288719541)) (node (lf 1126021967398977738) (lf 8707529810309797806088) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 8121131113) (lf 8781695115361749106744) (lf 8121131113) (lf 8121131113))) (node (node (lf 15033958558) (lf 1135039060579942512) (lf 15033958558) (lf 15033958558)) (node (lf 12953559217) (lf 9150666030031676768320) (lf 12953559217) (lf 12953559217)) (node (lf 15906676933) (lf 6051171644292049518604) (lf 15906676933) (lf 15906676933)) (lf 3375377)) (node (node (lf 130304812884133) (lf 109962706092076) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912455614601) (lf 1130534357481406472) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507057873069) (lf 9002749776382260445198) (lf 132507057873069) (lf 132507057873069)) (lf 3457359))) (node (node (node (lf 109960357789828) (lf 14228676692) (lf 109960357789828) (lf 109960357789828)) (node (lf 134702591025301) (lf 9297942734051098345516) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098999269653250196) (lf 1130531063107223622) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 112434676557187076642734132) (lf 7231952429390097743908) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 3691241495) (lf 1080973872671359048) (lf 3691241495) (lf 3691241495)) (node (lf 1548459) (lf 9150593965840568942644) (lf 1548459) (lf 1548459)) (node (lf 778327) (lf 7231862342004387381256) (lf 778327) (lf 778327)) (node (lf 136905574121656) (lf 8707908146763358076998) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 125906229502117) (lf 7895981169550786134046) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 136347495546956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577798375) (lf 6493992581253686394892) (lf 16577798375) (lf 16577798375)) (lf 3162407)) (node (node (lf 91277957943850287122169870) (lf 100067638165556) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928820162629) (lf 1130538755796418572) (lf 59928820162629) (lf 59928820162629)) (node (lf 110620845065368920025317422) (lf 7674737325460087685134) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3178857))))) (node (node (node (node (node (lf 1106053) (lf 3195245) (lf 1106053) (lf 1106053)) (node (lf 105015240155303) (lf 131953475846196) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344827939109294114947140) (lf 1130531059349127182) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080995317913796782) (lf 9076842997451894620174) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 80396297311661228071944203) (lf 16107044899) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 9002857885867424759956) (lf 8264961094718503436332) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426781003799) (lf 1130531063778312272) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664576181) (lf 9076626836764408348708) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118208171532435) (lf 5235114051) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466539) (lf 900819986267308086) (lf 1466539) (lf 1466539)) (node (lf 15101321431) (lf 9076536749378697986056) (lf 15101321431) (lf 15101321431)) (node (lf 8389566573) (lf 9076861061328427384936) (lf 8389566573) (lf 8389566573))) (node (node (lf 1026919682161262724) (lf 8855220868584682405918) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 954873085387358340) (lf 1117010363385823308) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040911015) (lf 8560027917512914272268) (lf 16040911015) (lf 16040911015)) (lf 3391789))) (node (node (node (lf 872488965) (lf 3187075) (lf 872488965) (lf 872488965)) (node (lf 1450033) (lf 131954281152576) (lf 1450033) (lf 1450033)) (node (lf 5436465229) (lf 1130538756333289492) (lf 5436465229) (lf 5436465229)) (node (lf 7584194641) (lf 6789194534027151147028) (lf 7584194641) (lf 7584194641))) (node (node (lf 5301854223) (lf 900815593925050414) (lf 5301854223) (lf 5301854223)) (node (lf 135802102669491) (lf 8265105209906579554348) (lf 135802102669491) (lf 135802102669491)) (node (lf 5839167561) (lf 5460866824533992112136) (lf 5839167561) (lf 5839167561)) (node (lf 8121147447) (lf 8560118009296671146032) (lf 8121147447) (lf 8121147447))) (node (node (lf 3825377289) (lf 131948912164931) (lf 3825377289) (lf 3825377289)) (node (lf 16980091061) (lf 9298167919530025418806) (lf 16980091061) (lf 16980091061)) (node (lf 1876163) (lf 9002839845076273135624) (lf 1876163) (lf 1876163)) (lf 1024113)) (node (node (lf 3154485291) (lf 8855301933377975222302) (lf 3154485291) (lf 3154485291)) (node (lf 8486466154191170060422) (lf 8265105231896812109908) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789388489) (lf 7674737324360576057356) (lf 132506789388489) (lf 132506789388489)) (lf 3522875))) (node (node (node (lf 13221666949) (lf 900806791725080606) (lf 13221666949) (lf 13221666949)) (node (lf 131954281685166) (lf 16643981388) (lf 131954281685166) (lf 131954281685166)) (node (lf 131956429430984) (lf 1130538757541249062) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507057660081) (lf 8707601875600417259542) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3288440841) (lf 900819991971561526) (lf 3288440841) (lf 3288440841)) (node (lf 9076626847213796245654) (lf 900815588220796974) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765570287955020955674) (lf 7231763262812585050120) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 2039929) (lf 8560172056890246201400) (lf 2039929) (lf 2039929))) (node (node (lf 86441664369572064459407374) (lf 1117010366271782998) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575599) (lf 7896161332227578953792) (lf 12953575599) (lf 12953575599)) (node (lf 7047258149) (lf 8707800026287440527368) (lf 7047258149) (lf 7047258149)) (lf 7584096321)) (node (node (lf 90673421238057828838834188) (lf 7896161313535881281566) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047028805) (lf 1130481580922486792) (lf 7047028805) (lf 7047028805)) (node (lf 15772246187) (lf 8781325797102559870990) (lf 15772246187) (lf 15772246187)) (lf 3227975))) (node (node (node (lf 13355786375) (lf 13087653934) (lf 13355786375) (lf 13355786375)) (node (lf 64324987297813) (lf 131956428636256) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470319301) (lf 1130534360702631992) (lf 134704470319301) (lf 134704470319301)) (node (lf 2007157) (lf 7674737329858134196246) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 1116998268757762112) (lf 1220629) (lf 1220629)) (node (lf 1116998273120780468) (lf 9150449850652492824628) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15101305045) (lf 6493929528659879837704) (lf 15101305045) (lf 15101305045)) (node (lf 991289) (lf 7674737355146901635140) (lf 991289) (lf 991289))) (node (node (lf 1351843) (lf 95668115193886) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 963880277192065096) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 7674485122781442850828) (lf 1892455) (lf 1892455)) (lf 3359007)) (node (node (lf 8707709976289488486540) (lf 131952938975276) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107132035209) (lf 1130493675819008012) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104127590573) (lf 6789194530728616263694) (lf 139104127590573) (lf 139104127590573)) (lf 3277145)))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (node (lf 131404458762415) (lf 109963377180726) (lf 131404458762415) (lf 131404458762415)) (node (lf 100344827939109294114897932) (lf 1130485979774369812) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1974385) (lf 6789077440436839301140) (lf 1974385) (lf 1974385))) (node (node (lf 11476787339) (lf 16912769148) (lf 11476787339) (lf 11476787339)) (node (lf 1499191) (lf 7822284272944942678060) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 1130538760359821392) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641205973) (lf 8560226089090658467876) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 118209782145159) (lf 123151745384515) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575925) (lf 954863182198439990) (lf 4362575925) (lf 4362575925)) (node (lf 794705) (lf 6789194527430081380360) (lf 794705) (lf 794705)) (lf 139104664527037)) (node (node (lf 10847144907794593103878) (lf 8264952079822667284510) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1630279) (lf 1135039055815114828) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 6789149493632830849036) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506479))) (node (node (node (lf 4630618117) (lf 3416479) (lf 4630618117) (lf 4630618117)) (node (lf 7583703087) (lf 13422411848) (lf 7583703087) (lf 7583703087)) (node (lf 7583965263) (lf 1130531059885998102) (lf 7583965263) (lf 7583965263)) (node (lf 7584161841) (lf 7674728321559367811092) (lf 7584161841) (lf 7584161841))) (node (node (lf 96217938911367) (lf 1116988376039227438) (lf 96217938911367) (lf 96217938911367)) (node (lf 101717107859607) (lf 9298167914032467279916) (lf 101717107859607) (lf 101717107859607)) (node (lf 712777) (lf 6789032397843495747592) (lf 712777) (lf 712777)) (node (lf 136905775538391) (lf 7305793455477668479024) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1261038683465875464) (lf 963886881576763476) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1564735) (lf 105558351380544) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 8560172030501967134728) (lf 1892547) (lf 1892547)) (lf 991329)) (node (node (lf 11745452171) (lf 900806792127774750) (lf 11745452171) (lf 11745452171)) (node (lf 4899528773) (lf 9298239993616737894484) (lf 4899528773) (lf 4899528773)) (node (lf 1117024664621465828) (lf 5534689832924518449166) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3440961))) (node (node (node (lf 1543577607) (lf 954852741804097566) (lf 1543577607) (lf 1543577607)) (node (lf 3557187603) (lf 16107044942) (lf 3557187603) (lf 3557187603)) (node (lf 14430150867) (lf 1130512369932877872) (lf 14430150867) (lf 14430150867)) (node (lf 8892402629997261095088) (lf 9076545764274534137878) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1225005487863463944) (lf 1135007172595253302) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 35737953558581) (lf 1080959575597367342) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056413) (lf 8707502788712033533960) (lf 2056413) (lf 2056413)) (node (lf 8121147497) (lf 8781541992974418231352) (lf 8121147497) (lf 8121147497))) (node (node (lf 12819095695) (lf 1080987068958376032) (lf 12819095695) (lf 12819095695)) (node (lf 12819226783) (lf 8265105220901695832128) (lf 12819226783) (lf 12819226783)) (node (lf 7852564517) (lf 9076842994153359736840) (lf 7852564517) (lf 7852564517)) (lf 3219847)) (node (node (lf 130303739125925) (lf 8855446048566051340318) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436416009) (lf 1130500272620437512) (lf 5436416009) (lf 5436416009)) (node (lf 68726792478797) (lf 6789140487533087719438) (lf 68726792478797) (lf 68726792478797)) (lf 3375437))) (node (node (node (lf 11208417415) (lf 13087801408) (lf 11208417415) (lf 11208417415)) (node (lf 101716973740181) (lf 138554572243056) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510330671253) (lf 1130517868833275972) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727597867093) (lf 9076861016248450646038) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 117110136283283) (lf 109962102145096) (lf 117110136283283) (lf 117110136283283)) (node (lf 499763) (lf 1008905279020564532) (lf 499763) (lf 499763)) (node (lf 1810645) (lf 7674521149379438624776) (lf 1810645) (lf 1810645)) (node (lf 136905775456441) (lf 8560226106682844512324) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1351717) (lf 116558836432926) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 9150539933640156676168) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 7674512144379207122956) (lf 7047274535) (lf 7047274535)) (lf 3490079)) (node (node (lf 26941189349415) (lf 109962840309806) (lf 26941189349415) (lf 26941189349415)) (node (lf 1044945627757707400) (lf 1130511268005314572) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1135037413930598572) (lf 9076590795872761413646) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3490139)))) (node (node (node (node (lf 1597575) (lf 3195253) (lf 1597575) (lf 1597575)) (node (lf 105015105872015) (lf 136351656640566) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028197523471) (lf 1130504671472320532) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856946225) (lf 6493992585651732906004) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1155085) (lf 819749701120606252) (lf 1155085) (lf 1155085)) (node (lf 65424633258023) (lf 9298023798844391161900) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116066455) (lf 1130538761970434152) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664330421) (lf 9076734923155465437220) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 963870385950048390) (lf 136350381572172) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389107765) (lf 963870381587415094) (lf 8389107765) (lf 8389107765)) (node (lf 843877) (lf 8560081958509419560968) (lf 843877) (lf 843877)) (lf 1139548160517701820)) (node (node (lf 127005875364007) (lf 819741998834958366) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821732469624815622) (lf 1008923970718318670) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282160193960349040712) (lf 8560081960708442816524) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3375413))) (node (node (node (lf 9463472261) (lf 3473791) (lf 9463472261) (lf 9463472261)) (node (lf 11216124835161333678124) (lf 131954818023496) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6510223437) (lf 1130504672680280102) (lf 6510223437) (lf 6510223437)) (node (lf 132507192107241) (lf 9076861015148939018260) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 95668115988618) (lf 98966985867316) (lf 95668115988618) (lf 95668115988618)) (node (lf 135801968418983) (lf 864786791067549742) (lf 135801968418983) (lf 135801968418983)) (node (lf 696393) (lf 8707493781512778776584) (lf 696393) (lf 696393)) (node (lf 136905775308983) (lf 8560181059691454447664) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1548437) (lf 1080980469741125716) (lf 1548437) (lf 1548437)) (node (lf 532543) (lf 1116998268757835840) (lf 532543) (lf 532543)) (node (lf 1925283) (lf 9076680864566774104072) (lf 1925283) (lf 1925283)) (lf 794689)) (node (node (lf 1417261) (lf 1008893184392658974) (lf 1417261) (lf 1417261)) (node (lf 57729796874311) (lf 9150666042126304673878) (lf 57729796874311) (lf 57729796874311)) (node (lf 1117024664621449416) (lf 7674512145478718750734) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3178821))) (node (node (node (lf 2617368583) (lf 1080953531370700830) (lf 2617368583) (lf 2617368583)) (node (lf 16308936883) (lf 123159530176596) (lf 16308936883) (lf 16308936883)) (node (lf 14430134419) (lf 1130534360165761072) (lf 14430134419) (lf 14430134419)) (node (lf 7986913395) (lf 8560081966206000955414) (lf 7986913395) (lf 7986913395))) (node (node (lf 1225023082331209736) (lf 105558351306816) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 4362543157) (lf 8855392014166615818286) (lf 4362543157) (lf 4362543157)) (node (lf 1728715) (lf 6789068426640514777096) (lf 1728715) (lf 1728715)) (node (lf 8121147449) (lf 8781587028970692018232) (lf 8121147449) (lf 8121147449))) (node (node (lf 1843359) (lf 1135030264486920288) (lf 1843359) (lf 1843359)) (node (lf 106115691389105) (lf 8855446067257749012544) (lf 106115691389105) (lf 106115691389105)) (node (lf 15638241477) (lf 9076870015751124008968) (lf 15638241477) (lf 15638241477)) (lf 3482023)) (node (node (lf 130304007577765) (lf 9298275992726942973982) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595147973) (lf 1130517864806744072) (lf 128106595147973) (lf 128106595147973)) (node (lf 110016824881924623630630956) (lf 8560027918612425900046) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3539277))) (node (node (node (lf 73735) (lf 622627) (lf 73735) (lf 73735)) (node (lf 103916265447573) (lf 783720898397323308) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098999269653364884) (lf 1130537660042870852) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 112434676557187077582389332) (lf 8707610890496253411364) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 117110136283269) (lf 109964249645128) (lf 117110136283269) (lf 117110136283269)) (node (lf 11584834534455200006170) (lf 8265096207105371308084) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 794719) (lf 9002686722688942260232) (lf 794719) (lf 794719)) (node (lf 136905708437688) (lf 9076861041537218084932) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10773348923200854310916) (lf 136350046027806) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 46734412128261) (lf 117653516173388) (lf 46734412128261) (lf 46734412128261)) (node (lf 7986798631) (lf 6789077436038792790028) (lf 7986798631) (lf 7986798631)) (lf 3260709)) (node (node (lf 61026184060943) (lf 131953073193006) (lf 61026184060943) (lf 61026184060943)) (node (lf 15772246155) (lf 1130533258238197772) (lf 15772246155) (lf 15772246155)) (node (lf 7449960527) (lf 8781478919489890746382) (lf 7449960527) (lf 7449960527)) (lf 3162467)))) (node (node (node (node (lf 1335443) (lf 3277175) (lf 1335443) (lf 1335443)) (node (lf 8781442908838841073806) (lf 12885540928) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1712209) (lf 1130531059751780372) (lf 1712209) (lf 1712209)) (node (lf 7584210993) (lf 7674584206371291693076) (lf 7584210993) (lf 7584210993))) (node (node (lf 11610988677) (lf 1135001675037114412) (lf 11610988677) (lf 11610988677)) (node (lf 93696104703966975552176150) (lf 1008900880974069804) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1108003719927611542) (lf 1130537662861443182) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9298262528114529304756) (lf 8781478932684030279718) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 188437) (lf 116559171977294) (lf 188437) (lf 188437)) (node (lf 1581245) (lf 8855392018564662329398) (lf 1581245) (lf 1581245)) (node (lf 106994141370981130044981282) (lf 7674674271766769500168) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 7986864223)) (node (node (lf 1035923583015338118) (lf 864777994974527518) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023044231) (lf 1135030259721961550) (lf 127008023044231) (lf 127008023044231)) (node (lf 136905372803303) (lf 8560117989505461846028) (lf 136905372803303) (lf 136905372803303)) (lf 3424567))) (node (node (node (lf 10000375941) (lf 774706001822973982) (lf 10000375941) (lf 10000375941)) (node (lf 132504104607917) (lf 14227767372) (lf 132504104607917) (lf 132504104607917)) (node (lf 132506252353737) (lf 1130531060959739942) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192074417) (lf 7231862349700968775702) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5435940877) (lf 1080962877555081268) (lf 5435940877) (lf 5435940877)) (node (lf 135801968320663) (lf 8265006131814288850990) (lf 135801968320663) (lf 135801968320663)) (node (lf 991305) (lf 6051171642093026263048) (lf 991305) (lf 991305)) (node (lf 1117028513516011702) (lf 9076843016143592292400) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 10551816850382935736334) (lf 1135023665269669972) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228243487) (lf 1008911876090347584) (lf 4228243487) (lf 4228243487)) (node (lf 1876069) (lf 8781541966586139164680) (lf 1876069) (lf 1876069)) (lf 8389533793)) (node (node (lf 59926672416781) (lf 1008893184392675358) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259986953) (lf 9298276029010826690656) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726091) (lf 6789077437138304417806) (lf 15906726091) (lf 15906726091)) (lf 3293509))) (node (node (node (lf 4765048839) (lf 1134996726899245086) (lf 4765048839) (lf 4765048839)) (node (lf 1482805) (lf 123159664394326) (lf 1482805) (lf 1482805)) (node (lf 7852433477) (lf 1130512370469748792) (lf 7852433477) (lf 7852433477)) (node (lf 16577880275) (lf 8560117995003019984918) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013707411) (lf 1008913531800387648) (lf 12013707411) (lf 12013707411)) (node (lf 136901614297269) (lf 7084369478396991160372) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510321749) (lf 8781316786604770230280) (lf 6510321749) (lf 6510321749)) (node (lf 66528306077753) (lf 9076843020541638803512) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 303139) (lf 1135043456478969976) (lf 303139) (lf 303139)) (node (lf 12953526449) (lf 9298239982621621616704) (lf 12953526449) (lf 12953526449)) (node (lf 15906676901) (lf 6493893502061884063756) (lf 15906676901) (lf 15906676901)) (lf 3408145)) (node (node (lf 130303739076749) (lf 11543347244) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147913) (lf 1130537656016338952) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127639725) (lf 9076536752677232869390) (lf 139104127639725) (lf 139104127639725)) (lf 3539279))) (node (node (node (lf 109960357789828) (lf 14362894422) (lf 109960357789828) (lf 109960357789828)) (node (lf 103915996881045) (lf 7896017206044386557996) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 1130533262130511942) (lf 1761367) (lf 1761367)) (node (lf 139104933028083) (lf 7305739405685070168100) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5838725143) (lf 1080973874818842696) (lf 5838725143) (lf 5838725143)) (node (lf 2056381) (lf 7379562420672666271798) (lf 2056381) (lf 2056381)) (node (lf 6376054815) (lf 7305649318299359805448) (lf 6376054815) (lf 6376054815)) (node (lf 2072827) (lf 9076843028238220197958) (lf 2072827) (lf 2072827))) (node (node (lf 125905692565637) (lf 9150359766565317345310) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681115941660810297348) (lf 138546787237964) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257863) (lf 6789140486433576091660) (lf 15638257863) (lf 15638257863)) (lf 3211559)) (node (node (lf 91277957943850287122137102) (lf 105565196386356) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535388872717) (lf 1130494775464869902) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192090799) (lf 9076689875064563744782) (lf 132507192090799) (lf 132507192090799)) (lf 3211625))))))
set_option maxRecDepth 524288 in
private def p27572 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x40ec739906b1cf601440968e8106be41a4175506b80a203040638dd51b0a04b474090690af20d94028816120a607b40c787830f521f341cb84830ef6390a834c57906ca0a3c1598f931c861e0c24187a90f9a0e5a833c1ed016941960158363018e36141bf846120c704d470f506190521ee4802505f82a202ca0e6c203039a023c0da42bb80a640aa15bc65d06190aae15b82bb06190a9615282ab06193ece41487f90a3d1c3e2f485ed0e1e3eca82ec7f31041206e413881aa02f048c72182b3202d416e2bf83d720b3155c2d95057a00a3a52408c7cb0bfa1fcc408505588e209f434e5053811202d2818c57f206141460b080511faf15dc7eb504f87ae16b2826c2b10341412e1b1802b06fd412623f9047851e045a7a8c71b1d2618dc7a850458cb21af2819c57f2065410e0d8830ca0833a241eb83a4a07f00ac8024f9382c215e40c8475b8b023e4a043c75b010d40ee81d8e43207e0ac40908e80a07f160481ec169034140ee2c08169057e068281cc1f3031d40de3e59015031d40d62c09033a05a40c67c9902f8246390a816c12d1d0140ae1b2857509020e5a814c20b1f21409e32b86aca04b1b8c2cc50238f961fcc40186e30b2540860948e1ea03f0584054818ea03b04041cb501b8fca1f1280cc27d01f1405e1af82eaa02b1fcc3c0500d8f9640342c9501383b60282808c5410b31403e2c186c50a661832806c7f31005402e2cc83951f761ff2804c2b31d2d401e0fa818ea00b0d8c2a6845f06fd12860a48114893f127c26884a09e9f01cc7a75003889e1272800c6590ac214f27ffc46106fd1ece1b587b2891300a40138d84859315d42448396858f0b1c18082c884c7057c1314ffd82c20a540c88fc50b353fee005800702213fe600381128d83196437686c087430db41d0428d80da0e92144c28d05f60a223eec0730fb90c4e189830f06222a0a7fbc7371feb1cac5354119806e01ec00880a0822b046400981149fe7059c02081809fe3029c05489668f1320543c44fef8ada1662234c46909b93fb62de86049fd719642b0869a9fd30d2c1604fe781ba044a7f2ced31dae184476a4fe381ba03e27f0c08901611b0e04480a08d7f1afc29686c2881f0d1c2074fdf86d6139c1c6482590761e9e17b87b50f4d1e7e412879e9fbb1af435d82bf09353f6e22886649fb31f1440bc829102d3e7604480b29d4f3e747534fd7852a06427eac0150a793f4e2bc839586ca0e527e8c36500be0e5a7e7c7771033203c40c4fcd84a60c327e5c1690b0e14f27d6c0611f591e5640e87949f93165c7e3c18f1f8b18243fe4793904e1e4a7c2c0131f093f0e0d4821a8cbf14f4380865f09b93f062bd85ae9f7f0bdc3d588350f413ef61b1837c87270d941c94fbb904e1f0a7dcc295141d05de0af81769f6f018c03e4fb18e023ec27dac3630a8a0f0c1be4fb3839a0c327d8c65b09b9098e1318547006205e27d7c545078e16627d6c1a9011e02c27d5c6970e293ea621b80d29f4f04c419d80fd02853e96098833f01560512261c6950d0a14f2207c1a904720882205c40b0986103a7d1c7270e4a2eea7d0cfa116ae1c9c5ad4fa18e6a1cac5de47178dfe1c5438b86590ab614f27cfc1670076158c13d81868107020c00380808e9f011c1c3474d800a1d3c3a64ebf8b860fe21d4c07107511d96412876487530db424b858907513a9e75386d71d7d3e7637486d31d593e6e2ab83849f3315642d84f978c3a15a42cd4f958a8e05da7c9c169055e0682236c6410171119e233846d09b93e460b48581033d3e3e2b486190b353e36356851b0b313e2e2aa85ae9f1305247c3c1131f0b00640594f8389d605727c0c25b06193dfe34986f89efb094c1614f7b808e03e27bcc04708e203e27bbc8270ff93dd606e81169ee715741c24f71891e1372224c51308913dbe2b2804907111efe3f987be9edb0524088801901611dd641487749ed7052405b4f6987b63d9e2bf8f5e9eab037c186477b82923d523a9c7530ef50806103820106191f9e40787e69ecb02440594f6389ba0bfc09d43a386da0e8a7b0cf4107dd3d7e1b683a49ebb16142c6821c9e9f0db47a74f5b868e0d827acc4191eaf1d5c3b64f5581663d4e00c81109ea316f43014f4f8b1a0e927a6c58b03413d2e07181109e9303740884f4781e603b40114f45835208827a1c5891e830db41d44f3f86da16341d441a382d216340d147d9906a1f62404c81d10113cf627483271e771bfc38b47e590521ee23eec58d03411d5e3ab87dc8f0f20bc3c347558eaa1f923bcc7bf0fe61de279cc31d1e4d10d628f84350f6d3cde3dc88290ffd3cd60d4821c8b6f148435e45b58b6a14842db4f338a5a14cc3014f318a42148c3014f2f8b061af2409c75710253cb61658f2b860e0892794c16b02da0c32793c1a903cd3c9617e82249e4700240594f2180d202ca3fbc3310fed3c7e3ab876101a53c7613587ad0f3320bc3cc4f1b80e20e9278cc2531e2f06a4191830c8fef093414e47b38ac20e2a305c7730c13209c3be40b98c1214ac30540b7816e004405c47598eb21eca3c8c7590f211d2e3a587f70a3d1e3640a878c8f1720d43c54f1581ba008a789c44f08ed20b6417882c9e231eac3b3c8350ecd3c3e41c876f8fea1dba786c51f0ffa10d641387f6885710ac5c68423174110ae215843516f9) (q (ReplayFast.packedGroup 6 0x165a749c2af202906860d085870e363a4a78dc6590d8936160198faf1e6e0e2a680cfc50b3120a60b482bf1e992016791807a8eb705a478d437f9a0202041e98d010eb639cc02880810eb639cc1bf880508fe340483d90871c3e41e4721849700e23a5c7c6828f1e9205246c247b98dda40a23adc37f0eb640bc680438b86c615147ff437f8eb6201423f8d010102164474583f106ca15b402983970f8a1f2c41487f30f72200c81981291d2a387c1bf8fef1f5e14fc744836b008e0e2a1bfc1291c3e020436386d31d2e40a47448545005612e41bf48059a0202043ad907b20ee422474b856b20420374846807120aa3dd4739828f02c201440c887830f5220147bc508d8102422474b85911d160fc4845c481146540868108d00a11341dc3ad8d010566421c70f8f7500d236166c28dd4a10f04a4680507982463402237c36520f111a62378468904715ac411508582c207e40c7508386c60dfa840c16103213e260b0856f1f1107362e081cca0ff0c9c186503782c212240fc90369b0b04d405d8d849f1b15bc0b081910f061ea4411c80510463e3283ec6e30b3540be82a902ea0f71b8c0404f799f5e166474485431d2a09f47bc505582d2415283cc483072d401e0b090068fbb05a415887dca0ab0abc3ee504f8ade40e2826c06d1e8140ee2a285690c3a165a819c5430db23fba814c6590ac2415278dc58b20993a3e2df84dc986701cc79f43a58a8218942cb40819d1e30cc2bf836d01020eac78d83a51a013e1e249903a9e373a3c619857f06da02041d581231e36390a748c36d00e2125c1d343a580ce0e921c5c471071530ce6198d01010239ee1d5808298673a2c1de8080900f20a4403480d903a2032410c1bf0a96101482b47f98292044a3d0c00920e5125641a87a105ed0206040849500ce3404038902e8f030d7c12444a18afe413a24ac08100963a3c74583651d221284031806500c2390c7398dd50af21fe424a8483072e1f2c3f9878102c20d7c175828f032607b40fc9033048d1fe62bc86c70dde1bc474b8e95090640ac32b8299205112560328e7300c2375473d81f30096018c721857902c20d9424183970f8a1f2c41487f30f721e040c9828f05320ba474b857d092a3a2408f8e1f04fa3a54802802f026a3612250ce8f01023a447458c331a023e1c739857909421b1c37786f11d2e3a5415d84810cae1f2c3f988210d5a0a3c14c871b1c863a4c83c8e7b0c7e04a470f835f05ca09bc13b8247041e081418644a19d1e02047458f871ce615e46808e91009641dc0348dd520f239ec25081290f96387c3f9835f10420bb417587f904fa0a3c74b8e950902195c36686aca0f301a40608dd489433a2c81584891d2e3a4c2be863f094140e60b09038a0ef40bc68050098cb21aea7c3cd0100de40ba748c75b1d02018c0928e428eb73a040968d00891315c420b839488fb0a4c7c940819d1e12246809071091234047478e8b06ca4194040807b07ca002c0128039006e3a2470f8d8508c241dc3ad90091ce6017c2bc8f87072e39ec3e288290f7211f41bd837f1d2a101429f86f11d2219142d78fc10afa3a4c38d8e96a0ef1224680907580f600e470f9015823e390a7c3c57900be0584004800b006e361405e8dd5029202c40888f8703da0a3c80a87caa0e30db42bf83df074941be0b487dc88fb009401e90051d1111e623c84cb08f915d602f8574a0d71adc24f500988fe12048048116a0d30dac1c550659d0204ac82d5015a02a064a831c4d709a6126282ec3070435416e70f9059807201ea820c03700f51e4e3c9877ca06b15542d9503185fa086a7a8c03700f912561f2905889133a3c24a8f5106da15fc0968e8109121bc474a854d20813e2614981909ea312547c4812d1d021bbc3788e971d2a1524748871b1d2615ec7a8502d86d6010c1c450298f9641743564f89a0d63a2a78ac27d05d91fe615982ea8b7309dc137830c8aeb40ac8368fd6892b122478a902d025a3a0437786f11d2e3a5432b85751d1604a40918e1f1c860d7c09a8d85017637540a48f8902ba3e0c24a85148aeb0d9481585750f8a1f2c41487f30ff21e0438d8e930af640a431f8e7302c2063c28f81ed0b721812816c051009a41c47394fd782c23f5a78ac4891cf603040638dd51b0a022481686ef1d2e40d4745836d206239cc0b080510aee414c0f6818f0efe20a43dc90651d1204a4091804307ae387c72188731e2940d6244902d0dde3a5c73d80c71b0a03046ea8053206a41a473950578b76176221ac5bb086940ce31f8e92894316bc2da855707d5122603b906b1d16128474b90331ce6418c6c28489018e02ec73d8dd50246390c837877f10521ee409681291d02387c1af905b05da3a2413e9056a0df15dc0b0818f20de0642831c12920c540ce83590331d1541ce0a480b2a0e337547c8c2091f2141ae81a906b1ce541be14781ed1ed93e1e1b2839708fe3e1a164c36505320b247c9906da02a1f2a835c4a11d2e41ac73d8053205604b43e58e810fe60d7c3c082eb051e3e4a834c1610aea41a2835c1610aea014c06080c71baa3614834d0690f961fcc3c08f93031e0a3c14c81ed1eda390a834c3650592390c80bc1491f391286250812d202e3a02827c557209d40ee24684dc894339ec0608dd520763a2c81681231c86125c15984a0a077) (ReplayFast.packedGroup 6 0x1ff485d8e77017e35ec0ed81188f87020c00283e9007a020484e8e7f0f8601ec0318d879c8a02fc6c3811f026a38823e1c03d010601ec008801300c61f0a806c4e90e211f0e1af83ab010202fc859900d023e429c7b784830f923eec3f387fd0982116c85d90131ef604d4137827d17ce36342a185930c1e186c12387c3041e362a853cd831c3b04d470e500d9c82429c7b785410c464032859c50f0101404e71190131ad9429e6b890131c8d3a0e2a185929cff001404183e9007a39fc741807b00c642ca73fc083000a0fa401e807b00c6004484e83ab0102429c73f8f6f1f761ff405f8d7f20263a1485dc5410c46164a853c3ab21761ff485350bb80ae18247dd8f891ede3902002c08100ce00146e59041217302fc6bd400581060f6403383ab010200146eb8dd10ade15148208d5d1f561f943ff85930c36376c85bc5851e8142c63ff87e51f5641046ae50ad823e35b2002c08307b20eac04080672082015c0b090ad216242dc7228d87010a00bc1ff800520b23882002c36301b6118400287b706f542de033856f1f5e17f43ff87e51f5641646b650b1a0b2386c71f50ad80ce410402b90ad216242d605f8d86a16315bc2a28faf0bfa06443ff828f0fca3dd485850ad80ce410485650b3824a3912858cfab1ad942be2738474a0333ff43189018a14f0eac37490a6a15b02fc6c050ab824a047c70c4e1b823e386a854c5430dbe16627d5c02f1f55409e36386ef1bbe0a6481350a78c5a145a70bc11f1c2d429617c82caa14700f4850c5570711427e2a487070cf942762b785791d19426e2be86ef0b65426601e9092a12300cc802507788c2400283ac4d10a2941b62be86eb2011419612c80e48b3b406c1cb459b80ca3db228bc59d0a2e166a82dc4831ae114760b082931f1206443bf851d0e99413e23887b2a06f019c1d148278daa209a796c34b1e5935f606280bf1af940ce79b8fdaa0333f147ed4e7d9cfa0ffc6bf50019fb6151401987ff0fca420a7fec057209d3f762b7818e9fb715142cb4fd39d163f1e8368e949f570ffc7da4fa58dfa196437d4f9b805a11841ff837a9ee73dcc7454f998a861b7c2ce4f958aba0e227c9c8291bbd3e4620984111bb53dce3e68783031d3db61058f4d8b0e067a387c55b0e1d20d62c58fdc905f160c78d48278ade3ff2410c56f1e990df61b1837c903f15bc7e3481d8ae240da40ac0691ed91dee034877a901f018403d47fb877640ca3fbc61710411fd61b590008593017c164447d80be11f23f9c15f1f291fc637f8faa827f04c409f4145826205120bac15f02e905e60af817886f30d8c1bc437b86c60dea3f6c2cf0fed051e0988146828704c40a14141826205020c9c16103250e5e1b28396831f05840c7418d82c206323dac3c721211dc63da87708ec71ed43b147d58fea1f523a8c7f30ea11f2e3f987ca8fa720543e94761902a1d823d1c82f0f451d264178748810f20bc04347d1905e1f423d2c8350f491e6e41a879a8fd7203c40f47e1903a1f82002c8270009147e3fd851e898f1fc426347e98fda131a3d2c7e9098d1e8e3f584c685ef1e9417b47498f460bda002c74900091d463a880049edf15e402f841307293afe2c283a0891301642444e9780c6410274ac05f1f250aee1de82ba851b0db41464e918e023f6a745c05f1fa53a261b78ebe9d03140c7d2474f86d61d3a739c36b1ee5390e1b58f9a9c3f16047cc46658e0219920dac16b0369067e0b4819e833b05a40ce43f986de0fe20c4c1670311061e0b381868307059c0c1418582ce06120cdc16903350e1e1b58386871b0dac1c645c98e06172238ac6ff0e291c4e37f87128e231bfc38843a786da0e9a12ec16d04b911661b884588303059c0c047198dfe1c621c4c36b07110e161b58384905301bc4144dd58b123a420e6c16b039936160358f90834701cc0d147a186d63dba1bfc05900be372a0d0c30706060b0a040c0811d1606841bf8e1f00c601643d04497889e1262040c49706fe387c031808120aa41923d0cdd50f4201ea040c08106fe41dc1ec8e89075639cc2b78e1f00c6361482d45fd878e361228cc5190bf9125e70f80810dd21b4c36e8e811d2e3a5424b858905661b02680c45b203106462b781611a0206420f5c06502d208240cf41e583ca0bf40f54e1f86fe387c03290749c3f390c739811f1c3e016c0d0837f0072425e033807aa09318442c947ef898e0bdc82487ee87170f1c1c550958b123d7a849c06700f94246019838aa0f716147af41a1a0f60682847c5bd0bd1423609e815c83430dfc04085910342390c0318083211301ec01e83e8a0430af40a581109eef00e484347b98ada40847bb8fee8343020474583bb0342047c092877d0592387c74085430a8a3a5c74a87b91d1140762ae902c8f87091c78b82488efb05842b683651fde1ff4413877d0f8640740c8508780c601ea83cc24704923c661a58f18a0ef020c1bf50498fea1e920d0ce7303420dfc70f80391d27019403d41a186fe39cc032816920921ea474b8e93034141260958e80a05f052405847a980ca1d6a3c1c7a90f0540a61a7815ca04305841b2877d0f8606448248396a02b00e47db4fff85460c321bec02f01360df27e3c1611f2e07d47e34fc9807a01ea7c6c06100f93de6030807b001202d27a6c16103ea18747e44f239f8a))) (q (q (ReplayFast.packedGroup 6 0x7260c980db823e38da042c56f1cf607ac7048057032638dc1318e990076072477186e90bfa3bdc2b2818503aa36b4042802d210e39bc06d851c839307ac70481931c6e39ec1318e99007615bc2c88057193a3e7c78586dd0a8617f40c88ef7051e15940c2818703a60724136830d06ae1bcc17542638ade015c01885470fce098c3f98ee3036e40943fe8609031e07b41af82408fcf15bc3ba87ff20491f260db81d50fe63a62260c03b0301064e01c8193210e39ba0c9c03903d6064c780806700fa0f746c0419380723a4c75185791ba6020c1d5846f0f9a1e0c3e487e706be120c0f58e0900aa064c840850d01060eac14782eb05ca1b1c13e84c11e16117c77b813507c6375c6d6419380723a4c75185791ba6020c1d5846f0f96200c3e6878306be07ac704815d1b7204d43078dad03260a3c17582e50d8e16ac13e8f071d063c2a0c9c055032607e478486411baf02fc7824dd3824a3b8a6dcc0391d263a8c2bc81eb1c12015464e90590106004c1d5846f0f9a1e0c0928ee306be091c12481ed069e06a41948135032608940f4830d051e3ccc13c825c9b1b018440641eb80c236e471b81eb1e0e36147518dd11dee00cc230880f001200ec74c8551010601841d583df210636347804dd1807a0f9403f41eb80c207ac7e48ef683d736e471b81eb1b971b8c2fe4db980c241620f5c5670ade07ac7514d8d88fa1eda6c5c01901f136261ee807c9b073b0410890529b033c14704807b006e02fc6d64d7da08236b26b6c56f2031203601d807a8f8f182423e8e950032411a28cc57900be07d42088f7288fb15e402f860920ce063a1c9c2191e990dfe8198faa810315b43ff87fd0fca3eec7da842707290016002806506fe020479f8dd281030dfc002806501060eac040807b004a00f401b80391ba235746d883ff019637347b68ddb1f2215c4230837b0f6e3eec1c9846f09023e4c6dc446f80ba11ba1bfc00500ca020c1d5808106fe0f7c2c083e5033e07b482080bf1afa416403d8d831b0211f46b68025082615c424484610f8a1f1c3f2880d06f6420c21c851883a307446c3c5c1036935ee1a283609ae3096c7484d01836214f2608c55b0df92f9e79b8516970b03940114971890a1ab21bfc00500ca020c1bf90888fd71a4c348838c8fc311c41c646318ada151480546078a5617a223ec0651eda41046c5437f800a019479f41b5811606d21aecf370b2500161ae80051b9a02040658d5d1d2e36e46e580830c0e374c2bc837f0756120c1cb87c90f9a1fac3c186311bae11f46e78d0114c6420414780fd097a0bac4b8815914bd18c604183ab06ba372c04080050c0e374c2bc837f1b9a032c6ae8e971b72120c1cb8fbb0ffa18cc83e46079b9a0eac1ef806707b2375c6e8856f0c6242c47ed443d8d2611ca1aec081018a0204002835d1c7635f409a8e1686bb3a5c6be40058106001421e8dcb0fc2374c1bf80830fc2374c2bc83ab01021b9c6e78b8507ca37441ae8db909060e5c3e287e5023e36c401c813500f635740098606970b1b8c6eb47e187be019c6eb86d31e86377a21ec0811af6361c002808307ca1b1c1d58081170a104c2bc8f6f0f8a1f1c3e687e50fc21e0c05f8dd91b1a30445f3860f0c8a12f421e83fd026a36225f3c6c7026a2f9c6b881251c3635fa608c6c70af23dbc3e287e50f9a1e0c05f8d8d0f8e1f842098c110c1e1914287843d07fa388c08f8e46982315e47b787c50fca1f343c180bf1b1a37747058125023e38646088e1b86be0bac83c82ec9bbb02fc7b787c50fca38726c6c05700c63a5c843800b004a045c802828f1b1a064c2aa81f91c7e362a5c2c08307be020405f8b851b05361e0028d871bb938560ed864a9b0f020c040838f07d200f484386e31b0d377600280810dc63a340339041216901661fe8fb4800b020c1d58081000a0f7c1f280591b96374c6e8837f0af20d746dc8483072e1f143f2811f1b6200e403d8013024a373c30381351ab9340681386f11bb9181e01783ff200a0dec6808ddc86bb15e40318e97210e3574005802500720ffc08b8db1051e11841bd87b70c123eec0c98e8b03da3e442bd863f0c0e3fb412382430b8a0d740f44059810201646bdce1b1c7202fc6bd811f026a385270dce972171016600280590102020c1d58e1b1ede1f243f3857907ca388405f8e25007201ec00981351ae2416c0928d7f0a1e130422d845f01f209f46c64e258102020c1d58f6f0f8a1f943e487e71c360f9420985791c4202fc70e8e0b0906047c855850f0982117c71286f1173538fe31f8fc09c17382c019846106f60ff408c81db1c8d38768568e1c9c431f343c187c50fca015c0318e97210e002c0128039022e4014147819303f202fc6b68d8d1b1611842aa863f1f820dec378812b1cf938766b88f9b1c15386e041808107ca02fc6eccd811d2e38fc09a8e1a80b3020c00283df00b22e1674b8e41023e387258bc5090a290166041800507be020405f8d82800b001404183ab01020fa401e80591b96375c6e9909d06fe421c6dc8483072e1f347dd87830ffa3e2485d8dcf1bb201ec0098b171f2210bc213863b17092c5e6e98483072e1f243f38081023e36c45cd850f09822e5c22d8f7b02ae0b7c4de80fd162d1f0e79986c480b3020c00283ab01021f0c73a8e71082601642b683951f76) (ReplayFast.packedGroup 6 0x37743078597019232743fe4ddd8efa18b451b447d87723a642a3877d004a354c0148e09004e377451b847d0ee605dc0db82331d820844121447d804a354c0138e0907263a8c028860908fa3f7404781ed0772009c70483931d4608bc23e8ec10112090c123831d03d137761dc8e990a8e009c70483931d4615e43be80251aa6183c32085971d821ff40638c9c8efb382401380251aa60eac3a983bd1e011d4e036907a8773009c0128d530efa1d4c1d5907b1e020efc1dc8f071e0a15ec2ac8f6e8ea7386471b82811e1600946a980271c120e4c75187531e0e150c2b780450dba16643ff87e5207e3bdc2b2818704f2385a3a9c045004a354c3a98e168efb00946a980271c120e4c7518051000e01b40348f011cde3dcc78383bf0236377471b8187050214fc78586d90ef93dce70480691cde001c2ac8ddd030d0e4e03583929dc715bc3748fae9c47388c7714e2586be385a704ce09004a354c05d8e251b591e1624a878503893dbe31e85b09ed701040c24f4d9f7a406c7454e418aca390279fc0450ea53c2632e825c9d2f067c78c903c9d1b010c1c34e838aca01241c64e7f811a3a2273ec557071939de7dd846e9c4739bc01281211aa537660708458809b14cc291869c804f376473780251aa6009c0258051009a3a8c7048149004a354c094812d1c6e3b8c1578f48804f388c0128d531c4a36b40138f071e1202ec0638e091d8239dc3fe86e31f1d39de6ec8e6f1e12009c78385690c121dec7b5828f041242047514281808a0a046c04e7184f6061a720c04920d1388e0138f07004a0f4c6a94dd183f23f723f3c5690c3610446e84027804a354c0138ec10fce031c6d68089024639bc70dc06920e5377e2a88177036e1b0a6c2c047209d1fa620687d30fd1283e2b990068fcf009c76080251aa6030470447c18aae1e0602383888ea715643a0c279030d074e13281d2889301c47b3437d8afe386a013c0251aa638946d680271bbd074e2a78178804f00946a980271c461f9a013c37d0c9200946a98a37004e3bdc2248129025a38dc7718047209e0d7c3888a1b0e8228ea013c64903a63a640128d531c4a36b40138551141e1f043a98177025a06dc3c08ee2941f0df432485b5004a354c7128dad004e39d21beca0f1e0a0eac0e98e99004a354c7128dad004e390478483e107b63bdc78085510ae202ec7048d851d4638843b987b706fa05da0e9c0251aa638946d680271c823c242ac8e7103a63bdc73b85670afe16047808ea3103a382471087b7025240140968e371e163b8c022827d030d39d60128e751aa539de2ac8a0f1e0a19242d88559141e3c1432485af03a63bdc73880251aa638946d680271c823c241ed8f010ae202ec7048d851d4638843db8e75a00a04b478586f11dc538863048fbb031e11bc0f68f6b1cdd283e0128d531c4a03246d641d38ab238946d680251aa6074c5078ddf81923c12507c64907c216c20e9c5590092061c7388e2103a638946d68e411e1200946a9857f0b023c04751881d1c12032478283e120d219242da86931bbe283c03481491cea03d41434e7584a63d2a738c5590fcd391e2bf85b09c8b094c1624e218ab206140228e209c8300946a98051009a3a8c6c28e089c470f247114e3f80d240ba71dc14900d23e7271cc06d1ecd283e0c58ee31cde0b1c1498a0e9c4b00946a98129026a38da711c5571ded388670c8e369c3b19241244e1b87b60a3270cc0250252354a70bc12d1dc51f9e1d580251aa60ef41e78f011e0a15fc3f34e0b80de07aa6efc0251aa609e40948e369bbb00946a9812102363b8c13c8e369bb716340cf4dd9804a048c6a94dd787fe28b26e9c03b0309374681183949b73016c14990809b03158c0c34d7d80ca20323bcc4c9093914762908f5e81b70c8c79340558ab20612016c7ff0b2d00960168ec100aa3c043bc8e9901b6009401e8039006e3bdc71b8dad075e11840dd851c993b11f40448dac8fe7118484147798076036a1efc03b210d015602a8063005a3b0406d8025007a00ec01c80371dee3a6471b8dad08c206ec1ef81bb0ef23d9c7834779878e14721efc3ab0a39036e843805580aa3c0403380db1af901561ef80831cde120c7048055005a3b041d587791e0e15b41cb87cd0f061fcc81c8ea28fe70eac73784831c1201543bc8f070ada0e5c3e287e500ca1fcc78283e31dee1ed482c8e368fe7382401680c51d811de6704802d1d820f9c0628f0487bf036c6d6838b806e203a06dce6f07be38241c580da8b3700ec03e40db80c2036a28ec55102ee1de4841438b87be38240308e6f075600b476080cb1e0a0f7428e83e720b23c0477b8f071c6e0174241802f0ada16741c543df805a02f476041eb8b0215640e4d03d033e061c78c8184832715940c340db80fa00e406d40858606079a016ce7b03d638241ef8dad1bae021475180650a3a3bdc0c98e3707be36b401681eb1c12166c78481c91e0212243e287e508c20e2c8418f070a7e16041f387e78c9216c228ec03d07c601fa1efc0851d460194820437b8aca06120e4c0851d4601946be81c907ba020a0e4c1eb1bae3822042ce7b032638dc0f58e09010a3c1c0e480631ba23bdc019846101060f9c1ef8f051e023dbc3e287e521060dec29f855107fe3a646d6803b06af07540c241c9839239ba131c06720e1)) (q (ReplayFast.packedGroup 6 0x1ad429e50f3813607123b1c7630fbd43c6191823b02fa06a40f150d98bfe180429e405d867e0172040c3ad01010bce1d882f286bb0f4c1ae43b7876e4362860c56f218106e618a81b88fcf0edc3f3437f87860dfa6b6c3c31ad918c61d88630a1631a4c85850e78ac20e1286dc4ef21cd41262b49048a073150c86d4dd189fe40e23fcc0690ff11fce0288dd0826700cc3f940878266021a6eec3271bb93d460338f5088cb017c232502f8ac640ba81fc3c9207d3d3618c8f4ca1bf15640c3427584ea437a3f0c5610fc10dee024837a9f270c847c94fa989e23ea2851c3e5214543be3d0901d03c143b6079813aa163094c07a90b0a1d70c441188354a1d3048c72a448d8b1212341d350e781ea1a4c23b50e580c2087a871c14500b60352870c4ff01fe050a83ec3f509c6131a6eec68d0e251d7e10e8221011237722cec4811b911316069875d0ebe1d9c3e884c502890a462f8865083f70a440fd42f38ada00ac2a282f31fde12e4258859d21050bce01587ff0ffa1f947dd9083054312a483e429f85420bcc14f41418a063d640a050df81be3c227eec0511fb90d762a2903f0dba0d727a8c3dd1ea11f8602387e0a09315048244f7580c63dd24cec0ff0202267286ec9f9045a28a286dc56b0d96166286cc05f0fcd435e0038f5e8c3318647ed4f239e46063a86ac545078e208240ec05f1039434e1a988e4a1a301ac7ce4fd5802e3f52867c051104143362a28fbca1970f547ca41df8082077a864c0491ee5077e2af81df03093dce0eb8f728c170e3c1f741778c1605da863c649088543161a98a1e8eb74154039858d0eb612747a04e719ce2061c13c8476a18714140a250c18a82165a85fcff71449376e0398ddaa17b1cac56948338c7a20ca85cc55d007a0f8c1c450b597121cc459a50b38cfe1c52858c2df050d42b643a853ca15715ec30150a788be21f284ec5850c05422629985eea0ff017c410507d80a60e5a83cc5bd1f9541ce1b5836d07dd41c62b586d30b31419e3458714a0b714ac2f7504f87fe28fa823c6430b61202e1a989da8f7f202c3df8fbca07303fc0a047f189da0c9c3f8503381ea0b92817c27b0305409e2ae855b08e5409628586b7021a1272811c32d09e23ea479d867f20151ebe3cf87aea03705ac0b4821a81ef03dc3498478a033113c23a5013835e0882805c5e10bb614f2803c52d0a421a727f6c5a107320fa27e4c4ef0d163ea27dac5bf07f13ea619687148fdf13943f78f4c9e1713c47854223862208a47d4421f84460c0c10f4fa9834e07120d0c1a104393e6e2fd81fc9f2713a479d419d8b1606727c8c45701c93e3e1908f3a9f17132c24e4f8980d6066a7b9c55f03091e460fe879108351e160d387849e1f198401341478e463c3c0a3478f8f1e07f23cec7490f3a0a6a3c7c76f0f1d3dbe2b1855f0e313d362ea84e50e193c2e1968f3a9e0f1d643eb4f018f0e1e6478041b985ea06e41344f0587ea1032780c1c505ea09aa77bc68d0e293b060ca8fe89d47178c2ee853c9c4b0cac7124e998aba41a273ac4e90e2939be1fa84069c6f1e7c3b54e2589d2374a711c561071138862c3819c88a7096422980e49c33079c70bc1e10abe061a704c44f0935377e1fa841a9bbb01ac0114dd38bca3cea6d6c0711e9120de7ab841a8f87160c3e148258d56093441247db8b120e82243c0ab0a0617ec20d87db0fbe1d5c3d18771106e051c24387229b07113c2394d538606078a262c4c50819209641287229a133cc4419c57b0b611e463c887de8fab1f54419483187f213723f7c8310fa610323f1c7a10efe07923e4c47708e61dfe0238f948efb01140c047738ab2060a2a8c0710745017604d80a5045605147d4805b8ec21db2027c04f00b6017c02e8ce480b7013c684805b19d9013e027805100a6392a23ec5591ba50386070802288cb15e40c743b98d3a1a64129907e84231e943f18464807f11343f7402781be0972012c0271c1211f43a980251aa60ee474c802907263a8c02885511e0a0df41ea8f071dee04a471b877303da08447ee8ec10efe031c3ba8dad007e377a3b9c0271c120e4c751847d0aa23c141be8f070ade1f2405c45519c1201b401380251aa603240668d831b5911f6780877308fa3c1c2a880271c120e4c75185790efa37743fe902488fb009c23e877d004a354c1dc8e99005215ec31e83e11dee37743db90051cea3e2c7854ddd804e38241c98ea30af21df40128d5300a238823b9cf0108fa009478283f10aa2009c70483931d4615e43be80251aa60ee474c802900a203347608e21042218fc3b98243036e05da2a8c47d004e38240128d5307723a642a885471dee3c1c1f08f05019a3b04108863f1c4a091a23ec027004a354c23e8f071bba3c1470b863f019a3b0270bc47d1e0e377478280270af638241c98ea30efa00946a983b91d3200a42d88a370a7e155c77b842f08723d326eec027193b15ec31e8f310b6111f60138e0907263a8c2bc847d1e0a110c3e4c3b91d32151c3be80251aa600a40138e0907263a8c028860f0c82165c76087ff0ffa1dd4304817704563f7223ec77d1c1211f40348e2307723a642a3802707263a8c2bc80251aa600a46ee860f0b2e032406687ff1b5a3b043ba835f0f920844120447d87723a642a380271c120e4c75185790efa00946a9847d1e0a) (ReplayFast.packedGroup 6 0x94c1a68bbf061932b66568d5f0176030c6ca4bbf89e20c9c7858fa91b0e38825ddc1cd171626dc8a882ea971726dc19386ff039a066c1ac84f11e163ea413e8271233604ea55fc1fd171519a6334874a95572efc5ad49b7936e055485f4a7ba0b2410409d49b7839a05741718dba930b115c26e48558d26205627791888f230bdc7b582828f1726148af8ab485ef0a0c2b18286839b0bdc3c88337039a3ea43468f0b0b96066c12188151f3646440d390eb0f561eb43c587871776088c04d8b78902b1a348aa4791839a066c1218abf1522069c59a8765167d1e361498caa85ef073417b8ff716b51d961a080a90bf6140421383f50f210ee6395916e83870c9404b813503850bde0e682ef8e56289214bc2f72229090e53d9199157d07f62139104839b1d947d4868d02aa073414b819b13ea07348bc87651f521a3419282ef034e090c0528341068a44543b6878d03fa330c1ad881485df2aac3968aac839b0c940aa89f50eca3ea4343868d1e161fc437f819b13ca21544b983610c8a27941a0855b0b96029417783b91b0e07345218a69013635a43728d6085df069c11591150ed21dac3c3879f1486026c0e282ef14d2284c35380fd05aa0a7242ac22b1e160d148bf885310aa27444db89990d4e402c04d82d5231a3f841ad8ead1bce3cbc7558ead03f2162c74d517f868a0d6c052822b22fe284a3c7c0a50f1d462607a8f128f1f1e3c88a42f78ede0bda5abc2850abe253a3b2c76502aa25ca3b2c9f5068246240cd8b57222a1da43c381a714d60c648798a42825f1dac3b2812ea34320e4391519f8b561bea8cec09b1485466e6c3830ca33308b41158a90898b0294262519780d204428cac50b02a5464e2d586fca3231cc45564f9b8e622b6a5ddc34101523e6a34bc6970d1a46420fecbbb068217d40fe519194d212e452b45c58b8a0c32121c24306c1463e285810d02a546361ad8d90a317162c35e5189833627928bcc22f04562aaa0fdc7690eda1d243c681faa28f13642678474a27703246624dbba28e29aa5abc9f5045627920cdc19b1f52066c5ab868d22f244ea5abcdbb22f22d5c0cd868d0e5a2d628bcd14b033545d62c586f4a2e70cec871516580c2019410d5155a2aa28928adc0bb1a1d443e8878a24a25f17947facd5306c13e26534872d14cd36ee0cd87f114ae36ec17184b914d1388613e813a9b770c8c6dd8df5868e08e41b04de3864605ec8b24dc78a5e14d43014dbb833636ec11f8a67033645443968a689b7727d41918361068a0d245098ff11f523c2c34685e5230245fa661cb230e5a2c924e7c5810b5d0a5e4e7872d13a106762be91750d79066e8b9819b068e40a20cdcff5144a45cc1ac9173068a0a5c710819d1f12066c03783450692284c7f8897301fa372438d8dc6852f45cc1a2829714251c2622a86af0d0644ba14bd173069246248bc832f060229ac4fa8ff112e6445409885050ed21dbc41c80fd016e0a5c6f18dbb22b604b46604297998607d40f78723052a0a5c6df8df70e92456c3848cc51bea033431c8df29987379c6de915b025a330a8c4c35b22e52c8659286a51641461e12982c0a30b03f46de51739fea2894535917323070b8c8a351739fea28948b9832306c116762ce8dc09abf330c6af80c91bd532b66618cad017e34528c0c22f14cd45fe4b98a69102b03f416a8de7102a39428bec30703c145ee18684db012945e68b88a6aa2ef3fec84351758a4a16ba139c273061945ce85f8a6b047e45c63938a66a2b70c8c031915b00f545be3928b58a2b705ec8ad516d80c6045a0ffc0a5222a17d40ff876ca2d7065c10e51698442086c2c3916780ca40f278bc34f1e2d43c62f190f0a2cb027c0f05163878e34428b0c0fd05392eae25f84b7175544262779108a2bf14147d341a3833a068c0cd806f093d0a7e08086ab053d4576053850321c5456e01c8282a2b30b4c50951579f9e19ea8aac2db14d11e263c4876c8f1f17d43c751538bca377289dc7310e6a2eea0e1d13b03852efe3988bbea2a31a347d4514f81362e2a8a6c42f2216029c78f44c58872138c262514b8bca3c2a8a4c30303d1451e3928a68a28b0cd488551439e9e127a12ac16d04a945062028ec4a27f1c0c0d6830ca22b141488a41ff8f1a07fa89ec63903c53c7e78f876ca26702bc89947d58faa441a89dc16f0505440e052833f22053f867f080070d85067e037819ea27303ac0788022a26f132409d510789ca17548835135860e0bf46805133815a008a898cb2101fe2662897c2570cc9253e1428287008a06124a6c94d129e14f2896d10d22520e3212ac255004544ae740833f0f1d439603290e4a2534434003803d1e820fc2893c23113c9449610e911f0441448e0d78224a243010c1f94d019e5234041864a7b845a08c453d511f80d640f288ec5ab0ca5446e7ea853d003a02d288cc2570619445e1b5836d07d144560528144a2270c3479481ad0a7909b6191826c9fe33fc45264f119e220d52888c0430719443e11689f4a21b0fcc1f480671e81442e0538503028909b60f1826d0619442607a813aa20f026c782c4271e0911462288472a1e7175487951058136034a881c4ff028944063d58354a1ff06b42e450fd8ee241f21abc04106ad43ee08184ff028543e629e90f5032e0b0a87bc1e503d206a412350f58d62)))) (q (q (q (ReplayFast.packedGroup 6 0x473e2af85eea39b08b453a50698aae41a25a3c4b5095a2d1a8e5ccaf1a1e032c68f50898a4a42228e4c5e10719471e1c4800d0a794716118822d1125470e29485370bdd416e290905aa383409c2f751bf8012001c05851138646444a8a0d1411da944462ae9110a37b0c0417c828aa377019c2cd43b78a8a0eda5b7c4bd096a12ec5b74965846225924ecc9d913da08ac4ed496792d208b44b349d9846208b44ec51999a1e04a471347ef8baa0c643f74b358d022cd28a7c4ed229d45e627684c30e2945c612691a2a2c30e0423951318676458234dc5630d3544562b1869e9bd3120c6f450ed8032002c0e150c385a236fa7ebc2931b8535be5098a05059e2892071c2b901c51ebe65a81291add0cc619887ae900b018440240b5801202d27c4c009000e02ca74dc1870026149412e4d8b9f0a09725c5c5e70d121c4a071c0e310452afe57b84a915f1208e330825c90270934081c33b02051f5628080a922611e3e27684728f17156c34f470f81fa430a0ffc0f103fe281231ac4ef0652027c87644fd80de3d2a0ffd17914ce07fc51242f582760a040f042f1867a13f20ffcf8917160c7407881ff02aa45ec8b886ff09e23ea417881a9068e0c3413a8f090276004c3ea42f197160c748bd815505ea2afc7d4866720ce284c4fa89730f161e3c3b482f10f32362c52b41ff971608e4113831d0e4e1cb407891710dfe13c47d48f0b20ce199c34485cb0bbe076c0aa835f06b61c3c09d91990496037c07380f904ea003c003828f21ea3a6c4fa89730bea0d04282911503fe1e3c3b4876d0ede062c02882f10f32204c41c82c704d61c8c7f38fd708fe290c3c180790872208c31a4ff1814a438a74dc9f5148625cc7f8843906823a6a8dcc34122293d5e7ab841a971745e45338b8b1449467682c8039002603e28b8c72714d52e2e5c589e4825f04bc0a14b8b82aa25cc8ce8343171645c28dbc32122f70d148bd51b58642419a8d9c30f04d546c602281e0a35f0c3c1888a80a35b0c2c26e51ab9a2e0eec68951a98d5e1acc75141ef83de0a6a32fc5890cbd469e21980d6a34b457c35391618ed61e7c8b051a3834e0c543a45161849a0b448b051318bf6106a710c3170e191e2e89891150f15362e07482d104d526660048d8a85eb0bd412689991c422ad28cdc09f027542ce19590b2a3333ca41958954a3230cac18647af859e1eba8c7c1e10b7a46362af85e8a313006c00a80b0a30f02441fc429d85a20a72331c66308ae09728c1c25b058509a61268268a3030d2c79a4f1b8df63c6c37e4e21845e1e3a27ec4fd1c4145fe3368fb2a2f70b841b0506789da419a20dc3f5084e106a8bcc73514cd448e3b39122a2eb1cc457e5171a29a29328b7c4ed0e29456e19087148f1f0cfc3c751598afe14f28aac2d706a91fb633387eca29f1a2c38840b5800e02d2899c34d231d44c61a0833d1569448e3d590eaa1f717c432650c386761e6c3b3829b027e062c051821aa17f0cc4875502983c22ed62af8bb4a0370ad410d4f5b83c638de02090de9b77096c3408e9099871bdc2aa86fa976b00ec0c347ed82de09a23d7c7ed0f5e0d525d5c68f0df92e7e19d90fa832701240c94103820613fc14e8e3702852d6e11e8f5a967f002c009807a966b1a3c29e4b2783ce078c590c0411b012afe8c089f48cfb0dc41b584728cf32c8435386ab1765146e33e851b0cf127266ce8d1f017637ca34bcd9122b6379a078c0f10d2e3ea2371c6e31b3d1e4609a879091bf004400380a091bb14141a181428fab3e7455546838686430a25ccbab16d612e45b943b9a2b22892177c52f0b06448c011429f97be1c1c5ed41cd87320fc20e1c0a1027503c685f8a6b039a03c411e91708337156c2f740f194d603c4177410ba262040407e89c881e329ac8c181cd0336330c0e1810b12aa255c0ae83b901e1042e395829e81e31a0c129810b06960c9414380f101d604d43ea8527129d1f560119133035e45ea1dcc253064a0d2c6ca8dbb07711a0e1a58169203605248c3429f99862892085c10b1d81070e0e18cc31f41070e8148cc3039a066c0e1824b060e1a0c5578b2716b60cc4118815d05a62e7c87587ab0f621e6c3b087d50436062c14f829b176a03ec8ca47d583362abc0518abe8d07070c66187d50d060ee40e6825711ba073412b816d11be4362341c7d51986070c18390290772073410e868322491f563338cc303361cac5488b3f166a1f547a646838b3e45d20e1d02919860c940cd8683155e2c9c5ad8331062208c41698c4b21d60c343d681a50f0e070c8a78d90a23301bc10f468399861a0c1dc48dd8a4e2372341c19b0d060c944a788df8b4a1bf2341ccc3039a1a44341911911bb237446f90d891bb1cac46e51199986073419290291b2a066c88c88df8e56237a88cd1050d061a4429e859f0bde1932814ccc320520732882c16b02d2087287cc21d035e02ca868c1951d8201a410f4e799d5239e40e08d90a0870884868821c9f370a0c17b81849d5701847ce4e9b8a0a438a2f5c55f0bd5388635587229b77094c348868321f1365638190429b0f084c7f44105821604140114d5f955601bc10d4cc3839a0c6c7ad4bbf8676442a5ddc70122312e2e4f2823314cd2aae110821b0b0e40f24dbc3271ded0ee61dc8aaa839b2e2c0ae89b703360c9c37f81cd1776) (ReplayFast.packedGroup 6 0x1bfc0b3908a8e8f15644198e7b0e061c0437f81670e8e2ea4845c875147614f4392859f14712ea662b8e7b06160c1470f821d13de08bc51b47478ab220cc1c78e7b09aa136432487471942126484547bd97521ef432185eb03be1c0c5e290ab179e1564381830b0e020c140b38bdd017a2f1c908853d0b5e446c007912521be0b7c5e88bcf05fe45ec30f90d2a42315f4903c71b17c11ef65d487bd17b52ea61f380828f7b15641c784d5099e13645e9854b240e48445ef87bd0b5e15f4239849917c2206622f86cd09022ea23decbdf17a615643818701099e1bfc26c81670f7a2f842be853d08e60a7c22f89408f7b2f7c5e98e7b0cae1ef45e48f3f1031484e2d1853c90331a8437b47bd8d8e2f7c84884630f7a206414f8676a423156438086ff05022f248a386990de204ac5e852078ab239ec3818701099e1bfc0b3863d17ba1c6c5f0857d0a7a481c140906d0dd6406434c52078dfe2f7c14f89030b561b6c4b14e7b8756481c73d87a120fd482638186ff0c8617a20fbc1f7159d481e1d5920723764822907c1f513ed481e903920507560f4c3d08c70a41b1b1c36a86cb18ba47dc63b45d98b7618442ec520b852a285a904d20707561e845e95207878e48141e48bd9075646ea902c1670ab245628fac7030b0a47d4901c6410c05480609a8c1aa02f2fec80b8c0ca0c3312c62c86df0a2e41843ff51ff8e06183c308860318ad47f63018c98a3f700ac02c51d78e061c041b691d6a22b173c0018fb2a0e30db41e5870309b61354267816720e2311c32f855f0ac631046228625207e1b745f350718796151401587010dfe15ac36990710bfa1ffc60987e504f21d34802845b222a31128fbc7010dfe47da866c6dd1f5d412e36e8c768e9b15141e5904a81b3320c3658c84813315bc0288161189a00ac2a2869b18b2026436e85988133151401583630ffe1f94866904b2122116c60a804504f203e406c874d013204d45f5469b8a8a1c0437f827b0ac61a7c34d845b0d8e420c8fccf3719f947de13d869aa3eb1c0c18583050b0a1d4c10d860ca3e71c0435d86bd08fe0a3c7e351e79f0a1fe27e3cfc704c94566381870106da4562600c04103aa1b0a2f5c6470bd51f1e38184db09aa133c63c8c6d06da197a3dcc0690f7111b60938c1a877f0efc02887fd0c123eec0c7839703da11fc2368c67103a1f1c60051a1880a3ef22f5c7030dfe17aa84ec703213917ae0eb85eaa0ff41fc5e983bd18d941fe1d783c917a9406e36986e918d53f463818fd09fdf30f402f8c7a9fa316143064fcf8e061c040b3836b0aca14f27cbc54908be0ff41bc43a58e060e9461b8c5d0ade40ec7ed8c670c1e42721d2c36d0e06136c38084d5099e059c1d2865f0a7a159c2c28fcf18ea31e436a8f969f9f151481d85990daa32827cccc99207631ca1d2c55f0ac60e942b78c41188a18947cc43a5874a42a464d4f238ada15bc61d4489891230145ff907f181512267dd86091ffa310c2448c3a9def15142a18c769d97017c5074e1d80ae07cc507459b80ca166a6aac1231ae934962b090269a0b0b8c5ad43b18a8a0ec47f74cfd8ade1662590c2791fe5283e2b78f228fef14141a08e810bf61dbc8d047bf860e406a3a3c5b50e8e15f42d84793864e13a477b47778056152c841462984f62c82249c4930fb514fe02f81f5141e1e4c11b443183aa0dea132c5791fa1074e202802f0f7e1fda01ac5a901061d1c8f985570aa616942ac85230a7e1bbc375857d0d8e1c9c7e78ecb0862074c13280350c063492132c6130c0634120e9c6130c06355201ac03508be09948f381d2886315f437586ef0a7e148c2ac85a50aae10c48f987470aa61c9c3638fcf1d96346c67e8d350c52189c1328d111a5a38743bb8819096e146a70ec175036e3872765c3c9025a184c3018eca9f9f3f3c1e4812d1d913f3e6918d511a0634c422f8265006a146c7e781789d873b0c1e48d1c8e8f10c42d48a1b23ea47cc2a985a90dd628ec38884e90e8e28d28fac72723e71bac2d485a50aa610c48fa91f30e56289a8fad14f0e2213a451b8a590966299a8f9c5a514dd349e68d845f1a4d349669186131a4947c668883af1a2547be68d83af1a3933fe67e83af19fd47b62838e08a3d3139c83a84728863155c2a985a50b521bac21891e89feb01e451b4a41863a3fd2218c4310e4e1ca4533443188621c9c51b4431886212dc2578a3f23d62902218c4b723da47bc2e8843108863bc28f6c3c9078247b42e891ef94b212bc2738473089e29828f6c0830886351a8f4c6eb0aa647942ab85a50b5228ec8f491e5096e12bc52e8a6523d7139c6c151e9a3ca29bc3998a6aa3cf3f3c28d51e586421c4a882c4eb0275409e2738f129d1f409c2f487031d1d42c62bf83a09e03168c1f443b387660f2c1df8eae85e7014c1794b8b86562e2a412c32521611ee602f87b88f8f01a43e3475fa20a1d7a33ec3151e01121e19e8824887b0d0c24340f78d6e1262070c6930cfa03dc21e80e108f1478e25d84b51461478617c82c4a3bf162436244ab895612cc49751dd8ac20e328edc33521c132d665680c1017a031465a51d9819a032c65251d78b1a14f28eac829093106ce0d985c887673ac41d98eb6a3a7345c68883b11a251fbe04d87ee904f014441351d18032002c0505109864a44224b2c96512d1)) (q (ReplayFast.packedGroup 6 0xf7c1f68a2d080a32247b980c718a10f7e1408c8d008a39ec38187010dfe059c2ac8f3f07be3224202866b0dc10f7e7b983de8cd7292443c8a3f0a7a19bc2d18a468a9b0a040708c8d0a9a39ec381830b0e020c1437f816703be322436d8c510cd6156438388910a7a16042bd8c3d043a322c0fa89fa8dc31bfc3838a3a8cd70e3c1b286ff190e0fb42b68625146221c451d8a2d0b2e19ac2e78f0c8db703841c78e7b0dfe0d5c0ea855907da28ec51685d513b91666040859900bd1b2e0ea81188b33011436580e10b3232241408c8d071e39ec37f8c6108be1b845188a5d147e296c1f485d10b562962318c02f23411666022855f1ee60aec1efc2ff09aa0c1426786ff06c21454364408180be0a04022870305fe0c1437f83df07fa0ffc04085591e7e0ddc0ef8f730bd22fb45f5863717f20d8420890c486ef156473d87030e02059c64d8bf706ae3154853853d0b0215ec6208519193102061ff83fd050239ec2cc863114620ddc041813517da2fec5fa8bc50dbe014c04083b08c630ff42cc80e1071e0fb41ff8281008a01ec0258061026a2fb45fd8bf517c61b7c20986308b330a04070838f1cf61bfc15d82790abe326c3a3874107d90f7e07086ff149221e473d8a2d071e1c0c380816707d2156429e85a30e4a291a02fc0e1071e39ec60e83df145a451c02f8a3f07d6117c7cf8c2487bf0ff41ff82f79842077c5f2405f982e03841c78e7b05fe1bfc1848167228e017c2b1855905ee30941f4874680bf0e3c381870109aa136402f8499184e120436b887f1466298c179cf010a79017e179848300be303c2bc882918250bce8a3838f0e061c0426a84d905e6126c4148c1307be099460f87cb10063b8a1efc7030e0215f429e91f310fa1bac22f8c2485e721fc519853d0afa0fa202fc70108fe120c60788291826017c17983951fa61f2c14788030d8a3b8c2be8c1e85e7307438187010822308c2c1853d0d76180c43a82a18b56445a070ce7b0f8a15b4070828110ce1b1c15082f31f5e17f43fe8bc91f7600ec2b68944854303841408c190542047c61542a181c20a0460c83df02522f4a070c7c50ada03841c78e7b1dee21bc82585990ffa3eec2378c2b0db60f7c1508bd28db7136426784731cf61b6c518486f89b2133c23987c50ada03841c78e7b05e621bc43d8a3107de00ec3a0892f0ff61b743fe85fd1f7625162379087181d24be2b68dcb184921ee22f846117be1d04612486f8f8a0bcc2b68e7b10de117c6348bdf0dd20f7c7d78c311cee1ff2437c7c509b2133c23980e1071e39ec51883ef07be0e3c26a84d9093629542418c290dd21bf452d47c581c20e3c73d84d5099e136463887c508e6325422f8a3107de0f7c24d8c2f090629523e2c0e118e20e3c73d87010dfe158c1409147183e1a7c230827b14621f141f748678ac6431a41ac27b228e1a7a40cc45f0e0e2dc23e2c7c507be30ba3e2c12518c51ef653887290e4e29a421f8a6c8d933fdc36447779f761824381870110ea14f42c58583187231d474585fb08c91d36380858b05621af23a3ca3b146219d4500474180761b2e13c8b3f01f119de2a286570d96164c3ff87e5102e1d3484183790cee44545ed46db87be0fba367c36106a6286a364ca250cd31ca4515454985863ee214acc3f0d420c141848c6305860a5450a42bb808a1d02099c6cf0d923252070c7470a9204cc3de80e109aa0e3c26c86a10932120415d87c50fca1b6c334903f0252317479f8c188cd31ef409984d5071e1d1c26c86a1093215240708559218e120436d82bb0f8a1f9473d8c7718d219a479f846118491b6e36b8a628cd31ddc904881881c313541c784d90d4212642ac87030e02133c0b385ab0b4614f47ea801d001e437c0708669189a1204497846108be30541408c588cd31b6c17182ff060a20d2099c5490e8e1ef42ac87030e020bfc18284cf02ce04cc2d585a30a7a3f5400e800f21be03843348c4d18f21bbc41ac3610db519a617f83050cd21bac37783610db6429c62c46db911208d443746698cd240f416f812d18d519a662d830b060a22246e3822f043a219a099c5490f7a156473d84cf09b2059c86384730cd204cc36d8c5b004a077c0638bfc8db71c0c380857d0a7a16bc32190a7193519a61c7870109aa136463c857d106a47cc61c413389b2133c2ac90c708e615241c78e7b0e061c0426a8167026615f441a853d214e47cc62241338b961d1c26c84cf0ab2431c23987bd02ce316c651845f0cd215ec3098617026519a638187010a7a1b6c49e46138b4229622a4c7bd0ab20d9426786ff09b217ac324887b1f8216bc4e785670afa04cc8638473103216ec3098549128a31e46518c4708be40fc0b08bad175e19a43db45498a96152463b49458b7613541c784d90afa12642b3836509020aec5db89450f961a8c28f481989b2133c23984d5071e126464d8c7310320092309c5590f7a17ac3248fc10b5e15f43098132a18f1c0437f8281228e1a62099ce7b18ea3264650802b0a960aec3e287e5200a04cc70fcc9f0502308a43dc6490bd61d1c2ac87030e021bfc0b385a30a7a222443d8e1f218e1c9c48e50c78dfe17444484e1f8e0647f25d4cc210502326a43dc5f310f51d1e3a390c70ab220cc73d830b060a2ea470f821d21a728dc2fa89ee9753156473d87030e02) (ReplayFast.packedGroup 6 0x40e464f41659cf6315c2b48618807f0db438184db09aa133c0b3803f18ae31542af865f0e36316a01fc7ff0fca39ec01f8c9903be2fe401787b5200a387a01fc7ff0fca39ec2b4861d007e28dc1ee80e102c72f6c3da835d175100fe30e856906da1c0c18584db0e020bfc26a84cf02ce00fc2c4865f1d46158c0f38c9b1ea20d745ed403f8c3a20043ca81b706160c1437f803f043a1c6c62381f513f61cac11b403f86da0c2c38082ff09aa0c1426c81671bb61634837807323ae3a8c0bf8f4103ce1d7c084849c800700cc73d87030616136c38084d5060a133c37f816718f631bc1b69205190e15340018c890abe17a402c8ea323ae197c62885670b0a30f410e8c8f191607d481d89ef0ffa0e6430489f30d560632001c54d036e31bc0198c7b240a321c2a2836306da39ec38184db09aa133c0b385cb0b0e323436e8003191616ec308856920921ffc3fe88070fca175c3188bf303aa193c443874b0cae19b46478a0702fa197a001c03318f648146438587191a1b742a68c6f0a8a39ec38185850006183c312860518a207541058bf3187a47e431840038a9a059c3808703006631ec1b685850a7a05f49028c87007e31842c38c8d0dba31bc73d85170ffe1f948488c1d000615bc2b58c3d191e01cc4148c2d024241645eb4003991a31bc3f28c870a8a0d8c26786ff09b211cc802845f00060de452e8a030b9e45fa01fc03318f648146438587191a1b742a681b718de15145e18e7b086a30f4837807320aa0a3c1588c2d191e195c2b5803f19163db462886250b261ff440d8970807f15ac32b854506c616ec30890490ffe1ff4390871f100e1f947d9881b0bb2175c0b1800302ca1ab41fd84030e1600fc8414435806631ec9028c870b0e323436e8c6f086a481464385451cf633f43ff87e50c6204d45f94435886a4814643856f0dba151473d8c1d21221f943ff85932092183c7988c8a886b4814643856f02c215141b1836d1cf61c0c26d870109aa133c0b3865f057614f46478c1d0b0a195c84884351915161e0198c7b240a321c1b68c6f0e06136c38084d5099e1bfc0b385630502197c29e8c1d0ace20d46478c610daa17f22a6cc6f006631ec9028c870a8a39ec37f81670b0e2fcc2e68c89080a18c43f287ff0a9a32342b191d71492277c61e85d3218115362a68c6e8b9b1c0c37f91ce8b0f01040c2856303be32246468c6f099e1bfc26c847308be28fc4f085d514b915b6383894088c31c0c37f86370bd10f7e381830b060a180c05c858704350ec636381330da247dc63143778d8e30fc36c86e5188a47dc61b41d791e624742d587251235038638186ff231902065bd8b631212168429e40598e061bfc2af81d70bdd00ce01980591832020409a8bee810300cc02c8c19050231dc02280e118de1bfc0408c4d1ee631cc20083de810300cc07080cb18dd0166070803318de1c0c37f805918e6077c2af85ef17de075c02fc0cb1899016607380e1006631bc73d87030e021bfc0b385cb00b231c42b685410c46165c3fe808110ea28ec5168a370baa10044ee8bef03aa193c1bb87771f9631e402f8c3886ef39ec26786ff09b2158c0be847b0e8e31da040c05901c20e3c1f4405f9f76182474a86ab04c9016601980e11cf61c0c38086ff02ce156402f82f300b231e42be853d112221e42e8888880bf31bc381870110ea14f42bd8c75082228ba02cc55901c200cc6378e7b0e061c040b382f300be016430a8c750af6371c29e405f82ce39ec019855905e61b1c4e786a70d4a3f1c61c405980b222249098a6c80b316ac2d0888d0a7900ce1b28e7b0e061c0437f816700be00cc040854b00b215641bb83fd145a292443c88771f7a14f43db85670b4615ec2be85a1148e291430a85cd19421a8c3a5437780b21564040805f01ce038473d816706ee451c38086ff0d321bc40958c6086ef039c3818701099e1bfc26c847b191a1b84231866b14ba21f42e886130a790166040805f0066039c0708e7b099e1bfc26c83770ac611ec1d8856d00b232342318a5d147e1744800405980b23cdc36d43b1990e32541fe8463147d0dde040854b00be00cc07083651cf61c0c38086ff02ce11841bb8c8707fa292443c88771f7a29142e6853d0f6e18542b3860919261d2c7e58583187e325c3548e9486ef1184040837707fa188c52243778ada02042a5805f006603841b28e7b0e061c0437f81670f960d5c1bb8bf30c2210143188c8b149221e443b87b70fca173429e87ff0e96160c1d886a3191d1f2e230808101c20e3c73d8c510c4a0fa451b47c586c21b22230c60f0102172c02f803301c20e3c73d865506ae0ddc64383fd07d228b21bbc54b0ada165c3ff87e500b218c45f9408180be038473d87030dfe059c0408c890abe17a430782f3190e15b483b42f38e061c0437f908b0b56168429e88910e4a2232040c05f01ce03841c78e7b0e061c040b391470102158c4338461146221f4179408180be039c8a380e1071e39ec040859107d21184518408180be039c8a380e1071e39ec040859908c628c443e83e906ee1c0c38086ff02ce077c2af8bf50a7a16842f4408181ce0bfc26780970275017e26784d900be0a0423980808db715b43118fda8b33326c0ef8bfa8a9b1bfc20283df8e0e2922040c05f008a03841c78e7b010216645eb854d17e6))) (q (q (ReplayFast.packedGroup 6 0xf9c419807f190100be0168003005e00cc73d87030e02133c37f84d902ce00fc6368c7d06c6152c2ac80991e7e11b460d847b1906424423187b701b215b429e40d98ace15ec2be85811902321461d85bb0cae05843a5409980660c141848c5f013203642be85810b46321461d82c30dae482a06cc0330ab200bc73d87030e02059c29e80d9189e0bcc44486170c06320206cc559006631b41ab8879080a2fc204cc5591cf61c0c3808167215a317c18283090afa16046428549187500fe0169205000600bc01f846d192a31c426786ff09b211cc22f870714b900fe902812d18c500b6001802f006639ec38182ff060a1bfc2a0802d013231b463a909d007e16140e9860f17a6058c306843f03da1b24099836106f230e204cc02d000602640178621006639ec26784d9030a05946408c5f0dd2145c3ff87e50f6a306c1408c8308e6117c52c8a3105fe0c1437f864101b10596381870102ce0db401f8bdd0b0a14f40b186030ac605920c2c70308da061401f8bdd0b0a058c3018165887e2f7c26786ff09b205920c2c46d005e15040198e7b17aa320c0c287e50ffe1b742c9856b1e461ea46424099805a1644001802f006639ec03a8099053e0d742368c83099e1bfc26c83ef08e620621aec033190201d42c88e7b05fe0c1462f83ef146e19043678c4e853f18840174099805a000c0178541013211b414f8c9f0c420fec621856f06b90fee83782b1194215ac1ae429f8e061614306860303a607b430783791cf604cc8388c34826701445074099805a000c017809903a60db43108e7b0e061c040b381330ac60a0429e8c230ace41da0e9c7030b0a480a099cc67193e40fc3748be681330db4001802f1cf61c0c38081670266159c29e856303a6189414f87e501310a7e73d87ff0a2e075636e86e918d1074e01591ff20c104ce2c8802f0a8239ec04c87e50ffe165c808862523fe162475340d9887e1f1204cd03f03a900b600181d307f602640168bcf025a312a016c00303a602641fd8569005e184406c802d0fca04cc0eac12d18ba31a43da8281182d04ce001802f03a60264308856907f6036401687e5026640fc62e41338cce164437f86df0e0e1bf4538402d8ad218442a08e7b0059036601785411cf62f440168bd3005e15042e58e7b0fca205c3188bc503aa0d5c7f9856304be2f7c374845f053e146a04cc0d907f615a401786110a8239ec09987ff0ffa1f94304809908da0de42018bd317be18c48488bc5086a2f22201c46d0fca00bc2a08e7b08061fcc61c8c450c6242445f48c13086b07545904403805e17c43f2848908da150473d84350a9a100c7ee454d98722ffc318806d20a62fa2244c5411cf60c2c18281ed044a3f7461c863118022fa221ac541188a10d40f68fdc88db1c0437f8563050220d221acc77181a18c4036905317f5100e37f87070bf6294a04cce7b179e0de404c8c34826700bc2a08e7b0b261b1c8fb802f1cf604cc36c8ca321821d3462241338d8e47dc2c8813281b315a401786110a8200cc73d8c6d189e100c21a87e50ffe43042c98c3b0d8e1d348fb80d8886b39ec3188bf103aa18a47f98c8304f2424460d44038ad218442a08e7b05fe0c247ed87ff0fca18c45f881d50f223fca1fdc02f0a8200cc73d803f18da313c1fd8c5f0dd241243ff87e5102e18c43da8bf1183607541408ff31906097c22f909e87f700bc0198e7b1f3e061464182378fca1b743ff904880ff00ec2f88e7b06161354182859b1f1a01fc61d8c05044a018c0fc8ac702a6029c4c141d3800608dc01f8003046e15a401786110a8239ec0e98bd30b2e1ff430483fb18720de40968c5c87f707d47ee437989aa13643ad41d3800608dc01786110a82172c73d81d306f20fec5e2862917be100c3f287ff2075100e1b185691cf6117c802867700022f8441087dd17990fee73d854103a60db411385690c22172c18484d902ce40ec3ff87e507f6010431480c106ba30340368089026a405c5c243fb9cf60c2c17f81e7205e2fec8488be504f21df21bcc6ff000600bc30882270b22172c17f830506f229bc3958361144d0de611390fa846f00bc2f88541006639ec63681d317e240ec3ff87fd0fca08dc5ea83791cf618a41fd43799cf6317c1bc83fb990642449004379850211b211bc03318da00bc2a08e7b046e0de43da828118350de66368c832122416460d423780c201942444185806631b473d84cf09b23e7c6419091183611cc3a0402f806600bc63f81df17e217ac627818517aa00ec05e818d901e30120c2c1df17e217ac0638c4e82ff42ac640402fa40a00bc64881df0bd62fd462980c702fb00fc5ec402f86da1c0c38084cf0dfe13640b3802f0b0a14f4301855f0ac631cc64d8163087e0596239845f14ba1ca452b41639e9e47d2017c02f0bd631cc64c8569007e2f6c0158c731cf6058c64d828110ce308436385fc82c7401479b90cc807f0f748dd402f82ca00fc01785cd18a900be01785cd193100be73d85690c3a40ec3ff87e50b9a058c015802f17b63d445fb41638b9a39ec0b181850ac6401464d41638076058a0b2c0331cf60c2c182816718e631d4626855f23ae1f1c61c821d241a07d440f89ef00a20f745e9403f86da39ec38184db09aa133c0b3803f02ca3e6481d81df0abe2fe48eb865f005e310c1d28ca10d36) (ReplayFast.packedGroup 6 0x172c18582ff0056079c73d836b0aca3f3c02a8059005a2f643118541009202242b3838f00be2f340408ecb0b0607b45f082c91c7e2f2a02fc055005a000c7e7856506d61c0c3808fcb0b16481c5ee4049979e2f6420f870306161c041828bc71c3a2f342c68fcb17aa193c5ee822101b207da016c02d0b9600ac02c841f1b1a017a016c5cb0056016420f802d0c9e01246c680d9149d01260178c810056016420f85cb0c9e00b4527800300fe0f640248415031901fe8dd807e80b3000c01580551f9e159c73d8591240a15ec2c080592146020206cc4130822302a040cbd5179e2f745e685bb082207d44088e8a805701540018fcf0aca39ec381870102ce1e84218802b07ca48142bd8bd5178a2f74200861508220202015c41f09aa133c28a800303263a0c01d802b01331a4c37e402b8132189c01540998006026420f87a100920fc4749841f0006172c7e780d90b06192a06cc003083e3a0c01d80990862064c73d84d5099e3dfc28a813301b210045f88be917fa15d45f64133a0360ec464b40d9971210b45be409980063a0c21887a100aa064c2b2836b0e06136c26a84cf02ce197c1ec803b178a2f647bf84012036291a02ac5cb083e000c7e7856506d639ec38184db09aa133c0b3807500aa183c04c87a10862168474183f10076475c32f80c917ea2fa45fe882717d9026620f80031f9e026490285850c9d02660018fcf1cf6135426c80990af615f42c085a10b3e126406c8b6916ce1a940668c5a81b30c2c182821d13de03342fd8c568133107c32a40598c561854629857b18ad015603a841f00063f3c3d08e830076015430a805907e2161401640598af604b463340558006107c741803b0f4201547e7856506d61354267816700b2168c28a802a80b301d438184db09aa133c1f891d70cbe0a5464b4055883e135426785150c46299c01fc42d149d00ee00185650092133c26c8e7080670aec23b402d8c461854649402b8dfe00ac5e0872f177900ae7d1873b0855000e0158033240a00b403a8003083e0fcc7a74033806600ac902802d000639ec01d803f0c46150402a8c4d18720144099882103da3f4463a4055800600cc73d802d0056481401d803f0c4647ec3f287ff218230d483883a4807f0334629403b807600ac902802d0006030c0648c0718022fd201dc033005a000c73d87030c46150401f8c39218204cc3fe81ed0c1200ec2008bef06ae30042908c030fe6183463a403f9cf600b401980030c4647ec3f287ff218200ac90283770a2d00ce0168003007600cc63983ff17ee033462a8c0101863022019c03b005648141b6802d000639ec380816703be157c02c80e10b9a3a8c8eb858500660ffc5fa8bf917d62fa42a290ce8067059c015855f23ae0164902802d006639ec63881610f8e313461c920d00a2207a01dc02d00ea00ac9028003083e0fcc73d8a2c805700b403a8003083e00cc73d8c6d00560fb401d8c7f03be375c5f8403b806631b40158003083e00b403a83ed1cf60ff4516402b805a00cc636802b000639ec0b38559007e31fc2a583fd1f7a1eec404803b036e0154640862702c9015630a9056807700cc6368003007e31fc1fe802d005639ec2a58fbd0f6e18242ac83630e061c040b3877300aa003c29e857d0b0203646428c3b1906414413d8c5e805b000c0198e7b0e061c040b3802d0ab248146368bd5007600fc63f83fd02ca32040408d8d0131059638187010af614f448a86ff03ad00fe019920518da15640018e7b0e061c0437f816703be03842308bf119020ffc0eb853d0afa1c6c642403b806600b4902803b189e000c307862b01c231fa01dc02d006648145ea847d036e31b42ac80031cf61c0c0b3805906ae31fc5f8854b07fa18c43dd88090076183c30a817e80771c0c3809057190215ec31f89150a7900b6019802d17aa31f401d816517e201ec019803f18fe0194791817c82cb1b2c0b2417d8006188c019837f18d90596001803318da31f401d8c4f1afa30ec6b6818c81331054602405f8caa0f7a01fc03318da000c73d81df00b203845f88c4f0c1e3eac3f287ff017a301401f83932076320201fcf2306fd00b6001802d007e017c5ed8bd303be03840be8bc50c1e15a41bf405f80ce017c0b0817d02ca017c0b0817d02ce1c04381836d1932161429e85631936117c04c904f000505f61b680030e061c040b381df0abe038429e860f0ace16141bf8bf882c30db4381870102ce31cc63a855f0b0a14f202fc00302c231cc0ef805900be2fba0b0c5690006186c73d854502c2164c3ff87e51f561ed40be859905020bda0bece7b0ad2000c30d854502c2164c3ff87e51f56019c0b39005000205940ef855f00b2475c5f590d517d105968208bf682c30db438081670d8e219c36e86d31936328c07085cd0b123a8a04cc4cf09b2451c1408472807f00b40018c9103be01645fa80cb18a500b6017802d0b960db4001841f1cf61c0c380816717b22f745e986230b0a0ff429e856317be1b7401f90bb0ffe1f947cb403f97b215bc5e680731eda1954522402d800618540178bd917a615a401f8bcf005a0dfc5e2402d80062f4c73d83570ac600b45ef403f800600bc5e983fd0c2a17c42e5841f044e193c522402f8076425a016c2371f2d000e0198003005a00bc01f817d18f900fe2ac920517aa)) (q (ReplayFast.packedGroup 6 0x9ea212c00303c5051678f8144846f08e411b440386360f8a1fdc2531f350f961958f3a87c70b8c1b043df867e3fc21dfc88d0e862222044cf0b002e003c044807b10ea0db41b583eb0c8641ca0e4c00303910ece33e87ac87630cac2f28712874b0cac6e943939c5a38ac2098db486ff16ac839422984520dde0d380ab22550dbe07e90c286bb17947c743578a0604c422690fd23b50b76196813a82fb0b746bd416189da11d206cc5ab0ca902660b080d901310586275809906ae0224007836f06e200740b086490a22190c47984dd0dfe0bfc18580031206078c44c80a10baa026c5fb4161811213ac1b68021002e007428a84f30a0e142447d80b3109223dc05383430d061dbc41c811301fe370c6e0841109021c8a04cc35d01321bfc0be40998a6a14bc1ae860309d2022428a850902c2026447f88f711e621242f9842506ed0dee1fa842708790de611c8f3881330db400b800f06d602621bbc0a71c050d761ae895d02b61cac472435d8e6a1c9c0ad88ec86af0dac1b682f707de005c007807a85ef022443a42f38a0e1262164c69f0df90aa61fa87ee853f141c24d42878e5223b211bc3471f85075e75b83c71d5d075627481d38a0e14520b0c017003a417a044c089075605820c2c7330e6e2392044c3ab03a602240c2817f91221ca4442408986d60db40bf83bd01120644321818503aa3b0c373829f046e21f4259888483ab05fc1b6836b01120644321818506e2075c11b86ef0de2075424c84c90e21075e1d5852f0a4e16ca0c8c3bd07a60f24774417f83ae02240c2828702fe064432184bf053f254c259893d09da3e3c39b88e882ff0a1c11b836d06d6075c04481850a4e003c1b881d50322190c324817f1bba061c37886eb19fe47bc24c84c91e763e3c19582a9075e34c414f8d10855334f4689829f837a202a0c8c36d06d6064414ac3af077634ba0bfc185050e08dc0ea81d701120db41b583710c86377438891e5099212640bf86ef23de35bc259887c846f1a2c11b4287830a12ec143895312ae0dac0eb8089052a0ebc1dd8d2f0c8618f46988d330e0e1c6c69a86eb1a6d0a561b6836b1a560f1c69d86430c7a34f469f87070e3635043758d42850f061425d872512ad09ee394896284cb14d429785270a7209944a6872712ad0996399872912b908de1b583710f1d07de49c87331269075e1d581d283ab12ac4a184a71269074e0448185088d0646695818d878e34ea0c2c08906d60db483f817d86de0dc40be417f86da0dc407b417d8a26144426e408981120db41b581651a560ed4696416587820ebc69c4089879202220b0c017001e01f2099c23b01b503be18d8d0481c3029c34140d986da005c007836b087e026603d83ea81130db41b583cf077a3b9a040c88f0e5621b202fc037224101561548ffe8093148429585ec80770ecc8e9402fa2221f8409d402b89d2456a001c0030056116c741402b805e00ac01d8c6100063f3c26a8305061213640248c87240a15f42c08499058604940958c2d025a30747ba8bd6809300bc015803b18c20124140812b18390126017802b007631840018fcf0ace39ec64690a9005600bc73d80031f9e064c12f8055191a150c17f803b06120a1c2c88c610ffe1ff440b8fbb0cf6195c64785890b1631ec61e8fef024a06441328c2d051e11fc7ba804880b32ebc3958b4a80ab00ac01780031f9e064c02c8c6104f6323436e86cd00a9016636b86e900ab323c2be8c8680a71ca4538402f8006064c0178e830d261e840298003032600bc140827b0f420f8c3738033982e04a45e8402f800600bc2b282bb099e136402a402f800600bc72083e307c200cc001802f1c820f840ea86fd00a71bfc3de402f80063f3c2b3819304be39ec22d805f07c60f841ea802f17a2318c6348c5f0dba150c029805918d6160c2c58c67186e1fec40f87fd18963eec1df846f185100be001805f07aa0f841f182ff03260c2414380ef1f9e39ec04085830b1600bc0ea812d17be2f545ee8bcd0a86049440e8bcb0f722f1a040c00300be0f841f181930dfe3dfc017901b0f79017e3d080028067318c017c12d17b100b63948a6e8057000c040802d00be00bc2c88193006600ac04c86be8057020401580031f9e1ad452886ff0e4a294a015c0031f9e02042c18589005e1644015841f0112432432980e0811331fc2088c988067000c7e780810b16160c2c4802d005e00ac73d8033011243243748c6481131ba46258c3718be1464633403380063f3c04086b300650206017802d2036017c00181930b223dfc019c41f09aa133c523851514a2108c534402d80be00b40018565099e13647cf803280ff0f6481b405f9d06000a02cc65720563f6433d402f805a000c2b284cf09b200bc7cf82bb00ab11dc741402f805a000c02a83e5005632448648c53005e31f47e781930aca0dac73d87030e02135426c8c6300b230fc7e5858b1926325c24c84110dae12045cd8f7f1d0501662ba8519192e160c6494055810600b201dc03b000500b60158003005a10c48648bdb01922fda01dc03b1d0501261f887a0805b00b401580cd18aa077c0648bea805b00ac5ed8bcf03be032c5e2402b883e000c7e7856502ce172c02a802b00b200b45ec862300be01245ea405f979e0c2c18291d70b0a2f343278bdd043a483a024c00306f6) (ReplayFast.packedGroup 6 0x69c0988505063203f47d38e51014a07ea0b4c0151e91051e29d83e3068a14c435e800f068e0d241978169002a007c08881b9107a1414432888b0d4e03f472781f303ea051a0dcc83d11161a9c07e8e58801f0f8c1a2886a801b00342dd83930b9a00361f18349107a003c1f18347001a06e4449400d803e0f8c1a28015069204441a3801b0162003443180a504564612006c29907c60d1c00a801b069202c41a2800d003e059c44b88cf1166069c11591b5062a029414b8dcd01f209846d94299803e0f8c1a28015069204441a3801b01620cbc298853b0d7a0a6444b88cd116608ac05282d906b2379a14cc169014a0a64115848711290a666f08def053236f20dcc345068e228c45081310692005400f811101fa06e43b488dc83730d141a388a305a2093418a832f0f321d240dc83591ca1121e8d2889c801f0f8c1a3834506920cbc148800f113e230c42f88cf090e22c2007c729001e0e4c1f18347068a0d24197889b10a6232c455848711790a463338fa8801f199c007802b05222274397889a8523003c1f18345068e0d2419782911182216c46688af090f04c412691a30ed246e2148c66700560be43978667117a19cc8b78930801f0f8c2a691c3001e165c393872d12bd003e1a48345068e0cbc2c982910b32199c29b85310a5214ec0078d830b36230c42f88cf1162252418a81310a0a069c24385fb1255166e29d85310d7a166c2ea80250b66233435589468b271664273859285230a4421f85938b261ca42e742918a7614c435e82910b36175401285b3119a1aac4a3872903a6164a2d9c6710d4e22ca2cdc5b3116d0a464af88c310be233c45883150262141412686a7034e1e9c41d82910e450f8e0ad83e30b361ca439289508b37166c1f1815b0dfe257c39789548b9f1cbc4af43e38b360f8c1c986ff111e1736394888087c7166c37f888f0b76166c17f83e28b771c9444545b38ce2245a2cdc31f1e5116662cc895f118619cc49f45998b3222ec33788c083773a1475481bb1b4116663388675127500ee01d88728b2f22fc4ac867112b5164e4a888bd0ce225522c8c34906423ca22c3c0a51159040e35581028727056c1c94575887e44722b4ce0f025233a2262c531002a10fc7af4393872621b214ec6ab05390e4e1c984c48acb139c28a44c58e56223a1c9c559065e3f247858fa9065a21a4274800d002a007c07c815702b604ec04b91110ada15d41c9884311c203a4262822f114a0d2c08888c501fa159470786f10c5e384a262c097229a23521c9c3930e6a215a1c9c0970b96199c27486ff002a006c26285150a0e02cc1c9873512490e4e00a85311e820b5c074866707261bc48868586898b0b5c074830f012e172c19785370036107c28883f909ba112c2b491b3098a24444828235229915a63cb87990ece1eb48858355046a2492262c4e3065e09342b488c9124a0d2c11a84c5115115a609885030ad1161e16b830f065e161c1aa8235096e23f22c3c2d701d20cbc3d687992366093425b88c711fa23bc1a58235098a229a2bac84f11b224dc11a914d123d15b6006801b1c4a02822b5d123221515a61fa87e88acb0b4416988b48ab31bfc1968f288a9b227444a8671113d152e17c82c0853b093414e4549859e204a2a2ccad196a476466580c71acd047608e8cef1cba049c708411d823a336c0908e2c823b047408d8d1e88df0884237821a82cb06440b28543852a34aa204c3f5084e1d843e9875701a2102420c807506e6182a0bbc17702b62c8a1bdc67d0ed105de18f8177096a2c7a0eec13106f505de394872f02ee2caa083c457020e12720bbd067165101461938714805300a402881772101073e0e781dd061915063938735145514f6513872b14dd14e619590b317163cec2ef83be884b160c79d85bd084914d603683a28a5f16f42c283be8a4f16ac3794141814e0fd42138140892f141c24b451b8aa6411a28cc04322220e342b08718899f16fc261c08d07f1003e00791c68967003c8894255801e0952255c00f22f1129e0079138894b003c59a4105801e0412244c00f235111f60078d0088f7003c89a446f801e41e2236c00f1d45118e00790d888c3003c87a4447801e408a21ec00f201510d60078f468863003c7e5442b801e130a212c00f0e2d0efe007853c8047003c011437f83b61b0a1b8cf5f0a560fe21b6c2df1ef90dae01e838685ef1c0c37f85530bd10a862c09166850f07e402b8a0e84f71c042be86ba84cb148435d41f7827611d423b80431c4506160c282d905ae28a20c2c9ff05b628220bfc17f14ae12b452a417f896a12a452f409980163fe200ec72f0e6e2cda00bc6592305003e04c8885001e0a1c218801d0309003e007801681130d1c11c8f34801f003c04c8885229610aa00bc099110a0efc04c888502fe46d425a81f6801f022404c888504ca111413d82650132005c007844100f60dfa044c26501320224222429782620d0c14b426585ee0dac1b683e9054202641328099110a0a84212836d0a6a149c2f68371236a3e3c8f284c90dd607dc24c84a510fd1096293852f0b5d0a8604c82a1110a1cbc446417f813205fa0e1c30b0849008600181e0803b0084007801d065a13c48a8914b20ce03e40e1431b9e22476a0bec31b02f910c639b872f11d110ae3948890850f1cdc143427b8e5e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2482287c57d080f0d8c2d74369896a236a1b3c61321ce182c00743638aaa154c167421186c61ca47e4836710c205541084367868604f42e843638e520d8c25e896086c71cbc27b836306d20d9c48c84e10e6e143c78588e70b960554203885d0bd61f3a30bc4ef1e25184e0238d851d320b3a308c4cf1e15050e0a188828c17444416745eb82621e9226fc14309be24cc271890e89bf137c270890a8ba324b421685ea8a330cb42788519001e011c3f0838d0aba0b3a108c73711d5050e108814302b62344469843302b608440ab884511ae0d0c2e846058a0e400a2ecc67f08c508460ab8211028623c410886050852176442546058422241a301c3a10746148400383888bfb0e248f545d580e23d7a108c5fd0c0a08442ea81430e62182c480885d12521084301460b89ce1454268868b229e47a43bf84768c0b17542738b168bfb055c20f82110baa17f4301c3370ba23f2439889288bfb3f24398885c8423055c0a185fd108e23d419b80a7084e08422fec433066e1cac2f5c8610ba224b22ecc3350ba1175e2c4828c8a3b0e1c1c280070a3917560ab83370baa0d9c1b485d70262138c28287a30ed2050c25b80e111e9175e0a184b7108d1756428814311f210cc49085d1814e0842245c52307f1102e4cc800e86cb0dc400483888287055c0a141678202059a0a1c40b087e050c42c873506c9102e1b2814306c617542eb84e90916212c19b884d084e1cd442c8e25107e3c2c18882310136172c20587310fae17443ac89b706aa0b5c420448b8286175424585d782ae21822eac72b06c917460ab885c8917142420ec4e90a290d960ad814302ae2112108c36506ce140c7ac910a8287050c282836506ce084420f85eb120d084620e84e902861454283821109522432108c41d09d2145428381430686241c885876b0eaa24344858211236a12c448c42118a0a0da41b2890d11a6242c07f84b10e6a122c48c89130d420cc20a1c41d09d2084421f85150a0e174405389230a0a0d0c07f814309c617522e8c50502621a0c3b4876d0b661d5c27185d1124617564908fc9096224a22e8c36506ce109c20c42118a0a0d941b385d70ba2176410845d1814e08464938505083a13a4098836306d20d9c39a872d11ae24a401589b7236a199c45c892101d2138c108441d883a175420f843f0a0a17f439585d08bfb1c9c48945d5898e17f407f8505068610740988369124624342ea82f48bfb10742828343028613940ad872b11a5131e2838602828704c41b48367098e1dc40a1441d883a252c28385fd0c0713ac28a45fd86ca0d9c20f892d0a0617ae05385d988321f7c3b88682883b03fc27f836906ca0d9c1a190e10eda1dac3ab875509161c6c49680a70839175e2eb8427085e244a2ebc9070872249a2e8c13106c60da41b384e50f4a1f3c20385d102b6238a2eac7712215174e2e980a9014a27022e9cacf014e261a2e7c135236203e22e6c2531ed60a2a2ddc1a905f609640f182ef0082008a2d9c36706d21e8a2cdc2d105a62b9a2ccc4e90e31165e0d3822b0ec9165624284811cb5164e0788ae88b23011486f458786023caa2b6c7330e4e2dd22a0ce5b0902398a29ec5410a791566133915702f115362ad85bf077d121e2a38594801b00342434331801a0cc2297c00d0a5d109600684248a73003429c453b801a4562255c00d0955129e00684a6894b00342524105801a0412244c00d091105b6006816c88db00342364463801a118a230c00d08c1111e0068446887b003421e4435801a10d229bc00d0fe910ae006842a877f00341df4023801a008a15bc2b70e290dde2fd83768a633f2407c4529823e04ac72844c5823e04a467340818c8a3c2a006c00d111e02040ad85cc810300340404487894a13bc21a8f1288f741bc8ea43e38ca616f432a425582f609521c9c2591f210dbe358825b05890cc6276868b229e17842ed87150de60bec2cf8e91077d0c6601a8baa85eb13941fa84c685df08ec79342cf865a1c4a08bc00b000e045a072c2af0546039214bc739144d0a561a5830704b611ba0e7c003039d0a161de829484c30c043df41fb8006382a0f5c00303d5074e27381d2820f142c08341c3863a37d201dc303007505de17f81c282db162c177416b86520bd20b3c30f0661053e19d91a481630c64879403b861611ea00fc73314d9006e37f9190802b0b3c12691b2801b1564006832b0076059c0fd828506b20d6c1a38345225e05ac00d81ff026a05b4399801f002a04440bb885704c20dbc45f401b802a006c0a780b084c3161c42b400d8dfe00340fd832106b63ca202ec4f900b9003600681fb8076220439b886c807700542748559065a0e4c1308e250ada04ec7d48f0b02ae1f840fd834b238a462414b90590a8a131421f864300750a5e1a8824083f7098471281570726156414b832f03f61cc4466885b113a448c8af426184c20e4e0ad886c869311644184261852e098216ec34b05950a6631c8647043d0a5e3c9839282d705ac0b3832103c20032142c6ff0b210986398873512b105b60b6816706460a0a0fdc2db05a623320facf8b0a2906e6306864a82d30c94882414784c2468a007c4f105b9003600683e3068e21941158862801b0f8c1a48345001a051c17c816d02ce0b8c142828302d21a340078347065e218c41e8865111e) (ReplayFast.packedGroup 6 0x70a0e7c765001a08fc2d781550a1a020c8f186350882070c05b83470ef61b5424f84890dde19520e1c4ef089e11042a2813508ea388c78941a39f4a0b22087c7291475003600688550e4100fe2b18368801b1434222803f0eca0c740aa856d001a45ec08781a9068e070c3c8866303463e140e784ef0632127424f84d507360c347ce8f090575073e1a38155063a073c7998f3104ba1dfc34f8d950db61bca0d1c347063a103c11b866f1e663cc46ca8430821f1d9418e800d22f600fc286844502aa15b405c80b7021e068c3908b3f09de18d4843807b0f52019c24f83190f4a37ca18cc44f063a0d6437691610efd043e2a2861f026a005e0948e29018236da006c765007e143422281550ada0c7411c835b06be02dc00b800d021e019c031878f093e0c64390410f80f618d439040178d6e005c37b86fb0c6a1a0436d913f04b20254087839b20d502560d6802307ee0252006c0b7007e068c3d18ffb001a0fc41f585a90b460e3427787b500261dfc37b8f090f4d1ed67a48f4b1e261e9e89f84a48f4704743d48135139100361cc839b02223d2c00c913f001a1c822b6c155063a14343d3917b0ada06a41a380830f462f5c186866f1f0a09742968f33224919be1a381a91556103c009866e8adb143405c80b70ada01e4041861e8f531ccc2e98a151fae379230fcd151996187c6a4456d817215b486985d31c05187e30f85d28f4f143411c80b701061e8c66587a58e66174a390c4b50e411e8e03c856d1fe91e5639989748abf0da437d40178d6e005a1b7d1652081067e0f3855f03c1005e37b86fb0aaa1a7c2968017033e0dba3c8c347063a1dec20782371e663cc403784311e9644fa0e7c347047206a418e840f20861dec7c281cf0b9e44da331c4d90cc60c3204ac02302e202523c7c01300c6019c24f877f86d2208c89f4779815202944e147658eca452c33447778e522ce2334c7370cd11dce1e983c71a591d6e39b875a8ecb1cdc3998a268ebf193c7a4475b8e521ccc5af47478eb61d1c4d0475b814e02a44c0475987d200f41f847558ca619442cf846c8ea316242be83f08e9b113c24c807120051d2e11a822d13ed1d1e0528ab88e8739040f247418656132c22a87150d3a3cea39fc3f11cfa0faa39dc0691e911c8652e873f14b11c7e6d58d4b01763812026c5df009a0b3a2e1c5c3230d166e390859b0e3e2c0a390c59b0e411ce6087810900451c8e56980a713151c8616d82d715c51c7e16c8ade8e2f0b54506471389e21acc29c46d38da6421a388c25d0a5a40f2385c329061a44fc0d4860c8e0f132c3bc46e7871a0fba2cdc2d50b3510ee12982ca8327437c0c983ee807f10ec01f46e589121b86379827d0df509ce00182728dbf3dec01c83ee8db7168c2d483be8db3115424e46d78326360423941cf83520ca42e78f2703c204ec0e784cb093a1adc41146d59e9e1d4c79a46cd8d9a0efa369c09f0da300e400746cf81f2008c04e800e8d9b115433246cb8032115c4184171813a05c234ec5e70d391af612c801a8d5f019c6c446ad87f214cc29586bc8ceb06a411d81e0885b10b421b8b2e8ce701543358463043919b67d484470de21804329417f82e6056c0bf8a63097a297a0bfc0d102e6056c8da817e8c9f004c00380f8881b08e40d4816a842336a438d8daa82e703440b9866d1c4a288c1088157081a08c4327440d881a193c33987310c522e1a339c73117350b760cb82dc8c9f1cc4554440d8e622732108ca2301a205cc3368e250ce603447e481570f263ea43338f0b0b96389419b840d0c9e19d416b821121d62ddc5c987ad0d47026c074867c8ceb2bb45788629813618a2327c3370c9e1a8c53f440d936a26f44be898d138e026c1fa842705ae138c2068f0721d519b633a866d0d5a1cc45db466d8cea03440b986ad17321e4c57d830f02ae272c19a910b0ece1eac16b866d06a91ab639a86748d533cb40cb847c8d471d9c18782d722011a6e0ca8f2c8ceb2d445998675134a2cf434cc0a70a0603842f98f568ceb055c0b9c173169e19d40688b83172e1a640788af922962a9c04d8231066e0c3c7e48f0b174e172c2718f050fae1d648aa46998e622eca0b9c73701a21cbc5a98fc9168d05c604f8022828705c40b981428d074744007467b865a454483380f88cef179c2ef83be8ceb19d45a78735176119d639b873316a119ce4f18231144519be799825c8cdb19b4511465f94221a9c53142bb847206a418e837903c2157c15d819308f1050e32f814281a303445324629884e029c314464f8c9e25f2336c23514c119ae3808f808a3f01140c340d18e5603420a1c1430a3d197e0a187508c9f038454e46318aa60c740e181a9081e02242ee8581223e0efc38080548b5f0c742d741a78136069c11581c48c5710fc06c40b18456069c058461d80f2469a068c61d02b6288a02dc68300b60342314cf1f0d05189e1f4858922191896300910c8c432eec35d461d94be1ca453246198c8e3c2a309c46d0b750d76278835c83df1da43b587490f3e07ba305c4f70bd7108c055c3f51d0202ac2fd88368ba344c47d345b385da0b1a2d7c23f22f515ae19084aa89bf453c19885e10bb60da635986af077d084616b83350ad5050e1088142835706b40d588308423084426f84b509ee1cdc1b4815510a204c42d9876901c2)) (q (ReplayFast.packedGroup 6 0x390c32a4103849a040a207c6ab0a910ec620790430a8509b60d48347047e0c742f283b104da2c9a058d1b90f1202c22a1cf8906b514d674181e88a1b3bbc1e48d4489f30bb427e82ea89ef14d425a44f59f0a1b3a270c1a906961af226fc1910a8512d62c284539e9e087a011c635086a114c01144ad8a9e156222ec10101fe2652178d15305e111162548b30886f0b5c18783548807129c09d433d820203fc4c843318586096408942f1864e1a346ee82df04a62d5a006c00d095a05fa108c23b069a0ca40d4821085c71dbc41c82f08593078c3f68718856b08cc54a42a3835e13f2010c3230352008478b4211842219ac2f1846d08c645aa12ecf5501f1084611d81a9069a0ca41778177013a184c186821b015e16ea086c63b1e1500b6352899c803f453c19885e10bb6118200ec67f0de5003639b801d001a287200ec01d001a1ca452491b5096a28fa00ec72f148e003621b850d003e0b8c16482b50dfe0034285801d069e111419e802d1f523c2c278832d0d121a3433f80490bda11f401d854d0b7a261412e9133021a1adc057824914f60874151811d026a026c10842e385c60b2439b833d09be12d4510433d85921cbc39b8a2885c719a4164c155003d0aee2e182c907f1043e22e8e6e80a73fec383401f8a1a057400f8795003a007c286823d00a615ac17182ba80a71cbc4bb401f8a1a007c0ae402d8e6e1ccc549401f80a6007c30f80530059007e00f8053803a143411e80530ad6043c171d1b506422d6c78584470cda178432186b309ee1102087c01d047a014c2b5834708061ca419e809b09f2138450c8fa70eda12ec0878a530b560b8a19ec72909f200345418a890ba23e9c38d876d15461d5c19e4053803a014c1908b5b09ea0ba43f8875e89eb3ea478585db0bc20c845ad86ff047a0d1c3398307035e1d7c11e8347085613d430086b905963c8410f456b863e45ea19ec0a7067913f61a58fcc89eb1fc42b5819705d112f630084bc8813066410f42c9836208720e7c0030c2501760d48675033e000c339401d8592073c00e91b500ba12d44f842e3814e10220e7c05d039d0b2602e872f13f1017600e87290e661cbc02e82c9171e2e348da84b517010b2602e801d09fa0b248da82e30b8e13d40aa84b5136513d600684b509e9171e27e82c9003a46dc17086b71e16158e32286fa8593003402e872f003a2a6c2b1872f0591158e0aa89b8859308ac16444fd80ba1ca452444f582622a645878aeb22be0d043b442c986ee2df202ec01d00ba00b4399801f236a181a02ec05d0592111c359859f1e16178400e91b502aa13d427e84f78732158c24f44f5803a01741648155236a13da164c01d02aa1ca416482ba85c71a343848ddd05c613d421e86450d661bd227bc4bb096a26c43058b6480bb00740aa872f0e52017400e4341868245c202ec4f706ba01744bf85971385017602e860b154113de27b8ba50bd6275a27ec6b705c2467a218c43107f113d6190868d1bba454c20182e306022d5a25ec5a10ca510c62e3830c885b011c3694423889e1d020fbc4d703ed0cf621184f484ff10c42da427384fe09ca0bcc54702f102e619e80b8856b1d6c7d0429d856a13f2122c3d9213107de26681f68173040414e401d8e6e10b439b801d01721ca45a240b9803a1ddc3b2801d0e522b142cb8a96803b0cb405c801d20ce12d459840b98eca02e412284df097a12d459d44bd897a12d455d44bd896a165c54742458f7609143978ac2848b1d9425e8597152902e63b2850d017211143e382450bf62b042f987c51d7917ee12285fb0f7e3af23e3c73316810ece07483b28f8b1efc560823314e51efe117822b15251ef6539809b156d1eee3978b428da31c2434883be83670fdc0d94189806e424a020c189008a01040074037806e1b42309c1a90c251ee674d8aaa8f6f00f41c647b582e204d47c847a98f4243bc0f145ad86c616b23d1c6ff1e1613c43d147a79ac2031c66247a5974217ec56e400d8eca003400f835d00a71cbc02947798ef22b4405389888f470adc33b44f589ea377a136c177063a09b41b04791a2ee127a3c7c585046d1dfe6f68d170176365a00fc72f003d184e0ca861306191b9e0cb86e68c27096c0cb861282c3113c0b0475f897a12d452d45b78a4a16da390cdf31d4a030468f47139d7635140608e008dcf1ae4163466f889e19bc331807c8da73e546c287188cdf00f401c84748cc7018c0338e08872705543af800e821305c409a81090725187e8da87330c0f12d452c40ef814a03ba2d8cf5b03cd15b620686fc8ac745dc7fd86e6881b0fa420683f0807f1bec01f86fc88631acc01a85b0881b00f48ee402d8e6600b21b7c44909310d6e11c81a9063a385c1bc4319a33204b40958cd48387148430341939c8e127a077c0a715a500363b2800d236a3ea427885191e161c4c33f85390bbe03bc36d839907de1b4c24f40ef8eca00348da91e2801b1d940068155047e16bc0e185ab063203bc1ad877b03261224379849f0e0e10341cd8f9c83270d1c0d4831d06f2078c04f836f1f3a01b40c9435b868e06a411f831d1556103c003916507360fc40c9913c86331d940aa82bb039e1ca452482c98c16294a15dc72912f108de32983e30c19073e39489fa83871d94006823f02aa0c7428681cf16b602dc8f186350106) (ReplayFast.packedGroup 6 0x160c35c90d11fcd0b2e1a582ca912b20042cb8718912735dc0918cae912310fc2d583e90df63e948ef488f8b5610fc2c28583081a149a306c5bd20b61832445c6ff052d17f644585fc8ae715cc842488d8e4a2ce2294c5291c1a0494713488ba3d6011c813469d8d3a38f40918cfa8d3b04940968ce28af315e472d81231a3915e6092812d19d915c62bc85710ae6392c0928e9c8af31a742bc8e4d024a3a7a34ece69024a3b3a1dbcd9b1b1e36646ce8da3076e367a15bc7151e760adc34e40e3892e038c70448498652466a311c62310912226410822b103d1fd63fa8ec5079a3b1a3fac3c707823b4a311c72b0fe9186e74781e88c2b3f9430a8ee10c463b7230acfe50c2a186c76d46158c2a3f92443ce5d0246347a440c72b1745181e30383cf079a0ed469d46078c0e0f4c1de8ef88c2722043094885887616ca2cac5951da121b617c914885173a0c145855d10d90ffe7648ed507fe3682441c45d01fa26d2440c2db05a6285a43fc72b13a916662b085988be717cc56841cf839e0efa43ec44f02223fec7a486cb08ea148c1c4487b889e115c07c46a986961aa2028c4e900a121e602190a090ef47c41e483bd1d5d21d68d583bd07a63ada356c4910d5a13723a1ce730e8514c63c985308f0b140c2e84647904208f43ad456982aa1f1a215c569025a04ac669437b81fe04044cd424b8612000c14141b582b60c7c2788f3b0bb60dec00781b504950dee18f84f11e76039c38a86670b960b340aa87c71046208440c881f2372026c115837a84970d6418f84f11e76172c37f8155061a092c3e388231042206440f81310686026c18a822b0f09102601b80f1167e046400780f9063e13c453d880f0c8e1d6c79d87150bb610ac20488208c8f13c418f875b03fe3cec38a80810c8e046453d8083001e019c3f083e890e709341688fa70ed21e64135c0e909e20c7c0ff87150cce09ac18a881e90e32084054880a908f204416888008eef211c16d82d90eed211e42382d701e220f2437c5570aba1952436c0470719170e40e872510250bee17d917c801b00342e14593801a164a435c00d2169042e006810a90d3003455f43b9801a0ee2433c00d221d21960068b7890c700345c44861801a2ad242fc00d15c121760068b1290b700345844859801a2c9242bc00d16d5214e0068b1c90a300345a4484f801a2b52426c00d131d212e00689d0909300345964847801a2d62422c00d1501210e0068aee9083003457b483f801a2b9241ec00d15f920ee0068a86907300345574835801a2a7a419c00d152120c60068aa4904f00345564823801a2812410c00d13e9207e00689e4903b0034535481b801a295a40cc00d1485205e0068a34902700345344811801a2c62405c00d149920260068acc900f003456d4803801a26fa400c00d15e51fee0068b9c8feb00345ba47f3a21a0e6c1f447ef80e2018c1f64745820a3c8214bc2970e891fb60d4918f1e4d1fa624d909509391f964d58727134d14e65aa872716a106fe3808703077d06f62748538810b0be404241bb844e06ec0de81bf1afd1dce1188628856b1dcc15a8b5c8fbf119c04680a08fbb14641f747d7801a449a3e9cd0f1d4a03246c847cb8186379a121c00d04851f1e006897288a70a3422947c5801a46ba3dfc00d14491eee006873116e51ee639080c5019a33123d1d0ff077d1e7627881ff801a07fa3cac18d14351d163a2872b0e4e2d723a2cbc10e6a2d8239ec7250e6228aa14bc7450e7a0a5a3a2ca6f0e8a28aa3b9c23504622ac21d2c4f11f523c2c80384cf0ee507fe1d281fe8f1300348ba40f1801a03c23bbc00d01e22b923b9cfb108791dbe1158a8a8ecb00345094679801a19e23afc22d06663c44881475b801a07fa0d3c315034d09560d48323004209540f041cf885635c20e4c733039e410c0ca8197001219d40cf81c8876306a41a5866b08c6073e11d81a9069619ac3998197039e11b40f14239835208e41d847238e4602a405289c48e83018c08947378cd610f2399c23b1e6900fe2ff803e8e5f0bec8f046378702443229ace8d0a6906861a581a08bf70ca43d144bb897617ea318c6370c6112e65b784b88e530c845ad4719801a2aca36fc3070f7119ce1a58672895b1b7c07c42b78e020ada018c03109591b4e03586d28e2f162482647079caa120c75a46f59cda120c77d45c980761722369d06f207a16041f84285a0de0a1481e46bd80d24462310c16d035e1882358d05b0c951a3646f800e89bf0d2c0ca843a850b162c24f419182aa1b220c6c4df03220a140c646699d0619a2343cf5d209919b611889e68cd3011c14544098c021022322c3f10eb2203a30fc5250a421b12309c717145107ce1d486fa83e31ac46dd41ef826203f40f7813f03e607c43ce431b866a0c6a305c2fb2149143630587730a19182e1e083cd079e34ba303cd45077634e22fdc4b7095e2e9a2f6d12923b917ae0388112898b1314706812319a9179e2c183be8a6b39cc29a42cf8bce1a5416745c7896a3d7a2a5c2fb0a9502ae28280aa8b8728141268a1286c70d8c7e045bb884a087a237c2d71e3a10da165d05d0595010619684f11ede0102164c7990e920694164425786020c1c12b846e85930cac164455989ce11da171c2e3173d153e2d285e30ca91526343843c89ef13dc1d045439ce6))) (q (q (ReplayFast.packedGroup 6 0x3ea2148d14b11bd05961f6816503a106360c681d084d70dd40e84245864a100a121c5071e5e0ba20e8c24303a2286a121c15b102d07d6151899883a31cac51d81f503a21cc451c41f586a2188c3ad801d0f75074639a801d06cd069e265907482cf141c0fa401f874214b4295801e81a734342428ce4805f1d44894401f874600440098348803b0074382860f003e00543c9815b05c90076382860f003e00543c9801d087e034c785844702ae1464321815b0df61acc2c481730106063401740d38d16453c32186fc805f0a4450d8a01081e25aa00ec7050c1e007c00a815b003e1c14307801503aa00bc44880831c4a1e4c00e8173088e069c2cf83a30ca61bec28682270d420a443ca8167140100be382860f003e00540ea84e90a2a142408a84d101a600bc3f08047201a464c3e491c881a7428c12280830dfa1a2c2b6402f823a10ac22e84271105007e12180d31e1617842ed84610bca0bc400e86ff065a3ea4223867f0b3e069c00f800f23a21bec7ce802f03a20e4c2c381130d510746223801d0b3e3c2c2f085db08c21bfc19680d305e2179400f800f0df600bc2c784e9099e069c53d815b13b209043298575098a14447b883a2805f065c0e88054803f034c00f82f11e1617842ed8447133217940d38fa90cfe0cb41218461003a1bfc059802f032e0e4c2c38fe70d5100be12182f11e16179406984470b3e069c00f899909d23ea4059832d14f604d4017815b003a2764120857504d61dfc03c916284d7103451789dd06ee27ba121c15701a73c2c06982e10bc2176c2308563236d034e78585e5103e3c2c2f282f10b963f247d486670f7e1f1440c83370462026c06988410f121eb40eb835481a708c421b87ad04620b5c069867c845335942418d5a803b102400e41d78f7e0b5c411401d8e0a183c1148015003e09ac78585e10bca176c31d8e73003a11848db86f3074a090c0eb881684d71c143078229002a007c13584bb0eb20fa48e48f0a8977161422344b98bda443200ec7050c1e08a400a85db0a5e118400e446f81323eda114c40904d6075471285f108de3afc25c8fa9074a056c27485150a12181c20689ef145e27741148a1a8973020c237cf0b1f521a2c33f888f087910364d78983135a165c4bd44098b3e111a1dbce0d1c2203146d7426b8c723c2a0ebc26b03ad0e9634485d887270d2c0ea86191e16069c2238639032e43e410f436786a23f245b684a902e60d0622181d486430b9437d42e9892e1d3483d429185222bfc0ad885a85230ba4148899285d3055c42d429186420ba414843218e6a2c2a174c85b1c4a2c14583877315090a463958b0c850f44442678467204d0a161c48d25070d09d603d808300ce0fa2135c3af07763ac2044c089104107de70b80848313183c3ad41618e4a1cb400a414f80da42da074c8330e62209a05cc0850435028e2a784630ea9005640e814f0146058427881ff0f7e1d6c05c80f10f8a0cdc00a80e9049a07dc04b800f01ce06220fbc4370f621d84067812903130a4423740e98e62216200ac337086e1eb416b8f0b1f523f242e58667002a20ec42e86a310a500567d486671f920cdc21b87ad0f320054069c0e9103502e6078884510be0b4c85f87b10ec202e42238fc91086210428c809b0c3a12a4069859302e6107c7f64161903a053c083c79d04d9028e40e875b2296028a05cc0f10e1d028e40e814f01721d6c0408fa902ba03c430c80a3088e3f2417283b90a321bec359858902e61fd420684a910ad028e3ad810d0c3203c402080810eee0b9c05186790d7e3a1c76f8ed90a8e030c69480371d263a8402b8ee5050e1f9c1d581891da1028e3ad80f10146003c285875b0c323ea4040810700be07dc0b083a483ef477437f87de820f0cb437f810706ce07dc233410782c212e2051c50b01e20b9c3bb86191f52020419684f101461bfc09a8275020e12e46c2866f0d0a09ac4e48f2f208a462c2c480bf076d041e13a850b065a13c437f8107006e21ec1428fed208a09ac7f1849c850b21ec23882451fc6126a083c1cd07e6411423881071ef509ae285844f0e9a137424e84350296024e049830c81730574135826d077205cc07887bf066e1f141aa87ab0f361d9405c882284d7028c438834f232a357c0d2826b04db1f5c3df426b81e20b941dc8c490f7e0cdc3e28355001a3efa0d3c32d20ce193c346414f8ad21d6c846881d04da03c40a781a706ba09ac4218895108909ae1ae850504d646d4439884e84d71414168824d1f4e1da43cc91b502620d041358830834f2174430885f23721da43c3914b1e1620ec2e581a6829f09b4078850502620a147d38769029e201c41e834106ba209a0a7c14f0d4e1c643fb8800850b217443091b90eda1d5c3ea881084db03c409e8fa90e520b3411e834704da07b419086ff05d246d422386f10a3210243008393001e474446f81111e120c340d780b3043e41bc14287dd031a05fc42d81030b250e4e09e81350c9e26641c980b3043e41bc14284bb07de05fc434810310b50ba617487288f131f4404d84e31e0a2002387c789107d125619d8131092a069438748a3860e361a450c725104d227e11d8f44913b3d747af4883949603fc080899688bb220c22e8b1084cb1494132447d837e11f244dc82305b2204a44cc725107906ee0dd8e78912f) (ReplayFast.packedGroup 6 0x16ac21490c48003181c6658623044e151400085f30b561694193902d198d00063038ccd011a41bc323856f0c46183c11385450be60b94363825f0caa077c65f84870a8e1ffc3fe87750c1205e40ba80010456063a323ccc1018a342a149c293141a08d450a4623844e181c2a2813507fa188c172863b825610aa311c2270be618768a8853c82db089c1a7816d02a645a428485f581e217d2207c40f19dd181e1138075018203342a28129026a36da2fac3b905ca10aa2f9c2eb0c2610aa2f6cdfd0906370a2f3cd4f078e34da2f0c5e1018217841de80c71ac902e614c81a9017117862f080bd0bcb33241d78cc68bc332c41d78cb28bb71cc453645958e56294a2b4c72b12f115262b482350a9115a650f80a712d1152652780a712e915066b183c71ad101462a480508a73198435d450d87760ebc77a44c1898208c41168a7889832a3c1158aba845f1d2c1174233898208cc11a89da898319b451343fb8d4a1aac50b43779a860ebc69b435f8086059219fc01d04eb1cac52e423f944208d452c423d834e0a7a0c0c541090616520a3c5390e6a14320a2c80522d104fe4378f30824f10fc0ea411b84ea0ba2058c3750fc20ba2054c11501323f9c1fd40a586ee08fc0aa815b0c8e03c43e380a511360074058881e814b056c11f8155024e1f1c113823d06ee191c1af80a9028a02dc052833f026203c46b08135023236d4662811b027e207c41181470ed1051611f809b1069049e113823f06ee05540ad8647015220d40ad8647047e0554078835f0ad202941bb823d013605147f9818109821df48df8ca51ab2049c6b0414586ee026c0ad8647047e05541af8569014a08f40a285db016e3572058c0b11039176e7f08135023236c40938cbe828b373c7f08d7e81531f1c0548427067e140c0a2809b103d0dde51e85db047e089c4ef881906ee05644b645db82b6191a2ecc6fd0df616ec32945bd8aea464c31585bd0b76467a2e8c07b210e203c34d45bb8cb2179a29bc5830a6d16ce1819029010915ce3e1821e8a2f0cac33b90f689db369c2418d7888eb35d42418d928757141c23a8e08845f289c11789ec83ef0c0c17c81f6872f0eac1cb439587560e521e4c3ab0a2d07461e481d087970f2c0e843c7878e0742219c43303a110a621481d0884310840e844bf897e07421e2c3c503a10f0e1e181d0879f0f3c0e844af895e07421dec3bd03a10eee1dd81d0876b0ed40e843af875e07421d6c3ad03a10f4e1e981d087a30f440e843cd879a0742051c23b014506ae18581aa80bb08ec02e40e38a0e038a1b3ce8d0e850ce627683668497015c2b941ef85fe092a028c05101e1057e19c81ee8287057c0a1459986021b7a02ec34b00b912ce0df84b28b2f1c945a145938e621cac5c8458f8e621cac5d2456d85ae0b4c4fe4563a06e42c4174450d8e562ee2271c173236a034223ac4e70c0a113c813858908ea3d7c0038e22896f074443b8e4310e90f066f48dbc864f0f040e84295852a221a164d003089e0dba09ec4b703a1043e14b813d22be1da43e887710a0a0c9c3ad84e902621fc479d8bad0b962e3425484e3176e141c28a841f1742043c83e413d940e0cec5ae915f0ece1eac21b822705a6040c5db875b0a0e14142e886a10ed20c3c12684e90dfe0a3c098813d056a108c1648499093a177c03886cb0221142e0b98f8f01a112ee24184811cb1117672984851d7111460d4831d068e0c32218c43109b9111e3f083ee80f301e40e844039cbe048c690437588060dd2139c32504e604ea215c7b90e421f2c687440f818a32f2082c1050fa5103618c8409020b04148e544098812033406387ae881304ac66d80cb194d100e092842a815f2724057913b1ac1100611891cc87fb335466d80c519750fce0168ce887db1cc44f443a593be08c450e43a3944e28744b48699143d0e4e6da811f1b7d0e462fa85f286eb10ac08f812319ad0d9e3428450852b04b414a42f185e2047c0948cee8693337c08f8cf485e338440918cda85d314341f981d0859712a451042bb8802450214ac12519dd0a467ca85990711084e1c881d0839f21bc1c641b3897a3d020b6c34f0ef6357a0a8c85905a220f20a6cda501963b62082c0cd018e3672074c73d14521cac53840af818602fc657408d87e2181c0e8404180e242da011c01d01e2008c04680410c320bb43bb886b01d2026c056c3ff1b320ff46ce408d81e200743bb886b01d2026c046808105da1b8c409408d8bc20cb427887050c1e00541a6801d01e21bfc056814d052a02341868299035e151401b8104815b0cb4382860f002a0d340a480ad0426065c39b404181e2010400e877702d902b60a680ad015e1c143078015069a00743bb80f109e2010400782bb02a210d47d48fb1200e10f40b6c81f05da06ea0a6c7050c1e00541a6801d01e2054c264832d011a16ec165408d8eee065453d826d05da1a5a011c7050c1e005428c829105d202340a6809d0045053614882e9011a010c382860f002a0d3407886c3014247448ca808b02fe3ea419687050c1e0054335801d10d614642b0816d05e205340cb8463087a06cc0e7416d803a40240b6814c85e31c143078015003a16ca0a6c4b1104e201c2cb87fa811b010c28c87050c1e005437f8105011a3ea40a6846685d30ba428c42918a320a44174c00f08e2)) (q (ReplayFast.packedGroup 6 0xb44126860f002a0c5c0b6810702aa03c41138865100605ac40484e5068e12543cb882b04d238847a6816f0b9620d404f81e482db10fc0bc816d101505e621f876482db041c0b6843f01e2210c307801502aa21342818fa70ed21f4488388450eda1d5c08e87d50e3205d61a3823882db10fc30780150ce2199c083815502da16ac37986a10f0a1f1a0b6c43f102505ae4088801108e093418b815e823b17c421f841f024204720a6c379013f0c7c0bb81a9013e11440f181870b3214946c5411d887e04743e341219016048440c4149903a20644058671055104b642588630ff604861fa8120823b055408e41279016441c40c411d8c7210fc08e41218a02029c41b80e0823b3c2c3644107887e041a07bc34b03524592075c50701ed013e08e896501d6276c0278a1f01c21da43e89107074903ae395804f846603ac118804e81d70474119826d13b2000411380eb06962884515801d0fe20bb41968fa91e161a543428463087a065c10f821d03420c1c45188970d720264361910481d7116c119826d14560b2c0b981270279013e4f5801d07d9008687883b08003090c0008107087e08bc11981a9044e013c0108509090d0086075802105d645440838243000210fc29e40218002107c1218107087e008404b81750a9204b409a8120825b01d402d41218002090c083843f046603ac1918021009e08bc0d482270a260dd46af83010506077c79d853c81d7008402782430002041c21f822f046606a411382e5031e144409a84870a9236d41c9812922ee3312010c04f04860004083843f045e08cc0d4822700420b940c78511090e15243d38329220a45a401c81f68043090c0008107087e08bc11981a9044e0c8c06d81e1033e05ec12b80210a9213ac0b5910522123ea413c80eb047e0a2c3f681c30bd2087c04a916700de1e9c096816c809f090c0008107087e0eb40a482430002041c21f822f046606a411381571bc63e148cb880f050e090c0008107087e08bc11981a9044e378c40781571f0a465c275832303da05ac0f081e7033e44242888fa900063a0c139908f0bd208fc10b85330b7e137422c847f029a184c37e83db0af215c402783970f9a1e0c090816d82da049467b4121818e04842328d7282db049422f8cea829b224c0638d268293090c0008107087e08bc11981a9044e04747c48f85232e203c19482871c3104760ab8107820e1b22000c00110ce09b40d4811d02da057208ec0010bea05341c581490ef604d408e414d80020ee41368867044e053440785f5020905360d483b90012001c7c48289101a0ca40f040018486089c0008b3f098e05cc8b6826b00f64104004803d029a05e47bc8f89069e10cc11981a904aa1a1c172818f0eb2060415087c31e6910ce2d586250ae905e6263800104d641040a69059101a01ec59f916d08663e0c424816905ca05e2219c2270a12054c17c8303069e07844ec426b80022cfc263916d02e6090c003806100ce09ac17282eb0812187c37781a70c4e10a686d838c8813097c06282938dea12142408e6684bf097c24284811b8109ae000806500ce018459f84c722da05cc1218227052605e4135822f043e06a43e1816d0a9205d407f859c8527131c0b98613052500062638000867f1d44377904d01190006113824300020cfc17584090b5615d40a7808c88130cfc1d6c2eb0c3a0b9219fc00102921dec14a42938d7e0fec6fc80c51db1053630982eb02e61afc1fd814c84bf37fc2418dc88293107c000825f02910a1e09a83748293089c20f81050772000406580cd0486184c0bc826b0da632ac1498ca902921022135c5ab0aea464c37d854f07c616ea0bcc243044e27640bc82328293052439d425f826a17ca121c22701060a1c03c82430002097c13581051a3e3a3468d83c3075a348471c8d1c84d70cfc219826a867f287409e833e84d7020c12182eb04be089c25a82eb05ca454403c826b1a5a150c29e433f85d6097c19f823e84bf097c21485f581e20b92214c24300f20a1c0418d1f086610a443245f38ef60dd212fc243095e074c0b9424384860bac12f82e510aa0d4a2b6c72b149112d625a823e84bf090c175813d047e0cfc12f4243827a12fc221824314b612d600e827584ea2882164c37d0c7a087a121c4410106144c14384bf095e05cc2218227089e0b2486e84b50bfa47ac3e485250aae090c32644b581060b2403c8227096a15842f944b59a360ebc1e38d1d1a420df425a9034859301e428885130ada1a3c2f98d1b078e348437582c88be71444289807917a20e248168047000e32bc1d5887d017a05243d3456d8dfa3c4c3e091ea890f0d3c6af81528513041412a82e4850f184c0c783b9059a0a1c34984870f420a243e086fc890f47ac1a9c4af02e50a1e1a9825f827a28820c7c56d141a0b444ff4179803a15d42d59193097a18ac2ff8f1b1f4a1b44252878a82eb25a411a897480030004311860f044e17cc36381750caa089c06287130a8a181c04682e920de407432383c91f8a3ff20bac623044e17cc2d581750c46089c2f9801d095e131c0684175844e17d2000c227000210ac1dc860702ea333411380010856332c5e386230c1e15141e686e9011a0ba41e4906f0ffa191c304856f1b72103c09a81570be604543158507050d05d611380010856181c66586230be6) (ReplayFast.packedGroup 6 0x9a40368535047608942218d0905d1050e0e187e4827708ec29e412f80a605cc19481a9069619ac09780a3001a12ba097c0530a7904b61f7818c824f121408f8ce0823b08740a7821a82071bcc35a81028217154c29d40c783520d2c194866b00a604d4063853c820f164414086fc82073d841d3818c81e306a470b8f2681cf110c0eb40c78e66118c2f182ee810b001419484eb0a0e21ec36b861a80a7056c00240238046041c7574023820e074468940179822157a00ac0072141001600288130e4a005440e4005800a1d6c0ae80a50ad61d92002c1910f8e202c19d910b0eb61da43e8801d000a047200ac07702b90016002875b02860572002c0c70eb605740528155000a02142ee85e30912005400685ab0df6194c3798359002e0efc29787910399005e29687010cba1c2a00ac0050eb60214244815d01e2029400b86f30eb6057405280f1000a021400b80830bc6183c00a870500461e2c31a816b07120ba2011c15d0eb602940788005010a005c041868106ce008c17440178106122400b8155063a167c28d863108da014c1b0830301ce07842c8840c81cf04d405b863b07f9014e22a80830de2014c332830705f61ea409a847902d90216002815d0eb60c7407880a5010a039c2cf85a50dde1bc42d88307035a1b32029cf3f1c6e437c029813a81cf05743ad80a501cd02160ae831d01e21d6c05283611482021471b80e780461952002c15d0eb602940bf8005095e036600680d8800b05740aa87c70eb605740aa810b022a049c00680f1014a005c0968bb5063a052400285ab0ca617c42e5817f01ce04d41db834321c21da4416810305c6217a081c75b0c1e005418b82670e1a139440c40e782fe13fc3ad815d014a005c0aa810b022a049c096831d01e216cc1b082cd068604bc073813b09de12a4434810310a505267d6838b03c104b600685ab0ca60b640a783f0824f12bc0bf40c784d605840ae875b0c1e005407881911132093400b80c7036e0d4442587fb10c60d0c28280fd22be029c21381410ed604b48b9879f0a7e0a6a066c6270df5031e093815105aa217a00bc017018e056c07881551f1202dc1ad81351c760332063c07702b603c4411814d018e0c7c4058819084e45ec0a441ff80da3d9200bc15b00f21d6c052800d002d031e0ad814d018d033603c814d03fe00343ad40c782d6005c3bd81ff026a033487480c7024635e2066c0c9019a35520ffc07505e20334262401780ea151409a8017018603340948db2836b4744088416b80461d6a03bc1ff02b603c43ad831f0e0a05ac785814d068a0d840da84f10e2a156c37f8673034a172c0aa87c71032202c411842700ed0b662078ce683ff13c40ad81fe80af015c80f42d19caa18b472b42cb96762144165815712dd0b2e59888511c4a1a645a542c380f2438a15dc457053d0ac61958e751e7619dc32c86d88553164c4468b3685430e443d2428b8562450a144c3cf076a0c9c6954283895225ba13cc3e30bb109ce0ad802284db0b4c16d8b1a84d7058442c426983521b5410d415d8486057212ecc330119095e334838c84ab11ac6ec4093812610c2128c4bb08b9093e06a87630fa9090e0ab81918eb6055c0aa87bf0322207400e8731102506463828157032108fe200876e84730024227887b064a07d2119c2f91aa5085e39287228423084469683bd1dcd08460e8821083ef0744667417582ea2a2a0b6ce4302da07dc1788d2d089208461d78d3883ef0ed41938d2b19b2112408f8cea83db1e0423481e78a42077e24580111ebd075e0ef81d7078a0f0c69041df9d8a347c1e58ed283af346c1e88ec683930c3c18d41c7875230cc16141c38e6a21fa0d0c9690e6a25d20cfc5210b5218da0c5c881168105f60be83bb07a634f20c4c50720de11ec14f417d9a9a0ef477e417b82f634c41e38d4c82f707441e98ef28127024c26e417982f234f41d78d3082f307441de8eea82eb1cc454d416f87f6197a056c3ff057602b20b6c12903a20f4c1e78e2f1c8638d20b5c1890029057e006911c829b02943ad412785b20542090c1a906963c6412e4107877a0ebc688409f85f240c2043c411082637da011c441001b008c043835d087e00342e14087887e021c01181550f8e20644058629103d003621f80f100460294307801d02aa0c7c2b58015020e0d1c5ad809f059a208c3e3811d001a1d9418b84950f9d041e20f881910161f1c0558820813f055404f86390299008e21f87bf0046452c7fb40238242041c21f80f1010e049c00e82ed02ba008c09a81190631049e21f86c8824310fc3df86191fed041e21f880b087e206421f80f103ae021c3df882310420c3c19983550f561f643ea408988da1e8a043c107044e022421f826d02fa208c1a28889083e055418f87c70ad60d840a486ff1f523c2c2ad85cb0ce6069403bc131103e20644058121062a026c1fa80e10bee029c2fc871d00b61da403b87870e92021c0e38251024d05260af81491025057e4508838823b207c40c880b220e2072083c089023a10fc0838867028716bc1ae85c2820f089c1088106824f093c0a1410786960ca40d481c8811310fc3b2843f01e20224411409f82aa05d2044c43f023a183c00a810702aa027c168824d062e1f1c07e8bbf0676057c3b4876b0fa21e7c093829b0316022440f409f887e)))) (q (q (q (ReplayFast.packedGroup 6 0x65c12c847d061a136483280e5105200cc6618184804f0b9408a8286800700a4029800300360ca400b81a9004e0d2c0cb8f5502e2018411d85fb052d009e014801b0652005c0d4903d0a5a009c1008135009500a6029800306520c241828135007d000e00284eb0652006c53d800b002e014c01482e5065206a402a8197026a06fc00181a9065201740f482f70aba156c0814029800a055c005801b1fce13ac1948a7b002e014c0d48039031e0d2c335819700520aac7aa817100c20824022810703d1011600281bd008a0efc04a80f3017101162a9855b0df100a61848003037e0b1401a80290652157414381e8807300140ab800b00363f9c194805302e6005c0d48c330302162c81e82ab18be120c614401b8036014c00b8195031e0b940cc806500de01cc009800b02e60ca4143818100c21b1478787010401006e0028053002e0654172806500de031a005c005002e014c19484eb001644144248e930036065403782e5050d006e00281710212115c0c4400b800a005c005800700e601bc43d829e80170014005801700a60ca40d4815702e2018411d8207013a006c07c85310109006e00281570652014c00b800b02e2018411d82070a0e00e404e81a901e601140f480dd0402006c26c87010312127424c878b055e042c37c40dd835207a401c823b06121c4412d8055032e145c05cc78b0ded02760028039007e1c4412d829d032e181407c80450a2e0a5a030c329035203c407985ce807f06a400d830d0006027201cc1a90b1640f415586b7000619d4445400b802e014c194800b0026115c06f80ed01ba00fc81e80610d6e00e204ec675052d01860028507093900fe00285070b1616342514039835240f41a5866b024211f444585e3047605da014cc330259005e0148017007100a6002809d02ae0ca40298017005202e408084eb0a0e145429e8005047610fc01f877b1f120dd403080fa807f001421f823b03520a6410f81e3193a00fa080c00502ae027402980b90052005c194811506ea04d41ba81070cea14f205cc09d00a60b92030c0050a2204d405c84f70ef6175c43d849c8097078402280f08073014c0744029800a0274029832902ae13ac0148039020208ec53d804b00c2019c0c782e5010605cc0c087c3027604bc72d413b867a1cd41bd412f8ae239247308dbf082e0e543e68783049504060028053013a00a419481a902ae0b940a285b3026a0004294404d80ce42da01cc005013a00a42758507009a00e443d849b0d5e1452026c01700a604ec0028329220a055c2758eab0a0e0274014801700a606a410f821b1cfe0c0418287b509ba019c3318455093e3cbc1728083000a08f41f3843f1e62068a014c00502ae45da00bc005013a055c00b8029009a001401b917700f6019c211829e809b001401b805305ce166c0ab807b00ce039a014c00500520274029801705ce166c0ab804d01cd03ee002850705760dd470480f881cf05cc08a86bf030101360028e250a0e01340ce84230931013600285070dfe13ac0968519092e47b435680111ea500a6002809d00a6005c173859b0652389437f8157036e13ac1c780e7009a1464250838107aa00a4283839b089e13747b280f701f63d2488284cf1cfe18545228a4f028225d207bc287015d00a6173859b02e6045435f816f0052100c2b78ea0809b0014073809d00a6005c173859b02ae06dc02685670a4215fc2c4839902e60454014c3750a3e100c34e83fb0a8e398c6948ea1020200a2026c00501ce0274029801705ce1bfc0ab84eb01ee141c1cd812f009a1b2c08882b0825f001428386ff09d60b3c2278339203213741df83f7086903de0028e25022a3d041ba80070c9e0b3c19c8187026a145a073c005013a014c00b82e70b36389407b812f0b5a039a097c00501ee0b9c2cd8e250afe039a07bc0050652146431a8290802f027400b8005037a16242bf80530641005e00281bd0a563f2428c84eb2166389404e805302ae005c096857d0db603dc1a0811481ef127c1a94017800a06f42958f0b1f92389404e80530652055c07b82e5010646742d18017220a1bec0ed857281ef00dc7e4806109e9027600281a902ae0d2c04e812f1f9206f428c80f7006e3e24112857b0b0a04b207bc005025e02740de8fc90a323c2c270834b065206a429886cf220a076c10e8f5d01ee15ec096412f800a0274270834b0352006c194812f029244140b8806904c2076c7854149800a0d2c0d4809d003604bc15c84e11c4a0ca42758149080e0d8c2bf82250ff2125c15b4149800a04bc04e805309c206a41a583290cd6055c0a48635059e061c0028f771c4a04d428b8005029a110c73a8447073217aa0a6c00505d2023414881cd0bd50526002832909d60ada097c005013a0d2c19481a909d604bc42480f3056d04be002809d1c4a014c17682c70a1e061419486ff03520d2c335828f02ae06dc0978121059e061c0a485170ace160c373822502e6203c0d080ff1c92397c6748e3d0a8e00a20a4c135025f001404e805305da0b1c0d4834b065213ac097880f084a0892097c005018f0ca41439104813b00141a58053065206a427580c7220a212404e812f05da052411d821b07161d14143414980a60a5c097c005018e0ca4882809d09d621241a581a9025e141c08487390d6e127c3a6839b00ce) (ReplayFast.packedGroup 6 0x47743f584a500be0f8a051c40904a1017e05282e4805f16ac00e800d0a5a1804017403d8b56007400682e907d24434026852d005f192c051905a802f16ac006818f005e149c05a8561002e023406980a5007a017c0aa83991f06052c172870904e212cc120403d801a00bc081803c80bf045c08a80b9010a017201ec01d0b5600340c7802f016a005c04680d30a4e158401e805f2252011c1c1852d01ca1a7a069c5ab001a1e3c0af403d805e149c05a803d031d03060608485024a381a060ccf11b8a030c73540578182048c0698cf9197a15dc02b814e824704a40618dae8183048c093403d814a1fac17240178a4e1584006810b003a0f6401e80170172034402e8085022a02dc2048251014a064205ac18f0b56003417483e900ce02d42c280c12082416407282e4816b16ac00683e905d2019c0178527031e08dc7a080a502aa040c7c1824105ca052c384869104e212ca017c5ab001a00bc0aa86b3046e02947c180b505d20fa43f99041075220347bc8241232a122443640b5805e1acc2d5800d016a148c2ae81b8816b00bc00680271d0605542d586b3046e02947c1818f0dda1edc1c6808d016a011c1d49195237a0b92017c5ab001a187c3138193010a04043db802f0719064e807800d0b560304313861f031e1bb40858f8303221d44894838d206611da0c8c10b05ca436c3db418f8b5600348c986fb007e055430f900f0c4e09e40608241020f192c060810703b21f8406e417da3261bec35a84b881b7079406d90de8103118c0ac85810102087a0bdc15d10f202320bcc09d0fd105d6657878d0255056e38f80bf01923342028c6bf0b061aec33082c0800b0144002414f883e00fc0aa8053143e05fc07d8337029e056c8ed87690ece1e1c3d5873116fa1cac5d286ff22960cb47858aa10b96026c118831121d6088c0e2843703222b440d284fd15e9056e39882431385054639589c4829f03ec00e859481f7051c0a8817500ee053c07d8b990e62056c7e484a9172903ee0a3841f01f505d60a380770e6a053a0a8c42702a1052635b8102828f051c213814900a622040a741498872051e522842f0e4e2dfa092c7230e561d1a07fc14701fe050a012c243010601e425f8a29024a1bec09689691baa04ac01280fd0d6e2832095cceb078e33c2092c083097e28a41a986fb0dfa1adc6c283751ff6388a08fc6ff01d1041e70a82468183029432940ad815a05d2018c30504f6063a012ca2301fe25a200ac01502fa00540bc87c1004a00541de81291c610096018801502fa05e42ab8d3d1c86426c04a802501be120428540319a4600540be817902561f0466e4015802a0dcc0bd857f051a00540fb80310182110c32481d1196e02f468c40c1802a11240e88cf3026a047c66e4031864e07446a340158062049400a80f11de615fc1468dfb01820f3c77840c1888619240608eb281e3180c04e80f1021200240038f5f06e214841c28467020d04966488c730aae14ea00ac0311a6200546a6403187a634c45ed80311aa2158487383890012001c3018371029100c65ed8031004a124c2c487db01e23d7c00381088063195c36e8bdb0f42340c28e845b00623374301809d01e307b43a740c78b1e165c5a2407d895e03c4063812503263bfc1da850d00fa3c0a0c9c3bb078e0f347768efb00fb00f485c807d00c6127c06880390a1504960928d430776353a092c3bd07a63bfa063c0f1095e020c09280790bce064c0688173005601840638d852196338404c811f19f1064e03c8083013a03c45f085e703260254227874d09ba079c1b2419381e214742f34125824a3c0c1e98d4a824b0f341e78d4e81e3064c1318125032e03c2092c193032e0662078c1931a6e0c9c6a590b103260df4668813d089203c467c811f024a33846948f3f1a0e110c64e8f4f0c8619246ab81351a1a00940f2821f197207e40e08a788333074409184491cc9065e00a8193895e020c0c983bd06ee390c06f817e8327350c09481d11c661f04776419184da2d0c16a8b00831f0bb421d82ea831b05ac850808c831312c45a141878dfe13720bbcac1159e261c56c835715ad05be39889c282db2ae455e8ab707ea108410984fb083100ce0198eb103a2345a00ac0151ecd05ae0b480270c0505a6721838506d60e1c29090d70119059e04e80950cdd0586041815d85120842040c59f014a0204074415b948a109c5d04159877e118c2e4415782ae283201ac5b504fe00d40c941578e5628620aac09d00b905462178a44829f053c522842f165d053e21c842716810536505872b13fd04ee227813a8293027423340358aaa00d437b40059e7a00120a2c5bd0009050614f8004827742bc00240eb81d60012097c3ab000904862ac80048217069c0024109850a0012071c0e30009041e2fe80048207059c00241018aca001207dc1d5000903e620e800481e706f400240f18c0a0012072c1690009037e24b8004805700ac00240dda20a0012063cf93000902e67ef8004813b141c002409589ce0012042c509000901860ac800480bb1454002404b8a260012022c511000900fe2758004807313a4002403387a60f1c6884029a09a30cc10f402783a6001200dc57f08a5005e179800480171c0c37f819a80070014275815703520ca402980170016006c53d8003220a05c4013834b0cd6)) (q (ReplayFast.packedGroup 6 0x12dc096864301b6013a03ec04b00aa031402d806b0d7a025c006821f0b8e04b432181fb01020be41a58233036a0372035c00d0c7a18042ea812c8097016c0628055001a0114025807d00d6028c31e86390c0204b47af83a11e9e058c008809f1d12037426e88df08aa000c8788158814701ac062807d098a025c02a80ab0103227c110901305fa028406e406b818a01f4262809700b6015400680810196028c7a7806b025a3e740f5864303ca013a065c0c500fa131402a80ab86960002051c21d0e660bf436180dc810300343a980a280fb03141ba809700b601540068649047604b47a7807d0d86175c06e80e50c16017a03ec00d018a016c324812d1e9e015411d864106ea01f43ed808111be037417c8f2480fb0034062807c812f031400680970156032c03ec64100f201f438d834881970314055804b1092013c26240ab9f12001c004805b018a015400680991ff604ec1a5804b109202ac2e3804f096d02ae04e800d0c9219040968f4f06e2123c8d68224814718f409640979f12016c0628055001a01bc04b83751ff60afc6ea812d193a192410f40979f12001c02d80c500aa02041598ffa810300340bc84d7091a11540968c9d0c8619243778081043e0a2c2db406f801a0d4a02dc00d06a6003402d81090086003402d8109001200fc02280c501ba039400782ff01e201a41c2852307f21374037849106ea028c176406f801a390c87386f301d101a62278617025e037c7fd80eb1fd5016e022803f001a015409b8d850e9e1e0440a844f01da148402d84dd060a0c2c034900309363d3c2eb8163044901a6185830500aa003404b806900de0894320821a812f113c7af811101d6047a02dc52109b6122c0ef9063002206bc70480e320420c3202ac05500b6014c4b3405b80a601540068079083e016c04b8747133e093c4c04097812e02ac3988778815700743958722812f016c02a800d00f2107c06a875d0fb2025c39889b90faa262204bc01d0eba1f6439589bb0faa262a02dc055134205bc02a801d02a101561398343001a02dc20f850500b601548a580970586287c11690bc812f452c3a3872b01dd015605b805b0a0a09cc1a1800d00f2107c04b83df05861d1c53b8ac90e56026c07780d7003a1d8402a87b121d5025e04b8a8d045a29da04bc23104562ae202dc00d00f2107c1a1915d015608c4116805b14ea452c3958aca80b7003403c841f04e60d0c8ae80ab046208b4885876d0eae029c02d80970a0a0fd420c838f042605fc06580cf001e034a067c231045a01e401f8137019e179421680d38e5629f2067c167027a1302065c227001a0ca406e87e301061782055c2730686442c3b68757001a01e420f80a700b6025c8ae82270ee21414098803f0196452c19480dd008a033c05583f5158a05b420c82f5071e112c24d81ab202a1ea42f240cf84e62872065c7bd015608fa062c00d0105030610b873100ee1d1a05cc4af017a05ca058c2e902d60232056c09d06a5029604e80d081471adc172408983ca06ec0564075a0b6422435d40579f06055202ac77905b61d1a01ec4151be100ee20884171be5009e59f8740802f005c01380a505c203648c9855b0289009e00b800d021602e40138101033e07c426984d50076464c2938121055a0a9c2308089026e171201dc00d0202021400b8825004e138c0f8819f0b56007401d8463007a0ca431a811b0fc2037402a85370dda0f8c0d6822700ae02c403a8125012e02140a680cf0eba1d843b387b11ba225a419b843680af135415e82b90619015604283290b56003408d87e101ba135400b801d0d8e183c37d80a3039601541528085016e031417880c107921ff43048056818b021405b83d904be021409240a38b5602dc00680d3011a421c051403d803a090430680d8807700340808085104a134c0f88027033e16ac00e815f0c9602240628003022e00f401d91290fc208248f3837f0c160372062c2410c6a041c08d403b8b560074006834b0006045c894803b0ba209741124089801a16ac325815f0d6a118489480890b8202d4120834b044a3a4c12e40b9818a005c2d5801d001a02e429080cb2326149c16682df0d6e0acc15682a701a203847c1910d00ba21bc2ae84d5044e192c3858313063615a2070c5ab001a02140a987170c89032e05c8521048616ac0068f8302aa12e205cc0170b56007400680b91f060174065852d0d6a149c37d82df0d3d02e6006810b0b560074042834d204a017405c91290eb214b435a8c330a4e0db434f40b98172046a065c09d2259031600e800d007e0554068800d007e017427981550486005c2d5801d01c2031406540e193562d3459c8b450262038422690fc8197111427282430952268c59d80e103ba1da455d87d10006441c54740c585be05f205fcf8300b9005e0068017017b00fc0aa40b58e2e203c046402f8a8a00bc1ec80b509da031411440b5817a032c2f6402f8a8a0f643838475017e0f0200bc5ab001a005c01786270c3e042c05a8123097a44a42144123816a16ac0068017005e189c30f810b003a08ec08b8f1b0d8206fc3629129211202e41c6864b08ee083c10285b8822f180435840b58b56003400b802f0c3e007405a823b00be464c78d882f0d6102d62d5800d003a03641f180030bdd00be2d5800d0a4e1bec01e802f2252) (ReplayFast.packedGroup 6 0x2c00284bd002e0164027803d0022090c01780190062061401d872f23ce026403d842a8077017401e804f04860064018800302e600fc02f8185030100c612183251c8a3f9c05481ef1d2d00be02e800b000a12f400b8059009e09948048539037e00bc1928f19129d00be00b805d00b2002c00284bd20123ea429c86bb04ca013c01e801102e6000c0c2818300ea19440188fe9043208543358139005e0222018c243007e01748f381131fce20a404f90ec800b005c02c804f007a0044121805d001608ec018800505da061401d820b0032014404c811300f6474403e401986622212002c05d0476013c01e8243007e002c1928a7b0032001402fc11300673f9c876400584a6017416e800480330c941328019094e01842e680a120da0d7a00cc00900321882018c01700b2013c01e8011048601740058805040608248f38f9d110a00cc132805f05da09bc2dc8277221209f412b803102c9017e00b805d00163fa43a88538809f090c02f403d80ba002c17c8303060a0d2c27c861300020834107803a8023001c02c80170486017400580110476237c01e804f2212017c1768185032a22147608051007614e42d080b4809f00f40088017009e03a40328243100a017411d88df1f52003c0868f150b0e3b04040404f800e002c39f403d80ba004411d88df000e004c02c824323ce1d0401e40479f5203a201ec0170016023439f863f22120bb401e40118026016400b824300ba002c25e8087000202fc26a804f23ce1d0413080110e16237c023404f8486002c05f84d500ba00040ca85ff02e60074442853904ca16ec3858fa9009e022c3834011800e00b402e801700b200040ca80130022090c00591e70e821fbc04f85a70762024646f8544805b002c0e7400182e6090c1758613022a1afc0008ead005a3942043c05d21ca002c32884bd000e016400b8243007e042c02f873f032a460410e82fd036212ac8e0405984860162040c00b05d6184c01d407d801602ba030c03f0489017602e8085001603e40408061002e01f2040c0e900c3018402ec05d002e014c05b801d001603a4040914b010e109c52387311439022e21382a8810f27641208dea810303043bc405d80a60d4c0298059813a002c05f4047801644241768185020900ce06e80e505da152a00fc053003e090c0198173010200ac174801705e2011c09a805d01fe33bc6bc80bb0952370c02c833f08e21bca02ecfa90cf61bb47c2805d090a33bc6e180bb1af10206015801701f5016e04081728067090c02b401f8116052404582e10056005c0b9801f010a03e4043401f81160b84015801705be201401b80ff0286051c6e1801f00b6000c1248032811f013c001822e806f2cfc7e480371e1619ec08d9111001d022e029808b22a20b92045c10b017a0344029808b21b60b92045c02b002e0202043c101010312a402c40798d3e11640c3402b80a6020c015807d0101016602c873500f1020622180b08057020422186f10dde00ac085809d06de040a040c05300fb002c05c402b895e00aa03cc727169901be00e8a4e807b061401dc01d007a3b3401d8ed6807b021c01e8ece80471cb4011406b9f0e3d0a002c00501d100ae0b9802b01a1017e30982eb01cd017638f815b1ad6030c65c405b814e062a02ac3f31a51012e1f5815c80670b44319862f1cd5009616b81c880471cd4514401f8e461c9c2e9401d803a1b1c005803f00a605540b9873103110076528801d001600fc02e80a514a2006e00b84ae802b1f0406e400d8886002e121805300aa031402d800b0c92006c00f804e80170314006805500b6012c005801500f204b47a7803f00461904019806f013a13747c386fb0dc2009402f403397b20f1c5e94025891e21ec7c48f2c80470034062805b003e013c019401b801a3274324801b0045007e0258055003e000c09a8132803f002c025805b018a01540068643025a13dc3728002802b012c02d80c500aa003409a813700fa012c02a800b026e133426d84d709a600347a7806b03fe161c049834b1b5a0cbc10f82270532031400a813500b6022c00e841f00f204ac00f9033027a25bc07e915d1629007e012856d02ae0b4c0ba84051a35002e02a800d003e3d3c005806b03fe087c11385870532136c26984cd09ae012c20f81371e16024c063832f00f2457425f89d70e5626a2035c00d20f60044744401f8016133426b804b00b60314006812d0c8619240118135095e142c2f081410122386a005c00b007e047c02284dc8017002c025805b018a015400684cb09a2136409a813700d6193c0408f4f003e01b41cf8299000a005404582a9018e01e409e896f014e15042028cc6811700347a7864905910206006807c80d7012c09b813500b6031402a800d00d601f609686430c920bbc027802280d7012c02d80c500aa00347b4806b0c3203a2035c4d90996134400f80330b8e02cc11c8000801701ac02280950096016c0628055001a11cc09a80f509ba000c37f800b055201e400a8bd3080a2f12035c00d089e0d4a025c09700b6031402a800d009601ac03e8649047604b47a7855100e2123c7af809d0a5600fc04086c30986028426e808b060a0892040c03f01ba3d8c17c82fd230e089203ec055018a016c025806b012e003435e807d01663e747c2919723ce023c1a5813b113a))) (q (q (ReplayFast.packedGroup 5 0x2ca2018c00113a500be0008b5c805b0004503402b800a1372014c0011561009e0008a4480433c64001401f8002023a00ec00113cd006e01c90b2803300045134017800229b200ac01d1741004e01c83e48023196c12a400b80020922003c001093e040c1ed8034800b014c00280010046176c5134005813a021426484d1000a001c008802b002e002c0388fe708ee1a2c29e400b80160044022801e8023002c002809d002240dc03f83dd019900460058007000a07cc37e837508e20114174400b800e001404e84c909a215fc13190b107ae3d0400b83db08e601c4378800a800f001404e8019000e15fc13186f11e8201c40084007800a006404e81730036135426984c9002a01ac1d486ed0026001c03383750cf614f200ac0450042005404e8085004d008600c809d010a0114174802101324772010c045002900667d4809d02e6006c04e805a802302740b9801b008a002e07d8294800b01140088005013a41b404680370015001604e8173000a006c07d8292802b007c37d40119f52002e00580ac8013000429e4005813a021401380110012027404281150132005439f800523ba1bcc15986fc802b0044004804507d5002604e8085013211bc00480450095002683487b3001100460568fc90017005c29e400980561bf2002c3e11c85000602980050002020c121800b065a0c9400480b11ece0584257818d02d21f04034817280130004041803f001100160008083007e0014004c0070016063402581550ac500160008083001602c47b3816102f60052000c001000a005c00482ed00ba0bac038839d0736137c80480468003005c00482eb05da094c192805d000208ec0028243007e01647a08f4305ba00cc2f54009800a005c121800b0012015c02e834b186600448f380410b0e071a008cc3300ba0d2c4428fe90b1214e2004c00520de005c30982430016004400c80091f0a01b47ce9197052a224c02b81730d7e032402a4019848600fc02e800b100a019c53d82fd044a055402640118002001401f805d05f20834004806714f5002600b86130486002c02c811501ed0006002803f00ba00240088005002e0174038839d00e60e6c0148001069601444424011800a005c02e800b05d60d2c008806d00ce01cc1cd811d03520242008c00500ba00fc004c00b02aa06ca002c017048600fc02e8059007a0044027800500320bb41928a7b00123e7401d803100410026192800b097a00fc122910900120a8c016802f037d00ee00b801905da0c94002805d00b200f4027803f002229ec00582431f3a00c40508043009500c600584bd20260a8c0df813f005f169c0b2401980ba) (ReplayFast.packedGroup 4 0x8439a800080071bfc01a854d005600140088682800300248a88007005a090c7d48fc91e16199c2e582d70002000c026801d004a026c4b78337004d00060049151005a0b5c1878053000e11fc000875f0505002e01c8053012a09d42548007802600c400a8009008e003402981731f92454437f8243065a3ea400783e70de21bac00f800b000e0c6409a804b0d2e0b5c00d4027876610da007c00f00621cd4037400f802a0024029800f008e0e3c01891510486107c00d8043066a451405385030eda1d9c3ab87ab083210dc1fa8235004d006e39a802c801f002437f801500a605cc01c8029007601240098047001a3f248a884ad025a04640074013802a0024023800d00a605cc7e491510dfe00e400985df01e62e2c00d86db006e0da41cc802e8063090c0298044805f127c2568049001e04b40318170805300540048fc922a23c2c308840b1f6900260298008802b014c074807704860052010c735004d005637f8023006200bc00a91450eda1d5c3b080a70a06009c20d8041006600fc010803d03fa00a2026c23504620072025c77b1c3607d405b40499f921462002c00500f100060008176808f001407c404580020e8a021c00103410106000810e807f0004150403d80020ad201dc005130900de00286ca806b000402440338002)) (q (ReplayFast.packedGroup 1 0xc011400180321cc400040038d8e00060018001002d000e02980230003000400491510016014c003847f1f523f2478586890cfe000c25482ca8003) (ReplayFast.packedGroup 0 0x530002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27572 : (runProg 6 (evenMask 217) (s27572,get4 s27572 0) p27572).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h20 h44 h63 h64 h72 h76 h78 h80 h84 h102 h103 h108 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s27572 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3795,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1175,(R (R Z5342 u20 20) u84 84),Z1175,Z1175⟩,⟨Z1940,Z6128,Z1940,Z1940⟩,⟨Z2820,Z7146,Z2820,Z2820⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R Z4294 u20 20) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1353,Z5438,Z1353,Z1353⟩,⟨(R u44 Z2197 44),Z6588,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2975,Z7514,Z2975,Z2975⟩⟩,⟨⟨(R u12 Z522 12),Z4579,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1489 93),(R Z5655 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6798,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7789,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z930 u84 84),Z5224,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1752,(R Z5798 u102 102),Z1752,Z1752⟩,⟨(R u113 Z2605 113),Z6949,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3856,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1198,(R (R Z5366 u20 20) u84 84),Z1198,Z1198⟩,⟨Z2031,Z6216,Z2031,Z2031⟩,⟨(R u64 Z2851 64),Z7209,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4370,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1385,(R Z5485 u103 103),Z1385,Z1385⟩,⟨(R Z2240 u108 108),Z6696,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2999,Z7586,Z2999,Z2999⟩⟩,⟨⟨(R u12 Z573 12),(R Z4623 u103 103),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1530 93),Z5693,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2506 113),Z6833,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u63 Z3229 63)⟩,⟨⟨(R Z986 u84 84),(R Z5260 u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1812 u103 103),(R Z5832 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2660,Z6987,Z2660,Z2660⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4203,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R (R Z5384 u20 20) u84 84) u102 102),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),Z6432,(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨Z2876,Z7311,Z2876,Z2876⟩⟩,⟨⟨(R u8 Z359 8),Z4458,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1407,Z5538,Z1407,Z1407⟩,⟨(R u44 Z2263 44),Z6735,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3049,Z7680,Z3049,Z3049⟩⟩,⟨⟨(R Z746 u16 16),Z4668,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5728 u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2523 49),Z6853,(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R u64 Z3279 64)⟩,⟨⟨Z1114,(R Z5288 u103 103),Z1114,Z1114⟩,⟨(R u44 Z1829 44),Z5869,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2714 113),Z7059,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4247,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1315,(R (R Z5404 u20 20) u84 84),Z1315,Z1315⟩,⟨(R u44 Z2151 44),Z6504,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u113 Z2934 113),Z7349,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4538,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1446,Z5593,Z1446,Z1446⟩,⟨(R u45 Z2331 45),Z6762,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u44 Z3068 44),Z7723,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4723,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1654 u128 128),Z5750,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2556 113),Z6890,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3395⟩,⟨⟨Z1142,(R (R Z5320 u20 20) u84 84),Z1142,Z1142⟩,⟨Z1856,Z6024,Z1856,Z1856⟩,⟨Z2771,Z7095,Z2771,Z2771⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3813,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1180,(R (R Z5349 u20 20) u84 84),Z1180,Z1180⟩,⟨Z1946,Z6152,Z1946,Z1946⟩,⟨(R (R Z2837 u103 103) u127 127),Z7165,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4300 u20 20) u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1357,Z5452,Z1357,Z1357⟩,⟨Z2209,Z6612,Z2209,Z2209⟩,⟨Z2983,Z7523,Z2983,Z2983⟩⟩,⟨⟨Z554,(R (R Z4592 u102 102) u103 103),Z554,Z554⟩,⟨(R u93 Z1495 93),Z5667,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2412 109),Z6809,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u64 Z3173 64),Z7844,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z934,Z5232,Z934,Z934⟩,⟨(R Z1761 u102 102),(R Z5808 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2615 113),Z6954,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1203,(R (R Z5370 u20 20) u84 84),Z1203,Z1203⟩,⟨(R u8 Z2037 8),Z6252,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u64 Z2855 64),Z7230,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u8 Z310 8),(R Z4390 u103 103),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1391,Z5496,Z1391,Z1391⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6715,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨(R u63 Z3012 63),Z7638,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R Z4639 u103 103),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5702,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2510 113),Z6837,(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R u64 (R u63 Z3267 63) 64)⟩,⟨⟨(R u93 Z1070 93),Z5265,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1817 u103 103),Z5840,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2668,Z7012,Z2668,Z2668⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4216,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R (R Z5388 u20 20) u84 84) u102 102),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R (R Z2082 u72 72) u102 102),Z6449,(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨Z2885,Z7321,Z2885,Z2885⟩⟩,⟨⟨(R u8 Z366 8),(R Z4482 u103 103),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1411,(R (R Z5551 u102 102) u103 103),Z1411,Z1411⟩,⟨(R u109 Z2313 109),Z6739,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3053 64),Z7692,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u80 Z755 80),Z4686,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1582 93),Z5733,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2527 49),Z6859,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3317⟩,⟨⟨Z1122,Z5298,Z1122,Z1122⟩,⟨(R u44 Z1833 44),Z5964,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2731,Z7066,Z2731,Z2731⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4262 u20 20) u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1329,(R (R Z5409 u20 20) u84 84),Z1329,Z1329⟩,⟨Z2171,Z6524,Z2171,Z2171⟩,⟨Z2947,Z7366,Z2947,Z2947⟩⟩,⟨⟨(R u12 Z475 12),Z4544,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R (R Z1463 u76 76) u84 84),Z5612,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u109 Z2358 109),Z6768,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u44 Z3072 44),Z7735,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5197 u20 20) u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5765 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2576 49),Z6895,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3462⟩,⟨⟨Z1146,(R (R Z5324 u20 20) u84 84),Z1146,Z1146⟩,⟨(R Z1865 u108 108),Z6052,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2781 u102 102),Z7109,(R Z2781 u102 102),(R Z2781 u102 102)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3824,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1184,(R (R Z5357 u20 20) u84 84),Z1184,Z1184⟩,⟨Z1983,Z6180,Z1983,Z1983⟩,⟨Z2841,Z7180,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4308 u20 20) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1362,Z5459,Z1362,Z1362⟩,⟨Z2231,Z6656,Z2231,Z2231⟩,⟨Z2987,Z7541,Z2987,Z2987⟩⟩,⟨⟨(R Z559 u76 76),(R Z4606 u102 102),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1502 29),(R Z5674 u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u80 Z2470 80),Z6819,(R u80 Z2470 80),(R u80 Z2470 80)⟩,(R Z3205 u128 128)⟩,⟨⟨(R Z960 u20 20),Z5247,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1770,(R Z5814 u102 102),Z1770,Z1770⟩,⟨Z2628,Z6971,Z2628,Z2628⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3877,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u8 Z1215 8),(R (R Z5375 u20 20) u84 84),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2042,Z6284,Z2042,Z2042⟩,⟨Z2859,Z7260,Z2859,Z2859⟩⟩,⟨⟨(R Z347 u72 72),Z4414,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1395,Z5503,Z1395,Z1395⟩,⟨(R u44 (R u12 Z2252 12) 44),Z6721,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z3029,Z7646,Z3029,Z3029⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4654,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1554 29),(R Z5718 u102 102),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2514 113),Z6843,(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R u64 (R u63 Z3271 63) 64)⟩,⟨⟨(R u93 Z1083 93),Z5270,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1821,Z5853,Z1821,Z1821⟩,⟨(R Z2677 u84 84),Z7039,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4227,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1261 29),(R (R (R Z5394 u20 20) u84 84) u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2115 109),Z6464,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2890 u128 128),Z7332,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4515,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u12 Z1416 12),(R Z5563 u103 103),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2318 109),Z6746,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 Z3059 64),Z7703,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u80 Z759 80),Z4698,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1606,Z5739,Z1606,Z1606⟩,⟨(R u49 Z2532 49),Z6875,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3325⟩,⟨⟨Z1131,Z5304,Z1131,Z1131⟩,⟨Z1837,Z5988,Z1837,Z1837⟩,⟨Z2748,Z7085,Z2748,Z2748⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4273 u20 20) u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1337,(R (R Z5415 u20 20) u84 84),Z1337,Z1337⟩,⟨Z2182,Z6548,Z2182,Z2182⟩,⟨Z2959,Z7492,Z2959,Z2959⟩⟩,⟨⟨(R u78 Z502 78),(R Z4555 u102 102),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u29 Z1470 29),(R Z5626 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6773,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3093,Z7743,Z3093,Z3093⟩⟩,⟨⟨Z900,(R (R Z5202 u20 20) u84 84),Z900,Z900⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5772,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2587 49),Z6918,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3467⟩,⟨⟨Z1151,(R (R Z5333 u20 20) u84 84),Z1151,Z1151⟩,⟨(R Z1869 u108 108),Z6068,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2787,Z7119,Z2787,Z2787⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3847,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1193,(R (R Z5361 u20 20) u84 84),Z1193,Z1193⟩,⟨Z1999,Z6196,Z1999,Z1999⟩,⟨(R u64 Z2845 64),Z7204,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u8 Z251 8),Z4332,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1380,(R Z5474 u102 102),Z1380,Z1380⟩,⟨(R Z2236 u108 108),Z6676,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2993,Z7559,Z2993,Z2993⟩⟩,⟨⟨(R Z563 u76 76),(R Z4611 u102 102),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1509 29),(R Z5682 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2491 49),Z6824,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3209⟩,⟨⟨Z981,Z5253,Z981,Z981⟩,⟨Z1799,(R Z5824 u103 103),Z1799,Z1799⟩,⟨(R Z2652 u20 20),Z6982,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1229,(R (R Z5379 u20 20) u84 84),Z1229,Z1229⟩,⟨(R u8 Z2046 8),Z6412,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2869,Z7307,Z2869,Z2869⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4439 u103 103),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1402,(R Z5534 u103 103),Z1402,Z1402⟩,⟨(R u44 (R u12 Z2258 12) 44),Z6729,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z3045,Z7658,Z3045,Z3045⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4660,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u29 Z1564 29),(R Z5723 u102 102),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2518 113),Z6848,(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R u64 Z3275 64)⟩,⟨⟨Z1096,(R Z5282 u102 102),Z1096,Z1096⟩,⟨Z1825,Z5858,Z1825,Z1825⟩,⟨Z2681,Z7054,Z2681,Z2681⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4239,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1292 93),(R (R Z5399 u20 20) u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2133,Z6484,Z2133,Z2133⟩,⟨(R u113 Z2921 113),Z7341,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z406,Z4526,Z406,Z406⟩,⟨(R u12 Z1429 12),Z5573,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u109 Z2323 109),Z6754,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3063 64),Z7710,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u80 Z813 80),Z4710,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u80 Z1638 80),Z5744,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2552 113),Z6884,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3339⟩,⟨⟨Z1136,(R (R Z5313 u20 20) u84 84),Z1136,Z1136⟩,⟨Z1848,Z6008,Z1848,Z1848⟩,⟨Z2757,Z7090,Z2757,Z2757⟩,Z3680⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R (R (R Z4280 u20 20) u84 84) u102 102),(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1347,Z5424,Z1347,Z1347⟩,⟨(R Z2186 u108 108),Z6564,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2969,Z7501,Z2969,Z2969⟩⟩,⟨⟨(R Z509 u76 76),Z4563,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1484 93),Z5638,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2386 45),Z6777,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3102 u108 108),Z7770,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z5206 u20 20) u84 84),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1733,(R (R Z5791 u102 102) u103 103),Z1733,Z1733⟩,⟨(R u49 Z2591 49),Z6924,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3495⟩,⟨⟨Z1167,(R (R Z5337 u20 20) u84 84),Z1167,Z1167⟩,⟨(R (R Z1920 u102 102) u103 103),Z6088,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u63 Z2804 63),Z7126,(R u63 Z2804 63),(R u63 Z2804 63)⟩,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3799,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1177,(R (R Z5345 u20 20) u84 84),Z1177,Z1177⟩,⟨Z1941,Z6132,Z1941,Z1941⟩,⟨(R (R Z2834 u103 103) u127 127),Z7148,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z4295 u20 20) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1354,Z5441,Z1354,Z1354⟩,⟨(R u44 Z2198 44),Z6592,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2976,Z7516,Z2976,Z2976⟩⟩,⟨⟨Z531,Z4584,Z531,Z531⟩,⟨(R u93 Z1490 93),Z5660,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2397 45),Z6801,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7806,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z931 u84 84),Z5225,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1753,(R Z5802 u102 102),Z1753,Z1753⟩,⟨(R u113 Z2612 113),Z6950,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3857,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1199,(R (R Z5367 u20 20) u84 84),Z1199,Z1199⟩,⟨Z2032,Z6220,Z2032,Z2032⟩,⟨Z2852,Z7210,Z2852,Z2852⟩⟩,⟨⟨Z300,Z4374,Z300,Z300⟩,⟨Z1388,(R Z5486 u103 103),Z1388,Z1388⟩,⟨Z2241,Z6704,Z2241,Z2241⟩,⟨(R u63 Z3000 63),Z7625,(R u63 Z3000 63),(R u63 Z3000 63)⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R Z4627 u103 103),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u93 Z1531 93),Z5698,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2507 113),Z6834,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z988,Z5261,Z988,Z988⟩,⟨(R Z1813 u103 103),(R Z5833 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2662,Z6988,Z2662,Z2662⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4210,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R (R Z5385 u20 20) u84 84) u102 102),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),Z6436,(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,⟨Z2878,Z7312,Z2878,Z2878⟩⟩,⟨⟨(R u8 Z360 8),Z4462,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1408,Z5539,Z1408,Z1408⟩,⟨(R u45 Z2299 45),Z6736,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3050 u127 127),Z7688,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R Z747 u16 16),Z4676,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5729 u103 103),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2524 49),Z6854,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u64 Z3281 64)⟩,⟨⟨Z1116,(R Z5289 u103 103),Z1116,Z1116⟩,⟨Z1830,Z5922,Z1830,Z1830⟩,⟨(R u113 Z2719 113),Z7060,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4254 u20 20) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1321,(R (R Z5405 u20 20) u84 84),Z1321,Z1321⟩,⟨Z2156,Z6512,Z2156,Z2156⟩,⟨(R u113 Z2939 113),Z7351,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4539,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1452,Z5595,Z1452,Z1452⟩,⟨(R u45 Z2334 45),Z6765,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 (R u44 Z3069 44) 64),Z7725,(R u64 (R u44 Z3069 44) 64),(R u64 (R u44 Z3069 44) 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4724,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5753 u102 102) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2557 113),Z6891,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3399⟩,⟨⟨Z1143,(R (R Z5321 u20 20) u84 84),Z1143,Z1143⟩,⟨Z1857,Z6032,Z1857,Z1857⟩,⟨Z2773,Z7096,Z2773,Z2773⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3816,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1181,(R (R Z5350 u20 20) u84 84),Z1181,Z1181⟩,⟨Z1947,Z6156,Z1947,Z1947⟩,⟨(R (R Z2838 u103 103) u127 127),Z7174,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4302 u20 20) u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1358,(R Z5455 u102 102),Z1358,Z1358⟩,⟨Z2215,Z6616,Z2215,Z2215⟩,⟨Z2984,Z7531,Z2984,Z2984⟩⟩,⟨⟨Z555,(R Z4595 u102 102),Z555,Z555⟩,⟨(R u93 Z1497 93),Z5668,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2421 109),Z6810,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3176,Z7846,Z3176,Z3176⟩⟩,⟨⟨Z936,Z5233,Z936,Z936⟩,⟨Z1762,(R Z5809 u102 102),Z1762,Z1762⟩,⟨(R u113 Z2616 113),Z6955,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3873,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u8 Z1204 8),(R (R Z5371 u20 20) u84 84),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2038,Z6256,Z2038,Z2038⟩,⟨Z2856,Z7239,Z2856,Z2856⟩⟩,⟨⟨Z320,Z4402,Z320,Z320⟩,⟨Z1392,Z5499,Z1392,Z1392⟩,⟨(R u44 Z2247 44),Z6718,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u63 Z3018 63),Z7639,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R Z4642 u103 103),(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R u93 Z1535 93),Z5703,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2511 113),Z6839,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨(R u93 Z1076 93),Z5266,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1818,Z5844,Z1818,Z1818⟩,⟨Z2671,Z7014,Z2671,Z2671⟩,Z3614⟩⟩,⟨⟨⟨Z88,(R Z4219 u102 102),Z88,Z88⟩,⟨Z1254,(R (R (R Z5391 u20 20) u84 84) u103 103),Z1254,Z1254⟩,⟨Z2083,Z6452,Z2083,Z2083⟩,⟨(R Z2887 u128 128),Z7323,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u8 Z369 8),Z4494,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1412,(R Z5557 u102 102),Z1412,Z1412⟩,⟨(R u109 Z2314 109),Z6740,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3054,Z7693,Z3054,Z3054⟩⟩,⟨⟨(R u80 Z756 80),Z4687,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1590 93),Z5734,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2528 49),Z6861,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3318⟩,⟨⟨Z1124,Z5299,Z1124,Z1124⟩,⟨Z1834,Z5968,Z1834,Z1834⟩,⟨Z2734,Z7082,Z2734,Z2734⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4266 u20 20) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1330,(R (R Z5410 u20 20) u84 84),Z1330,Z1330⟩,⟨Z2172,Z6528,Z2172,Z2172⟩,⟨Z2952,Z7371,Z2952,Z2952⟩⟩,⟨⟨(R u78 Z491 78),Z4547,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R (R Z1464 u76 76) u84 84),(R Z5618 u102 102),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6769,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3080,Z7736,Z3080,Z3080⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5198 u20 20) u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5769,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2577 49),Z6899,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3463⟩,⟨⟨Z1147,(R (R Z5325 u20 20) u84 84),Z1147,Z1147⟩,⟨(R Z1866 u108 108),Z6056,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2782,Z7110,Z2782,Z2782⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1186,(R (R Z5358 u20 20) u84 84),Z1186,Z1186⟩,⟨Z1984,Z6184,Z1984,Z1984⟩,⟨(R u64 Z2842 64),Z7182,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u65 Z239 65),Z4314,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1368,Z5460,Z1368,Z1368⟩,⟨Z2232,Z6660,Z2232,Z2232⟩,⟨Z2988,Z7542,Z2988,Z2988⟩⟩,⟨⟨(R Z560 u76 76),(R Z4607 u102 102),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1504 29),(R Z5675 u102 102),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u80 Z2476 80),Z6820,(R u80 Z2476 80),(R u80 Z2476 80)⟩,(R Z3206 u128 128)⟩,⟨⟨Z962,Z5248,Z962,Z962⟩,⟨Z1786,(R Z5817 u103 103),Z1786,Z1786⟩,⟨Z2649,Z6973,Z2649,Z2649⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3878,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u8 Z1217 8),(R (R Z5376 u20 20) u84 84),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u8 Z2043 8),Z6372,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u64 Z2860 64),Z7263,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4422,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1396,Z5516,Z1396,Z1396⟩,⟨(R u44 Z2253 44),Z6722,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3033,Z7647,Z3033,Z3033⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4655,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1555 29),(R Z5719 u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2515 113),Z6844,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R u64 (R u63 Z3272 63) 64)⟩,⟨⟨(R u93 Z1088 93),(R Z5278 u102 102),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1822,Z5854,Z1822,Z1822⟩,⟨(R Z2678 u84 84),Z7041,(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4234,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1281 93),(R (R (R Z5395 u20 20) u84 84) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2116 109),Z6472,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2891 u128 128),Z7334,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z4519 u102 102),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u12 Z1419 12),(R Z5564 u103 103),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2319 109),Z6748,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u44 Z3060 44),Z7706,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R Z776 u77 77),Z4700,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u64 Z1624 64),Z5740,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2549 113),Z6876,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3328⟩,⟨⟨Z1132,Z5307,Z1132,Z1132⟩,⟨(R u44 Z1838 44),Z5992,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2749,Z7086,Z2749,Z2749⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4274 u20 20) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1341,Z5420,Z1341,Z1341⟩,⟨(R Z2183 u108 108),Z6552,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2962,Z7493,Z2962,Z2962⟩⟩,⟨⟨(R u78 Z503 78),(R Z4556 u102 102),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u29 Z1473 29),(R Z5627 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2382,Z6774,Z2382,Z2382⟩,⟨(R (R Z3099 u108 108) u128 128),Z7754,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨Z901,(R (R Z5203 u20 20) u84 84),Z901,Z901⟩,⟨Z1712,Z5780,Z1712,Z1712⟩,⟨(R u49 Z2588 49),Z6919,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3488⟩,⟨⟨Z1154,(R (R Z5334 u20 20) u84 84),Z1154,Z1154⟩,⟨(R Z1870 u108 108),Z6072,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u63 Z2795 63),Z7120,(R u63 Z2795 63),(R u63 Z2795 63)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3850,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1195,(R (R Z5363 u20 20) u84 84),Z1195,Z1195⟩,⟨Z2001,Z6200,Z2001,Z2001⟩,⟨Z2846,Z7205,Z2846,Z2846⟩⟩,⟨⟨(R u8 Z263 8),Z4350,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1381,(R Z5478 u102 102),Z1381,Z1381⟩,⟨(R Z2237 u108 108),Z6680,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2994,Z7567,Z2994,Z2994⟩⟩,⟨⟨(R u12 Z567 12),(R Z4612 u102 102),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1527 93),(R Z5684 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2492 49),Z6829,(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R u64 (R u63 Z3216 63) 64)⟩,⟨⟨(R Z983 u84 84),Z5254,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1800,(R Z5825 u103 103),Z1800,Z1800⟩,⟨(R Z2653 u20 20),Z6983,(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1231,(R (R Z5380 u20 20) u84 84),Z1231,Z1231⟩,⟨(R u8 Z2050 8),Z6416,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2870,Z7308,Z2870,Z2870⟩⟩,⟨⟨(R u8 Z354 8),Z4442,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1404,Z5535,Z1404,Z1404⟩,⟨(R u44 (R u12 Z2260 12) 44),Z6731,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨(R Z3046 u127 127),Z7661,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4662,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u29 Z1565 29),(R Z5725 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2519 113),Z6850,(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R u64 Z3276 64)⟩,⟨⟨Z1107,(R Z5283 u102 102),Z1107,Z1107⟩,⟨(R u44 Z1826 44),Z5863,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2682 49),Z7055,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4242,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1293 93),(R (R Z5400 u20 20) u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2136,Z6488,Z2136,Z2136⟩,⟨(R u113 Z2927 113),Z7344,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4527,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u12 Z1432 12),Z5578,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u109 Z2325 109),Z6756,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 (R u44 Z3064 44) 64),Z7718,(R u64 (R u44 Z3064 44) 64),(R u64 (R u44 Z3064 44) 64)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4714,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u80 Z1640 80),Z5745,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2553 113),Z6885,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3363⟩,⟨⟨Z1137,(R (R Z5316 u20 20) u84 84),Z1137,Z1137⟩,⟨Z1850,Z6012,Z1850,Z1850⟩,⟨Z2762,Z7091,Z2762,Z2762⟩,Z3682⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z4284 u20 20) u84 84) u103 103),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1348,Z5426,Z1348,Z1348⟩,⟨Z2187,Z6572,Z2187,Z2187⟩,⟨Z2970,Z7504,Z2970,Z2970⟩⟩,⟨⟨Z512,Z4568,Z512,Z512⟩,⟨(R u93 Z1485 93),Z5639,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2393 45),Z6795,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R (R Z3103 u108 108) u128 128),Z7774,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨Z926,Z5212,Z926,Z926⟩,⟨Z1734,(R (R Z5792 u102 102) u103 103),Z1734,Z1734⟩,⟨(R u113 Z2602 113),Z6946,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3496⟩,⟨⟨Z1169,(R (R Z5338 u20 20) u84 84),Z1169,Z1169⟩,⟨Z1930,Z6092,Z1930,Z1930⟩,⟨(R u63 Z2807 63),Z7132,(R u63 Z2807 63),(R u63 Z2807 63)⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3800,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1178,(R (R Z5347 u20 20) u84 84),Z1178,Z1178⟩,⟨Z1943,Z6136,Z1943,Z1943⟩,⟨(R Z2835 u127 127),Z7150,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4296 u20 20) u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1355,Z5444,Z1355,Z1355⟩,⟨(R u44 Z2199 44),Z6596,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2978,Z7517,Z2978,Z2978⟩⟩,⟨⟨Z550,(R (R Z4590 u102 102) u103 103),Z550,Z550⟩,⟨(R u93 Z1492 93),(R Z5663 u102 102),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6802,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3158,Z7810,Z3158,Z3158⟩⟩,⟨⟨(R Z932 u84 84),Z5230,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1759 u102 102),(R Z5803 u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2613 113),Z6951,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3527⟩⟩,⟨⟨⟨Z35,Z3861,Z35,Z35⟩,⟨Z1200,(R (R Z5368 u20 20) u84 84),Z1200,Z1200⟩,⟨Z2033,Z6224,Z2033,Z2033⟩,⟨Z2853,Z7212,Z2853,Z2853⟩⟩,⟨⟨(R u8 Z308 8),Z4378,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1389,Z5489,Z1389,Z1389⟩,⟨(R u44 Z2243 44),Z6713,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 Z3005 63),Z7635,(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),(R Z4634 u103 103),(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5699,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2508 113),Z6835,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u64 (R u63 Z3265 63) 64)⟩,⟨⟨Z1042,Z5262,Z1042,Z1042⟩,⟨(R Z1814 u103 103),(R Z5835 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2665,Z6990,Z2665,Z2665⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4211,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1251 u72 72),(R (R (R Z5386 u20 20) u84 84) u102 102),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u103 103),Z6440,(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R (R Z2080 u72 72) u102 102) u103 103)⟩,⟨Z2879,Z7314,Z2879,Z2879⟩⟩,⟨⟨(R u8 Z363 8),Z4470,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1409,Z5540,Z1409,Z1409⟩,⟨(R u45 Z2303 45),Z6737,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3051 u127 127),Z7689,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z748 u16 16),Z4677,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1580 93),(R Z5730 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2525 49),Z6857,(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R u64 Z3282 64)⟩,⟨⟨Z1119,(R Z5290 u103 103),Z1119,Z1119⟩,⟨Z1831,Z5956,Z1831,Z1831⟩,⟨(R u113 Z2720 113),Z7062,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4258 u20 20) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1322,(R (R Z5406 u20 20) u84 84),Z1322,Z1322⟩,⟨Z2161,Z6516,Z2161,Z2161⟩,⟨Z2942,Z7360,Z2942,Z2942⟩⟩,⟨⟨(R Z455 u77 77),Z4540,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5603,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2337 45),Z6766,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 Z3070 64),Z7728,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5193 u20 20) u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5761 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2558 113),Z6892,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3434⟩,⟨⟨Z1144,(R (R Z5322 u20 20) u84 84),Z1144,Z1144⟩,⟨Z1860,Z6036,Z1860,Z1860⟩,⟨Z2775,Z7099,Z2775,Z2775⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3821,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1182,(R (R Z5352 u20 20) u84 84),Z1182,Z1182⟩,⟨Z1948,Z6160,Z1948,Z1948⟩,⟨(R (R Z2839 u103 103) u127 127),Z7176,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4304 u20 20) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1359,(R Z5456 u103 103),Z1359,Z1359⟩,⟨Z2229,Z6620,Z2229,Z2229⟩,⟨Z2985,Z7533,Z2985,Z2985⟩⟩,⟨⟨Z557,(R Z4599 u102 102),Z557,Z557⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5670,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2435,Z6816,Z2435,Z2435⟩,(R Z3183 u61 61)⟩,⟨⟨(R Z958 u20 20),Z5241,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1763 u102 102),(R Z5811 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2617 113),Z6956,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3874,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u8 Z1209 8),(R (R (R Z5373 u20 20) u84 84) u102 102),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u8 Z2039 8),Z6264,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u64 Z2857 64),Z7240,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z340,Z4406,Z340,Z340⟩,⟨Z1393,Z5500,Z1393,Z1393⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6719,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3023,Z7641,Z3023,Z3023⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R Z4643 u103 103),(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5712,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2512 113),Z6840,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R u64 (R u63 Z3269 63) 64)⟩,⟨⟨(R u93 Z1077 93),(R Z5268 u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1819,Z5847,Z1819,Z1819⟩,⟨Z2675,Z7029,Z2675,Z2675⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4223 u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1255 29),(R (R (R Z5392 u20 20) u84 84) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2084 45),Z6456,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2888 u128 128),Z7328,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u8 Z372 8),Z4502,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1413,(R Z5561 u103 103),Z1413,Z1413⟩,⟨(R u109 Z2315 109),Z6742,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u44 Z3055 44),Z7697,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u80 Z757 80),Z4694,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1591 93),Z5736,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2530 49),Z6869,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3319⟩,⟨⟨Z1125,Z5300,Z1125,Z1125⟩,⟨(R u44 Z1835 44),Z5980,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2736,Z7083,Z2736,Z2736⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4270 u20 20) u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1335,(R (R Z5412 u20 20) u84 84),Z1335,Z1335⟩,⟨Z2179,Z6536,Z2179,Z2179⟩,⟨Z2953,Z7375,Z2953,Z2953⟩⟩,⟨⟨(R u78 Z492 78),Z4548,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R Z1465 u76 76) u84 84),(R Z5619 u102 102),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u109 Z2361 109),Z6770,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3082,Z7739,Z3082,Z3082⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5199 u20 20) u84 84) u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5770,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2578 49),Z6903,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3464⟩,⟨⟨Z1148,(R (R Z5329 u20 20) u84 84),Z1148,Z1148⟩,⟨Z1867,Z6060,Z1867,Z1867⟩,⟨(R Z2783 u102 102),Z7112,(R Z2783 u102 102),(R Z2783 u102 102)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1187,(R (R Z5359 u20 20) u84 84),Z1187,Z1187⟩,⟨Z1987,Z6188,Z1987,Z1987⟩,⟨Z2843,Z7202,Z2843,Z2843⟩⟩,⟨⟨(R Z244 u77 77),Z4318,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1369,Z5461,Z1369,Z1369⟩,⟨Z2233,Z6664,Z2233,Z2233⟩,⟨Z2989,Z7543,Z2989,Z2989⟩⟩,⟨⟨(R Z561 u76 76),(R Z4608 u102 102),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1505 29),(R Z5680 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6821,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,(R Z3207 u128 128)⟩,⟨⟨Z979,(R Z5249 u102 102),Z979,Z979⟩,⟨Z1788,(R Z5819 u103 103),Z1788,Z1788⟩,⟨(R Z2650 u20 20),Z6974,(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u8 Z1221 8),(R (R Z5377 u20 20) u84 84),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2044,Z6404,Z2044,Z2044⟩,⟨Z2863,Z7266,Z2863,Z2863⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4426,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1400,Z5527,Z1400,Z1400⟩,⟨(R u44 (R u12 Z2255 12) 44),Z6723,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z3034,Z7652,Z3034,Z3034⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4656,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u29 Z1556 29),(R Z5720 u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2516 113),Z6845,(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R u64 (R u63 Z3273 63) 64)⟩,⟨⟨Z1091,(R Z5279 u102 102),Z1091,Z1091⟩,⟨(R u44 Z1823 44),Z5855,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R Z2679 u84 84),Z7042,(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4236,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1286 93),(R (R Z5397 u20 20) u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2121 109),Z6476,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2892 u128 128),Z7335,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z4522 u103 103),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u12 Z1423 12),Z5567,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u109 Z2320 109),Z6752,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3061,Z7707,Z3061,Z3061⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4702,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R Z1627 u16 16),Z5741,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2550 113),Z6878,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3333⟩,⟨⟨Z1133,Z5308,Z1133,Z1133⟩,⟨Z1845,Z5996,Z1845,Z1845⟩,⟨Z2754,Z7087,Z2754,Z2754⟩,Z3677⟩⟩,⟨⟨⟨Z141,(R (R Z4276 u20 20) u84 84),Z141,Z141⟩,⟨Z1343,(R Z5422 u102 102),Z1343,Z1343⟩,⟨(R Z2184 u108 108),Z6556,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2965,Z7495,Z2965,Z2965⟩⟩,⟨⟨(R u78 Z504 78),(R Z4559 u103 103),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u29 Z1477 29),(R Z5629 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2384 45),Z6775,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3100 u128 128),Z7757,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z5204 u20 20) u84 84),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1723,Z5781,Z1723,Z1723⟩,⟨(R u49 Z2589 49),Z6920,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3489⟩,⟨⟨Z1155,(R (R Z5335 u20 20) u84 84),Z1155,Z1155⟩,⟨(R u45 Z1873 45),Z6080,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u63 Z2796 63),Z7123,(R u63 Z2796 63),(R u63 Z2796 63)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3854,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1196,(R (R (R Z5364 u20 20) u84 84) u102 102),Z1196,Z1196⟩,⟨Z2003,Z6204,Z2003,Z2003⟩,⟨Z2847,Z7206,Z2847,Z2847⟩⟩,⟨⟨(R u78 Z281 78),Z4358,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1383,(R Z5482 u103 103),Z1383,Z1383⟩,⟨(R Z2238 u108 108),Z6684,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2996,Z7579,Z2996,Z2996⟩⟩,⟨⟨(R u12 Z568 12),(R Z4616 u102 102),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1528 93),Z5688,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2493 49),Z6830,(R u49 Z2493 49),(R u49 Z2493 49)⟩,(R u64 (R u63 Z3220 63) 64)⟩,⟨⟨(R Z984 u84 84),Z5255,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1801,(R Z5829 u103 103),Z1801,Z1801⟩,⟨(R Z2654 u20 20),Z6984,(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4190 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1236,(R (R (R (R Z5382 u20 20) u84 84) u102 102) u103 103),Z1236,Z1236⟩,⟨Z2051,Z6420,Z2051,Z2051⟩,⟨Z2872,Z7309,Z2872,Z2872⟩⟩,⟨⟨(R u8 Z356 8),Z4450,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1405,Z5536,Z1405,Z1405⟩,⟨(R u44 (R u12 Z2261 12) 44),Z6732,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨(R Z3047 u127 127),Z7663,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z724,Z4664,Z724,Z724⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5726 u103 103),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2521 113),Z6851,(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R u64 Z3277 64)⟩,⟨⟨Z1108,(R Z5286 u103 103),Z1108,Z1108⟩,⟨(R u44 Z1827 44),Z5864,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2708 113),Z7056,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4243,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1304,(R (R Z5401 u20 20) u84 84),Z1304,Z1304⟩,⟨(R u44 Z2138 44),Z6496,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u113 Z2928 113),Z7345,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4534,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1440,Z5581,Z1440,Z1440⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6759,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R u44 Z3066 44),Z7719,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4716,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u80 Z1646 80),Z5747,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2554 113),Z6887,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3392⟩,⟨⟨Z1139,(R (R Z5317 u20 20) u84 84),Z1139,Z1139⟩,⟨Z1851,Z6016,Z1851,Z1851⟩,⟨Z2764,Z7092,Z2764,Z2764⟩,Z3684⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4288 u20 20) u84 84),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1349,Z5429,Z1349,Z1349⟩,⟨(R Z2188 u108 108),Z6580,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2972,Z7512,Z2972,Z2972⟩⟩,⟨⟨(R u12 Z518 12),Z4574,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1486 93),Z5644,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6796,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨(R (R Z3104 u108 108) u128 128),Z7782,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨Z927,Z5216,Z927,Z927⟩,⟨Z1735,(R (R Z5793 u102 102) u103 103),Z1735,Z1735⟩,⟨(R u113 Z2603 113),Z6947,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3498⟩,⟨⟨Z1172,(R (R Z5340 u20 20) u84 84),Z1172,Z1172⟩,⟨Z1936,Z6096,Z1936,Z1936⟩,⟨Z2810,Z7137,Z2810,Z2810⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3811,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1179,(R (R Z5348 u20 20) u84 84),Z1179,Z1179⟩,⟨Z1945,Z6148,Z1945,Z1945⟩,⟨(R Z2836 u103 103),Z7161,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z218,(R (R Z4297 u20 20) u84 84),Z218,Z218⟩,⟨Z1356,Z5449,Z1356,Z1356⟩,⟨Z2205,Z6608,Z2205,Z2205⟩,⟨Z2979,Z7520,Z2979,Z2979⟩⟩,⟨⟨Z551,(R (R Z4591 u102 102) u103 103),Z551,Z551⟩,⟨(R u93 Z1493 93),(R Z5664 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2409 109),Z6804,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 Z3169 64),Z7835,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z933 u84 84),Z5231,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1760 u102 102),(R Z5804 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2614 113),Z6953,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1201,(R (R Z5369 u20 20) u84 84),Z1201,Z1201⟩,⟨(R u8 Z2034 8),Z6228,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u64 Z2854 64),Z7227,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u8 Z309 8),Z4382,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1390,Z5494,Z1390,Z1390⟩,⟨(R u44 Z2244 44),Z6714,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u63 Z3006 63),Z7637,(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4635 u103 103),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1533 93),Z5700,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2509 113),Z6836,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R u64 (R u63 Z3266 63) 64)⟩,⟨⟨(R u29 Z1044 29),Z5264,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1815,Z5838,Z1815,Z1815⟩,⟨Z2666,Z7001,Z2666,Z2666⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4215,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R (R Z5387 u20 20) u84 84) u102 102),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R (R Z2081 u72 72) u103 103),Z6444,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2882,Z7315,Z2882,Z2882⟩⟩,⟨⟨(R u8 Z365 8),Z4474,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1410,(R Z5543 u103 103),Z1410,Z1410⟩,⟨(R (R u45 Z2312 45) u61 61),Z6738,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3052,Z7691,Z3052,Z3052⟩⟩,⟨⟨Z750,Z4682,Z750,Z750⟩,⟨(R u93 Z1581 93),Z5732,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2526 49),Z6858,(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R u64 Z3284 64)⟩,⟨⟨Z1120,Z5292,Z1120,Z1120⟩,⟨(R u44 Z1832 44),Z5960,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2726 113),Z7064,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4260 u20 20) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1327,(R (R Z5408 u20 20) u84 84),Z1327,Z1327⟩,⟨Z2170,Z6520,Z2170,Z2170⟩,⟨Z2946,Z7362,Z2946,Z2946⟩⟩,⟨⟨Z459,Z4543,Z459,Z459⟩,⟨(R Z1462 u76 76),Z5605,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2356 109),Z6767,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 (R u44 Z3071 44) 64),Z7733,(R u64 (R u44 Z3071 44) 64),(R u64 (R u44 Z3071 44) 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5194 u20 20) u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5762 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2575,Z6893,Z2575,Z2575⟩,Z3460⟩,⟨⟨Z1145,(R (R Z5323 u20 20) u84 84),Z1145,Z1145⟩,⟨Z1863,Z6048,Z1863,Z1863⟩,⟨Z2778,Z7107,Z2778,Z2778⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1183,(R (R Z5353 u20 20) u84 84),Z1183,Z1183⟩,⟨Z1950,Z6172,Z1950,Z1950⟩,⟨Z2840,Z7177,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4306 u20 20) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1360,Z5457,Z1360,Z1360⟩,⟨Z2230,Z6624,Z2230,Z2230⟩,⟨Z2986,Z7540,Z2986,Z2986⟩⟩,⟨⟨Z558,(R Z4603 u102 102),Z558,Z558⟩,⟨(R u29 Z1501 29),(R Z5673 u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u64 (R u44 Z2452 44) 64),Z6818,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,Z3202⟩,⟨⟨(R Z959 u20 20),Z5242,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1765,(R Z5812 u102 102),Z1765,Z1765⟩,⟨Z2626,Z6960,Z2626,Z2626⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u8 Z1211 8),(R (R (R Z5374 u20 20) u84 84) u103 103),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u8 Z2040 8),Z6272,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R u64 Z2858 64),Z7249,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z343,Z4410,Z343,Z343⟩,⟨Z1394,Z5501,Z1394,Z1394⟩,⟨(R u44 (R u12 Z2251 12) 44),Z6720,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z3028,Z7643,Z3028,Z3028⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4652,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1553,(R (R Z5717 u102 102) u103 103),Z1553,Z1553⟩,⟨(R u113 Z2513 113),Z6842,(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R u64 (R u63 Z3270 63) 64)⟩,⟨⟨(R u93 Z1082 93),(R Z5269 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1820 44),Z5848,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2676 u84 84),Z7037,(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4226,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1260 29),(R (R (R Z5393 u20 20) u84 84) u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2110 109),Z6460,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2889,Z7330,Z2889,Z2889⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4506,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1414,(R Z5562 u103 103),Z1414,Z1414⟩,⟨(R u109 Z2316 109),Z6743,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 Z3057 64),Z7701,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u80 Z758 80),Z4696,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1593 93),Z5738,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2531 49),Z6872,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3320⟩,⟨⟨Z1128,Z5303,Z1128,Z1128⟩,⟨(R u44 Z1836 44),Z5984,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2742,Z7084,Z2742,Z2742⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4272 u20 20) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1336,(R (R Z5413 u20 20) u84 84),Z1336,Z1336⟩,⟨Z2180,Z6540,Z2180,Z2180⟩,⟨Z2958,Z7390,Z2958,Z2958⟩⟩,⟨⟨Z495,(R Z4554 u102 102),Z495,Z495⟩,⟨(R u29 Z1469 29),(R Z5620 u102 102),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6771,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3087,Z7742,Z3087,Z3087⟩⟩,⟨⟨Z883,(R (R Z5201 u20 20) u84 84),Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5771,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2579 49),Z6909,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3465⟩,⟨⟨Z1149,(R (R Z5330 u20 20) u84 84),Z1149,Z1149⟩,⟨(R Z1868 u108 108),Z6064,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2785 u102 102),Z7116,(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3843,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1191,(R (R Z5360 u20 20) u84 84),Z1191,Z1191⟩,⟨Z1996,Z6192,Z1996,Z1996⟩,⟨Z2844,Z7203,Z2844,Z2844⟩⟩,⟨⟨Z247,Z4322,Z247,Z247⟩,⟨Z1375,Z5462,Z1375,Z1375⟩,⟨Z2235,Z6668,Z2235,Z2235⟩,⟨Z2991,Z7544,Z2991,Z2991⟩⟩,⟨⟨(R Z562 u76 76),(R Z4610 u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1507 29),(R Z5681 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2490 49),Z6823,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3208 u128 128)⟩,⟨⟨Z980,(R Z5250 u103 103),Z980,Z980⟩,⟨Z1789,(R Z5823 u103 103),Z1789,Z1789⟩,⟨(R Z2651 u20 20),Z6976,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3884,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1223 u20 20),(R (R Z5378 u20 20) u84 84),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u8 Z2045 8),Z6408,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2867,Z7285,Z2867,Z2867⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4434 u102 102),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1401,(R Z5533 u102 102),Z1401,Z1401⟩,⟨(R u44 (R u12 Z2257 12) 44),Z6726,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z3035,Z7654,Z3035,Z3035⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4658,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5722 u102 102),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2517 113),Z6846,(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R u64 (R u63 Z3274 63) 64)⟩,⟨⟨Z1095,(R Z5280 u102 102),Z1095,Z1095⟩,⟨Z1824,Z5857,Z1824,Z1824⟩,⟨(R Z2680 u84 84),Z7045,(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4238,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1287 93),(R (R Z5398 u20 20) u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2122 109),Z6480,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2895 49),Z7337,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z4523 u103 103),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u12 Z1425 12),Z5568,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2322 109),Z6753,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u44 Z3062 44),Z7708,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4704,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1637,Z5743,Z1637,Z1637⟩,⟨(R u113 Z2551 113),Z6879,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3335⟩,⟨⟨Z1134,Z5310,Z1134,Z1134⟩,⟨Z1847,Z6000,Z1847,Z1847⟩,⟨Z2756,Z7089,Z2756,Z2756⟩,Z3679⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),(R (R (R Z4277 u20 20) u84 84) u102 102),(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1345,(R Z5423 u103 103),Z1345,Z1345⟩,⟨(R Z2185 u108 108),Z6560,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2967,Z7496,Z2967,Z2967⟩⟩,⟨⟨Z505,(R Z4560 u103 103),Z505,Z505⟩,⟨(R (R u29 Z1483 29) u61 61),Z5633,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6776,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨(R (R Z3101 u108 108) u128 128),Z7761,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z5205 u20 20) u84 84),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1730,(R (R Z5790 u102 102) u103 103),Z1730,Z1730⟩,⟨(R u49 Z2590 49),Z6921,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3493⟩,⟨⟨Z1158,(R (R Z5336 u20 20) u84 84),Z1158,Z1158⟩,⟨(R u109 Z1917 109),Z6084,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u63 Z2801 63),Z7124,(R u63 Z2801 63),(R u63 Z2801 63)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3855,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1197,(R (R (R Z5365 u20 20) u84 84) u103 103),Z1197,Z1197⟩,⟨Z2030,Z6212,Z2030,Z2030⟩,⟨(R u64 Z2849 64),Z7207,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u78 Z290 78),Z4362,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1384,(R Z5483 u103 103),Z1384,Z1384⟩,⟨(R Z2239 u108 108),Z6692,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2997,Z7584,Z2997,Z2997⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R Z4622 u103 103),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5689,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u49 Z2505 49),Z6831,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u63 Z3228 63)⟩,⟨⟨(R Z985 u84 84),(R Z5259 u102 102),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1811,(R Z5830 u103 103),Z1811,Z1811⟩,⟨Z2659,Z6986,Z2659,Z2659⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4195,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1242,(R (R (R Z5383 u20 20) u84 84) u102 102),Z1242,Z1242⟩,⟨Z2073,Z6428,Z2073,Z2073⟩,⟨Z2873,Z7310,Z2873,Z2873⟩⟩,⟨⟨(R u8 Z357 8),Z4454,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1406,Z5537,Z1406,Z1406⟩,⟨(R u44 (R u12 Z2262 12) 44),Z6734,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨(R Z3048 u127 127),Z7676,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R Z745 u16 16),Z4666,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1567 29),(R Z5727 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2522,Z6852,Z2522,Z2522⟩,(R u64 Z3278 64)⟩,⟨⟨Z1111,(R Z5287 u103 103),Z1111,Z1111⟩,⟨Z1828,Z5866,Z1828,Z1828⟩,⟨(R u113 Z2713 113),Z7057,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4246,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1307,(R (R Z5403 u20 20) u84 84),Z1307,Z1307⟩,⟨(R u44 Z2150 44),Z6500,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u113 Z2933 113),Z7347,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4536,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1443,Z5587,Z1443,Z1443⟩,⟨(R u45 Z2330 45),Z6760,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3067,Z7721,Z3067,Z3067⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4722,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u80 Z1649 80),Z5748,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2555 113),Z6889,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3393⟩,⟨⟨Z1140,(R (R (R Z5318 u20 20) u84 84) u102 102),Z1140,Z1140⟩,⟨Z1854,Z6020,Z1854,Z1854⟩,⟨Z2769,Z7093,Z2769,Z2769⟩,Z3688⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4292 u20 20) u84 84),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1350,Z5437,Z1350,Z1350⟩,⟨Z2189,Z6584,Z2189,Z2189⟩,⟨Z2973,Z7513,Z2973,Z2973⟩⟩,⟨⟨(R u12 Z519 12),Z4576,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1488 93),Z5653,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2395 45),Z6797,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7785,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z928,Z5219,Z928,Z928⟩,⟨Z1736,(R (R Z5794 u102 102) u103 103),Z1736,Z1736⟩,⟨(R u113 Z2604 113),Z6948,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3500⟩,⟨⟨Z1173,(R (R Z5341 u20 20) u84 84),Z1173,Z1173⟩,⟨Z1937,Z6120,Z1937,Z1937⟩,⟨Z2817,Z7143,Z2817,Z2817⟩,Z3794⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27572 ok27572)
