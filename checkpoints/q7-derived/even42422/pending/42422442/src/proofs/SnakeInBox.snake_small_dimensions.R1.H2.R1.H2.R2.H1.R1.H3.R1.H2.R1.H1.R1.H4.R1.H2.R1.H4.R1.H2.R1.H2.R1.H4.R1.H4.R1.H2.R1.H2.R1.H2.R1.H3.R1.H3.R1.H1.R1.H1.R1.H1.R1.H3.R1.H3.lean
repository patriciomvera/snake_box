import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s37804 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162391) (lf 1153029266679037972) (lf 57349)) (node (lf 999886538786652302) (lf 819754099167117364) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114341567) (lf 123157516910646) (lf 17114341567) (lf 17114341567)) (node (lf 140752589668572) (lf 13959913552) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 13355901063) (lf 3195205) (lf 127556637229126) (lf 13355901063)) (node (lf 103915728511141) (lf 95667712540696) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729259987013) (lf 7822284274044454305838) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 96767425839152) (lf 16040911047) (lf 16040911047))) (node (node (lf 1225023082331226124) (lf 3309941) (lf 1044931877553242160) (lf 1225023082331226124)) (node (lf 64324987412517) (lf 94568469331996) (lf 64324987412517) (lf 64324987412517)) (node (lf 999913480043151502) (lf 138000520839195) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 17248936145) (lf 1130537662727225452) (lf 17248936145) (lf 17248936145))) (node (node (lf 100615985488019) (lf 783715955963707422) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953526455) (lf 7379472335485979164702) (lf 12953526455) (lf 12953526455)) (node (lf 53332287348821) (lf 1130538755796418572) (lf 53332287348821) (lf 53332287348821)) (node (lf 9372058511608756486326) (lf 91268860657676) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1335431) (lf 3490079) (lf 936831191771381782) (lf 1335431)) (node (lf 10773348927598900822020) (lf 1144014369366499382) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 106115691389105) (lf 139653010145376) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876163) (lf 2097179) (lf 1876163) (lf 1876163))) (node (node (lf 1006739467) (lf 3375445) (lf 2097240) (lf 1006739467)) (node (lf 26941189316623) (lf 8264916047727113371672) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729796874249) (lf 7896026217641687826484) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908937) (lf 1130538758749208632) (lf 1908937) (lf 1908937))) (node (node (lf 83418980732527781374738436) (lf 3506557) (lf 8560226106682844512324) (lf 83418980732527781374738436)) (node (lf 101716973625493) (lf 7895981168451274506268) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430150867) (lf 1130500272620437512) (lf 14430150867) (lf 14430150867)) (node (lf 1153052362329948336) (lf 6493929528659879837704) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 31337759301641) (lf 13087637548) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564861) (lf 9371756724247253647390) (lf 1564861) (lf 1564861)) (node (lf 614427) (lf 1062934733740933134) (lf 614427) (lf 614427)) (node (lf 140753864818872) (lf 1153030365653811212) (lf 140753864818872) (lf 140753864818872)))) (node (node (node (lf 2483200005) (lf 3391789) (lf 130853024677926) (lf 2483200005)) (node (lf 1035927981531652258) (lf 1144030862041055267) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1663171) (lf 7379517379178834346028) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 1130533259848810532) (lf 7315693637) (lf 7315693637))) (node (node (lf 95118293049477) (lf 3318163) (lf 1153029267752779812) (lf 95118293049477)) (node (lf 131403384971407) (lf 7084369463003828371480) (lf 131403384971407) (lf 131403384971407)) (node (lf 1044945627757707400) (lf 9371909858729212428340) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906676909) (lf 936857579513495579) (lf 15906676909) (lf 15906676909))) (node (node (lf 117110136348821) (lf 783715955561054232) (lf 1107999865461997648) (lf 117110136348821)) (node (lf 65424767508503) (lf 7379517370382741323804) (lf 65424767508503) (lf 65424767508503)) (node (lf 12544308436063486509076) (lf 1107970729612066824) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7852564565) (lf 7674638242969750470664) (lf 7852564565) (lf 7852564565))) (node (node (lf 84122707067016) (lf 15033983072) (lf 84122707067016) (lf 84122707067016)) (node (lf 1548349) (lf 9371900839435329765406) (lf 1548349) (lf 1548349)) (node (lf 9224371956932425629850) (lf 936833944576983060) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445881521099197104318) (lf 9530179598) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 2617319431) (lf 3211577) (lf 12348751928) (lf 2617319431)) (node (lf 24741897609229) (lf 7822122132363240767512) (lf 24741897609229) (lf 24741897609229)) (node (lf 1630279) (lf 9371909854331165917228) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1044926383417786406) (lf 1892455) (lf 1892455))) (node (node (lf 10671480967) (lf 3228009) (lf 8781478938181588418608) (lf 10671480967)) (node (lf 12953460911) (lf 8265096191712208519192) (lf 12953460911) (lf 12953460911)) (node (lf 1495254455284219916) (lf 8265042170506912530496) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 2089199) (lf 1062963871671484496) (lf 2089199) (lf 2089199))) (node (node (lf 47830836371463) (lf 711654507528044572) (lf 47830836371463) (lf 47830836371463)) (node (lf 7010591510958326464662) (lf 9371909845535072895004) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426915254295) (lf 828747552983023628) (lf 65426915254295) (lf 65426915254295)) (node (lf 13798732086116386390102) (lf 8560181037701221892104) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 103914386137229) (lf 1008900885470511148) (lf 103914386137229) (lf 103914386137229)) (node (lf 12684992669) (lf 109962840309806) (lf 12684992669) (lf 12684992669)) (node (lf 17114587351) (lf 11006148635) (lf 17114587351) (lf 17114587351)) (node (lf 3449251) (lf 6493929535256949604372) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 286727) (lf 3408153) (lf 101165136543766) (lf 286727)) (node (lf 1335331) (lf 963869282075697204) (lf 1335331) (lf 1335331)) (node (lf 12819226783) (lf 117660629778496) (lf 12819226783) (lf 12819226783)) (node (lf 843877) (lf 2056280) (lf 843877) (lf 843877))) (node (node (lf 1677795335) (lf 3162439) (lf 13959364688) (lf 1677795335)) (node (lf 130304007577741) (lf 109961363914776) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535120453641) (lf 7822320302841473335342) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503777959) (lf 1130533260654116912) (lf 15503777959) (lf 15503777959))) (node (node (lf 3422724115) (lf 3252619) (lf 140749300236336) (lf 3422724115)) (node (lf 64325255864357) (lf 105563585773596) (lf 64325255864357) (lf 64325255864357)) (node (lf 1071978770662473870) (lf 1130480481410842632) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 15906709713) (lf 76974940848136) (lf 15906709713) (lf 15906709713))) (node (node (lf 118208171532423) (lf 819741998096760862) (lf 118208171532423) (lf 118208171532423)) (node (lf 12416622745) (lf 9371720695450234617886) (lf 12416622745) (lf 12416622745)) (node (lf 53332287348761) (lf 16845488142) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249001705) (lf 114358605185036) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 1597579) (lf 3260709) (lf 96768029491236) (lf 1597579)) (node (lf 125905692565637) (lf 963875879145439267) (lf 125905692565637) (lf 125905692565637)) (node (lf 869299194305118384) (lf 7822203208151649861676) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892515) (lf 1130494776941264932) (lf 1892515) (lf 1892515))) (node (node (lf 13624254603) (lf 3359063) (lf 135255768875116) (lf 13624254603)) (node (lf 61026049810471) (lf 7084333434206809341976) (lf 61026049810471) (lf 61026049810471)) (node (lf 99135754527527676485861384) (lf 7822284277342989189172) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040960235) (lf 1130517868833275972) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108257235091) (lf 3408255) (lf 1153051260133146692) (lf 117108257235091)) (node (lf 134702322458773) (lf 6715398554930970476572) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134419) (lf 1130511267736879112) (lf 14430134419) (lf 14430134419)) (node (lf 7852679219) (lf 107761266884616) (lf 7852679219) (lf 7852679219))) (node (node (lf 48929945329673) (lf 12080930868) (lf 48929945329673) (lf 48929945329673)) (node (lf 2056381) (lf 8264961087021922041886) (lf 2056381) (lf 2056381)) (node (lf 1810635) (lf 1130537656418992142) (lf 1810635) (lf 1810635)) (node (lf 25502318700) (lf 1153035863212032012) (lf 25502318700) (lf 25502318700)))) (node (node (node (lf 10000343173) (lf 3457327) (lf 107763951239216) (lf 10000343173)) (node (lf 1400875) (lf 1008923977362178134) (lf 1400875) (lf 1400875)) (node (lf 6778691653) (lf 9371765739143089799212) (lf 6778691653) (lf 6778691653)) (node (lf 6778560549) (lf 1130538757407031332) (lf 6778560549) (lf 6778560549))) (node (node (lf 94568470126730) (lf 3473761) (lf 7231916401692590342182) (lf 94568470126730)) (node (lf 8781505959783715651750) (lf 8264961083723387158552) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1925323) (lf 7896071254737473241142) (lf 1925323) (lf 1925323)) (node (lf 69826438291503) (lf 138001997561926) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7822230220957885309074) (lf 819738699561877528) (lf 140753863868504) (lf 7822230220957885309074)) (node (lf 93694038668630720082395158) (lf 9371765730346996776988) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510330671253) (lf 698136016963354636) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443662549) (lf 7231952413996934955016) (lf 16443662549) (lf 16443662549))) (node (node (lf 101165338624136) (lf 783720897659125804) (lf 101165338624136) (lf 101165338624136)) (node (lf 532541) (lf 95669054717996) (lf 532541) (lf 532541)) (node (lf 123160135106716) (lf 1130538756333289492) (lf 123160135106716) (lf 123160135106716)) (node (lf 17249067201) (lf 135249460641806) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 4764852231) (lf 3473723) (lf 135252279214136) (lf 4764852231)) (node (lf 59926672416805) (lf 86871619387416) (lf 59926672416805) (lf 59926672416805)) (node (lf 98531217821732469624815622) (lf 7379508373079091216430) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 1071947981182058534) (lf 7047274535) (lf 7047274535))) (node (node (lf 1006739465) (lf 3162479) (lf 882802289893998640) (lf 1006739465)) (node (lf 3691421747) (lf 9371954879332323426328) (lf 3691421747) (lf 3691421747)) (node (lf 16040730827) (lf 9371900858127027437632) (lf 16040730827) (lf 16040730827)) (node (lf 140203773485231) (lf 1130537660848177232) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 84023517546408279848181778) (lf 819740898585133084) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 9076653869361651826838) (lf 98966650126366) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151126) (lf 1130512367516958732) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13798732086115580952630) (lf 8707800026287440527368) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 990895282651873428) (lf 1144008871808360492) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362592303) (lf 139649654702126) (lf 4362592303) (lf 4362592303)) (node (lf 17114587295) (lf 16845684774) (lf 17114587295) (lf 17114587295)) (node (lf 3211529) (lf 107762072190996) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440925) (lf 10067050518) (lf 77978150488493595035746308)) (node (lf 417827) (lf 864791188308672547) (lf 417827) (lf 417827)) (node (lf 1581121) (lf 117661166649416) (lf 1581121) (lf 1581121)) (node (lf 942183) (lf 16846258284) (lf 942183) (lf 942183))) (node (node (lf 110511187370119) (lf 3293511) (lf 134154378182736) (lf 110511187370119)) (node (lf 8707655931444491223180) (lf 139648178307096) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933703852101) (lf 7896161322331974303790) (lf 48933703852101) (lf 48933703852101)) (node (lf 197919140266084) (lf 140749299908635) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 14161207443) (lf 3449251) (lf 7305793459875714990136) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 123155772080156) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 794705) (lf 1130484879457419272) (lf 794705) (lf 794705)) (node (lf 15906513073) (lf 6493893499862860808200) (lf 15906513073) (lf 15906513073))) (node (node (lf 7896026205551489900690) (lf 963859941058854942) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 499763) (lf 7895990176750040891422) (lf 499763) (lf 499763)) (node (lf 48933972287513) (lf 792718756098211854) (lf 48933972287513) (lf 48933972287513)) (node (lf 17248985273) (lf 134149814779916) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 1089541) (lf 3211559) (lf 11006574628) (lf 1089541)) (node (lf 1026919682161262724) (lf 1008913531800387648) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1153027620231119024) (lf 6715425585324827770924) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1990819) (lf 1130504672546062372) (lf 1990819) (lf 1990819))) (node (node (lf 1155085) (lf 3178841) (lf 135256305746036) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 8264925054926368129048) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128107132035271) (lf 7822320306140008218676) (lf 128107132035271) (lf 128107132035271)) (node (lf 893035) (lf 1130531062973005892) (lf 893035) (lf 893035))) (node (node (lf 86321931657349) (lf 100066497421366) (lf 8560226107782356140102) (lf 86321931657349)) (node (lf 9002839869819446395028) (lf 7895990175650529263644) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327403610181) (lf 1130517864806744072) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662515) (lf 127552476479496) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330573011789929414664) (lf 13423108168) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 2056383) (lf 7896071241543333707806) (lf 2056383) (lf 2056383)) (node (lf 1827019) (lf 16845537300) (lf 1827019) (lf 1827019)) (node (lf 2089087) (lf 81373390077966) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074117765) (lf 3391797) (lf 127555160834096) (lf 11074117765)) (node (lf 11745468587) (lf 5829873772398985314328) (lf 11745468587) (lf 11745468587)) (node (lf 117111478853765) (lf 8265006130714777223212) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241445) (lf 882796796832153638) (lf 15638241445) (lf 15638241445))) (node (node (lf 2080497675) (lf 3162467) (lf 1153029267886997542) (lf 2080497675)) (node (lf 8781505959233624260750) (lf 7896071238244798824472) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7315480645) (lf 9371846809433940754486) (lf 7315480645) (lf 7315480645)) (node (lf 1648386740300070958) (lf 1071965573368102982) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 1237015) (lf 963859940656201752) (lf 1237015) (lf 1237015)) (node (lf 101717107957927) (lf 8265006121918684200988) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269653364884) (lf 10403020812) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443416757) (lf 8560117987306438590472) (lf 16443416757) (lf 16443416757))) (node (node (lf 1302683) (lf 819749693805658147) (lf 1302683) (lf 1302683)) (node (lf 4094009373) (lf 109962706092076) (lf 4094009373) (lf 4094009373)) (node (lf 6510338079) (lf 1130493676490096662) (lf 6510338079) (lf 6510338079)) (node (lf 17248821441) (lf 792711605648752654) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 9597689991) (lf 3375425) (lf 13154058308) (lf 9597689991)) (node (lf 90673421238059478307651620) (lf 6715326495137909162008) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13490512007) (lf 9371756733043346669614) (lf 13490512007) (lf 13490512007)) (node (lf 7986798663) (lf 140748628738075) (lf 7986798663) (lf 7986798663))) (node (node (lf 5435940873) (lf 3285391) (lf 1153030368069730352) (lf 5435940873)) (node (lf 12148170899) (lf 6641539521041959993372) (lf 12148170899) (lf 12148170899)) (node (lf 14027382927) (lf 8265096218100487585864) (lf 14027382927) (lf 14027382927)) (node (lf 17114718383) (lf 138004547862616) (lf 17114718383) (lf 17114718383))) (node (node (lf 100615582834835) (lf 963856087936163868) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772813337) (lf 116558836432926) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804653068487) (lf 1044920335097200652) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114783975) (lf 1153051256106614792) (lf 17114783975) (lf 17114783975))) (node (node (lf 10551816850382935736334) (lf 864786790262095907) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228309023) (lf 116560312827956) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457315920) (lf 16845832248) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3408145) (lf 127553281785876) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335429) (lf 3359007) (lf 7674593214670058078230) (lf 1335429)) (node (lf 1466531) (lf 963870381587324982) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702584) (lf 123159530176596) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 106994141370981130044981282) (lf 16846323828) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 109960357789828) (lf 3391821) (lf 15838576728) (lf 109960357789828)) (node (lf 1433647) (lf 7084324427007554584600) (lf 1433647) (lf 1433647)) (node (lf 48933166948361) (lf 9371909855430677545006) (lf 48933166948361) (lf 48933166948361)) (node (lf 197919140249672) (lf 936849887965347896) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 46731190542357) (lf 3391869) (lf 1153035866164822072) (lf 46731190542357)) (node (lf 99517816152213) (lf 6715389547731715719196) (lf 99517816152213) (lf 99517816152213)) (node (lf 1843409) (lf 738675560167014408) (lf 1843409) (lf 1843409)) (node (lf 17248690353) (lf 81372987424776) (lf 17248690353) (lf 17248690353))) (node (node (lf 1253401) (lf 1008913529518686238) (lf 1253401) (lf 1253401)) (node (lf 516139) (lf 7379508364282998194206) (lf 516139) (lf 516139)) (node (lf 778323) (lf 936833944174329870) (lf 778323) (lf 778323)) (node (lf 1153056760913526968) (lf 792710506137124876) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 4630585349) (lf 3195179) (lf 96768163708966) (lf 4630585349)) (node (lf 10847144912192639614982) (lf 1144024264971190339) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 614467) (lf 7896017206044386557996) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 1130512369127571492) (lf 7852597349) (lf 7852597349))) (node (node (lf 368653) (lf 3359067) (lf 1153012775078117412) (lf 368653)) (node (lf 97318524477583) (lf 7822230218754297856024) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912455598217) (lf 7896161325630509187124) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315693613) (lf 1130534361507938372) (lf 7315693613) (lf 7315693613))) (node (node (lf 117108257235077) (lf 10939990040) (lf 1153051260267364422) (lf 117108257235077)) (node (lf 31339772796967) (lf 7379508363183486566428) (lf 31339772796967) (lf 31339772796967)) (node (lf 12544308436063486623812) (lf 1071941932593037320) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 9224480056519836713138) (lf 1153012773199069192) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84122774184073) (lf 14227767363) (lf 84122774184073) (lf 84122774184073)) (node (lf 1400987) (lf 7896107270340352737310) (lf 1400987) (lf 1400987)) (node (lf 2056403) (lf 1130500273425743892) (lf 2056403) (lf 2056403)) (node (lf 14093884494345342271550) (lf 96766553096206) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 13221798021) (lf 3408183) (lf 135251742343216) (lf 13221798021)) (node (lf 15772016811) (lf 6641530511643681980440) (lf 15772016811) (lf 15772016811)) (node (lf 954873085387358340) (lf 9371846803936382615596) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16443547845) (lf 936839987327189019) (lf 16443547845) (lf 16443547845))) (node (node (lf 96217938911371) (lf 3309923) (lf 1071947978161979430) (lf 96217938911371)) (node (lf 4362477615) (lf 7896107267041817853976) (lf 4362477615) (lf 4362477615)) (node (lf 7315529741) (lf 9371909859828724056118) (lf 7315529741) (lf 7315529741)) (node (lf 16040943791) (lf 140754334302278) (lf 16040943791) (lf 16040943791))) (node (node (lf 47830836387863) (lf 1008889885857701912) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802102669463) (lf 9371846795140289593372) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 747682759690207244) (lf 1761367) (lf 1761367)) (node (lf 69826975260727) (lf 8560172030501967134728) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10478020865789331144716) (lf 900814488306475052) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953559213) (lf 139649520484396) (lf 12953559213) (lf 12953559213)) (node (lf 15101321431) (lf 137998776336406) (lf 15101321431) (lf 15101321431)) (node (lf 3293443) (lf 1153029266276384782) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134610055) (lf 3506497) (lf 135253084520516) (lf 10134610055)) (node (lf 90673421238059478307602444) (lf 7895918115857467949080) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8486466154191170060422) (lf 7896026214343152943150) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 1130511270421233712) (lf 16577798375) (lf 16577798375))) (node (node (lf 5436219405) (lf 3539315) (lf 8781587024572645507120) (lf 5436219405)) (node (lf 8929043885775664726162) (lf 7822131141761518780444) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 13624729743) (lf 8265105231896812109908) (lf 13624729743) (lf 13624729743)) (node (lf 16040960177) (lf 17181925464) (lf 16040960177) (lf 16040960177))) (node (node (lf 118208171548823) (lf 10603749406) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115288719541) (lf 6420241643651337650206) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108007568553951382) (lf 1071941932861472780) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781943) (lf 6493893502061884063756) (lf 16577781943) (lf 16577781943))) (node (node (lf 86441664369572064459407374) (lf 1008901984982138926) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341855) (lf 105565330604086) (lf 8523341855) (lf 8523341855)) (node (lf 141302345490641) (lf 13288128539) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178773) (lf 738671708655091732) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 155653) (lf 3227927) (lf 140747421188116) (lf 155653)) (node (lf 999903581552459926) (lf 864790088998453300) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819292335) (lf 139650191573046) (lf 12819292335) (lf 12819292335)) (node (lf 1153045214564942032) (lf 16846028880) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 13356032135) (lf 3260741) (lf 134153707094086) (lf 13356032135)) (node (lf 97318390243469) (lf 98966247473176) (lf 97318390243469) (lf 97318390243469)) (node (lf 40136939708425) (lf 7896071250339426730030) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 138000521166896) (lf 16040911015) (lf 16040911015))) (node (node (lf 1225023082331226120) (lf 3162487) (lf 1062946276331159600) (lf 1225023082331226120)) (node (lf 64324987412501) (lf 95667980976156) (lf 64324987412501) (lf 64324987412501)) (node (lf 1071971074081079438) (lf 138004682096667) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 17248936113) (lf 1130537662861443182) (lf 17248936113) (lf 17248936113))) (node (node (lf 118208171532435) (lf 810737553727979550) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416639129) (lf 7822194193255813709854) (lf 12416639129) (lf 12416639129)) (node (lf 48934106603593) (lf 140747891376140) (lf 48934106603593) (lf 48934106603593)) (node (lf 17249001717) (lf 96766418878476) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 1597575) (lf 3522847) (lf 8560226081394077073430) (lf 1597575)) (node (lf 88255274414894044026257412) (lf 900825483422752832) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197744825) (lf 6641611587432091074604) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876131) (lf 2097307) (lf 1876131) (lf 1876131))) (node (node (lf 2885804043) (lf 3391829) (lf 134155988795496) (lf 2885804043)) (node (lf 61026184060967) (lf 9371720692151699734552) (lf 61026184060967) (lf 61026184060967)) (node (lf 57730333745161) (lf 8264961099116549947444) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925227) (lf 891820488761327684) (lf 1925227) (lf 1925227))) (node (node (lf 83418980840614172431630340) (lf 3539325) (lf 1153035866970128452) (lf 83418980840614172431630340)) (node (lf 134702591025317) (lf 8264916049926136627228) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309199059) (lf 828747552714588168) (lf 16309199059) (lf 16309199059)) (node (lf 1153052362061512880) (lf 1153003977105915912) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 48929945346057) (lf 11678277678) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548467) (lf 7084369466302363254814) (lf 1548467) (lf 1548467)) (node (lf 1558297153620230170) (lf 1130533258372415502) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 2089211) (lf 936825694213242892) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4630683653) (lf 3457325) (lf 135251071254566) (lf 4630683653)) (node (lf 1035923583015338118) (lf 1144030862041055299) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728707) (lf 7822239236948668891180) (lf 1728707) (lf 1728707)) (node (lf 7315693605) (lf 1071946881670430756) (lf 7315693605) (lf 7315693605))) (node (node (lf 774704907278172292) (lf 3375457) (lf 1153030367264423972) (lf 774704907278172292)) (node (lf 105015105872015) (lf 7379517368183718068248) (lf 105015105872015) (lf 105015105872015)) (node (lf 1044949476249747592) (lf 9371954894725486215220) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 130307833233580) (lf 936857584546742342) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 117110136283269) (lf 810737553325326360) (lf 140751447720016) (lf 117110136283269)) (node (lf 30239992635415) (lf 7822239228152575868956) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704470319301) (lf 1130538755527983112) (lf 134704470319301) (lf 134704470319301)) (node (lf 7852564533) (lf 792708307113869320) (lf 7852564533) (lf 7852564533))) (node (node (lf 101165338640532) (lf 17046986878) (lf 101165338640532) (lf 101165338640532)) (node (lf 4362575925) (lf 8265105202209998159902) (lf 4362575925) (lf 4362575925)) (node (lf 15101305045) (lf 137998642118676) (lf 15101305045) (lf 15101305045)) (node (lf 9408965512754617893054) (lf 127552879132686) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4764803079) (lf 3277113) (lf 127555697705016) (lf 4764803079)) (node (lf 59926403964965) (lf 7895909108658213191704) (lf 59926403964965) (lf 59926403964965)) (node (lf 12027736550504451858498) (lf 9371954890327439704108) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7449944167) (lf 1130531060959739942) (lf 7449944167) (lf 7449944167))) (node (node (lf 11745222791) (lf 3260777) (lf 1153022671488221232) (lf 11745222791)) (node (lf 12953460909) (lf 9371900836136794882072) (lf 12953460909) (lf 12953460909)) (node (lf 1495254454881517580) (lf 9371846814931498893376) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 17114718383) (lf 1130533262801600592) (lf 17114718383) (lf 17114718383))) (node (node (lf 47832447049751) (lf 10940022812) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 9371954881531346681884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426781003799) (lf 882790748511567884) (lf 65426781003799) (lf 65426781003799)) (node (lf 13798732086116386390070) (lf 1153030365385375752) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 121506572181645) (lf 1008900880973979692) (lf 121506572181645) (lf 121506572181645)) (node (lf 864795044384964764) (lf 116559910174766) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 14967038111) (lf 11007123492) (lf 14967038111) (lf 14967038111)) (node (lf 3514795) (lf 90169885884436) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548871) (lf 3424537) (lf 107762206408726) (lf 548871)) (node (lf 303139) (lf 1008905279020490804) (lf 303139) (lf 303139)) (node (lf 17114325167) (lf 123158187999296) (lf 17114325167) (lf 17114325167)) (node (lf 942181) (lf 15570526312) (lf 942181) (lf 942181))) (node (node (lf 4899020807) (lf 3211591) (lf 127557308317776) (lf 4899020807)) (node (lf 130303739076749) (lf 116558433779736) (lf 130303739076749) (lf 130303739076749)) (node (lf 57730333745223) (lf 7896107279136445759534) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076870068535266164902) (lf 1071953478740197424) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10134659219) (lf 3277175) (lf 1153052358302613552) (lf 10134659219)) (node (lf 64325255864341) (lf 109961632350236) (lf 64325255864341) (lf 64325255864341)) (node (lf 1712209) (lf 698136016694919176) (lf 1712209) (lf 1712209)) (node (lf 15906709681) (lf 6493884492663606050824) (lf 15906709681) (lf 15906709681))) (node (node (lf 118209782210711) (lf 864777994370547742) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953526425) (lf 7084333437505344225310) (lf 12953526425) (lf 12953526425)) (node (lf 48934106505241) (lf 1130493675953225742) (lf 48934106505241) (lf 48934106505241)) (node (lf 17249001657) (lf 9395961868) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 1335443) (lf 3309861) (lf 101166076067876) (lf 1335443)) (node (lf 810742502000967812) (lf 963875879145463872) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 9445602264933595545776) (lf 7895990184446622285868) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1990891) (lf 792723704772952100) (lf 1990891) (lf 1990891))) (node (node (lf 11476787339) (lf 3408215) (lf 17181802604) (lf 11476787339)) (node (lf 34637770711055) (lf 7379481339386699038744) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912455614661) (lf 7896071253637961613364) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040943787) (lf 107762542116932) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516339626131) (lf 3441023) (lf 1153052359644790852) (lf 99516339626131)) (node (lf 6936804533563976614036) (lf 7084333436405832597532) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309182611) (lf 891797947497889800) (lf 16309182611) (lf 16309182611)) (node (lf 13651122103080490516530) (lf 108860778528776) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 48932092846101) (lf 12215148598) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564851) (lf 9371765731446508404766) (lf 1564851) (lf 1564851)) (node (lf 2056413) (lf 1130485979774369812) (lf 2056413) (lf 2056413)) (node (lf 25502318652) (lf 140746884317196) (lf 25502318652) (lf 25502318652)))) (node (node (node (lf 11074084997) (lf 3162419) (lf 108863462883376) (lf 11074084997)) (node (lf 3154485291) (lf 1144031964036055126) (lf 3154485291) (lf 3154485291)) (node (lf 5704818693) (lf 7379562415175108132908) (lf 5704818693) (lf 5704818693)) (node (lf 15906709733) (lf 792724797103849499) (lf 15906709733) (lf 15906709733))) (node (node (lf 774704907278172292) (lf 3490145) (lf 7674638259462424887334) (lf 774704907278172292)) (node (lf 8781442908838841073806) (lf 9371765728147973521432) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1663115) (lf 8265006136212335362102) (lf 1663115) (lf 1663115)) (node (lf 1648386740300103782) (lf 1130531063107223622) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 7822230218758660702340) (lf 864774695835664408) (lf 1153055660864077932) (lf 7822230218758660702340)) (node (lf 93696104730989123407855654) (lf 7379562406379015110684) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470204565) (lf 698139315498287116) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662517) (lf 7305739390291907379208) (lf 16443662517) (lf 16443662517))) (node (node (lf 237595) (lf 878297596391964716) (lf 237595) (lf 237595)) (node (lf 4094074925) (lf 98967589650476) (lf 4094074925) (lf 4094074925)) (node (lf 1826911) (lf 10066550806) (lf 1826911) (lf 1826911)) (node (lf 2105569) (lf 17181032462) (lf 2105569) (lf 2105569)))) (node (node (node (lf 2617434119) (lf 3506491) (lf 17181376568) (lf 2617434119)) (node (lf 59926672416781) (lf 6346391613663047041048) (lf 59926672416781) (lf 59926672416781)) (node (lf 12027736550504384708614) (lf 7822230230848925761582) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986864231) (lf 1130534359494672422) (lf 7986864231) (lf 7986864231))) (node (node (lf 3288457229) (lf 3211631) (lf 1153029268558086192) (lf 3288457229)) (node (lf 7717969971) (lf 86871887822876) (lf 7717969971) (lf 7717969971)) (node (lf 14027415695) (lf 8265105220901695832128) (lf 14027415695) (lf 14027415695)) (node (lf 16040943791) (lf 1130538760359821392) (lf 16040943791) (lf 16040943791))) (node (node (lf 84023517546404981246148614) (lf 864776894858919964) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653868811560468630) (lf 100066161770526) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164807) (lf 936833944040112140) (lf 135804116164807) (lf 135804116164807)) (node (lf 17114783987) (lf 1153035862943596552) (lf 17114783987) (lf 17114783987))) (node (node (lf 990895282651873420) (lf 810743601377476654) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592287) (lf 100067638165556) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 11812429872) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 108861583835156) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1106053) (lf 3473693) (lf 127553416003606) (lf 1106053)) (node (lf 1351843) (lf 864791188510081078) (lf 1351843) (lf 1351843)) (node (lf 35738356228145) (lf 123158724870216) (lf 35738356228145) (lf 35738356228145)) (node (lf 843843) (lf 15973179502) (lf 843843) (lf 843843))) (node (node (lf 110511187370117) (lf 3342663) (lf 135253889826896) (lf 110511187370117)) (node (lf 8707709976289488486540) (lf 6420241640352802766872) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729796874309) (lf 8265096203806836424750) (lf 57729796874309) (lf 57729796874309)) (node (lf 1621353597059760200) (lf 140754334122032) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 8560172056890246201400) (lf 7748434236364146507923)) (node (lf 93091568025196665124454420) (lf 139648446742556) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510223433) (lf 1130485978969063432) (lf 6510223433) (lf 6510223433)) (node (lf 17248886993) (lf 7674485120582419595272) (lf 17248886993) (lf 17248886993))) (node (node (lf 7896026202252887867526) (lf 963857187447791646) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 499755) (lf 8264925058224903012382) (lf 499755) (lf 499755)) (node (lf 53332287234073) (lf 882790748645785614) (lf 53332287234073) (lf 53332287234073)) (node (lf 16443580601) (lf 135249326424076) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 872488965) (lf 3309863) (lf 134151425392676) (lf 872488965)) (node (lf 8412526040113556504708) (lf 1144019866924638272) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620096901296) (lf 7084360466799689891884) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 8929278100447367282850) (lf 882795697320525860) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1946263563) (lf 3211609) (lf 17181868148) (lf 1946263563)) (node (lf 97318524510375) (lf 9371729699350954491928) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912455614601) (lf 7896107282434980642868) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315742765) (lf 1062957274601717828) (lf 7315742765) (lf 7315742765))) (node (node (lf 99516339658901) (lf 702645109250031640) (lf 1153035867104346182) (lf 99516339658901)) (node (lf 9002857884217955877012) (lf 8264925057125391384604) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48933972254741) (lf 137997836812296) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880275) (lf 135249057988616) (lf 16577880275) (lf 16577880275))) (node (node (lf 10330573028832560988180) (lf 13422362691) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1466539) (lf 8265006123018195828766) (lf 1466539) (lf 1466539)) (node (lf 2056415) (lf 1130493676355878932) (lf 2056415) (lf 2056415)) (node (lf 1720444884563640382) (lf 82472901722126) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 13221601413) (lf 3424565) (lf 129754184122416) (lf 13221601413)) (node (lf 11611234443) (lf 85772107743256) (lf 11611234443) (lf 11611234443)) (node (lf 125907571875973) (lf 9371810775139363586092) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443613413) (lf 1130511269750145062) (lf 16443613413) (lf 16443613413))) (node (node (lf 2080497671) (lf 3195235) (lf 936839987864404006) (lf 2080497671)) (node (lf 1450033) (lf 8265006119719660945432) (lf 1450033) (lf 1450033)) (node (lf 7315480589) (lf 8265096208204882935862) (lf 7315480589) (lf 7315480589)) (node (lf 13503584176538450182190) (lf 1130534361642156102) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 17044108140563) (lf 963853888912908312) (lf 17044108140563) (lf 17044108140563)) (node (lf 105015777091751) (lf 9371810766343270563868) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098995421161226388) (lf 16845471756) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1103514964915290292) (lf 1153022668803866632) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1269907) (lf 819749701120606252) (lf 1269907) (lf 1269907)) (node (lf 499757) (lf 116559775957036) (lf 499757) (lf 499757)) (node (lf 8523604055) (lf 1130500273559961622) (lf 8523604055) (lf 8523604055)) (node (lf 3187075) (lf 1153018271159943182) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134560903) (lf 3408193) (lf 127556503011396) (lf 10134560903)) (node (lf 90673421184014633310388236) (lf 7084261376612771282968) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 118210990497927) (lf 7084369475098456277038) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798631) (lf 828759092217905179) (lf 7986798631) (lf 7986798631))) (node (node (lf 5436219407) (lf 3309935) (lf 936845485422542896) (lf 5436219407)) (node (lf 16308936883) (lf 6715326497336932417564) (lf 16308936883) (lf 16308936883)) (node (lf 14966988943) (lf 9371900862525073948744) (lf 14966988943) (lf 14966988943)) (node (lf 16040960233) (lf 138004682096728) (lf 16040960233) (lf 16040960233))) (node (node (lf 118207768879251) (lf 1008892084880957468) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953558553) (lf 117658348077086) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804116066455) (lf 1130531059214909452) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783959) (lf 1153052355618258952) (lf 17114783959) (lf 17114783959))) (node (node (lf 10551960965571011592206) (lf 900815587817930787) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8523341879) (lf 117659824472116) (lf 8523341879) (lf 8523341879)) (node (lf 193520556818520) (lf 13153894427) (lf 193520556818520) (lf 193520556818520)) (node (lf 3457297) (lf 134150351650836) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597573) (lf 3408159) (lf 1153012774138593302) (lf 1597573)) (node (lf 1351717) (lf 1008906383028650038) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702576) (lf 139652204838996) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892581) (lf 16509747227) (lf 1892581) (lf 1892581))) (node (node (lf 900803497552822404) (lf 3440973) (lf 15972810840) (lf 900803497552822404)) (node (lf 26941189349415) (lf 7379472332187444281368) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729259970569) (lf 9371954891426951331886) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908967) (lf 138001058037816) (lf 1908967) (lf 1908967))) (node (node (lf 46732801155093) (lf 3416479) (lf 891820484265033796) (lf 46732801155093)) (node (lf 134702322573461) (lf 7084324429206577840156) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101206729) (lf 1130493675550572552) (lf 15101206729) (lf 15101206729)) (node (lf 1153052362330144976) (lf 6493920521460625080328) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 13745439023113) (lf 1144003926154002462) (lf 13745439023113) (lf 13745439023113)) (node (lf 516123) (lf 7822230222052832739358) (lf 516123) (lf 516123)) (node (lf 778315) (lf 85221681332238) (lf 778315) (lf 778315)) (node (lf 140753999134904) (lf 1153018271025725452) (lf 140753999134904) (lf 140753999134904)))) (node (node (node (lf 1409392645) (lf 3244331) (lf 101166210285606) (lf 1409392645)) (node (lf 100617059360903) (lf 963886874261880899) (lf 100617059360903) (lf 100617059360903)) (node (lf 680003) (lf 8264952087519248678956) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 137999715860516) (lf 7047258181) (lf 7047258181))) (node (node (lf 1946263557) (lf 3391835) (lf 792723700276658212) (lf 1946263557)) (node (lf 131403519221927) (lf 7896017195049270280216) (lf 131403519221927) (lf 131403519221927)) (node (lf 128106595131529) (lf 8265096207105371308084) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315693613) (lf 1130537660042870852) (lf 7315693613) (lf 7315693613))) (node (node (lf 117110136316053) (lf 10201096216) (lf 1044949469739286608) (lf 117110136316053)) (node (lf 65424767508531) (lf 8264952078723155656732) (lf 65424767508531) (lf 65424767508531)) (node (lf 12544182333624451366932) (lf 1130534357481406472) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007157) (lf 6789194527430081380360) (lf 2007157) (lf 2007157))) (node (node (lf 101715094462613) (lf 14362632278) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056363) (lf 9371846796239801221150) (lf 2056363) (lf 2056363)) (node (lf 1728667) (lf 1130504671472320532) (lf 1728667) (lf 1728667)) (node (lf 9445881521099734106334) (lf 101164599672846) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1105927) (lf 3424567) (lf 17181311024) (lf 1105927)) (node (lf 8633859947400709554314) (lf 6715317487938654404632) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1026930679425286276) (lf 8265096202707324796972) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443547813) (lf 936839992360697894) (lf 16443547813) (lf 16443547813))) (node (node (lf 10671480971) (lf 3342691) (lf 140748629147686) (lf 10671480971)) (node (lf 4362477613) (lf 8265042148516679974936) (lf 4362477613) (lf 4362477613)) (node (lf 7315431437) (lf 9371954895824997842998) (lf 7315431437) (lf 7315431437)) (node (lf 17114718439) (lf 114359611883600) (lf 17114718439) (lf 17114718439))) (node (node (lf 47832447000599) (lf 1143997876691820568) (lf 47832447000599) (lf 47832447000599)) (node (lf 100617327796375) (lf 8265096193911231774748) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106587159) (lf 1130494775330652172) (lf 48934106587159) (lf 48934106587159)) (node (lf 69826975162455) (lf 1153029265873731592) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1279038238836817932) (lf 900827139401121836) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953559197) (lf 98967723868206) (lf 12953559197) (lf 12953559197)) (node (lf 1843423) (lf 1130533258909286422) (lf 1843423) (lf 1843423)) (node (lf 3318163) (lf 936826793724870670) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208351879) (lf 3522881) (lf 17181474884) (lf 11208351879)) (node (lf 97318390292645) (lf 8264852997332330070040) (lf 97318390292645) (lf 97318390292645)) (node (lf 1646665) (lf 8264961095818015064110) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 1130512369932877872) (lf 15638257863) (lf 15638257863))) (node (node (lf 5436219401) (lf 3178869) (lf 9002947953457562779696) (lf 5436219401)) (node (lf 1482805) (lf 7895918118056491204636) (lf 1482805) (lf 1482805)) (node (lf 14966907023) (lf 9371909876321398472788) (lf 14966907023) (lf 14966907023)) (node (lf 17248936169) (lf 1130533264412213352) (lf 17248936169) (lf 17248936169))) (node (node (lf 100615582834823) (lf 13087522846) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107974297) (lf 6641602572536254922782) (lf 101717107974297) (lf 101717107974297)) (node (lf 1108003719927611542) (lf 1130534357749841932) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577650871) (lf 7674485122781442850828) (lf 16577650871) (lf 16577650871))) (node (node (lf 105014031999119) (lf 1008913530592428078) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575607) (lf 109963377180726) (lf 12953575607) (lf 12953575607)) (node (lf 141302345474257) (lf 13288824902) (lf 141302345474257) (lf 141302345474257)) (node (lf 3195157) (lf 8560027921910960783380) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 548869) (lf 3293463) (lf 1153055654958497812) (lf 548869)) (node (lf 999903581552459918) (lf 900818886352986164) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819292319) (lf 109964048269376) (lf 12819292319) (lf 12819292319)) (node (lf 140752589668560) (lf 720923) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 7305658333200028598407) (lf 3293509) (lf 135253218738246) (lf 7305658333200028598407)) (node (lf 130304007577765) (lf 100065759117336) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933703852103) (lf 8265006131814288850990) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577781959) (lf 1130531061630828592) (lf 16577781959) (lf 16577781959))) (node (node (lf 1225023082331209736) (lf 3211639) (lf 1071953475720118320) (lf 1225023082331209736)) (node (lf 33538930286629) (lf 98966515908636) (lf 33538930286629) (lf 33538930286629)) (node (lf 1071978771065159822) (lf 138005219033115) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16040730801) (lf 140754334679156) (lf 16040730801) (lf 16040730801))) (node (node (lf 118209782145171) (lf 810734798842003486) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288703129) (lf 7895981169550786134046) (lf 106115288703129) (lf 106115288703129)) (node (lf 48934106603545) (lf 698139315632504846) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577896681) (lf 101164465455116) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 1204363) (lf 3178789) (lf 1153035863883120662) (lf 1204363)) (node (lf 99517413499013) (lf 954868679756480547) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197744817) (lf 6715398563727063498796) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925351) (lf 2097403) (lf 1925351) (lf 1925351))) (node (node (lf 9597722763) (lf 3424597) (lf 135255500439656) (lf 9597722763)) (node (lf 61026184060943) (lf 6641611576436974796824) (lf 61026184060943) (lf 61026184060943)) (node (lf 99135164195684672269221896) (lf 9371765743541136310324) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449976939) (lf 1130512371275055172) (lf 7449976939) (lf 7449976939))) (node (node (lf 86321931657363) (lf 3359103) (lf 1044942872669519940) (lf 86321931657363)) (node (lf 134702591025301) (lf 9371720694350722990108) (lf 134702591025301) (lf 134702591025301)) (node (lf 14295916691) (lf 1130504670667014152) (lf 14295916691) (lf 14295916691)) (node (lf 1153051262549885104) (lf 96766150443016) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 48932092846103) (lf 11677491246) (lf 48932092846103) (lf 48932092846103)) (node (lf 1548459) (lf 7379517371482252951582) (lf 1548459) (lf 1548459)) (node (lf 1827037) (lf 1071941932995690510) (lf 1827037) (lf 1827037)) (node (lf 2056435) (lf 8560226075896518934540) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630814725) (lf 3506477) (lf 17181229094) (lf 4630814725)) (node (lf 1035927981061849222) (lf 1008923970718318627) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1613893) (lf 7896026213243641315372) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 1130534359360454692) (lf 7852564549) (lf 7852564549))) (node (node (lf 85771370446980) (lf 3408225) (lf 140748494929956) (lf 85771370446980)) (node (lf 131403384938639) (lf 7822239225953552613400) (lf 131403384938639) (lf 131403384938639)) (node (lf 1044949476249731208) (lf 7379562420672666271798) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1957999) (lf 1130517868967493702) (lf 1957999) (lf 1957999))) (node (node (lf 6641530511650192507012) (lf 819738698689306648) (lf 1153055658985029712) (lf 6641530511650192507012)) (node (lf 65424633258007) (lf 7896026204447548293148) (lf 65424633258007) (lf 65424633258007)) (node (lf 117112149942421) (lf 140747891343368) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852433461) (lf 8560081958509419560968) (lf 7852433461) (lf 7852433461))) (node (node (lf 828746454143238280) (lf 17046683715) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575917) (lf 9371909846634584522782) (lf 4362575917) (lf 4362575917)) (node (lf 15101304989) (lf 1130533258775068692) (lf 15101304989) (lf 15101304989)) (node (lf 2105599) (lf 129751902421006) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1543626759) (lf 3359035) (lf 129754720993336) (lf 1543626759)) (node (lf 59926403964941) (lf 8264843990133075312664) (lf 59926403964941) (lf 59926403964941)) (node (lf 12027664485213765386246) (lf 6715425586424339398702) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986815079) (lf 1062940781927301158) (lf 7986815079) (lf 7986815079))) (node (node (lf 11745353871) (lf 3309929) (lf 7305793455477668479024) (lf 11745353871)) (node (lf 105564995961004) (lf 8265105198911463276568) (lf 105564995961004) (lf 105564995961004)) (node (lf 1495254455284170764) (lf 7896161332227578953792) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 1958063) (lf 1071971070926241872) (lf 1958063) (lf 1958063))) (node (node (lf 84022336846697872777953286) (lf 10469531676) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651925142) (lf 94568603549726) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151174) (lf 1130511268005314572) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13798732086116386258998) (lf 936823495189987336) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 846763051944411276) (lf 1008913530458210348) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564735) (lf 117659421818926) (lf 1564735) (lf 1564735)) (node (lf 2089183) (lf 16845668388) (lf 2089183) (lf 2089183)) (node (lf 3547567) (lf 96766955749396) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286739) (lf 3375389) (lf 108861718052886) (lf 286739)) (node (lf 319523) (lf 1144013272338382900) (lf 319523) (lf 319523)) (node (lf 17114325151) (lf 139650862661696) (lf 17114325151) (lf 17114325151)) (node (lf 827459) (lf 16846225512) (lf 827459) (lf 827459))) (node (node (lf 4899151881) (lf 3227975) (lf 129756331606096) (lf 4899151881)) (node (lf 6936768500368374268044) (lf 117657945423896) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933166964745) (lf 8265042160611307880494) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908841) (lf 1130537658700693552) (lf 1908841) (lf 1908841))) (node (node (lf 14161191059) (lf 3309943) (lf 1153055656837546032) (lf 14161191059)) (node (lf 64324987297813) (lf 116558702215196) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510223433) (lf 1130481580922486792) (lf 6510223433) (lf 6510223433)) (node (lf 17248919761) (lf 7674476113383164837896) (lf 17248919761) (lf 17248919761))) (node (node (lf 6715326495144419672198) (lf 900806791725080606) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 864792845495992472) (lf 7379481342685233922078) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 53332287332425) (lf 747682759824424974) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577798329) (lf 127552744914956) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1597587) (lf 3326245) (lf 107763145932836) (lf 1597587)) (node (lf 1026919682631049378) (lf 1008911880586788928) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1153027620231151800) (lf 8264925065921484406828) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925283) (lf 1130500274499485732) (lf 1925283) (lf 1925283))) (node (node (lf 13624270987) (lf 3424599) (lf 135255903092846) (lf 13624270987)) (node (lf 61026049777679) (lf 7822203197156533583896) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595147973) (lf 8265006135112823734324) (lf 128106595147973) (lf 128106595147973)) (node (lf 9224444023324234301610) (lf 138001863344196) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117108525670547) (lf 3506559) (lf 1153055658179723332) (lf 117108525670547)) (node (lf 9002857885867424759972) (lf 7379481341585722294300) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8929188018558074372242) (lf 1130512367248523272) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577896691) (lf 114358336749576) (lf 16577896691) (lf 16577896691))) (node (node (lf 48932092846089) (lf 12886237248) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564843) (lf 7379562407478526738462) (lf 1564843) (lf 1564843)) (node (lf 1810587) (lf 9932333076) (lf 1810587) (lf 1810587)) (node (lf 25502253116) (lf 8707908114877520871436) (lf 25502253116) (lf 25502253116)))) (node (node (node (lf 13221568645) (lf 3195187) (lf 114361021104176) (lf 13221568645)) (node (lf 7181033515) (lf 1144031961552699459) (lf 7181033515) (lf 7181033515)) (node (lf 97926681115941660810297348) (lf 7822284272944942678060) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 792724804284579878) (lf 16443580645) (lf 16443580645))) (node (node (lf 94568470126724) (lf 3514795) (lf 792724799788285990) (lf 94568470126724)) (node (lf 8781505959783715651726) (lf 7379562404179991855128) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5436432453) (lf 9371810780636921724982) (lf 5436432453) (lf 5436432453)) (node (lf 1648378493627318318) (lf 1062958374113345606) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 7822230220957683957892) (lf 900803493190197272) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730989123407855638) (lf 7822284264148849655836) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269653364932) (lf 1130484879725854732) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443547861) (lf 7674674271766769500168) (lf 16443547861) (lf 16443547861))) (node (node (lf 253979) (lf 810742501865848876) (lf 253979) (lf 253979)) (node (lf 4094074909) (lf 100067101294636) (lf 4094074909) (lf 4094074909)) (node (lf 6510338135) (lf 16845553686) (lf 6510338135) (lf 6510338135)) (node (lf 2105537) (lf 747675609374965774) (lf 2105537) (lf 2105537)))) (node (node (node (lf 4764917767) (lf 3522875) (lf 108864805060676) (lf 4764917767)) (node (lf 59926403915789) (lf 6420178589958019465240) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430052551) (lf 7896017207143898185774) (lf 14430052551) (lf 14430052551)) (node (lf 7449927751) (lf 1130537658029604902) (lf 7449927751) (lf 7449927751))) (node (node (lf 5435940877) (lf 3244399) (lf 891809489148756016) (lf 5435940877)) (node (lf 92487031301390908245950482) (lf 6346391615862070296604) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14966988999) (lf 9371909865326282195008) (lf 14966988999) (lf 14966988999)) (node (lf 17114718439) (lf 140751448268880) (lf 17114718439) (lf 17114718439))) (node (node (lf 84023517546408279848181766) (lf 900805692213452828) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1515577) (lf 105563719991326) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 85221547114508) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880279) (lf 1044909887320686600) (lf 16577880279) (lf 16577880279))) (node (node (lf 8117414155484147122316) (lf 819750793317302307) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523358271) (lf 105565196386356) (lf 8523358271) (lf 8523358271)) (node (lf 53332690018385) (lf 16845766704) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326217) (lf 114359142055956) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138821) (lf 3490077) (lf 135249997512726) (lf 1138821)) (node (lf 1368227) (lf 900819985864613942) (lf 1368227) (lf 1368227)) (node (lf 11806208975238779568176) (lf 139651399532616) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 876611) (lf 16846274670) (lf 876611) (lf 876611))) (node (node (lf 83572078723204) (lf 3457353) (lf 17181573200) (lf 83572078723204)) (node (lf 8707709974640019669132) (lf 6641602569237720039448) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535120437257) (lf 9371900848231422787630) (lf 44535120437257) (lf 44535120437257)) (node (lf 1621353597059760200) (lf 1130511270958104632) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1220629) (lf 3219847) (lf 8560181064089500958776) (lf 1220629)) (node (lf 101716973740197) (lf 6420241642551826022428) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101206729) (lf 10402988040) (lf 15101206729) (lf 15101206729)) (node (lf 17248886961) (lf 639585919782993928) (lf 17248886961) (lf 17248886961))) (node (node (lf 7896026205551489900678) (lf 1008895937332641822) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 499739) (lf 9371729702649489375262) (lf 499739) (lf 499739)) (node (lf 12691760790363645214744) (lf 891797947900542990) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17248886969) (lf 17181016076) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 1409359877) (lf 3326247) (lf 135250937036836) (lf 1409359877)) (node (lf 1368103) (lf 954873077803057219) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 7379508371979579588652) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 1130511269615927332) (lf 1876069) (lf 1876069))) (node (node (lf 3020136461) (lf 3277145) (lf 17181884534) (lf 3020136461)) (node (lf 97318524510351) (lf 7084360455804573614104) (lf 97318524510351) (lf 97318524510351)) (node (lf 128106595147913) (lf 8265042163909842763828) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315742765) (lf 1130533261996294212) (lf 7315742765) (lf 7315742765))) (node (node (lf 117108525703317) (lf 734173610880778264) (lf 1044943972181147718) (lf 117108525703317)) (node (lf 9002857885867424645268) (lf 9371729701549977747484) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327403610133) (lf 1130531058946473992) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880243) (lf 17180983304) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330573028832560988168) (lf 13423370312) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1466523) (lf 9371810767442782191646) (lf 1466523) (lf 1466523)) (node (lf 1826971) (lf 1130494775867523092) (lf 1826971) (lf 1826971)) (node (lf 1720444884563509310) (lf 90169483231246) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 11074183301) (lf 3522869) (lf 130853695766576) (lf 11074183301)) (node (lf 15772000427) (lf 6346382606463792283672) (lf 15772000427) (lf 15772000427)) (node (lf 125908377182341) (lf 7822320301741961707564) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676933) (lf 891803996086911014) (lf 15906676933) (lf 15906676933))) (node (node (lf 3154239495) (lf 3228003) (lf 8707800042780114944038) (lf 3154239495)) (node (lf 35737416622125) (lf 9371810764144247308312) (lf 35737416622125) (lf 35737416622125)) (node (lf 7315529797) (lf 9371900852629469298742) (lf 7315529797) (lf 7315529797)) (node (lf 17114718443) (lf 1130537660177088582) (lf 17114718443) (lf 17114718443))) (node (node (lf 17044108140551) (lf 1008889885857439768) (lf 17044108140551) (lf 17044108140551)) (node (lf 101717107859607) (lf 7822320292945868685340) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002017000365523092) (lf 738675560435449868) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023543) (lf 7674728314962298044424) (lf 2023543) (lf 2023543))) (node (node (lf 1269899) (lf 864785690750451747) (lf 1269899) (lf 1269899)) (node (lf 499741) (lf 117659287601196) (lf 499741) (lf 499741)) (node (lf 6376054815) (lf 1130511268676403222) (lf 6376054815) (lf 6376054815)) (node (lf 3260675) (lf 7674674275065304383502) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208302727) (lf 3440961) (lf 129755526299716) (lf 11208302727)) (node (lf 90673421238059478307651596) (lf 7379409281792660979736) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15503909063) (lf 7379517380278345973806) (lf 15503909063) (lf 15503909063)) (node (lf 6912794663) (lf 1130504673351368752) (lf 6912794663) (lf 6912794663))) (node (node (lf 3288440841) (lf 3342703) (lf 8560226095687728234544) (lf 3288440841)) (node (lf 12282388627) (lf 7084261378811794538524) (lf 12282388627) (lf 12282388627)) (node (lf 16040730767) (lf 9371909869724328706120) (lf 16040730767) (lf 16040730767)) (node (lf 17248936173) (lf 138005084799064) (lf 17248936173) (lf 17248936173))) (node (node (lf 87421443301511) (lf 1144000075715338268) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953542169) (lf 123155906297886) (lf 35737953542169) (lf 35737953542169)) (node (lf 1108007568553951430) (lf 1062934733606715404) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17114783927) (lf 1153055654153191432) (lf 17114783927) (lf 17114783927))) (node (node (lf 10551960982613777399830) (lf 954858784151683107) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228243487) (lf 123157382692916) (lf 4228243487) (lf 4228243487)) (node (lf 193520556818512) (lf 13154607172) (lf 193520556818512) (lf 193520556818512)) (node (lf 3490065) (lf 135249863294996) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1138823) (lf 3440927) (lf 792716003695263766) (lf 1138823)) (node (lf 55528894341157) (lf 1008906378532118582) (lf 55528894341157) (lf 55528894341157)) (node (lf 1441187619047669808) (lf 123159664394326) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925349) (lf 16510050422) (lf 1925349) (lf 1925349))) (node (node (lf 109961364447366) (lf 3457357) (lf 16375513176) (lf 109961364447366)) (node (lf 26941189349391) (lf 7822194189957278826520) (lf 26941189349391) (lf 26941189349391)) (node (lf 57730333810761) (lf 7084369478396991160372) (lf 57730333810761) (lf 57730333810761)) (node (lf 1908965) (lf 1130533261190987832) (lf 1908965) (lf 1908965))) (node (node (lf 46732801187861) (lf 3441021) (lf 1153030369411907652) (lf 46732801187861)) (node (lf 103916265447589) (lf 7379472334386467536924) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728595) (lf 747682759421771784) (lf 1728595) (lf 1728595)) (node (lf 1153052362330144944) (lf 1153002877594271752) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 31337759301653) (lf 1144001175226966046) (lf 31337759301653) (lf 31337759301653)) (node (lf 417835) (lf 7896017198347805163550) (lf 417835) (lf 417835)) (node (lf 778267) (lf 137998239465486) (lf 778267) (lf 778267)) (node (lf 135256306679992) (lf 7674674273965792755724) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 2483134469) (lf 3326251) (lf 114360350015526) (lf 2483134469)) (node (lf 127005875364007) (lf 1008922871206674467) (lf 127005875364007) (lf 127005875364007)) (node (lf 1614019) (lf 9371756731943835041836) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 1044925283906158628) (lf 7047258149) (lf 7047258149))) (node (node (lf 3020136461) (lf 3490139) (lf 1153018272636338212) (lf 3020136461)) (node (lf 105015240155279) (lf 8264952076524132401176) (lf 105015240155279) (lf 105015240155279)) (node (lf 128107132035209) (lf 9371900851529957670964) (lf 128107132035209) (lf 128107132035209)) (node (lf 892973) (lf 1130538759554515012) (lf 892973) (lf 892973))) (node (node (lf 99516339626117) (lf 774708756306296856) (lf 1062963868517204048) (lf 99516339626117)) (node (lf 31339772698647) (lf 9371756723147742019612) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544308436063486623764) (lf 1098963530357309448) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7852679253) (lf 7231916385199915925512) (lf 7852679253) (lf 7852679253))) (node (node (lf 101715094462601) (lf 15033720928) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056347) (lf 7896161313535881281566) (lf 2056347) (lf 2056347)) (node (lf 2056395) (lf 1130511268542185492) (lf 2056395) (lf 2056395)) (node (lf 9445881521099734106302) (lf 107761669537806) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1006706695) (lf 3506487) (lf 107764488110136) (lf 1006706695)) (node (lf 1417261) (lf 7084252369413516525592) (lf 1417261) (lf 1417261)) (node (lf 8412670170696942895236) (lf 9371900847131911159852) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 1130517866820010022) (lf 15369543845) (lf 15369543845))) (node (node (lf 11745222795) (lf 3178857) (lf 7674674293757002055728) (lf 11745222795)) (node (lf 106114751783085) (lf 9371846792941266337816) (lf 106114751783085) (lf 106114751783085)) (node (lf 1495254455284219972) (lf 7822320312737077985344) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 1958119) (lf 138002668650576) (lf 1958119) (lf 1958119))) (node (node (lf 30238650327059) (lf 1144003925751349272) (lf 30238650327059) (lf 30238650327059)) (node (lf 135801968418983) (lf 9371900838335818137628) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426915254343) (lf 792718755963994124) (lf 65426915254343) (lf 65426915254343)) (node (lf 69826975162423) (lf 7674737322161552801800) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1279055281468424212) (lf 954857684640227372) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 12685058221) (lf 100067235512366) (lf 12685058221) (lf 12685058221)) (node (lf 15101321375) (lf 1130537656955863062) (lf 15101321375) (lf 15101321375)) (node (lf 3350935) (lf 140747018534926) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3547567) (lf 114362497499206) (lf 13355835527)) (node (lf 97318390292621) (lf 9371657641756916432920) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535120453701) (lf 9371765740242601426990) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257831) (lf 936845489918836784) (lf 15638257831) (lf 15638257831))) (node (node (lf 1225005487863463944) (lf 3195253) (lf 9076734929752535203888) (lf 1225005487863463944)) (node (lf 31339638579237) (lf 8264852999531353325596) (lf 31339638579237) (lf 31339638579237)) (node (lf 16040648847) (lf 9371954912317672259668) (lf 16040648847) (lf 16040648847)) (node (lf 16040927441) (lf 1130534363923857512) (lf 16040927441) (lf 16040927441))) (node (node (lf 118207768879239) (lf 774708756708950046) (lf 118207768879239) (lf 118207768879239)) (node (lf 12416639157) (lf 6715389548831227346974) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568553853078) (lf 1098963530625744908) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 135805995245751) (lf 81373255860236) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 122606218043535) (lf 1144009973803499566) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575599) (lf 116560447045686) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564942032) (lf 16845946950) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3277077) (lf 7674638249566820237332) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 155655) (lf 3326231) (lf 96767089967126) (lf 155655)) (node (lf 8191210140077751713934) (lf 954862082686738484) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325175) (lf 116561118134336) (lf 17114325175) (lf 17114325175)) (node (lf 140752589652176) (lf 1269848) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 1122313) (lf 3342661) (lf 17181491270) (lf 1122313)) (node (lf 103915728511117) (lf 105563317338136) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729796874311) (lf 9371810776238875213870) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 1062946279485440048) (lf 16577781927) (lf 16577781927))) (node (node (lf 1543675923) (lf 3228023) (lf 1098975073886994480) (lf 1543675923)) (node (lf 31339638464533) (lf 100066027552796) (lf 31339638464533) (lf 31339638464533)) (node (lf 1071978771065127054) (lf 698134917183275016) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 17248919785) (lf 5239505895649074839560) (lf 17248919785) (lf 17248919785))) (node (node (lf 100615985488007) (lf 819744752982736926) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953526453) (lf 8264916051025648255006) (lf 12953526453) (lf 12953526453)) (node (lf 53332287348809) (lf 10403037198) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577896633) (lf 107761535320076) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 1335435) (lf 3195173) (lf 140747555405846) (lf 1335435)) (node (lf 125906229502117) (lf 954868679756505152) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197695665) (lf 7084333445201925619756) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892547) (lf 747687708499165220) (lf 1892547) (lf 1892547))) (node (node (lf 11476770955) (lf 3539285) (lf 17181769832) (lf 11476770955)) (node (lf 25841409253391) (lf 6715398552731947221016) (lf 25841409253391) (lf 25841409253391)) (node (lf 99135754491495030974873608) (lf 7379562419573154644020) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7449960523) (lf 936856485035114564) (lf 7449960523) (lf 7449960523))) (node (node (lf 99516071190675) (lf 3383707) (lf 140750642413636) (lf 99516071190675)) (node (lf 103915996881045) (lf 6641611578635998052380) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309215443) (lf 882790748243132424) (lf 16309215443) (lf 16309215443)) (node (lf 7986913395) (lf 101164197019656) (lf 7986913395) (lf 7986913395))) (node (node (lf 31337759285257) (lf 13087653934) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548443) (lf 7822239229252087496734) (lf 1548443) (lf 1548443)) (node (lf 1810643) (lf 1130534357884059662) (lf 1810643) (lf 1810643)) (node (lf 2056427) (lf 8707800028486463782924) (lf 2056427) (lf 2056427)))) (node (node (node (lf 9463472261) (lf 3359023) (lf 101166881374256) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 1008923970718318659) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5704851525) (lf 8264961094718503436332) (lf 5704851525) (lf 5704851525)) (node (lf 7852564517) (lf 1130537657895387172) (lf 7852564517) (lf 7852564517))) (node (node (lf 94567463469188) (lf 3440993) (lf 6789194543922755797030) (lf 94567463469188)) (node (lf 7010555477762724118670) (lf 7896026202248525037592) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1663051) (lf 7822284278442500816950) (lf 1663051) (lf 1663051)) (node (lf 69826438324271) (lf 108862053744710) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7822122132367603810436) (lf 819744752580083736) (lf 140753326932056) (lf 7822122132367603810436)) (node (lf 65424633159703) (lf 8264961085922410414108) (lf 65424633159703) (lf 65424633159703)) (node (lf 134705007206597) (lf 140754333794312) (lf 134705007206597) (lf 134705007206597)) (node (lf 13724904574675183108148) (lf 1153018270757289992) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 101165338640520) (lf 783720904101576748) (lf 101165338640520) (lf 101165338640520)) (node (lf 4362575901) (lf 9371954882630858309662) (lf 4362575901) (lf 4362575901)) (node (lf 14832803997) (lf 1130537656821645332) (lf 14832803997) (lf 14832803997)) (node (lf 17249067201) (lf 130851414065166) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 2617368583) (lf 3391803) (lf 130854232637496) (lf 2617368583)) (node (lf 26941055082509) (lf 9371648634557661675544) (lf 26941055082509) (lf 26941055082509)) (node (lf 12027736542807803314182) (lf 7084360467899201519662) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047274567) (lf 1130533259983028262) (lf 7047274567) (lf 7047274567))) (node (node (lf 783713206178758790) (lf 3342697) (lf 7674728336952530599984) (lf 783713206178758790)) (node (lf 1466419) (lf 9371909843336049639448) (lf 1466419) (lf 1466419)) (node (lf 14027415751) (lf 8265096213702441074752) (lf 14027415751) (lf 14027415751)) (node (lf 17114718443) (lf 1130534362313244752) (lf 17114718443) (lf 17114718443))) (node (node (lf 84023517438318590189256710) (lf 810733699330375708) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076626847213796245654) (lf 95668115193886) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103366625961301253300994070) (lf 891797947766325260) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13798700558169410289718) (lf 8560226073697495678984) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 990878240020267148) (lf 1144008874291871788) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592311) (lf 123156980039726) (lf 4362592311) (lf 4362592311)) (node (lf 1826975) (lf 11141341222) (lf 1826975) (lf 1826975)) (node (lf 3178761) (lf 101165002326036) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548883) (lf 3391773) (lf 114359276273686) (lf 548883)) (node (lf 352291) (lf 1144013269854871604) (lf 352291) (lf 352291)) (node (lf 9371810785588483047582) (lf 116561655005256) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 876647) (lf 15838961772) (lf 876647) (lf 876647))) (node (node (lf 9740205143286557491204) (lf 3260743) (lf 130855843250256) (lf 9740205143286557491204)) (node (lf 8707709976289488486564) (lf 123155503644696) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729259986953) (lf 9371846805035894243374) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621353597059760200) (lf 1130538758212337712) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 12013723795) (lf 3342711) (lf 1153056756349190192) (lf 12013723795)) (node (lf 93089501971846011145191444) (lf 117658213859356) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 663625) (lf 698139315229851656) (lf 663625) (lf 663625)) (node (lf 17248919729) (lf 78074452492296) (lf 17248919729) (lf 17248919729))) (node (node (lf 7895918115861830975622) (lf 954849988058832926) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516157) (lf 7822203200455068467230) (lf 516157) (lf 516157)) (node (lf 53332287332377) (lf 1130494775464869902) (lf 53332287332377) (lf 53332287332377)) (node (lf 17248985321) (lf 129751768203276) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 7158066364012550996100) (lf 3162407) (lf 114360215797796) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 1008911876090257472) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1153027620231151792) (lf 9371729710346070769708) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1990851) (lf 828752501791981604) (lf 1990851) (lf 1990851))) (node (node (lf 7453250302387237781643) (lf 3490135) (lf 17181818990) (lf 7453250302387237781643)) (node (lf 91276186993368266130636814) (lf 7895990173451506008088) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 110514274869385) (lf 9371810779537410097204) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941613) (lf 1044942876092203076) (lf 1941613) (lf 1941613))) (node (node (lf 117110136283283) (lf 3539327) (lf 936857580050448454) (lf 117110136283283)) (node (lf 9002857885867424759956) (lf 7822203199355556839452) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1744981) (lf 936833943771676680) (lf 1744981) (lf 1744981)) (node (lf 16443662547) (lf 9127526408) (lf 16443662547) (lf 16443662547))) (node (node (lf 10330428896601853558792) (lf 13087801408) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564827) (lf 7822284265248361283614) (lf 1564827) (lf 1564827)) (node (lf 1827027) (lf 10403086356) (lf 1827027) (lf 1827027)) (node (lf 208914994790460) (lf 1153051256375050252) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 10000375941) (lf 3277107) (lf 11811881008) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 1144037459110920259) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 125908377215173) (lf 7896071249239915102252) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241477) (lf 1130500274633703462) (lf 15638241477) (lf 15638241477))) (node (node (lf 1171471) (lf 3539297) (lf 1153018272770555942) (lf 1171471)) (node (lf 8781505959783715618958) (lf 7822284261949826400280) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7315529803) (lf 8265042165009354391606) (lf 7315529803) (lf 7315529803)) (node (lf 1648386740300103726) (lf 1130533262130511942) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 7822230220957885309060) (lf 954846689523949592) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93696104730988573316399126) (lf 7896071240443822080028) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 990909030104334484) (lf 698140415009931276) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16443547829) (lf 828737104132898824) (lf 16443547829) (lf 16443547829))) (node (node (lf 1286299) (lf 810742495423397932) (lf 1286299) (lf 1286299)) (node (lf 499765) (lf 105564659515436) (lf 499765) (lf 499765)) (node (lf 8523620447) (lf 738675561106538518) (lf 8523620447) (lf 8523620447)) (node (lf 17248821441) (lf 7674638246268285353998) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4765048839) (lf 3350935) (lf 114362363281476) (lf 4765048839)) (node (lf 90671650296583557193433100) (lf 6641539518842936737816) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15503794375) (lf 8264952088618760306734) (lf 15503794375) (lf 15503794375)) (node (lf 7449927719) (lf 1130538757541249062) (lf 7449927719) (lf 7449927719))) (node (node (lf 3288457225) (lf 3260783) (lf 8560181059691454447664) (lf 3288457225)) (node (lf 12282405043) (lf 6420178592157042720796) (lf 12282405043) (lf 12282405043)) (node (lf 16040730823) (lf 9371954901322555981888) (lf 16040730823) (lf 16040730823)) (node (lf 140203773452463) (lf 138004279394392) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 87421443301523) (lf 954848888546943004) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953558581) (lf 109961766567966) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116164759) (lf 137998105247756) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577880247) (lf 140746615881736) (lf 16577880247) (lf 16577880247))) (node (node (lf 1302559) (lf 819750800632234030) (lf 1302559) (lf 1302559)) (node (lf 4228309039) (lf 109963242962996) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457315920) (lf 12349300792) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3375377) (lf 9932832788) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204357) (lf 3522845) (lf 17181098006) (lf 1204357)) (node (lf 1400995) (lf 954863182198366262) (lf 1400995) (lf 1400995)) (node (lf 11806208975238779568176) (lf 117661971955796) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 942147) (lf 16375513115) (lf 942147) (lf 942147))) (node (node (lf 900803497552822404) (lf 3375437) (lf 15570108504) (lf 900803497552822404)) (node (lf 8707709976289488437388) (lf 6715389545532692463640) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57730333745221) (lf 8265105211006091182126) (lf 57730333745221) (lf 57730333745221)) (node (lf 197919140266056) (lf 1130512370469748792) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 29139004497941) (lf 3375485) (lf 936849883469054008) (lf 29139004497941)) (node (lf 101716973740181) (lf 6641602571436743295004) (lf 101716973740181) (lf 101716973740181)) (node (lf 1712329) (lf 16845438984) (lf 1712329) (lf 1712329)) (node (lf 15638077617) (lf 1152999579059339272) (lf 15638077617) (lf 15638077617))) (node (node (lf 7896026205551422750854) (lf 1008893184392585246) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516147) (lf 7084360459103108497438) (lf 516147) (lf 516147)) (node (lf 12691792317210438467608) (lf 1130512367651176462) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 140753999134952) (lf 7674638245168773726220) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 2483101701) (lf 3162411) (lf 17181212708) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 963880277192015939) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 581699) (lf 7822230229749414133804) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 891802896575283236) (lf 7315726437) (lf 7315726437))) (node (node (lf 237581) (lf 3293529) (lf 6789149506826970382372) (lf 237581)) (node (lf 105015240155303) (lf 7379508360984463310872) (lf 105015240155303) (lf 105015240155303)) (node (lf 128107132035269) (lf 9371846808334429126708) (lf 128107132035269) (lf 128107132035269)) (node (lf 893029) (lf 1071964473856475204) (lf 893029) (lf 893029))) (node (node (lf 99516071190661) (lf 711652308504789016) (lf 140750776631366) (lf 99516071190661)) (node (lf 1499191) (lf 7084360458003596869660) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 1130533257969762312) (lf 64327135043605) (lf 64327135043605)) (node (lf 16309182643) (lf 1153011673687425032) (lf 16309182643) (lf 16309182643))) (node (node (lf 10330573028832560971784) (lf 14228414548) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 2056371) (lf 7822320294045380313118) (lf 2056371) (lf 2056371)) (node (lf 1728715) (lf 792718756500865044) (lf 1728715) (lf 1728715)) (node (lf 1720444884026638398) (lf 91268994875406) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 13221666949) (lf 3359031) (lf 134152230699056) (lf 13221666949)) (node (lf 11745452171) (lf 6420169582758764707864) (lf 11745452171) (lf 11745452171)) (node (lf 1026937276696404162) (lf 8265042159511796252716) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15906676901) (lf 1130512369261789222) (lf 15906676901) (lf 15906676901))) (node (node (lf 3154370575) (lf 3260771) (lf 1153035864956862502) (lf 3154370575)) (node (lf 3288719405) (lf 7822320290746845429784) (lf 3288719405) (lf 3288719405)) (node (lf 5436383245) (lf 8265105215404137693238) (lf 5436383245) (lf 5436383245)) (node (lf 1958123) (lf 1130538759688732742) (lf 1958123) (lf 1958123))) (node (node (lf 30238650343447) (lf 1008895936929988632) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802102669479) (lf 8265042150715703230492) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653250196) (lf 1130493675819008012) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 69826975260759) (lf 882780299661443080) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1286173) (lf 864785690951942188) (lf 1286173) (lf 1286173)) (node (lf 12953559221) (lf 123156845821996) (lf 12953559221) (lf 12953559221)) (node (lf 8523603999) (lf 1130512368188047382) (lf 8523603999) (lf 8523603999)) (node (lf 3285391) (lf 828740402667782158) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355786375) (lf 3473729) (lf 134153572876356) (lf 13355786375)) (node (lf 90673421238057828838834188) (lf 7822131139562495524888) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14430036103) (lf 7822239238048180518958) (lf 14430036103) (lf 14430036103)) (node (lf 16040927463) (lf 882802294390292528) (lf 16040927463) (lf 16040927463))) (node (node (lf 5435924489) (lf 3482023) (lf 8707800048277673082928) (lf 5435924489)) (node (lf 16308953267) (lf 7379409283991684235292) (lf 16308953267) (lf 16308953267)) (node (lf 16040681671) (lf 9371954905720602493000) (lf 16040681671) (lf 16040681671)) (node (lf 16040960209) (lf 138005219033176) (lf 16040960209) (lf 16040960209))) (node (node (lf 100615985504407) (lf 10940039198) (lf 100615985504407) (lf 100615985504407)) (node (lf 1405154423445291032) (lf 139648580960286) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 999917328870719638) (lf 1130533258238197772) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577781975) (lf 78074720927756) (lf 16577781975) (lf 16577781975))) (node (node (lf 10551960982613777399822) (lf 1008901980485435427) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523341871) (lf 139650057355316) (lf 8523341871) (lf 8523341871)) (node (lf 193520556769360) (lf 16845930564) (lf 193520556769360) (lf 193520556769360)) (node (lf 3522833) (lf 17181081620) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204359) (lf 3473695) (lf 1153018271696814102) (lf 1204359)) (node (lf 10773348923200854310916) (lf 1144014371850010678) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1441187618913452080) (lf 139652339056726) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1990885) (lf 16846340214) (lf 1990885) (lf 1990885))) (node (node (lf 109961364447364) (lf 3490125) (lf 16509747288) (lf 109961364447364)) (node (lf 61026184060971) (lf 7895981166252251250712) (lf 61026184060971) (lf 61026184060971)) (node (lf 48933703852041) (lf 7822239241346715402292) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638241481) (lf 1130537659237564472) (lf 15638241481) (lf 15638241481))) (node (node (lf 83417800140907063963435012) (lf 3473789) (lf 936856480538820676) (lf 83417800140907063963435012)) (node (lf 103916265447573) (lf 7822194192156302082076) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839167571) (lf 1130494775062216712) (lf 5839167571) (lf 5839167571)) (node (lf 1071986469257216176) (lf 82472499068936) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 48929945346069) (lf 11544059948) (lf 48929945346069) (lf 48929945346069)) (node (lf 11584834534455200006170) (lf 8264952079822667284510) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 680011) (lf 1130531059349127182) (lf 680011) (lf 680011)) (node (lf 140753999036600) (lf 828739303156154380) (lf 140753999036600) (lf 140753999036600)))) (node (node (node (lf 4630618117) (lf 3375405) (lf 11140792358) (lf 4630618117)) (node (lf 819750800901554310) (lf 1008922871206674499) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630403) (lf 7084369473998944649260) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 1062939682415673380) (lf 7852630117) (lf 7852630117))) (node (node (lf 95118293049483) (lf 3539291) (lf 1153022670682914852) (lf 95118293049483)) (node (lf 96218744414351) (lf 9371756720948718764056) (lf 96218744414351) (lf 96218744414351)) (node (lf 1044949476249747652) (lf 8265105214304626065460) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906726061) (lf 140754334285892) (lf 15906726061) (lf 15906726061))) (node (node (lf 117108525670533) (lf 774702703288090648) (lf 1071971067906162768) (lf 117108525670533)) (node (lf 65424767508519) (lf 7084369465202851627036) (lf 65424767508519) (lf 65424767508519)) (node (lf 12544308434414017740820) (lf 1130537656016338952) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7852679221) (lf 7305703361494888349704) (lf 7852679221) (lf 7852679221))) (node (node (lf 101715094446217) (lf 15033172035) (lf 101715094446217) (lf 101715094446217)) (node (lf 9224227824150015983770) (lf 8265096195010743402526) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1663131) (lf 1130512368053829652) (lf 1663131) (lf 1663131)) (node (lf 9445881521099733975230) (lf 114358739402766) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1543577607) (lf 3178809) (lf 114361557975096) (lf 1543577607)) (node (lf 59926672416811) (lf 7379400274593406222360) (lf 59926672416811) (lf 59926672416811)) (node (lf 1026937276495052932) (lf 8265105209906579554348) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9003074085041038983332) (lf 137999850078246) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 96217938911367) (lf 3211625) (lf 8560118009296671146032) (lf 96217938911367)) (node (lf 11879702701) (lf 7896161310237346398232) (lf 11879702701) (lf 11879702701)) (node (lf 1495239061718728716) (lf 7896107289032050409536) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 16040911023) (lf 1130531063778312272) (lf 16040911023) (lf 16040911023))) (node (node (lf 47830836371475) (lf 1143997876692082712) (lf 47830836371475) (lf 47830836371475)) (node (lf 135801968320663) (lf 8265105201110486532124) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106488855) (lf 1130500272888872972) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826975031351) (lf 891787498916200456) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1279055281468424204) (lf 963864884029186092) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 12685058205) (lf 105564793733166) (lf 12685058205) (lf 12685058205)) (node (lf 1827031) (lf 1130538756467507222) (lf 1827031) (lf 1827031)) (node (lf 3416479) (lf 82473304375316) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11208417415) (lf 3178821) (lf 13288276038) (lf 11208417415)) (node (lf 95119232770189) (lf 94568200896536) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933166964805) (lf 7379562416274619760686) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577847527) (lf 1130517867491098672) (lf 16577847527) (lf 16577847527))) (node (node (lf 1225023080049508360) (lf 3277173) (lf 1153035865627951152) (lf 1225023080049508360)) (node (lf 64325255864371) (lf 9371657643955939688476) (lf 64325255864371) (lf 64325255864371)) (node (lf 1071978771065159878) (lf 9371954913417183887446) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16040927409) (lf 1130534364192292972) (lf 16040927409) (lf 16040927409))) (node (node (lf 118209782161559) (lf 774706001822973982) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288719513) (lf 7084324430306089467934) (lf 106115288719513) (lf 106115288719513)) (node (lf 9076798001593970114710) (lf 1130537656284774412) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310192311) (lf 90169349013516) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 855771350710796430) (lf 1144009971319988270) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575583) (lf 117659958689846) (lf 12953575583) (lf 12953575583)) (node (lf 123709958095056) (lf 13959299099) (lf 123709958095056) (lf 123709958095056)) (node (lf 3293461) (lf 792714904183635988) (lf 3293461) (lf 3293461)))))))
set_option maxRecDepth 524288 in
private def p37804 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a560a0832ea527029407352918bbe1702947c0a5018d4a3610a928b8d0e091a2b4c3fd0ad14a262d285a909fd181e21e85c308bd080e2f382028c0b181c2d2860490db0e7c43e886ca50f14a42f18574a50b0d34941c92b10b7244442d5281887a196422f85c70a96107a93fc28f052e094c0624205881208120f5c1cf03d549f62ee85fea4f70294062527983aa073c06252778a461ce247ec8df122a23f293ac21704a600ba939c33f047149c61fe842891131f9c3e9c7d31112119a937c0210c6549b633a8467886e119a935c43700de11a247fc82911e223fa934c2ef077d499e10a86830c654996038923a904f209c931c9150fd14986349925f846e49768bd88dca4b7222448987e6a4b31d7c70f52579d3e0c1c6e3525580e21402929c53924a32474452c91111491cce31987a50e66170248cc3e9082d1f7e48c87df118a17ca927c43708c54936412924b92262222924c33f17f5491e105821ea48b01c403b8500a4831e9492052438bb617fa920c72f0b8148fe183863d0082088291ec63b092e1a5242fc20d00d60cf411b882f86ee20bc489885ea477094405580e6a473042c0a3523782f2178c10340cd8bd210343e040c98192005406652358a2204028c0c405230148ae91585f2a46707341f8815703e9482e1f4920aa4630f4c35e87aca45f0f242e6922d8bea48ae20d92299196233443c46e783a2080a2b4c25105ba0b32219c5690fc220720eec1cb0be614d40ee414f89921e9c2f286e70f820eb435641498292005c0a744318426012c32d83230461027e21983a10861027604f80130139489e039809ca44b015c22c52238152031a910c7a30ed61efc2d78738a43f17d490ec7b72423249446151a985ba46a2405c9111015481e20587c2a40b193c22b52038cc61a5a004c06301ee03d4004907d20961c648434fc38c7a087a7dac2150485002607b805f00ba002480784f11f650ade10a8fb4801303dc031805d00120adc7df91cf211d0ade004805d09e213bc7e3400981ea03dc030805d00b600248268fbf207a0ae4045c2150d12090a004c0890116018402e805b2406002490282b7243613c47e142b7842a1a2415c8fc309620adc9084009a406018402e8009240a1a3402d91c906aa0d7c38c879e8013480c044808b00c2017400492049f6b0d54122400985721a2410a843f00b6002423c82b7a40e0912004c21509563f047de8009056e3ed426d8fb11f8a01541428657045d1ffe1c1879e8fb7101c3de45478fb61ffa2a1c5430a8e170290dc2150cfa090a90cc0ab057e039a90bc7670c161a528f5c00b000247aa90ac2f7077d484e3a8879ca42310fc258867b08f1483e1778362a41b015c0a5520b8792106a45ad1ed10c11f5e3eb88b50b2948260858192a40f05fc54447c38f461f0a431c8f110c508fe10a823ea40b13c47db520381ea03dc031805d2399480621e845ea3ff10f41098059005d47f632a8456a3f7195422f51f9a3e61a523fdc9150ff547de46e88e9922623a28fac7db120113b627384ed0ada17026d2cda71b4a17028f9d1ed11bd47c632e805908b547be4608884a3db245441351e98a662b5a416c0550652052a004c6630c76002400086950172239c10f87dd8fba20b2057c1d5015d0ade29991e885670adc15983bea3d3002c000863b0cc647a28f5c63b23d31a548da844c915b23c445a4819915a20628f3c4f109de0b323f2c8230bea1f9446751d7a3ae20628f2c6c50599478e3438244a3c3085412351df821e06328eec10b0319457e2e2915ea3b7039416651d987c207a28ebc9271185475609f812d005d474e0948139005d474612882cc83d3171c0f451cf89ea13f483e51cda09a3ee4278904a840b179c0e880e50409472e3d185e50de21f028e4c2150d12091a8e3c3db085d09c63578270a377073c8dd47fd91e21ff242ac7e510a94716386870f0e0e43d28e1c915110147063448244a37f230c454c927115146f640788c49083246c42048afa2de2312456c927122d1f863f088ac90bb22bc466885ca3770f6c0f551b9910a230441548b38b2a220448a88b28f7b1e8c3de51b78d2a46d6440891511bd46ce4298911123946c612882c8a35f456c49051ad81621abc8d051ab924a245a8d4c3d90851469e1c29164a34b0dac1d982d0a347085c10c83bea3430944149519f874a0b228c2c3e7230946768c58418a33721cc407c91b101d1fd68c584168fc71f8c3fa48378fa620dc127519981be08128cbc31110e6214648d8850a32b110422185c0a327147c2b4519185de463e12883dd077d46360e581dca31745bc439518987be461e099841e98eb0fa41f38c74a30b0ba41a65183827607228c0c1d102ee080a8bfc65908b945f6412917b922620ba8bcc0d71f7145de497841710f71f9443d48d18fa6234430c484991ee2122423c927108d45d6085802ea2e7074410251718a4215428b7c91b123145b6438916b924e20628b4c92d104323344104925924e24928b3c0b1052545961eb8428a2c7186446e891311a14586492892710e1457e1f081eaa2bb0fa41e381cb05aa106c05a887903be456e3f18814a2b3072c05a81df22af04048aac80f12361fc20f4c1cf026a07a220fc1cf03d1107620f838f0839454e0e583c703b945460e685d107d607d28a7c37307ce10728a6c4c909fd) (ReplayFast.packedGroup 6 0x18622d1c8bf0b4521a645c85a290cf22f42d1484f9176168a1cfc86b073d2136434839e9097219c1cf42ed909a0bb241ec84b05d920ee42782ec849f20ec12748399072093a3eac83d049d00463ea80108fb31f64008531f839e4c7a987c069261d4dee2e2927ca5ef01bc97b52ef891a4bba952c213254949de3d29276843f190c10f52bd8f464af2936c06f24d948de0e89236a44b10f491251a987fa46a28fec43d23f947ee21e91faa40b10f490242b780fe0ada90cc07b2431457e0e7915e8227074c08947398f4a1ce212dc21704b51eee3d187ba8f7f1e8c3df47c18f461f02120c215048107960e781e483cf073c0f341ed839e07b2119c213046508c61098230845b084c116422f842608ba22cc43d08b11ab63d386ac88f310fc23c42f984320be2296c4430a5908ae109822a84030744100420783a2081a0ffc1d103fd4de61ea87aa88b710f422d4457887a115a8f1c07f23c51bc62f286f0a6771a1499d52f580fe4bd2989c07b262503363d180cca393020c8e451f1887a47c29bbc3b3075a0d8a231c667086e4b94231537582de00ba983c497260d4dce0399227837a026a18dc1bd244d08e6334820d26b608e214bc31b077d090e03a82150572090a148c291074a0a5a9b8c5a90a094dbe372871ea5b3125c96c536d8ef615e29b5c04325b14c069808144a6d3013425f53678b4a16a428053658caa4c628c8c4032321205640a839f119a21aa9b1c2fb029520d64378834a6c3039c172929301561c3c14a525f841a480c151925ea4c308341519260a40f1784903535f8cce4a5a983c043247a46d496c4807a60e201a9aec07501354d6e92e8694a3c708541af91e2848f085412381fea6b316dc2bf43578bbe15e21a8c21506ae1a1c1204245842a0914121835105654bf610a92fca6af14e446288a39236228a96cc4350c764b629aac55d18214d06030869526824d3a9a9c561068e239a9a5d19b08294a8e21b934a8a931524951444d886a11329a8c20d04714c6e1068669263522263338888a51701fc10a835f2515485e333846691cf19a41068239106a21bc473890f242d470610a91c0a69f00d40d4808ea69b0374017534b8abe11a296fc20d25bd47061aa91c0a69319a49795347815217029a2c63b0cc61a4a9a1c639254d4bf634392fca5371fb494d8692a6834a6c3f646f18de2481a99fc765011d4c460df93248ae315c4988533d89f6170299dc43f010215cc23c48d38d9a1864475891511a54ce602b845a8da7083433782ad0d4a08e499886d28ce7018433948ef921623c4477533787da487e2e7921e8a0f1dec994400d8cd61a943b38905121e245443788d3100e1864006816a8a07140c2d88506a66b191429b8746a4e70cfc417927291db242447653338d9a4cc641a886f11e921964938865073d4cbe20087c9085d4bce10692f2a643157c990532d90de201a995c7ed10de224c232c43708c94c8621b867526420cf497b5329842a4702339c67324e61c9c3b3930710694c9e3bd83668aaf06e404d45538aa6169c2ab53258092026a991c77b0af5117621e845ca6434bac234531f8b8e079a981c5b70b6215d2440c881122a01bc981487f808614cc083844d02d621fc400c91310014c761a08766a6370cf411c5319887a014c22d531785321b3218fc31f062e0efa98ac06325e34bc40475273841a49ca989c2b924354bae9758890a62315ac2e0530f8cda119a986c04f01894c2e0bf81c6a6131dac31952ef80c64bba983c86f121d4c1648a88d30c3147d610a8244910b47d444249039226240a981c88b24d94c0601280caa5ff083403092738ce649ca97ec357048948260dd9208a4c7203c40d476984b20efa3b2d263110118463b486110ec94bee01c857ca5f319ac36652f7841a19d411c52f58cfa0ada979c2a1046d4bc63f6886f112649b2977c4370ce2157423452ed881a17a437352d5a5aa20d2964c669067a4b2492e92e6850f0a1c13e83bea5d7230441952e98512031a973c6370d294b9634a92e3a4962372970c28703c24a8296fc2a3046d15f621a86450a6211322bdc57b0b5e15f296ec5210af14b6e39686590c654b66299844ca2ff10f48bf52d7868e4b2296ac86f11ce1a42969d2a700c64b4647287eb811e0da646087ea86cf0d9c1d58368a59f011c947523f841648fa964c20d25914b36106833f0472497434b52cb802e004c0c652c98cd201ac11c43358ee61dd40c84331866a0e8c19852c7839a173c1fc87b522d207d2962c5df08da15d28e0c08323814b0e0bc85e30af14b0609a85c70aa1180e28c85db0c054afe30c876111a6245448252bd8bca1b843dd51cb8816472a95dc3c907a630ca7f3c047012a00740634195832a3f9c0d49060832b069c0d68fee8323065400f81908fb71dd43ed52b9a16640dc1868ff6a56f084c028822aa0230fac2e8922a9fbf3f7c7f79061033a40427efd2b71fce06947ef52b78356067c80452b582160512959c51b25631f2c30252af8b8617fa956c0b924621af413a92ab923e210e47b8842a553141c27f80ad01cd4a9e3338694a54b197411952a38a8a1702950c0a501854a7e06d802e848f1014204824688bf10f432e82330282117a94ec10b031d48e63e786048407074491c8202a53721bc47352998d2a4a5e3e988dc843f082c01e826d043d)) (q (ReplayFast.packedGroup 6 0x1f34a5bc38b013d52d609d832ea96701ec01754b18b8a180aa57c7cd085d52b6490889f0bdd52ae1c3809e8c071f4430154a987f60e0421654a787f21ed4a52d16903ed528e08b918ca36746cc18854a18666527e1d9828ea93b050420f549b90ce24b2a4cc3fd085d525e2e293a0a92b1d7c3da549385d22192180c30104ed52462ec8600a91f170c3005489a91206baa46c86f1241522e48f889d09c152264078808a2cb0fec1bc9164a90f0154115548582a21d541b24faf8d7a3eba8ddc5c52375520e2e281eaa9030fec1bf842ca46b02e406b82d703ee48d4a3fc7f3103d51f6030848d0cea023c92d8468a8f71924a13547983724a72459c1ab0a66010c459844ca8ef1944025822ea8eb4e3425a817f01354e3625a938ca8e71b3c18488b4a373011436791b90af945d603c9174a8e319d411b546f8796092c426546d8012023a426c66900c24e149a882e907de0ac4424884ca8d719a49eb533f807206b499f857ca8d300d49a7876525b14e9629b93a4a4bf01ec92f54678cd21a52a32c865107e09d2a31c03509325022a30c051045d517e32d822ca88b1974a22545d904e0882a1ac05528694d8e3249362a8b7178c8b954598e620be2a2bc65d00b24fe2a2ac0550cb60ca4118545380a61162a28c63d284d513e32e944d80b24802a07c369281d1aae439841884b71aac12d544b8072023aa24c63d0cc647e4a135447864608c2a22c05908b920a64148220a8870ab49c2544189564c6294cc663253150fe3249247287b0974947543b8c9e12dc98c543980b24fea8bfc05722fd50b6327942ca67b13e499e52df8cde4b7aa1ac6510da30c8411846cf861250d2307c6cf0c1e1b42a1bc9230f5d50d63238220a8670bbc1b248b5916a0dda414c829024550c63378236a85f4ebc3f3539186ce4e42122c08304890d4e03f93fa856750bc122861b046208bc18a827b05660efc1a9823ea85f0a0418e822aa85b12b422d542b84f60efaa14c4870d25509e01e8267248d509602183070441508e32d8230a82301142409411044150869f288dea83f0bbc2018364a83b16942bc541b8c3608baa0cc3dd2341505e0b98112a82b012c03a93faa82719441175411a3da237c953540f91ca1822948c52125215036022864928120c1ca05c8870fba0882a04c5330899501e9d78824a80b1d442a953fd892e4ff2a01c1b9012950060398098a7ff157c2428468a7fb192492391b908994fee33e865127f347d47da8231232208ba9fbc65d04614fd602684b901314fce32e822ea7e30a0c11747d7a546157c3eb888ea7df01cc0de8094a7db48fc9f5c63d23f14fa60268098a7cf01d404a53e5a3da08829f1c077096a02629f0c5e70dcd20a63fe8828a7bf013425d8098a7bb12cc04c53db808a18f434988df23da491c9ecc25d259d4f5e31e8694a7ab19a49c15363808a1134110852f26c54f4e030934e906b19d403782a31069497e162925ea7a300bc0c080e6a79f10141b253b5a76a493a951c06d25454f361bf8428a79717cc42788c4a7930bbc19553c784b218ca9e2c5af0b6e14129e1d1b50c114f0646f868ea77f0a94366454b8a9648029dec4610a054eee200842ea7730ffc2174fe785123f9a9dbc2fb07194ed6456888ea63701ac98d53b3834a0d042b08ac6a76323749d7d24b24d94eb633384670c764b929d5d26d0c76492c46e92a6a75304bc08953a78c721a529d2c64508994e4e0269392a7471b9428153a187b6107a9cfc3ff03fd4e7620281fea73702a4062539985e2044a9cbc04701314e5603a8098a727193c22d5391867a2fea34cc38306cd1a5e22d84590cb21542304c6990c121a5a9c7c5dd040145fe2a5917ea71b01dc489538b9c6e38e42e051a5880646929c4c5e704014e1e9c1863b0086237c8e1844ca693019c9a453858cd208da9c1c63b0d254e063408478a5d74bac97b537f8f421cb43cf527380d249ca41ac83524d94df631c8698a6d7195422d53438216456299cc5af0b6e1402990c40306c54b6e265802e91fb23f43a347cf8f9e027a969c5dd22e54b3619b8780a55b17140f35273a4da19d41508835912620d411b52618576497e3418fb4a3331f3404f51858bce10348b940118ffa00428acc18f03263f0e20289278bce45ca48dc8ed0d9924563448478922719ec23c487f833e21fa488c43d26711b4e03386d2921719a49664909891e4b4a22fc21308bd23e61e8915891ef19a493048f18cd2497a123c1d1048d236e030927291b301bc99048d787a64ab246ac48b268519ce19f8672919b10f496d48cb84163f0a0f8c1cd03e107de0e681f68447082c1114221841608820efc1cb03bd07660e581d883b7072c0ed48c186de46120fcc1cd03f107d60e681f483e707340f94469886e11a211bc20d046d22fe204919888d710dc235487d892e4daa411c87d1045205e43e88168fef21f43fb4867919a219a44fc8cd119521be466889e8fab21bc3ea47ed90de1fb23ecc8c10fb122de46088b69123230444848059182201244ec8f71139225647b88948fe723dc3f948539222214a427c91b109d212e48d884a9133246c44c4869924e21a242bc92710ad20ee478883a917b23c4485424f9212093a176c91505d920e648a8838907b244c41e472b91f21caa30cc8db0c3122ee46c86189173235c30c486b91aa) (q (ReplayFast.packedGroup 6 0x19040188269248e20944748e8709b635e2743c4450d4a1b3426d866d2aee3682717ce2f00b2013468c4e2f9a4e012c7194dcf8fa608b40188e2f1ac2373c3219247104a23a41dc83af053203ec07a8d6b1af2479c35286cd0cda359a717c3b9075e1f4c166829903a607548ff80fb01ea35ac6bc8e2f23ce1a946b3866d00c61b3423388f3912223ca717cd63090638ba71fc4f11dc938be6b18d67092a13c46b54dcf81ea35524e3c1d303a206640d3819b1c5e373c1aa818c8fa7271c68a80f50fa5272e2e883928fa71f4c7098d611395357603092de93970e9c1dc829303aa07447438bc8938f3544116804d03aa074426d80eb01ce364a3e9ce1303aa074c8ff822d00961a944e38d631a0e19043e98d591f6a1a2433e8d671ae2120c0319298938f136c07a8d268fa70a8c3378061266608da116c3a707720a4c75987d3074e0ee414981d3075e07544e589c705920854017843d1aba368471f822d1ae21c4c6c14e3f887a35d626d8df49abb35d47578e3e938f35844e38ec30b7e074c2da81d51aba08540178ecd887e1422761c1d503a2039a743c2a501ce35226b0cd612af635d26b0c26704d638fa6aecd5d054a0a847344d5d8b7e16d42d685bb1b1a0a8c6d249cb874e0ee41498e871ac235723e9c3a707720a4c3e98e871aba272c6b0ce2b04da074c0ea84db1dc239da4e5c3a707720a4c75947d3874e0ee41498eb3075e0e9c1dc829313961f4c1638d6103a60754766826b1d86271c017843d09b639441508d929d9b35646a48d55054209a44e34ec39ac209ac1d383b90526267a759c1d303aa3aca3e9cd61074e0ee414989cb09fa13d40e981d51d9a368426c843d23fe396c761802f205e19d40378623043e116c412847b0fa53b3627a81d303aa3b346aa82691b423b8621e899f005d3b3627a81d303aa47fc6d04eb3845e084c310802e9ccb0fac20c4da19b42136426a8d629b4335ac26d8ea69ac30e9c1dc829303a607546ba8d61005e084c71f8267133d35861d383b90526272c7328d75087a10fc7598ecd007e19d40378d611c7e099c324924709ae2094770917b25e613d46d049cb83a6075410a802f0c42272c6ba8eaf045e38fa757c2671341272e21e843f139609a43218eaf1ac6359c022957f1ae2199c24091f9a3f2232aabfc43d1d5e358c26a86fd1ad53abe21e803d09b61364753957f0dfa3abaabfc269087e10f475186430cce55f646589dba3da237c34849cb8c4210f44ed84db045e38ca116c3a707720a4c6ba868d1aba35e438f822d1395276e1178d54939735e46ba8637074e0ee41498d5d03a60ebc0ea8d5905920a8c4e382691aaa084c8ff802f1ac610fc6b3806f090223da4e3c1d303aa272c4e3802e845b18dc0e981d5042a00bc21e8d63045a276cabdc2691aa908b60ea81d30cc60854116802f1ac31884117422d83aa074c8ff8d630062012c02a8d071a96126c9c386930a6e23946be83690cb655e40d3822d1ac155e604780ef00c63524abbc4f11acd276e21f8d670902145c4ed557582b207caa2bc6890106515a116c323045955ce32a86530a9955c68ce87acaadf178c3bd818b0af14e8e28b846d01ca4e8aab6c85b10e955ae2e380ad014a17041d481eaa80b050ca0255698306062401755678b9e072c427556584ae0b3235dc6bb0d6a458aab1c4050bc6062c37355618b9a173c676555f880a05dc0ff555d8bc605e4100555b8bc605e43735559aa9a46f42f95557aa9a46f42fa55558bee04043fbc7f7119d554e2db85b10af10e4e0fb8279a3ae17ca139c279072609caaa8c92522d60fe4a8c81f70d8a033c28453598bbe4d64284554f8eaa0544963554d87a2552e05a81deaa93173c2e88bb495371af454d5163a2c61a4aaa3c51f0b0a14f2aa2c775080e17943df554382660cc2266c59f099a14eaaa0c5df08ee1422167c7730bc21efa165c2cf075a0b2aa9fc5df02e615e298fc135263d54561ef9514aa7b1f143b992bcaa771dcc3785539a95a48c2a99c6e32a6554de09a854eaa6b4ddc164553388161f02a98c5c5231154be8b087b4a99f1764a6754eb8fa253aaa96c847055d54ae3438240aa5302c40f2552784960b5c46b55258a52044aa91c049013154161c5950483f3175c1fc875f03f154861eb83850859547e03d823eaa3b4ca4281551ba67624541b154f3a9e62472a8cc3f90bae1edaa8bc4cb015d545609981e4aa27195c1175511822a52f23dcc35500fe47720fcc1630f7245a40fc51e5819e4792a87c387085954363ba87beaa17212c42c8348aa131f34a5455078f8e472aa82c3db0859540e1fe82e1085d540636294ff88c21422a7ec6bd0f5d53ee2e294d0a9f31d148d94417882e21cca7bd16f246153d63e286e30fb50c461cb8310a9e7229429e54f18d821afc31954ef87da1ed2a76c7cb29d7146430253cd87f64f323e7c38b0f9d53a63e694aaa9cf0f3c3a287aaa9cb0bbc19754e3a3161eaaa70c86712411fd63fa87aaa9bf1d540a88366a9bb105ca6dd18b0f595366a4684dca5070d3494187b4a9af04ec2a851b3879e46cc3d554d58d060902a69d305111553462ed94cf8a3217faa66c6e50591532e2928112a993205c45354c78cae08c2a62c3d50d5e1eb2a61c133065d52661ec82dd293153062908576a97f11d431954bd8e760cbaa5dc2e32973) (ReplayFast.packedGroup 6 0xc9470780fb1bcd119e71e8e32858b0c9423382c5006249e2162c1cf03aa031471b80510026097416291ed1196378a162c2c51116485c6fd42c583aa0744031806100ba39546ca82c501cd38de0e780c89c57383c12e828b119638aa6f3c1cf03aa3b0a233c325039e379c03186671c6e49e4064803100a2097472188cb249a119a71bc667039e38dc93c80c90062014c028825d1c6618f48fc4e378cce018c94b93449bcf073c76892791bce032401880511d46097471b934523e6232a763c28b205d3b0e01880371c560a2c0654eb7895647c2757c8af0f593aae23d91f09cd30df41c481909c7b014471e4e2380aa388a730c0591c45221644293349ca305fc0e14e3d8cae0a2c1174e278096388a310c1d303aa1882711c2852a251d963b2934e9beb196ca2348298c8e0c3441446ff8dfe14226f7d17d248d379e02992789b370ee41d381cf03aa03140648051051d35f624184669af3074c0ea8215010600ba6b8d447046235ae19085509ab31b941664d498bae07da6a2cd450e1e388a6a2cd451a9235626b3c3d50f59358e8b684189ab308b403e85bf0b6a13fc1dc83af045a01ec16480711a2a01f43848d630a2e35645f04d639c16128c2478ec69a8b35143888deb1b0e03ac6a84d558936128c755408b8106022a6a5c873082935166a28d498dea388a6a2c5bf0b6a1412008c011024534660d1855f28f90ed65c8815718f10c961168deb1aa203ac07a8d8700e23452116c22d064a0ed46958d188c431884311802e9a57195402684b908b534661928d2b009200c468c8deb1d5e35446fa8daf28a220ac8f792d91c0d34ae1da83250a2e026268cce0b1a320ed24d0d3eb28a10ed64d083b50d061b947da4d1d809205321dac3b5064a268410a8deb0772074c1d381cf03aa34ac6a28d6b1a3a10fc017804b051a02dc5804d459bd60c944d083b5042a35546a2804901f235c46b184931a9535162df81d30b6a07540178d41887e13fa695c25d1a8a359c10a8d551a9234ac2498d7104ce38f2695c2151aaa35240e981d51a8234ac21f802f0092135c6a5cd711af2352c33193870a6635b21dac5bf064a26842da867d23ea0ed427f4d679ad6099c8174d499bde358a1dac3af076a4e3425a809d1a4f0e0c0bf8d269a4701240e149a187720e9c1d78d9b051a268469182c91792073c58180bd1aa1348e6a48d231af934ae2df85b50b5a16ec6b38267271526866a48d23074e0ee46cd828d1c020c946f589a11a5635666f38dea934335f46ac89a11c4e0a8c72149a184ce268475b8e611ca239a424994489d6f0a8c26b8eb69ab335641518d789bcf379c1518e129afb13f46fd49a1809a26826a4ce011bd603e46a44d5583a6075421e804d005d35267008deb01e63522691c3a70772366c1468e01064a37ac1168d231afa01346f182671341348e23085bf0b6a35646aa8ec31a4635c2761c4871d674ec4a354e878c5a1b0a6f7c2671c65366e7008d5103aa074c8ff8d7d89ae37d26a7c3b9075e07540e880e709fa0b224d0c1d303aa267c4d0802e9a8b012c7594d4188c2347269cc3091795348e37984fe864b0c946918e0a9a5f34bc75584951db534be24c849f1d4d349e3bd83649a4708b46938deb1a461c1c6a24d2b8de608b2693c3251c163466384822c9a170df41974d078ab2343a192c22d1a0e1bdc1924d079a160c961928deb1a32341c07c8d2e9a33128c2508eda9a170c946f58d0b1a32128c2478d6d1a4e13c40758d9a9a4f16fc2da85ad0b764e2c6938ed09a33342c6f58d071a723464693c6630c7a276ca284d0b864a37ac0e981d523fe35046838d27090234ac27880eb1a1535060ea81d323fe37ac24d80f51ac534f602e8d9a9a4703ec07a8d6a864b0c947034d1d8b7e16d427f43259bd6074c0ea83251a46341c69391ff1a3a3462691cdf51bd6074c0e781d523fe03d46aa863d006e182446f88e523da0da41108e8705f606640d181a91a9e352c02b92b49a3b51448f692f2864b0c946f54d0f80c611a2192d40f1a1e3b0c9e180390c7621f4226857d0a5e37bc07a81cf1a9635f41928149033206ec047805f1a9d343e7618d071a46343c33286691a824bf468e4d0f807e18ec0e981cf0d2a4c1c46f8d0f238647b4226857d28f614bc69e8d19064a01540a64ec38c76074c0e78ee10d2a4c1c46f88e5238647b41b48ec31a0e343c01f947b089a15f468c852f1a7a0154194814c9dc33b84979c8df0c113b86334866703a607548e191ed10fa182447283691d86341c6958d1d1a1e51ec10a8d1900aa10fc0174ec3807206b4a368e8781f655e46b54dcf8d52499a6d0c43d087e13026c1c6650d2935d647293a69ac3018c61bc1ad011d189631286c28fa70cfc5f545559b42087a116cdeb1c1e0e9c1dc8293045a1f4c6e78d150aaa01346ba45558062341c026804b0092358c6b08d551d0e35c42aa878f1b0515566a58d551ac60e9c2d683b50b7635f41998555186d3a1e32088cb23da237c26a8d6b09de359c717c481254d373e07a8d509b4320ac1b4946c986f14dc1868c368fa71f4c11680311b9e3a1c71782690c86491c41288e91b4234e40268eb69b430a641dc83af0d4a1b343368ec3009a36848f38ea29d870ee41d78d071a5603e48f38d2e9d0f0ee414c83af059a3a1c75784db1a0d3abe0258de29d0f)))) (q (q (ReplayFast.packedGroup 6 0x5722aedc07b23e9576602780c6abaf0f7caeac1eb083e013c94755d3a3361072abccbd714370b6cacc495798160db41e495790d7e1b04ae782d30df21c4438782df019a179495e8d410f820f94203841510e245ac1c48e3712ae26544fc959d14355746376876b1c6e1fac01380e6ab9f145c37095cd8d421f1439155cb8f8a3a9aae4c3e718f5571e07b8f82ab8b0bcc1df55c3887a10fc25f55c181ae07daadfc16303e15626ac483329a8311046a055ab87ba56aaadece55162156ee35288dd11d21b2aadcc7c520b555e63e286a10dc255e2adbd5af17ce2a3c6008b7507d25674adad16d082950ae1ee8315285556ce0299200ab6300940c955af85b22f9aad6c0cf02a207faad5c28f2b530c541df55a78bd210343e155a58dde18caad1c2d92415502e2e3940aab0b1af4ac251cb8f8a472a8cec3e72339568643d8418ab3f17540fb559d81ae055c0f8559b98c656661e4923111ae248c1cc887b0835565e20283bea7e301449f8549d87be5272acac1630baa07d2ac9c13b0aa55646040802eab1f4fcc117804b09895636285936eab1718ccac3823d06c556261d98294ab0f1dbc3bc8632ab0b02e413a55838dae1b7431953cf85de4f3aac0c3df083d55fe2ef8504aaf70f7416f822704a20a3aabcc5170e351b7e236857a8db31b6436f8632a46b0fd491a4e0b8902382a091c0410245379e2518de69aab191c6aa49c78932271aabbc66925cd55ae0e7956aaaeb0f24ab84c3780c230da6b0c48d1ac1155601e8554a8d3125ca3453fd808a4ff2122c68904894a662439298a8231924a0854298cce50a29d6c4812759117e02b845e9a171d44685526f8b8e49ba76dc5cd1db5552e33192e6aa7f18e46c14d958c8e36526bec0631af954de294953eaa271484a9b54c38baa55d2a53c5d7294d528e1ef94c2a8db0f34a515443806651b29e9c4a327a54ffe03693fea8130184a21404380865022974c05325d120f6108883c9077084441d42ed84220bb23eac20f0fa920de1078836849f083c1274839841e20e29e1c5d727854cd61f993348ddb17943764de380ee378aa38c06f28e1544624c92faa74b010c9d247b983761ee2a3cc07328f153f61e994fca93b171ca4e52e1809e4b82a6bc3ff25a552ce33682a50d4a1b3245fc1d1117d52561ed81e8a56b179c95a42338cae08ca2a5c6590a9535e621f8d78a7e701649f9539389764e4a48ac08312294a9602c92a4a8d70fe48b5892528d551fe1ff955aa8d7175c9e181f50eaa05442bc5447a696552aa12d1f126ca0a32a05c41f03d602948ea53eb827e07b2685c2ef0282342a9e1c3f90f694e761ea880f22de4634a889378a70b04649b1c3d523194cd62e99494a6670f1416d8414a613175c8b5892525b307d41a087b4a56b10240728206a4f3173c2f9526f82821d442a851f98eea0d928f7c5cd0be547a63718d6f8f8a03326b6cd6f1ada17028dbc18b273910ce21981f4814307dca3f8102807714142d485fc8023028401d8010a2fb17540ac81f49ddb16242fb4ee58be63b8690887b49db716048c94ed18bd210343df4ec78b4a16bc3a894d69d8705dc20283609d4f1b840664ea385920b3405294b29d330f74a4f832c8ddb1bb43b887ba9d17205c49187ac9d031dcc3cd4e7d8ee61eea73bc07b2519393672685049cb70f540ef4e55816e077a726d29300fa13fa721c40118091ef620586e30f7938fe3a586329c6f1dc49844e33881a17a406687bf0db64c22715c12b24e9383e1ce83e70516105219cc3e705aa092c20a839f05170ce4157423380a20a2c1194dcf8ca6373a705c0390c762424333863b254e00e446f88dd2386492c22685851a1d37ee01b863d1211048e29a830d024537ae03093849bcf18ec8db92fa9bc712cc9cb4dc1a38647b49b1454b80ae152a6dbc4b527253696022864908993666039810b0372064a233c1d303aa119a6cac30d0441364e9ad82369b230cf411c4d858c76125c47b42c5858a34541928d8524f1363632480451aa936160098047045935569d2830d2815353e0228649248d34be03e8d4e858b0b146f147eb804649ba162c2c51bd516d669781a70fd620aa162c2c51c1e1c242da49c7835247a22dac5b5058a004c1168051009e014c07d89c70f2a3bb2697c6492849271e7538dc1205e3a64a068eda8b6b0b14009822d00a6383c3848d2e858b383c19282c508f64d946aa8e0a88cf084c028802e858b382c1928e0f039e07541628d910b6a00c401c803708ce032c6c28ec68b6b36441628d99064a0b146c885b5087e271c6bc80531d4e39dc07784f11b25271e19282c51b2216d44e38e0f03a607546c691ff1b0a40bc7728e7d1cb618f469e4d8d9a9e39dc0778d929b0b1954a2045b5864a16d44e3c01324f116d66c882c51b32271c31d8d91058a0c942da8e4d00c249e40278db728d23a022dacd4f01de36342da8d3d80c223da4e3cd91058a10fc1928d79009e37ac07789c71b8213c46c249c79b3210fc6bc8051010618ec0e780ef0b6a365433188df11ca4e1c8f683690a66271c04780c91a7a097427888cb205d366627e84ef1cfa03bc6cc4d95a68a16d62df85b50b5a16ec71f8da49b230b141928d951bc6014c6c849c7938e046c1104d91839e03ec0788e771b2213f474586632706237c8f68e2b0191378e93c83249b2b) (ReplayFast.packedGroup 6 0x52f61e48c9b2803538c9054e0f829e0f247078c9b16660fb4b2a4e0f8686053c70752f986ce022c99150c98f4e09541df503b87ba089c3a7832c9c1f0fa416c83dd05de0f2420d887110e645ac492939d16c6292481d965894930bbc2028ec302ee0d943aa86870f6a172c10380e11f691f8e0e6916b108e57c44324673888e21bc27243438ce6577cb0595c90ce6577c1e4841b10e645bc0a787e32192383cae495df0792106c438916b0686352452443438792106c438916b19b6318c1a18bc6a1930f7ca8a91870b4a1eac39d94a32a860eacb1b49fb8bae57023f1c6732b92577c1e4841b10e6203c5eb954d16211f563f181028ce757240a783c913f619cc64d8c7b1726595c3ea8e73922e248c47ad3092b411f562eb8e7303ee03440e6825d07921eb43d586b10e7656bca51841b05ce21c443289250faa54649e188f525f139ce1e4916b10e2594a339c9fb2c1a0f2416c920b10e645bca0083dd10e245ac4fd95c9029e1eb43d5873b2946550c17383b3184252f439d86af05b2482c43b87f310e22494ae483c9266a596c3aa965d23e21e6c3ce87150df61a6c1498241016239cc08080fd0ce61354864565d8d421e72b2dd4a716e9500616c920b10e6203c4fd95c9029e0f24a008e552075500616c920b10e6203c438916b0792500408a918d16c659666a48afca8030b64905940110e152f66a48ba8a80345ac0e1815103e22dd24fdc3dd2802033ca5e89f913f6595ca8a9187017e03042d2820126eb05d49ba5657ab920f24b2b54bda802033c1ee83c905b2482c439916f2cb204cc8c385a522e61eac1d594bcacb30b649058873101e21c44929401019e053c1e49659022a46345b18b47266a55745af565985b2482c439916f2802033c1ee83c92bf20cbc1d58926a8035724a0081332a2a02c4ad783c9083621dc3f980fd010e0722a00d5c907925004b2bcb332cab592cb29d5af0835592e4399643901e3952a96c0710131500616c920b10e6203c1e495bc868707340f8824b068654b281dcafd01ae2cca73bd61b2319053e370814e9c6f089c3a78330829f053c6b7c7c50fb5053ea0095df1ade053cb058e0f81ae2926acc8b8691f3035c5c3915d15f9053ea008d6f2bbe0f2447c814f18f6311c5d4824b1332206cb16953d19ad26664209584829f053cb25427180a2031a0a7d5df2b920f2420d8d6f2b9221c48b58773029e2e4cadf8c96829f1dcc3e2887322de2104438916b02660f7c6b795df079217943e083ab29460cac39d874f0426086c138962d14921ebc71b86af029d09c64cc8b871c6e092c138814e91f3500447c8c7b188e45745a348f98f6257a4a008d6f2bbe57241e488f9083621c4439916b101e59440fb85cb0f8a1eea47cd5df1c1e30b46468b330a1e23e2707d5df2b920f2473b87731c1e2034b2881cd2076207c410884906722f5a81dd6512c8658b4aa68c5e9c1f0f248b588472c86383c0e5886504962e1cb168c5e9cef577cae483c910e221cc8b58847101e59440e681f12c5a39dc19e82af0ee6092c62f4e7790ae1d547dd90671cee58f481d834386862192b28cb872a9a2bf2b27cc2d2a9a2ccaae8d5d1188d59360b794caa53f038494f5401a802592e3e292bcac932f9cb06c0d716e950063b587710f8a500409989c107ba26f4a7885e5029e1f0431983ab2c1950063d895e917ce35bc3b987c507922c44b2385e510361f0440783ab231a0454a00564796ea58b460e56458bca1f02b21cafd2c5a2d7aa00c3dd065608940e494010385590629092c0ac7f0924147563d873a0aa41a5563b87ea07dab1cd16f0f5958de8b98051251d235e12588d6a69b038c9a6563583a60bc48c7563387aa58748c6434f855e0e741a7469f8d3e1d3c3ce560381be580ab18c225026e0cc286bd0d7204a0cf488c562f84360caab16c0d707ea567ab0ed1af26f157a661096112c3a57a2b15c8431025587661086e10bca145c6a086a10f8a1c6c95e86bf0d8226f471b55d1aa9a2d1aae6c22524f5431eb088c2112ae587486386e10a2e5734ae882e4ac534a4c009928eaba31f1495e876b0a2e1b84350871b0dda17946a086bf0d8253c4ae8899513f2035c7dd879f0ee20cd41208fb31f6e438619e8c00a18f572c6104e73a1c239cc86382a910c9589e14a870f051958961ee86c1044e0a52a96c3e92416092ca968870ac4717242e0562183aa16fc27f850508e2039ab0fc12b027a00bab0ec6a10f8a1dd43cf55f585be55ecafa561ba336106ab0cc1772569585e8b6841aac2b4fcc2a9529587be4a52b09d16d03ed58468e58c20ac1f0fa41f58b92ac1b089c195560bab3230b2b04c6832c0f01fc7da560587660e941dc93c695cb2b940b18a7aac0703640174ecd88823b32b00cac919ae05645d455ff85e61ce2442c885274957f6196832f00aa08baafdcc4706e62a82910c2f30e964882afcc73b0f55481e3b99206abef132435655f584a20f748d882cd28320a3c10a80a500f6366c11293f9231e189caf9c2f1005d57c6157834303e13a2e1e98e8b2a9957be43995ed901e5532af5c2db17ad1f8e3f1887892af30845fa8957239657a6370851705ca5732af3c5b709fd579616495db0599578e02984c4abb3107caec81eaa78f468c9e383beabc30fac1f38ba8abbf0b6416d8c2cabbb0144a0955c987d2)) (q (ReplayFast.packedGroup 6 0x4aacac256fb87de0fdc66d56f98bce46023e0c3f522d6211c0fb82b10b961f02b0ed61d2a995bd620087c908555aa6b15826e8517206c40f884b10920a2aa1bc817286d59261eb964907fe5bc2b24d6f507ae59241fd96a8adeb1cec19296f92c7b5bb45eb8b1118422dd4b1e954caddb0fd41fb8bc6ac930f5cb2484012d51598e28b9662add31c448a65649864a5b9cb2496f52dda0fbc5eb8b1116ea0f4c12596e92a995be61928c2d2c9e205cb7bc92329f95bd663d8c9b07e6326c5c9964f24c63522b79c5b90b56153ab78c7cd08595bbe3e49656addb574466d8ba92dd720341fb916b13f55ba63f1880cadcf2f9c16b8bd6adcb466c20c44338a3e175421956e3a526004c93d56e1a65214220bac17527115b7e08c918cadbb11d4b6455afab5e302ab6dc1192a8d5b66900944f00a60a32b42c3dd044a5a12b4bc3dd044a5a5ab6bc3ff085916c62d896d5817e02bab69c3d51ca95b463a89200ad9f4a7c9c456cd88de140a192c32518160e1c1719198ad97149c3b6874b2bfd5b26a7896c7abee18ca8b4c3f90bae45a4a8c56c585de0d82b61c4471e515b06062828cad7f1b9c03c9172ad7b0f7409e80c103c95aee04a96b500920792b5cc9172d6f249499a5039a0723ee41569054ad6b011c04a4f79a53e07fa788cf111ef203dc7e756b38b4a16a42844f0b9e223c2c0768f40ad6348ec9498292ad5f11b4b56c5df09fd5aae0238096abcf177caf356a98f8e10b2b53c52d0b81455672d915501f95a962ea83f9266a058c8b4548987aa52248c6431986320efab51c1772d463b0a96dc5e7253e081c282817525b559862f386e72cc245cab51c3650d0e3ed403d81fead431ed49ce8928ad3f0f74112813d06555a76177877506c51f0636287c0ad370234670569980e6064ab4bc04705195a56200842cad27228c4045691802e064ab47c23d05915a3603a91f49f333e647a180e91fa10c962088324ad171dd476856898a6a1eaab08c591036d55ee16f918f84a2476a6cdc409231d2706360957a864b366c19281cf029e27044de96112d120db43559646ad130fb44de89c10792073c0a7841910e245acb44837d0d555a2654782df04a23004b4191db16e95a1e04e8f24a3b710248ed568581820a32b08d6111b35464e2c29192ab6f1dec0c58364a4431b846b74d9b9b360bbcad783c9064a0f744e089bd17ce0fa4910841b10e221cc8b5916f13f62dd420285e706fa1eac39d832d065e0894095966aa44326f44e082ef064a073c1ee8c210f46101c1df825506fa35bc3e2903b0db648843194d9b87920c940a795b71b355a0e2eb9232ad0313643d651638eb21d748b14e0f86a2383aadbd5c92b5e591c20a8871124a2a3c60095b7266a3074b29809d18260234b348c190b223cbab34c52124dd594e2f186a10a2e11b426184bf009a025403980e12b7b4ce42bb552baa56383e8e4823f00fe15ea6cdc14f0792591c61095cb2b6d0d0e0468c12866b1f14b2b4325866a0b4c1a195af137a270458883c92b7a0fb4707887308320db435582c5064a1abc6cd46ab85de40ec8c887a52cd10d0e1a18335029e0f24ade83ed2ca6591c35555bdac220d0a870c3e706e610621a1d5af066b0d0c19a836d07da0f24ade841486870cd487082ef07da0f741e4841b068621ca870c14f066a0fb41e490e12b7b21cc40795bcacff18dc3485647951e0dcc60048ff91fe1d1a19ad6110669438620e841b078e29941b98b46866b053c61095cb2a7a0cd41b6841d10e245acb2343358f8a4af419a90172cae101ca95904521c241aab3ec3b3066559ee1e487aaacf3027479a47c38dc21f0ab3bc843103d59d62ce87b4ace72e1c4fd8c2ca3b71b948ed56718eaa4f0a339c8450a1e19cab37c3c7078a2c8ab36c3ab05e259ae94f91729f373e6c0748fd2ac7b498c4fd47b3ac7a1ecab34c2ef2322100c3d3958aaccf177c48a56658ea204ec1984e3f9c6e38fc19856638d42130ab30c16f253d38ce06686d51c65597e12c95f6abcf579c2bb565bac363952b23d64717cd59663aa92bcacaf1b84b225655878e39520a7c389029d594e1e482d32bd6383c588563780a6153ab0cc07100f207020a7c14f2af15836994857aac17143c22384e4abeb086c39d9542a2d345a40fa5485a78652140fa55f1901e0b6c96c55c182760bc4b2654bd84360cc296cc8730835461e10c95f294930b7c128840b0dc61ef4af286872361053e52483dd029e0b7c96c81cf0266461c17784032322528c19587a50f4e196c10989c10c661b6411e91b0a30f0f244de89c1180222fc5ba8e730f56461c39d83ab294539ce1f68e72a30f26f43d687ab0d5e1cecabd94a3076e0bcca5e48bf87ba1024a8a9187017e03042d285ab117e58d401752d985be0fb41e492d9080609445888e0f1252206cb0c8b7523cb54648f28d48a5b30b7c1f683c916223004b258e0f083224a440d9335183a566c5ba85d725b1566e0bc92b4a97b27043d686d90d5e57d2707d16f101e396c3d680b10d5e5062524cc212396053a1a1d39d1621053e0a783431c1e577ca5e960b2bbe0f241f6841b10e645bc1778a492bf2528a524c3ed2bbe0f2420d887122d627ec439880f2ca2577c1e483ed083621c44928a48a97b577cacd4e0f86860bbc0a78e0f29461cecad783c9297a0fb4a71d4e30835) (q (ReplayFast.packedGroup 6 0x4ccc438887310ea45ac492916f101625540ab96830686255c67e81b50b2233da4aac3d312aa25645708ae90f5a1eac9e195190d721acc39e875d11a52a8607e832523962a82a30c389029d511e832814f06da0c94a238c4719965744af0919b2665511e0a7906507120db407e83252ce6472c1928aa107a6511c5e38bb32ca2466c3e05447a91a0f4c1f894612d062d8ca238ceea91b0f4c5698a6515d257bc3e04aa195422e1a832c387029f41940a75461903645ac40788712a9a29945a883732665419e272948d246141968e580fc95430fc462894611542318c1e49063883245b4b41414f864a57d4b39814f2c8e411c5eb80fd0532591c83587030e1e1c54833906520c61acc331967f11ba23a43665647ac8e302aafac0fd07ae5c3a139d6e105a1053eb869711029e33bc5d985d719960fc40a7832518a204ccb3981c302a207d440d884122de09ccafa94fcae235c341ef80fd2e1f0ff41708428ae1b0c94b87814f18a2332c5d98cef16a20fc4b86570fae1e03f417091a6ae1f03f419283e507fa053c6288ccb176633bc5a8970d8bae02d4aa6880d102645ac3f98d4903ea033c0a8816319d6071c0e18137010e59cc082850b2b7a11b4b85c07701315c261f38414ae0f111427156ed8ca2193419856e788da56f62ef95bcad2b194c3615673abd6302ab37c15b02ae2f0ab36c6c5019e0b2aa8ed51d059559ae12b9516ac9f085c10a82c8abd34d34af4564b89924a42a52d51907f2175ca5256498656577c117558b85de1d3c3a5958a8ed31e9c3b4563daa024a82b07c9252c1e1b14a8c560f87e207348b589251a925714067886504920b32afdc187030200baaf4c2cb2aca08ec01755c587e6175c9e1834503e956de3d295c4aa03013c02883309f2f16a426595d88687255c1a18a8e9e233e047c68f091efe3e247c780370c7a088425091ed11be55da12dc0ab04b503f6a80838701f93c2e7858f1101d203c47cb5501864a55e460554bf8a521702a30d5fb18a146562f391952cd54a561e2841aa0bb08d41b04b33903a266640581b281fb03f43e289989463141428184c9297d03f6518952701f9279620295b693c34a3c0f248d78ea24a5207eca3111ae266407e83df064a27944f08c6307ee417417784050f9a23e46288b331a16053c905832f18b62a84438813d0256249445485e71ef24a7c0a88187031600bc62f84cb0ba6161428f85672a021edaa00d5df28c20caa82eca31064a318c4f089e511ae266407e8c470f9a23e46288b33029e0f2490595fb10e221cc492916f266a317c2f187ad20ba5004b1e505d87be0eac94a832d289e411c82e871909aa417a518c325185a26643e688f92b32321246bc3252bd223e446b960f2b3228c246bd5e9064a23e446b8c84a90b175c1fc916b124a5212af4c7cd13315436203950cabbf0cac32d832e91af235c62855978eaa15faa90c4cb0a1152f62f3966ca8030f7c09e833100a20792863c08103252cce39d8c5107925002591c2ef2b2d0e7e1cf89fa93330c944cc827511f3577c47c8c849463314463183c90f8245b4b39499981fa0f7cb4a8998873f20841cf4a2d865a195cafe4999933203f41ef96d716e9266607e83df085a2f9c07e83df2dae5bb4a5e8a2d16460c94b73899907560fec1968a310436206c420827381721af4139499995622ba453d83d304965bb44fd899910352c8ea5183ab2a4128c64fd959d19b528b604f82d317ce1cec1928bd7124f092c95548f985b20b5c62840fda18e03f45a88b33064a2c8c175c2d72b310ac611a836284eb0b9482d40fd84ea03f48ae827501fa10440a783252bbe0ce463182b105d50ce61e3964b0f8103f6208814f064a577c1e38c2d2c9e02d4409880f0fe621cc3e08c9b1562104419c95e9230a3234067808d01f91f061f6841a8673583c20d4275839623e419282fb0f8228b46428c5107aa02d416b824b2a9a28c4b24966f074209d406780d7124e2eca13ac2d710261fcc13a80fd2bd20ce2b77c079031928c61e8880d107e0764518826eacdf0f44196832f04360454b3747b387de249442b87b310c95aa6097832ead371004b77563da2e61b9c06d9568945b2f9c1eb88f90f9a28b41ff842b05a658f4177832d065e086c08a94bd07a202d4125966fad520762b1ec7cd07ae2f9c51683ff08560b4c47c81cb07aa52f405a824b2a9a2034409884304de086c19682e710ca595cb7d54bd864a2f5a518c115297928b63e683d7064a10b4200963c8f83072c47c8325218e321462883d32a9a02d416b824b101a204c421826f04360cc409b9649065a0e8412582d72a9a20345168a310f8259845d947c1a2d6035c1fa89fb19de1f143e0564985ce0bbc43283ef199557e620087c92a41455635087a0a18f0f5c47c83250f9a10b41d5832d2bfa19443d048f9ae0e59241928b512bbe59bc59983e916a2106c439916f2bf10ce6b4d8ad285d71ec419282fb18a22a84aef90c718ae023405b91548563033c06b918511f22eca13ac3f704960b5c4068813101e456c42388650fe6210c43982b1055e084407e827504de1b2436380610c8600dc110882522f64d441758339145e2342b83d6490e760c94b0e8c51185a0f1caef83e908365c168c59378ae070ffc8b957019022202c0d856ff8e765872b7ec74f0e96560a955c3d329fa) (ReplayFast.packedGroup 6 0x5eee7e0903f00ce5eea7eacfb91faa413213cc5d104f207d2ad4c04b2a590c7618e95a8af9f4d841ee82e4910b3fbc84e888520e15f360e08321038d36460358d90af974fccbbf84c4af8704dc093929eab130f7402980572b115ece7c5908901ee3cbabcdd79b2f655e9ebd38f8901ea3cb2bd3c0f901f63c226aad7a71aa9571e847908b207a42248378fed0cde4c1a7ffd04d2b8e3c926aad10721d23ffc6aa90baaf3f5f0cbcf567da4fe0a44147804f2cf95f262b5933caf8f05e42bb57c580f201ecb6257c387265f0616d8b64af7f195436157b1af2e5ec2bded1f10646154abddd08920e240fc8309097213e124c48555f387be073c8d195f3077d5ee615282a120815ede44f85f4af6b03bc0798f64af672dfc16b8b8aaf632f7c16b8bcea1b30a9415090d8af5f5e5c20e57ad87921062a71c3c929c55eaeadb96c8af532db416c8b66aaab1444aaa57a7a1e63d0c24a90e8a3f747ec26257a58ba20facbd1c5f523ae07dabd0cf2f209e03d47c55599ab322d92bcfcbcf16da14442e89538af3b0fd44e5579b96ce0b545b243938ba20fac1c94fd78b6e14227a7cfd701de3d3abccc2d91501407680e8f4303363ffabcbc2db05b22f22bcac593011a144c25247d58faa1072bc9c2d905b62a4a2b2c5cd0ac93e7e7eb8f4f01d23e7aa90c5732a4255a2ad8c01d2b615e469188a98af1f0f7c0c9906502560792bc6d5f524c656520a6c01f00260532bc2c3f5039a5e12a30c74928c15e2e1f683eb178d5e268e981c8af0f0e0404f574b87aa203c8b78e5b0f5a02c4ba540cd819a4ee2bc2d16b10ae21940f882a706915e0e17483caaddf05ec11d8366acdf4adca4381e4a7770f6c9dd5601826a07b21acc3592c01544e2e395128b6b00e42da47eba0ba1fac3194ae580fe4782460d77d2ddd0d66b378ae4850f30045fa836f1815096e060813103c9043e1f388c0819b3b441ed96d7081a17a437383592d7e461406681cf0f46043c1df825b050e07941679208af033e0c79280e91f715a660de86e6a91b5234b4c577f80960252bbec025003e039a3f5c7eb0052039a27ac4fd09ea12fabbdc219005600840c7836a821f043c39ac73505f145de8bb9334aef30f241b794e71233462c48c57778ea252d2942c16325095dd60be8071038d50061d59400846b055c11a571f8d5e5c7a9f5c5c707c203049f5577387fe4f82050c0d7014127ee1fb89faae7b045cb9e57718bc64b72b89c4032e255cce1fd9732aedf0ab4867576d90e24a52bb5c5df28d55da61e183c5187559d6637836f18f51ece49296750f65021623b8084aecf0f243d657658eda149c2ba4f459e863d142458f3eaec71db43bb94f0aec32a84b55575f85360d220bad29f02ea00babaec52902260edc2e047338d0a1ccabadc50f0209551e08d95468797092c1e5884aa7730f6c9dc5759811a03fababc745177d5d561e787aeaba70054012814aa34b03040f642b1819e4692157c81b103e212c42482e705620abaab6c3752ba651b21a5c2e907ce57bcab6834aaea70dbcada502ba05659ceb39918c91830dbc4605751a4c658b282ec0270042039a1cec39d05ce4174157574f8ee64b72ba6c37106995d2e3578290a9270fbca495749809e051239bc7370a520be2b88c2dd07fa0f64b88506387f2418aba3c6e50e394dc62d29370ae8b12cc04b452b8a561ce2ba1cf8520be03e482357418cc6379ab2dc025002e03128f2d16b124a47920b6c745023646ca0b4c3c72cb5001e0b6800702d15cfe39284f50e395cf608d8b5aae7757d48d794e6925f0f54497573986ea5b94a36492f925224bcb9bd3332b415cd63bd879eae670e042155731808e0312b97c15b25095cb61ff83d9085d5c5eb8b8870ae570d1c9e1477f87ce0fb466d46f18efe1bc28d2c1510eaa1b148d257298cf618cab93c3a122e508d61f8885722d60d240f88235019e0b1a4ccc99910215a2e3e2968aadc30dbc66d5301809e4c02999c3d52dc10b061f3933284b70b0412d5725873a0bf4137528587e61d7c9429334ae4708ec163572186b60b1ab8fc25123425c7614780512e37194411857198e9249dab8bd16b029d5c560258230ae2745ac492948507664792b88c251235a24a440d91e4a913045ca4452f98ef605fc97c551b830e546ab86c17f0bbe4b72b70c80f22de4634b48c30b26f12306460956d082959ce1869378aca31d343d055f5879a04748c654f9823a53e2af7c3e7083146b61ea880f22de46b28f2c3f923c957860248144ab2b0fc4aca51ad9cb646b43d653f780b24fdaae8c81110a60c3aad2c2e107fa10aaa46c017003e0252a30c74d0c6550de1ea94371cb5511e013801901894c26028804f06553f560788f249f3b3e747a680e91fa9459637495a4a0cb2a84b4880c69a930cbc02a832c9543007400980c692b3175c1fc81f492af0fe49844955808e4e520a7c3f91a9103f607e8205029d0c961ef8342829f053c1be80fd029e53d44ab814f064a59cc4ac8955170d256607e82ef08063084192967312b20f4c192967301fa100c177948510e21f04605495998a2318c1e483eb083652144384957829e03f41709164868704cca009514829f4194192814f188e286c665414f81fa472c0a79065288e5184192967315420d0c4aad59917650d0ea4e836d01fa0a6417d83f11816))))) (q (q (q (ReplayFast.packedGroup 6 0x5f32a0cc3dd01ba0944a0c828f00a20312c12c3c703bd446e88d9125090644d2c11c217051d6086bd097d900a60312c09c4811ebd446e247849b22355fe6bcc8a86863b051c18e98130e1e1c641c48ffd2ff20324c0ec5113001604e18e83890f9a051c06787c5303a142c279871309e213ac7fe98132f3e6044be0d7c116d95666acc8b6cb0270e24c09581f826607223e0c3c90f81607618e8389039204ccbd5581b8cae1b0a734d0891e5e425c2508e68a4bb4234845903d211e3cb431b866309461a3c92e8deab0334134792904f208e127cc0bc1ad1511605645e8766b01b413cb1497e9a6ca5e9abcfc5d12f4a17d446188c52aa245bc9188c52863b1f340a380cf0f8a0c747fe980d0a161c6438984f130266044bcf97e916da4d4c0f981510af6033c3aa94a72c45604e7fe80cf01ca5ec4c08cf25209241448e6980f80c64eb2c06c147063a3ff43e680cf301260342888f2d20de422c24d8c052f4a2dbac06c7150f1e5e9ca80928eb017144484458098f9a039417297b11aab1444826431d8f9a051c067878b0f221e5418e850b0e321c342788d552bae5e7cbf48b6d26a607ccba0c1510af5575e06789c693c3033c4f04d55819e03944f0d7b1138f47348298f2520b2413c82b90510aba123431f8462863b1e543c8878b06fa1f340a389c713c21c3c17280e301ba0af415a82b91aaa0bec06497b31a2a575ca2295c70639575e0648f10ab8f38547068d171bee5d0470c4d55839e0f7c81f95d70b4a16ac6a091a32c3e1444ae349e18e3e18946aa80e32f560f7caeb980923ba4b2c4f058098b4e1694944857908f158a6792905520b2415c82890491fff19ac6f34d55ac525ec47ff49c78f2a1e443e681470bce039406d80e11a820b94bd8871f2c6e47f474383df2c3e07949478e3d0062355428889c6b00f4d4c20e8879113e17d42e79622b00b1a6c34e878f0e0e57f410c83b32d8d600e35782c4b0033e2483784db2119505e2949416afff5ffc58d82d916295ffe16d82d716555ff6aa68817124648c2bd5c0c92f4d3ff68f88457244a1964198464d8c9a194419649c79ffa3d044e390e6a07f5fcc22c48f7a112413c797909b207e427484b8061094218e447b56a1816e2d4ab10cb5d0b1e299aac4d7c303914d4e9a98acf0b1233929a9c58f0b022b42950c3ed29c547fe45787aaa3f703247c54e69a12e3cbc84c903f206218dcabb80372841051e0a396628a5b173c1f683c9245513ee02c95888407267c16d89ac828f14b495082df01164d4c73487cd0e2a11bc03e84fb09f210fc28b87c50bd61314b108147289e5f3a0a3c3dd03a2036c8c3903b23fe0cb4195874b0f06051c8c081c72f8647ec4d58df11bd20cfc70f41478406051c1d6802b2d9147fe81d83dd0f8a084c141827b23fe5b243a595b70a560cbc1f28755024e5eccb5396230b9e5a82b11ca910b1e306ab10c2df07ba1f3428b838906fa1e2c3c8962320ba5f3c91d9621081e089cbd5562387ba074406d91872ff60ccc1018147021a0ec4b1157fb8426089c13d91ff0a565b22950d3530a5a1f341728e690e1e0ae495087150a2e0bec26293f31e215a9e529858f1619592649c858f136d4d4e734852d0e2a11b427d84f90a2e17ac9a983dd05be5f8c0e896a709894d4e3e68e690a5a0b9438782b90e2a145c17d84c500a60164788d7df1e213b962e78ee49cd314b438a846d00fa10fc28b97fb1cd213143e683df0f8a4d4c07280dd057a0b7c15c91872fee59243c1961f06c6270c4dd89772d4a26aa9a9c3df25025ff2734c5170e2a10fc03e846d2ff61f3423d837d0f161e4499484c52ffa039406e82bd056a39a4af98e091c1a373468b8de91c3e017c9a957fd87be513c90093610c46036cb0f94bd06655fee26297f387be04f402981e4af4f5e9c7ff51fba6ea07ec8d1452dafe613ec27c85170bd61a8438f86af058a47ec2368517002e1a8426286550b925a9c1d483dd0a5a1702b53c0170b925a9c02c80572ff61e4419957fb802e015c02c85c906565a9e1db82f32d4d5fe6099838903915fde1ef9187065e0cb4109961eafe75fcc28b86a123f747ec38f57f5a4765eaabf9c13d07be145c350871f098a18ac0f257f187923992bf7d28b0ae95fb6b698af4afd702dc57641f38ba21f940f957e9af4a0b6c5358593170158de0648ffea7531af45c242f185e24ea2743c6231d0d505e17894168c4b186c31240cb8196050cb1b57e785220a3c93f83b326115f968f897e4af7b0c84bde55559faa03bc0798f2c871f17dc462880f118645ac06797e32a5a0e3cbd490511e4a47342479554871f17440fb838f07d60fd472a8b2aafcb153c194854cafc7005400980e6afc30a44bd8904d20a613647c157df816e02e45805555aaaa02dc58557dd97c20b6460255a78bca569c206933b0dcd56ce0b981c2a25f268c16a899e9c0344bc89d848f1ec934567008d1501ee3542a50c3dd29413f1600c80ca8c571954ad9452d8d8618ac2964fbd80920cca7dccfc51f7a136c7bb48f381de03ac78446cba0a641447dc90552096198c352806909161b2c4799216afb70f74148828f04a25b8abecd07f1e5e426484d909720e219b42478d7d0c6e4b92be8d7d12fb23e240748f2cafb303b40788f08afaf01dcbeac04b01315f4e8eb81f4afa33efc7bb80f71e1d) (ReplayFast.packedGroup 6 0x432c39384a30cca08345e889b30d75424628890f29f335ec411f980715423e6269ed7b11a7a411e8828f432206440485d9107006e18fc33194210d213c4616591051e8643a48808fd1219a355624d8d41855a2f8269ed6230b9e17d4467887b2f5e2f7ca938bce9377009400b80c6934f0bcc93b497baf7a0c52014c7cd00521c0c37d84fd0dca1c0426185111aaa473c8458f2d091e5f72292c21330450c761ee828f2b9a0a4a18ac3dd2cf909fe2ae8462805b0324bf04029805a0c7401487190e1a09fca4e941884ff0c740148719062a1c4c38685170a1600b44bd80cf0f8a1f343a88e9923e2604490997a90eaa529cbd28c0c81573a648f88552805300b418a8751293a00a4a80927a80530c7401482df2f4d00a6016897b2fc65274014870f04fd00a62928715005a25ec18a949d2fc649ec014807900fa269cb3189ba805300b418e831512f61f3429287150f8a48ecafb97e3293a49ecb1280e703aa00a482e83dd2306484cac3840f13765b740554525863a00b44bd949d2fc60f74b58801d018a5e9a279c5b30b7a13fa18ec97b019e1f14292850b09e613c427587cd0639149618a802d0ea234f4071949d2c7a149438787150572527417d91832f660b0cbe58f109a7b1f3417285248157130c237807d0f02039c05595b69a2b0f5c93849e187660bbcaf2497b862a00b406785e701ca1f343a889e1164610f46a0850b0e321c4c4bd4b2387ba2c8c19683310432050ca5e4b2387ba038406d8213044a4a7c8c396a893c300b43e680e5062a602428587190e1a1c4c3a8949d2c7a5ec406790512f423c947c19047239a414c31b8033035a24224e3d7b12c6d26ee16197b2934f04ec0e2468b8426085cb134443818a0894a4f9308862b1f3401687c50886527406783150a16145c38c84f30e1a13c427597bd2fb60c76bcf97c12b310c56221837d0f8a0c5401687950e1e269c16f840f2a3e41741ee878b0ea2527434596e32cc613146d0831d089e345403e97f4934f0b9415c8299293a0324bd988fd8a22497218ac7950f160df401687510886527438f852507ba0c54bde980d3016189c90c951f2c4e509406e94050189189e288908f1e5a422c81e9091094618e469e431587ba1e543c587512cc613146d0845100fa11bc93d923b2c4e084c18a927729e11496016949d2f550bc629282f088870e24016949d01b603943e687510f161e54221850b0a2e1c6438697bd13c20a4498694a088870df4072951f005a52743e687950f161d4407080db0bce3504221870f05ca189c345c52f05f65ef473485110c5f42348478f2d2116424c848863f0946552c39388fc8c4f0f74262831d08a2461c93d97fb2c4e0ccc09792748887547c47b871f08866034bee85932ff1110ea4e84c508a209fa1c7c08d03690c76237868a83c7126c88f414783a22c8a016c147063a1f34016870f0e2a1c6416f81e308860e3c0e380792f9e4a4ca22981c8887078c18e802d0e321f142f38d410886179c8c081d107ba071cac481fb02f218c431491a30f0226ec4d592591385110e016871903c61c540a3838e83c70c7401682df06fa1e443c587190e2a1c3c0a387c52a3e1444846903d2122423c79690932116422431f820d00c21a9425182391366458c60a418fac92602a016c31d005a0e240c784430e1a0f740f14443805a0e240e48133026e09fe93d97a683c7071c0e4807902665064b58418f805a0e243e6831d028e036c0c7827f0a163ff407280cf12f6078a13fc5e7071235040f1c0db07ba0724ac497cd026660aa0c7c5e707121c4c3c787071a825f3474c402d8f9a0c740a387c503c609fc0c789a70a1613cc38684f1019e3ff4c0883dd2fb226bc07180dd04a2506414781cf005a1e0c19495810b4e16ac2ba919126a60644bd28fdf14d100b6b5e81cf0f3a571cbfb9191088618bc01686270f0206342bb49a7831e051c0f1838fb0160b0e2888f2d2116417c2519816831f1f3413f81e3063a051c38987890f1e1c1cc0c8e99044a063ca0c82c2831f073cc0589af01c60374bfb802d1a8216cc2ef9191031e1444849905f2766403a13fc1e30f9a051c06780e501b60e3c285870d0e2613c47fe89a730225f7413f9820934f0c74b5e81e3071e1c4c0a38ffd09e21c3428580e101b603943e680cf134e1e0c4bd80e5019e6044bec97dd2c92164c2c68587253e4a1c56f49a7afee25ee4d39810871f03943e681471aaa0b0ebee827f3015078e3e6831d028e033c1be878b0f221e540f189c70a1613cc38684f12bae0b0ca0c838f118225ea161c0cf207e5f64ae382c301c601e44bdd7a90af65e949a942c3839e0f74067923b2d620a3cafb95ab1382084c18a83210586560434585a70e7215d431993532f4a25ea4e3c71f23fa602c28890932122423c796908b1ffe41ba0f1c7950f221e2c1be87cd063a051c06780e501b6038411f97990a161c3427881e3304226bc4e3427f8b26163454541e383a20f74b5e827f064204ac148828f03c60eb41dd8217232909fe34580e507ba033cac081e52942169c13f8213044e0c5439c95f70c66269c4e35799847e1c7cc0688f7135f5f742c9858d2f322b3a4d3c9af05b2269ac15c217288e0a32c14c51121e63d9488f913b09365f72c13d61f083d5b762ef8d4107ba48ec95495b72db95f36109822526ea)) (q (ReplayFast.packedGroup 6 0x2ac1c4878b06fa1e4401689a70e060f7437a85250df6179c87e88db2b060bccb65852b218e08026aac9af0449269e38183dd0dea149438086fb0bce0744b3184c508e2368427b96fd134e3a6411395830f4a0bcc19785491a81269e38183dd0dea1494b7e878b1a82113c4d395829a8313ec1ee944f062a0a3c71594a095bf5f948234911af6a355407d8f148d17236c4e3462ba3ee1a420c7d7dd17c2305460283e90b9e0f24916412f9e9212047a540cba226120c88a40ab8f9a00a42f38ecd005a1f1431580ab0e1e1c5438c82df0a0604bc848818f1ffa236c0658523138e26c42c689b6831f140c84885e70a0a16dc09782d31d9a1e441be878b071243f4aff88db019608940c78a30844b4d4c112858d0b0e164c56f4225879231d493885cf0283144491640cb8a222442055c029005a18ac2f38ecd07ba1a2c88d80cb025e1d44909870d1d3214940558225027605048b99389075a1014a9082932b62110a065c68b005a00a42f3911b231e18ac3e68ecd07ba3ff46a0870d0a4a236c06585090b6e3c442918241848244048748f431fa243b402e93ac9e235b2c2ba877704a9032e01680290bce446c345862b1ffa1f346a0870d11b60f742928ecd138e032c291c523181e160460845238b1a161c60b40cb805200b4315868b231e42442f38ecd07ba1f3488d8ffd1a821c3429288db138e142c3e28f1101963d3c2e785ef118624942e78522938f5b2c23a825491b71d3c7ff4523afba424417d8523138e3cbc077808d11b63f326a0d18f0a06424428898291a825f742c68c0797c60b646034d419f9e43d47a090cb21f2128c6a0511b9d9a0f74389869b0d3a1e243c787070a0a14942db90d9abfe0952345c029005a18ac3c8868b025e5ef438683151a970504a50468b87121e543c5837d0f220db4016918f005218ac3e685e70f8a1a2c285870d21fa436428485b70aea352c11f807f040143f627d8458a1b300a4016918f0c5642441ee868b0e1a149428583890f2a0df43c8836d0f9a179c76687c51a965b2c23a82551fff089c32f42558c660954b644d4b9a9626bc9a9841d10f2227c2fa85cf0b9a32641f492709a973c446a58151019607fc1f2921f1ffe43641518fcc9fff2a045f2815b17b9352e78885f72fba231c405838f2ff11a2e1c487950f161e441b6802d231e00a431587cd0bce1f14282871f0b6e1abc36091fd2bfe3b34c1489af2c92588c518935307921eb48b783ed1a9518ae2f38ecd07ba145cb6686a12cc61414262846d08e216dc26484cb0d16513c315870f239e1e441be84fb230e0ccc90482008c571c7c866862a8d171d447ff90fa8c571b041ee862b289e480434580571c7d433636083dd0f221e2caff94f10426086410b868b06665b640a09446a08f0f74bf34d55af6a3f6a120d7dd22360902488d13f22763f6c7b290d31aaa447a291c2ef080a546cb6242458b9e48b2120cf5730263db2065cbe905b23032016c02d048a179c014875101961bec380824124261aec9b393390a451aee2f392768483032c38186dd0dca1c0437d86f5048a1d443e6802d06fa1e2c12086ba819709143a887cd005a179c014812f0e321c3438980cb242649dc28485b70b52148ebf290cc81971d442f3878b028614242db85a9099643ec93780cb0a9a081448897a12f6218d4825905920a21574245846282875ef41be875105f64ca416597b1208e40e48288f2509462f82097c5e71d9a1d4428285030b6e16a426590fb0a9a050c09789112712188cac8402d848a179c01485170f9a1d4435084c308da11c47ff90fb0a0a1bd438185170bce1d4435084c308da11c47ff90fb0a0a1b94262844f1b42563c016875107be49bc19985230432560a87dc5b70b5215427ffc13b025e45649c442458052091492c86f50bce1c3428284c90a061c1c7ff86c30e9e195c3ce90bb267607fa7ffc0290bce091437a925923fa1c3438787072e061e441be878b2a3a5ec4c14851121f243f48e28f4121f63ffc87352598dea179c386850509921c1c36186550989091601485e724b2091293dc79d24ef4cec10052718a2248bc67a858d19f54966b819219840a0b928e7d44f239e1d2c3a78633003248028e7c5e721994736bdb892ca20f3b842fa50f785ae314a138c2d905b630ba122c27121ee145c12287cd040a03247fe97b11f06414c26d9048a1ef00a413887010e26145c3e68245040a607c1ef85e721ee022c7cb8508a1ef3ff4bd88f1107be179c766964922e64e247cb83ad080a1424afb933b01021e743a5874f0c6611d4ad8978e938f53bc3da8bf907de2f7a138c7cd048a00a413890f726de271a882cb1322ba2f6287bc5e72e4e43da881c4cb0a0109c612280290bce0f7c87b936f0f9a09c287bc69d0f1e1becafe8ecd05e66012866d17321770eac1d0832ca12347248db8914848b179c0149703040a0b941224271af623f52122c2450052179cb81820501925ec4bc042458bce074401483df0f9a1e4484887030e320b9476685050a064ad420485a90b7a132c122808105a2468cb0f83b3066609c40f6509187121e2c1be87950f221f341ef85e700520814848870129aa1aec2f3917307564e2426184c52ca611c49f9934306654246bd883df0e3e3e5c28b8509207e4ca4b148f108d775ec4848851121fa43d487b90fb1e82) (q (ReplayFast.packedGroup 6 0x352eb278ea29a83175caa84d3d80f24f4243fc43510fd2b3669e8cdd0b1e2b3269ec5930b1a2b3a662c3f318e5148e1e3852295bf173c90e85f293c30fb41f483e718f9271e4e385930b1e303a4e3ca8b0b1a2a224d7cf5709263db24bdd17f065523f61e881de91ef05fc99146d782761d44b0a85be8d77173c2e88b768d1739cc918462f97464cd45da46279d5e17ca2e5c3c92c7116fe1c496648a475b940ef446f824e505a221c5cf0ba217345e244418cb2480218bc0d72f390b0e1f5917c852f4e7472d83b322cd09f66398c872d4a320a120c0d72c7502aeb698b24805b3c2c07780eb01e63c32014c7cd048202ac1ee802d00521f1417d83170e061c3c38a871905be140c18a843f011609f48c181c9038e04dc093808124ea110c1618523267655fc0bf879d0b7e103c14b42c3826e0f74237844084fb02ac18b82df0e0600a438c850301161c5438782410f8a0bec22182c305f6140c0458443087e0f74237846d098a5f4413e82832bee172ca4e844f0ea2511c35d832c8b97014c1ee96490dae38fa221d7b3050639a2220c46d0dae131218bc3170e0223f218bc0ab11fa1c3428b8029062e09044d385cb08825acc3658443293a2b7a221c3dd0a4a3ff446d89e10a4511061ee8525087e1104a4e9213208e110c3428227003a271c23c4441887e0f742928ffd0d16148a18bc3dd0e261c1c69e93c50a4a10fc33d869d0f121e3c86c424187121f1401680ab04820b8c16f80290e061c649b88315062e140c04593c50e2a1c3c1b682fb0f220df43c5840f2bfe189c47b97d10882148c4bd852f0c5d11069e285df2afe11042bc48f78e061c6438a84c50a0611b4237843f05c60b4cbe880b111ee113ca23825491ef4d4cb5383c9083a466c0ef462785f6381ca158e68862f0f740e781eb2b0209f418b837d081e0efa18ac5b30b7a1412120c02904820c52220d2cb27350c5605583dd0c4e00a4281870d0a4a34f46a089af0f220c54220822723e2278429197d88c4f00a41208389198a1e5421f89af01560f7401487c50f9a1e441be878b26520b2c313870d062a14942208227138e35544d346278e3e23dc313980c998b1e5421f80ab0052145c23784c5278a433438f49af8052090401683890f9a1e2c3c88029198a34f4a4e80ab2d7a350422c85032d661b2c4d7870d2b021ee4bec88f30a4534f63898d3c9a83145c2618d3d8df6140a662c0ab00521f343ca83890f220df43c59329198a26bc120c701048126bea4e96bd08b20b2c4d389af2c51331621f949d0a2e11c466284c50dea3502662c43f2d7a52741ee851708e24dc40f59581017e587c311852524021c1c26249e18d96177c7668f1091e7177c2bb414381f603e478340ab828602ac0e4813311e6032438c80290b9523f6014824091e700a40a180ab039204cc44246d7a89e3312365c5af1fad1896be985f4844b1a24319418f8ba22034407916b118a07dc07985f4828700a40a18029031e527411287190c4908960c7802911f9063e3e680ab00521f14112850b0a2e1c643868713031e189606485cbaf0223cc78780f51eed063e4d383df1f2e063c28485cb0bbe17d49a988c3118a24948b7967b0e761e743aa94ef0d960b6c22fcaa30b2631620c7c3df1f2e3ff4291954108be26ec29184752c921894165818f2f62164c81c8a808c4b10fc7da93292cbe100c4f0958b1a9257a20c7c2cb031d117e1ef81e5087e5924b0f951704ae5ec48289049092e063a112c22500522212112c0ab00524f14281843f07be34f43e287cd08be4dc4ac081eb1ffa1b5c55086250d1211d434293430e3e0d9cbdd82d3044a144414c925c9a7b1e243c795ff3009117e9b883df03d6560402785032d9a1a84262846d08be3316900854b0c3e1e7419682ef0f01269e7978fc101de413a36bd37103d6140c7cb8aa12afe11e235dc3b305e65b1a055c0290156050e38086d6815700b43e68389015652743ca878b06fa1e441b680290d76142c28b87190e1a5ef406481432f4234f4be085d10bea230c46288cf22d645bc43d97f12f22164c9198cc492f7144c5448589182123f6a4e888581925f42055c02d0f9a0e243ca878b06fa1e441b680290f8a0bec442850b0a2e1c64380870d11fa4ca4b5980ab12f64ca41b689a71a7a5f042e885f5118a233c8b7887b1a960324bf888f32f223c3c0d181f29a970db41ef95812bb21ee4ab2857b07ca5eb49a94d3da0a641648288f2520ae415482590290c6e1c9c33586a5086e4bbc10594d2934f0c849f995812c5203244798fb892f70db47078f9891fb0b2cbd88d3d209e4fccb14488580521aec36bc70304811aee3e687950f160df43c880290a064ca4120870f05ca0a6447e82fb1cd2422484b8f2f213a427c19093f309421c9c442452ba3c615d2120cfd52aaa3c3c07d8fbe81575f64bd0903f019100b60558703005a1bd438086fb0052269c12087510a56484c74c86bb26ce4ce4bf2452b8ea21c0c37a844192f65ef46a54241805200b405589a70f9a1c0c1ee86f50a4a1b9438086fb0bce14ac36b85011ffa110446d82412b065b2c29146d781561bec381852b005200b44d383dd0dea14942f3843f2dfa49ea295c029005a02ac4d3870307ba1bd429286d70dba1c0437d85e70f221e2c29593390a0243f4aff844111b618ca295c43f0052) (ReplayFast.packedGroup 6 0x5c6c11b84811c1908de7ff8eb0804711ec04e911900e216cc011891b0f4e16f43d28213046e1bfc7658651223a18ca37fd11900e6246c6eb80751cae01c46cb819905f616cc1d883b71f4235ac103836d067a0d845b580d710bd08de88c819905f601cc03a86ff091635ac72f8dd9067a08da6b5c91b08f616ac2dc8fff20aa51142188d6a8dff446c706911900e2246c2de85b30dfd446e88c80710b66246c2de911b1c1a447633b8508a2370ec41dd911900e201d416380230f4e1e9410986330ca2089c74291a72f614466025911588f60262889c49d090a3b2a7cccec91dde121c7cc4eab9d56444c764847d1db9444e248847f1d893aae7528ea9090a3ab248dd1131d5637da483c7670d4a246c48351079a76347c1dd83b10592441c6905113a226126c23d97d71a2d444e706910d84261944865510785462f7287ec05f03424242781c4ef1e0508963d387a5087e089287cc55d249d0ca6031929684670ca411950f58f4a1e8c343835f0f0143ae9af88d4a1b334c424e8d329dfb13bc75c4e639cc601847428efd25be20cc07a8d7311221974a20926d1d954346a17934ea19b4bac82350cb8f4e1e9421f9728a18f0144141928ea1871e9c2de83bd0b6616ac75e8ea5087e1cca860c637121142f673390a91de20184251890aa123126ca2550579dde123c6995053a0a63ab42498edca0ab3a6c2458e96a0a7125c24e8ea8a04f382424e8e02a00b1ddc2ba50019bfa122c7044fff9ffe12042458eac9fff3b2424b8ea49fb334ac7804fd1a4da3b5a7dfc7a70f4a084c21e865d0c653eae21f87a70f4a084c7d586330cc21a049c192031d713ee677f93451d693eae32b865b1f5619a49be8e6c9f574b9c9d38f009f43199c3348e569f373b3c6958ec49f333bc46958edc9b3b397c74193491b393e5e31d86391d753dd60378d929ee709a49234f7180ce0a846c94f6380ea5f527adc7cd070e5692717c63b1c5d3ce61ed81e49e6f157433887669e470c8495b4d938cd2364a78ec3eb07860ba420a978510e13c5e1d99720993f0f64171842e96670fac2e8922c905f21cc43c8827901e45bc44f81dd83ba4de237ec5dd07fe1b9a356c15724660dc459945378aa6148423c854d0b4a530223cc0730092155a215c8270d9d08de41792f6803711ec34e87850cf21e24791801b0026006411b8057009a10ac7dc8fb523ea327cac387090dfa096435690fb240910ae3c490271e4608dc02b804d0f0a1e3402c833100a6004c33c847b08f21c5c38482910a6e10ac78b8f751ee23d1c184826917953c5e78b848d221203d47d54f17a1e203d47d045378dfa1c243c490270a6e1e34230933b09e23c5c0e282cb14fe2a0416b8f9a88f314dc198847b193e118499d8479038a1dec5418a851f7e3f4424f8f7506123cda64fcc9f1e3a44dc24491429e3b123424f9132993f3dbc7b584851ec514de29b8f6f03563c7229bc1ad034e400a215cf37218a123486142379e4611ec813878d0f0a1e2411b8f5b0092012c215938d1f721dec23d842b26760cc42a98fff1e7214dc7b990c08a6f11ec2489149200643147e883090a6e327a79ccfbf21ae2faa215cfff226644742489136846f3c8c23d90270f1a1e143c487090e2e08dc02480470096154c198829108563ee479c442b9e4608dc023847b0e2e1c2402582910f0a1e3402483310aa600c400c801b204e1e242158f399f2e3ce47cc8307061240127cccbf1179609a47cc4f738aa6449c8969001061214d45f84f39a21243c423f90ea88571a7433c86fd0e2e1c24813878d0f0a1e249c6933b09e21db416584e70c6602743568199075a0e9421597b1221a433c85e901f067a51ca11bc47b0dfa1c5c384878920ae08da791c78920aa414c7ad87090d3a11ec3c4905520a63d6c37e8717212208de78b8f3909e23c8c7dc805d046e12640779108846f44a489590d121d61a9411b4f39a23a126489b4f239fba12647ec4f178dfa1c5c3c48f631ee23d1c7b9933b09e21a947918f1700ca08dc7dc8f38846f0a94337823726624efa7add0c71eb63dbc2488f6aa18f431c24f84992245431e89384952285424623d845b20af415c7b78483224d415e23f848d1eb541563c4905320aa428423f907a9fff3ffc893847d22853ffe23084851ffd3e5e7cb90c4a0ab414c3c49057210e378c82a5057a0a61e249f1911d226e3e842488fff0e12136c89c5055a14241ec2489094a0a71a7423d845aa0a326ac4d6836f1351412e14195dca08f19d493550278f121e348354fffa24611fc8994fd78b0247ba7eac3ed0ba654bc3e04fd1a26e4cec9949027067a436a79fc5cf239a53ba79ecf3d08fe3cfa7e7c1150aa53e667cc914a829b0534a914fcd8b9e441a7dfd02f228a0c2488c4fb98a0e2452691cd2327293e668a3853122513e5e861847f21813dde1fd838108513d5e1c587cd22a93d3e00a801301265e227a5c2e92e5d3c5628a92429e235c5c20e4f0f8b9e0f241f685f511862314467892522de21eca7787ab08321d5439d836d0f393c1e177837b29693b3691485f69d5f539c3a294f29d470f348c64e9980f6486a734c3f71dc938fe1be969c9ac300dc6b04e2b87e256fa707c3db2dad381e094964c9a170f7c6854d95808236526d0c0dd2cd51bae375965e874f0ee416286af074e0a4a6aac045287d)))) (q (q (ReplayFast.packedGroup 6 0xc861178fbf06421a14285891a86430c8434086770d1a08bc191d21327ed0c863408323045e19742d585b908620c8237fc37d24251a06a27822e8cef0c8c117828509763832191c323045e1bfca274323864608bc7df865d087a1e9c2de83bd0b660ec42d583b7042619dc3bc8d2d1a4a089439986811a3e0d8c6a1833f220d1de6485867786461de4117865d087a1e9c2de83bd0b6616ac1098e611d9e34dc74e910d044a1ccc85e8efa86470c8c1178e610ef23842191c4610a161e9c117843d0f4a1974471822f1f7e0c8c48584610a1619dc69a432380460c8c4858d479a42347c41a8d3a92171de407d80f71d1238f46af4323864603ec6f64323845e3efc33f93f70046347c6a1806f121634941918d3f276254fa431c4af23e11de6285822f1f7e1de488686768ef3218c11793f70a16513c8f88fbf00b2008c1d483b70dfe130cbbb92130ef21ddc9f3948d1be2373470692c91bd1246e33f84f290c708bca2793f70cba10f43d385bd077a16cc2d582130dfe1ccc90946ff845e197402c85ab0b7235c2190c6d10aa10a168f8822f845e0c84142910d1d4a1bfc26a8ece8dff0c8488687071db10a1619082851bf919e62de85b324a90a1633c891b050a1bfc708843f045e1e9c3d282131c7a195c319868109ae35ea37fc43f0f4e1e941098eb51d72195c3408632850b08bc37f8eb51c7a0a146b280f91cf11bfe331822f004618ec34788df2386135c6b9887d1a8e218ca2a86fe9ae716f42d985ab0b7236aa6a3c0230cc608bc31d868f11be470c26b82130afa00047088e3d0cae0a141128d5f1b0a356a48dc679045e3bec7588e3d09ae35ca42fc2b9062919e66fb84d5045f08bc190885f1d9619e43ca8ed88cf30c84350865100461e9c3d282131df23a5c1d883b70cf219f476b8f051cad217e8868e0d045f08bc42f8e0291e301cca01485f864237f42778e148cb701846c9422f9c0608bc31b80230cc6363c4788da71b6a196c73c8d211cea00e47368693238623941b48e831bce21f461b8e931d19196e7018d8f1b6a369c4788663045e351c73691c310be08bc31b83210046084c791869311ba23948bd836912363aec32d822521864bfc729491b89b636a477a865b123536a60118039035a21f461b909100ba3a4c6bf90c71b513a4e109865b28aa3a4a791ce951d363a7c43e94551b75217e701822f1b1e23c46a38e6d00461cec8e1871910bd39b6331863700464f026a3c7191a8d36d66d388f10cc608bc35280231f56237c46e91c322f623a46f6911d1cda36d46948d3f09b64e946848f231a2139b698b808a9b6b44748e1822f00463ee4a048e531cda136c9d28d5b1b6a3c8e1418f229f7344740118fb9223144763d2865b28aa44b288cc4f11b513ee68e1873b1f721e2c42f4fb98e761a3438c87969f5708bc31b911891e30c844788e7b0e323b626c7ce031b4e23c47018da705a6198c117863700460eec1d88d8f1a521a4c46e917b1dfe44cc7294eff854637aa6c7c023268a23744748e031b4e198c11786a51b1e1b3475fc2990546022c68f4d8f8046380c11793451b4e03bc46e88e90cc61a946c74e93844a36d26c7c2d307760ec436684f123ce0a8c0458d8e9b4f0c846fe422f864208bc767870d1db108be886822f1df638f43888d731d0a03d44788d34845f13bc75f822e9ad715f48da923c91e312ccbeb422f91e2369c117911d1dfd08be0118663268a237c8e1911d045e00e401f8d371bc635da117d11d004635ac117865b1e0215f47784d6b809635aa478c02307760ec41098eb51d7239e432b82251ca60b2415188f117c201842598d289b4f008c1098da71f72195c1128faa9b4f369c744870d1d25369e46e917b042644ac77f8657044a39ac9a484f11b4d35ae7788d3710fa379c6b5512b91ba45ec895913787760ec4899d1e7011544ae1dd83a907620b24895870d0526399c6f182a31bd634da895c0231bd20a8c6f58be10966351a88ec7a730350a163d38657050a1b0a87cc069242d19de33b84f29f2f135476f4ef9936a18ca6d5cef11c7a35b2471d26709e5218e7808e3d1afd1bfe6e28e3d1a99130635095c28643008c7048ef90cce0c84a2a8df7247a4c1c46e924b254636ac2608dc923c649b46da44c18cce43e2190cef90cce382437f846100461e942d587a30b72084c2a68f97226e3aec34a88dd11c6492c43192a31baa44cc29a8dbd22561304694911b25de343c17d83211d7a15642c28e95223a0ddc30d92cca2673aec2dc85ab0a9a008c1d483b7181e1304025912b1b7a4fbc8998e94a26f3be47048e0b0cce008c89b85310a6634fc6e3912b247a377446e924b254544de77c80230cce47ac9d65133865e0c2c5f8512d86465bcc3a9512b80e606e4bbf47d7834a1f5a894c3370ab23662893c8dd249635f2891c7cd180935f63338d7ca23f018c01a81a7011d447692587a70f4a26d4319868724da394a48dc5bd0b6616ac2dc87111235220644093a4a237303c3a28beea233008c347491b9de24fc448d4f0586c64922368c0550da13be637f8e0c9d7f1c4470846ff8d421bfa6b5cdc528aa3c0248dc4db1ad9217e75f8ef925f63c1237fc65100461e9c3d28213136a08de34d86328047008c48d8dfd1a2e123470440239236012c011971b27ee08dc7ff8eca846f246c01193f70096) (q (ReplayFast.packedGroup 6 0x367c3998696812f01342d983b12d32025a6cfd2451aae35fc8d782d31cba0eec1d887a31b3e0a6416482c70d8a033c27e927b04d23bec7678e670c7a3dd26cfcd571afe46bc92282d31cba4a1c77183151b3e1b1431e929704d2368c7b88e66a52f18f43d18c59170254644968821029e3dc46f45287a48a19e46bf8d31009a0b4c72e85bd0b661e8c27f85010d8a033c754826b24f73164a528b808cf319e469852459a6216f42d992451c4a355c6bf8d3124f60c8a34bc5ab0b721a5a93dc04d0b6616e49b98ee3062a4e047cbc78b0af13bae2bc89149b3f3b7c0798d9e9dc70b4c27e871e9d5316cc1d88ee29c23199c9eb4dcf8046346c1348d369a6338946ab8d7f1d5234c435e8e109a63008c7758f97205e34c431e8037119647b446f86910cca373a7cbc0fb1a2d3bae76f80fb1a6909ae0118eeb04d63902775c26904ce35da754c2d31cba1e9cbdf4e5d80460eec1d4828d26ca451a6bfcd571c1a397471280230f4e35fc8178ea9008a1bd477386631dd6414c36186531dd235ac76e4eeb804640bc754804504ba232c8f688df20a64d126e7c78b1dd535fe72e8e251bee373c37a8d7e8cf301dc33c4d7f9c2a46bc33184930f4e135c9eb88df23da353c12e86c30ca635fc9ed83149aff01142de85b30b5616e46bf8d6b1ad9373e21e8e251cba37dc249863b00461e947cb80fb1a364a1c69d8dcf1a7e49ec97952878046346c02287a70cc64d1446f91ed1a9e097436186531a7e35ac69951af804637927cbcde909260b4c1dd83b10dea0b245f082a301f634ea771c0972d324a4a72ecd571cba3ac482980231c6a3ad413483bb05a60ea41478bd09cbb0b4c6ab8e2500463b8c32092870cbe39747cb84d5205e46bc022957c9cbb10f43d387a50cc218cc7cb82150cd2135472e52878f223892771cee31df6124c3c8843d1df6008c3d387a50cbe3c0494386610cd218cc10a8e66a50f008c72080451ad63bc26abc7951c4909ae1358d56a4f701148e191ed050a1d1411052778cb20892938c30917dd49be46f94669e0b0ec41db87551e0946461d0841ea2db0fac1e381df101e063c96c513386ea44ca0edc11903b50e9ead1916d13f5075621e840304a20bbc8c8963503aa0e9c984802f2f8a5c8a60bc47526b12a2e545926f1832162460b526f8b1e161460e4a8b95162a3c2c08a8c88cf4d4c937422d887a119c116526f99ce33ac2c28ad2a4d731742c78aa2a4bb0deca0f525985b64a5292ac50b2f6d49261768864a47b3eac766c5111d99487693c92291af147e61e191f89df345ac49291511df253ba8fcc37508310e4e1c99011054a2b7a6bcc3c71af140e60679038a39b0fec8e6510b9fa65dbc88551f787fa0b748d851f5a08642b41568fc8a0735ee481c51eb87fe327a8f3c2e3296d475e0ab843ea39f173c74e51cd86f250ca8e2c7cd0d421e7a1cfc1cd07f20e7a8dac6a10e4546ce1ed93cca35f008c81782691cfd451e1dd9146a353147c08d8eae899b147c08c84cd10d1463e3e68680a3170dfc8d45187ab6a0b0a8c1cf2328d9459e06794a4a2b3203c47e4f8f89ae13547c7514b87d2106a8a3c023051d45161e8826b03bd44e61ed8428a2670b0c8b68e64a25b0f1c599512b87922cca268c4d12795447620087c72a0917c62c485f1058544669148418a223230c8b595948d5b046c35645f1a3ae17c2050c3f50141443601193f8a20f10140bb9432a1d31d44ac9453dabea532429e4a49a9ea2922065c12f01963d42870d1b312460e5cad050c386523fba7dcc3d71f7142f6206955aa0eb0bbc20391f8825f04bc247849b22213cc62418f308feb0f243fa506fa316539a7dfc5e32f8d3ee61778379065d3eae1e490e09ee70ffca874f5b8d421c92791d1bd0bed3be60a887550af53b6648b94e69d97231475cd16f29cd38fe2038e3e9d3b14442fa4e938b9e53ba73dc7530f4139b61ff945a9cc70e1468a4e618bba18062e286008c87190c7b94e5384d2353a6f3c5a5083d1896331967e898343a424190ec887f17441f88624887b130421f843d1bce394c730906d20e6122c8384e618982379c7298e6108fe120484b4e61898210fc6f38e532102125c83f4e53887e394c83e8713210d394e729847f2142394c23f87132111394e21e907b0e2641ba6f3c4c1087e10f46f3906d090a41c26f3c49108fa41fa6a3cd4726c536d646285f69b57083c108884a936b0f5c7ad44c1936a145c2604da98b3617d26d3c89d09bd363e08a93629b0b0f5c2174d7987da10626b9c4d920e935c61ea880f22de5a0472d4d47a35e359a48dc5310a6658ca485c0472bc5238e33293068ef32fc4582811915051cce03a93108343017c01b81a1011d1a061ed950286470c8c84b9089090e41fa33bc677201a158484246778abe157480a432986523fa42988ff2865314d4299907686470c8c845848b20f90c8e24e848521010c8631e9428850b0114226422f80b2008c6bc945680470c84701822f27ee008c32e80592da1008e11780230cba1b442d585b90aa25132011c22f289e08bc14284b700461c643d04023845e3efc19186870cfe0a1425b84b900460ca47318d34865308bc14284b91f7e0c8c343867f0956008c33b860911ba45ec1948e571da6357473d4329845e3efc3308023065119de6a38d2c864708bc14284b70645) (ReplayFast.packedGroup 6 0x3c145e844298046345c6f48de5035a37ec782863d1bfa387c99d89c884d738941358719046e409c712826b0e3216cc2d585ff18261444701426b846e0004712802307520ec41db842904d611e419590011bca37a46f88db126760c1c1b187d31c3d09ae1d883b706c2008c1dd83a92002409c6e68ded1bd237c46f1870d067a0a341358bcc88530ec400083a908520edc6028cb708f20d845fd8dcd1bd20cf46f84cb787920004712802307520ec41db832b17de19e439d87832cf60d8c4918bfb10f630d61b795ee97a31e0c77b49c99bd236446e6485990b246ba4d2ce9b06123bd242cc8591be1213676a83091d2d1cce1db83b106c63a6c72f87d31ded08de7068e250e2a08da34bcd431a4a0ec41db8d1f06c61f4a332c023076e0ea4325c32d1d3649c477a42379c1a199471280010d2e1e3c01183bb075216ac2dc82370c9e192c2a6828f0e663a0c746884d1a4239e4298849919611cce2dc85ab0a9a008c4d28733139238ec7238e350932446a399c5b90b56153474f8733223527264e482691de23ad47808499237127265e88bcb06123aec24c8ef4934b008c6928d1b1b9e34e469f42378f121a5c01183bb07520ec41db86fb046e0854b2783630e0e1f3414789a5225e26b24d2d0511ce908de21e87a50f4e08da399ce9b1d2a1264692469780460ea41db86968ccb38340008e2500460ea41db86650d2f1e3c19646659c4a00047068733272610f41d487a5134a008c3d383bb0b561c1c389869d0d360a3c34b84790c66199420f80271f891cce71287890e6526ce1b99062934b0bec3c78679009216ac2dc87890e6606e4085814b2726153242cc3091c3121360118e751c5a0c2474647338b7216cc2bc938d0b7a1bec38984fe8cf3008c33c8e311c8e0c2c6d94697986a27348658eaa8cf3495c184830d1b751996011826b1c5a357c1368e8889e72d6465b973b19e50d3657b8b99049b5cec5db4097804639241838dc88003000469a406b8b6616e46984001849a025c000806b1c4a1e443c58da3069a128c2798ef71cbe13bc3328ef325aa3bfa1a6ce250f16093404b800100d60d342778696869b0b4c1dd83b105922f8489182d307520b545e8870d228d0006126809700d6355c712834d09de1ccc0008de309de19e2399c2d307760ec416480230752347c69d82a30e1a0a3c6e78bc8800313bc01187910f16368c3998de3000236047378d9f1c9100062778da305a60eec1d882c90046199434888df000247b44268e28800319941dd82d30752008c14680771b4613bc46f88dd23da45ec9a492d7134a09ac42c89b328a2491c6bd800125bd26ce10680231c8a391c15186a50e4e272498249a5804634ac471942709e2362a471c5bd0b6616ac2dc8d6d092e359242cc0231bb639040de94512d5635da399cda305a60eec1d882c91a3e350c69d8d3f041a19a475f87270d22269446f93050e1a1a9469b434d812e09341698e250e6621643c88da3069a3ffc7d08023009a238c71c8e570d22237c46e91ed22f651449a48d69251e365a471cfff009a3e8416980230b7a16cc2d585b9091638ec72f869111be23748f6917b28a251c46ce8d6d053201c475448599cba3ffa399c097049a38943c8878b1b4635fc46e924b0e663f4473747338b7216cc2ba87330b7216cc2ba80231afe237c46e91ed22f6216471c8e5728a24d2496b8d691b2e375c0238071244d21669aa93af1cbd2136a288d5a8e6734b49aa8d328d2f008c6f28e1f1bfa382431e92ef25c6360a126c0971c4a01ac126878b05a644dc68b84f30b6616e42ba8c111c1237f4705855d0abe3af46ef80f5056e360430d9318869b0d3469644f38946123c764434d891634ca126c78b0e66093470f8e091b62238c6fb4097812e37b2126c07527e9025e712871900d7389469a806b0f22368a035c06b1c4a13cc34b8d351b2a37a4030836d0046025ca3388df11ba23948f6917b06d237ac1f7878b1c92341401b82211196023c17483cb10b20d340d18ef6812f34d427986971bd249bc426824d1a6a13cc6f48669041a47b404b9304909b1a5c4d9424d8d2e36543d187591829025e712809709e6355c68086971a6a01ac6f487a3182a19a4011869511ba45ec6f586c7049a3b9c7228d03006e088446580f1109936560358d350d2e38946ab809709e634040118d951c8a39ac31e8061047136560358d350d2e38940118dd300c236e46ca878b1c91374e2798de89b73198c011806126a245ec46e953f1b2a1e447234d958c7a08e2035cd171a6a1a5c7128d57012e13cc68085bd0b6601ac2824d93855a019c6c9406b80460ea42d983b100e20c6c6f684271b9a1b9c6f48de500d64d8431e82991b2534d66ab8e0c8d2f355c8138edf1dde124424f91131d6234d403b804d26221a5a680c7031d0a39fc680849d1d0534063818e7f1d0a008c716863d1c9e19a436287910f161a547468e8f11be23748f6917b1b2a4b5c6dc8dd308f223748bd88df23da3a140118e2d0c7a393c6808d21006e37ac07888cb28de0882426c3d31099368e011863d0c72391a6bfd4670d2a1994737485fa1b212842518edc89e7025c71284f30e0637b2279c0971bda13cc42f808a9a63470477540979afe34c4026936b012d367ea28866913b519e68d78e151c1a51246a940979afe34c40268679012e))) (q (ReplayFast.packedGroup 6 0x2460498091005d346e052804f0879345e8b98d13874207aa688c25123620e841474d0f80821a4c9c388df02364f922a1d2410a861d4a686d0931f9203c479947ff8eea1ffa008d3630022396a21ec43d22e9342621e8f4e9a0b10f4c134d03887a5fda12ac43d04a92c8e21e8b229a0310f4be14cb7887a5e22659c43d2be5303e21e961e980b10f4a304bfb887a57ea0bac43d02e92fae21e937497a310f4bb14a31887a5b3a4e4c43d2bd1269621e958a92f710f48b248e3887a4b6a45fc43d1461217e21e958290b310f47bc484d887a59823e9c43d29791d9621e934c8e6710f494f46d9887a580a355c43d278d1a5e21e96048d0f10f445f4679887a38ca332c43d0d55198621e940a8c9710f46a54633887a53c2313c43d0db116ce21e95868abf10f4ab44557887a474a231c43d23a90ede21e8d3c86c310f493a435f887a18ca017c43d005d0a2633480610c7a00dc144935106be023c1b8942128cd0d7e31e929a851319a431e935a850b0a24947427f8bc239f2135c04d095e116a11bc05527f508963b29462843f173c313405b809a1162000c001050a09ac10a805b044a196401183b707520cb410f8bef042a089432c8858812f00dc02f808e80b710f41b08285043e09ac10a82370d1a000401187a70b7a1e942d985ab0b72025c9c5866704fe118c17d85570d0e18cc46686350cf24a9c02b88dd24964a8c68784691ba2346c02d806925160d7c08581b91b16580c8ee45578b7216f401185b30b564e2c13f8e310f4a1e7432c917f0ea636cc29781ab276a1652231c26b06c2025c2dc85bd004616cc2d5938b04fe000411b8285043e1a341d483b708c61d542ba8cb312f61e72231c43d04d60d8404b85b90b7a008c2d985ab271609fc11b821f042a1e9c3d28e490d0e18cc31a846284ff008c2ac855d0abe392487a8dd0812f0004142821f00460ea41db855722fe0cac5f7843d046e18f4000826b043e1e943d38215050a155c32c863322fe1a1c1b0809704fe3a5c1838dbe812f025c7504557800208dc31e826b06c20a1410f864b109a19e433392a700ae2374472924b06d24a8c6f883091ac2377469f807f0aad192e01183b707520004196821f17dd0d86142821f046e000401183a9076e38ec74d863d06c23b2495388df23da48fc6e1917f0c950d860118e3b00020a1410f826b042a0ea41db82250cb2192a142c21f04d6085411b800106c23ab4142822525e6008c71d80450c7a47b46a782210cc22692142c0231c7618f43d28ec928224a9c17d89a511be470c8f682851a9e14bc3a986618ca61af47784361843e09ac11b80011c4a0d848d7863d0cc23a547528667254e237c46e88e523da492c1b4923f254635846de8dd508f234a2330cdf10c7a46e433086971c163b5433280450c7a1e948e191ed050a353c110852f05f61d4c32986bd1d9d1a5e31e87a51a5a34fca0892a705f6237c8e191ed050a353c29787530ca61af469b46618cc237f2332c8df1b061e0c76b4661a81a46e431e866728224a9c17d88df11ba470c9258285254614bc33289550cc119962148dcc8cc31e946e38d4d0ea6136c3298dc48853042c0dc80491b810d8621e826b122a1a2410f8215046e1a3400087a70b660ec43d185b92652022c60a956f0ef62dbc3ce946b2b16518448b8bef29ce303a10fc26b042a08dc34680011c4a008c1b0873b043e414c7ff82250e1a197a10fce25000208dc135842906c218e410a8661043e089432a8ef10cca008c71d885f1a6613bc01b8ef30d9e198c8f9967e843f1a34764866720ae3e644ed8ec90d1a415c0118e3b0b7a16cc2d585b9043e25546b646618046128c245849d0cc238e46968ec51a563b3c3808ed30cc659fc46f91ed043e25546b44661893a128c1b0873b0d1a245433086971dce1e743bd86e523911a5e27786651a75198610a82250caa128c33086651a6d198633184a30d4a199442f84f11a1a59fc46e88e9277e1c646904429a0aa199434b4361842a0d8474d90551d3e125c11286591d290d862148361042a1984245849d092e1f4c39988e3139208947cd8ffe939319643298eb491c73ba47ec8eba8fa7125c24e848b042a1f4c11288e30cb23c0c77448e39dfa414a3e9c43d0f4e1e947ff8ed51da6196493347338cc2122c01186630e663ffc76a8e3922fe36fcb3f91f3247d1cce21483610ccb2454994809d02fe348a330c42906c208540118e3b1dea19848298fff0d12089427786531de63bc433186a50cca23ac8f6821f12aa238a332c0750d9a0a647da4661887a008c71d863d042a1e9c3d2865922fe18cc6e1866113b648fa214c2150946123c24d8ef51d9249dc7564361842a34cc69f848b092e34b493b8d2884d708dc0008e2500460eec1d483b704d610a442f86650d2e0d843e98d1b1a6634fc24b8d290cb245fc38693190656344469b8d09052a1cca3e9c023077616f41d485b30b560edc2dc84a3093638ec77a8ead0cb245fc38693190656370c77882951ada1cce183826d17951a5e74d84a31a49199668f84a31cbd0d8601183b707521cec19683b10cca346c699830909161a5c696933b06c2344c19e8bea8ccb008c1db83a90e760cb4251848f1c763b2401b89a50d9e1ccc412933b22f64c6c6ec45ffa3564f0a214c2370002008c1358e251be210a471d8e5f0cca) (q (ReplayFast.packedGroup 6 0x9064cf821504821b948fb4241848226b2209c08d0a1e3daa120c99f05a6104c1098217288e0a341d0824088270f2416983e10a4a1abc16084130482100c4e189ab1ce65d9a209c2d305821abc20989c307da55c2209c2d305821abc20989c3132228342e5892893230b044e185cf0ba6287c4ca899114971714a674a1f842e476a506c215042e1edc36282c9081225da500c215042e0b2416386c522cd26de0a782a52a3126a6174928493373f1c1518fb692bb3724073436787d65d4caca40ed878e0fac2e8912d083603b4b0942c1842a085c1b342618426006401380c31efe02244d68963133e26ac4d49051078e0f9c1748261058125461fe82dd1b9109161f68244928f26b449a83ed138524e61e68e54926b26f44d6899f13860f14122492fa48605e4aae84f10af5178610a82171b010f2e1c192f886d7160413c436788160f2a0a2c96313520dac0a28d2307d625da0a2c36b1352266c4b183c7042a084c1b385e11b6605146c5895d1b8221cc4db41459b6614841e3801900560db41c184191272051449a895d10e21cec8b885a528d517862f0840702a205fc659893506da0fac4a3436786d6085410c83670eea101cbbd838306c50d9e4e189a912c60dac6d9892f08860f1c0e58215042e08641098e930f6e1d544db887110e645ac407916f2666454c72d96732cf6359c18180b112a221941c1826506c60d9c6df8dbb216e0e840a89627055245445bc49b7925e3a4c3aa83c7042a10641b6933306ce206c0a8915112ed0dae4d48963078e26dc2028da32d1625441b58755140225741f6892f1d252806692946d1496266640788c51a750dae10a821906c60dac1b681511af2257452581170b1226624a8c87310f2203c8b7889f28da396c4a885cd13cf5a042fa49d38f8a3b424e6c87b05a610724cdc963133626a24dbc21504320e0c761499bae7626da4c3c2170432384c70a83be84c3072c438887310ca203c13088fc93071dec962497d86de0f248ce87aa928f17446b149438d5e5d9a0b6cd9d072e05b24a0c2e902d924f681b8f95214e416c850907b04cf099c9fe4939ae0a1062498c14f2cda5462410c1510acd0f2e37182c884d3163c2f94241842a085ca6640e7a9d2267c49c83fd1346090449c83ff12ee039c4d4424192720fec4d540e781ce07341e7893907ca0ba4125886d2ded039e6de893907fa0fec20083e50f9a25f40e685d101ce28344f38a1f13fa0f3c12582e91096206ca5b923312b908262e8824081cf25f43e6893901ce52dc1fd83fd13de0ffc010802b031a25040ab901681cf36f44be85d10f9a24e41fd83ff07ca0824010802b07961ed4a8c87270cd61b1436380e70e8652dc0c68269128e24c445c8d5f302909a61e7821505d209a48678347203d09a60e6821504260a8c14f90b9203621b40ab8923127a09a43d640e78f9a24e41fe83ff042a008401389cd01ce0b5c88543cb92fa1f3449c83fb125a20841e58a01296e5a0c4a143cb925245bc49c83fb079648c44e943cb925a208449481cd12720f9417483cb296e5a0c49e497d8f9a36f449c83fd07f610041ff83e5042a25f44c1899b130e26041e985cf05d2092c6e689172461373649288650f6e3a441518e709b7b36f44de493992720ea4a5749399b9a1f34a5783db07ae52dc4cf802b003205141098963135224e408b8fe504d23f8a6e6c2c52346267c1ed8e8b12c5372610b821907b214946e3d803077d37161ec8019042e084c01382e32d81370e3e58e609b7b26a4a7d89630f965cec6de89b69b83203c8b79333205536fe10a8219264136f62ed948e9b7745bc40783cf266659cc85f4db98a3646d20a1c75f028536ce1f583ed133536c617494f89b47085410c840503161dec1b54d9f87da36766a894e69b2f0234b084d8b82fe4c9a6c1c5db0bfb14542fe4d538aea15dc3aa815125053546491887b23f117862f0974e9967085410c877b06c522d6183923f035622d2044c99f1b16085c10c82130112365c6a98f7f1aa23e1465989ad07f626c41df896307ae26a4184961c9967362c0448d971f0a085410c841105b63e0c172840306c632cc4b1954d101e21cc3e08775138532ce1098f7f1aa6188c00c8217004218c40138cb313520dd418489391f224c7c3a949b1839e360a10ec9a320ba45e44bb408986fa08546c58d971f02084c7bf801900420cdc4d4821d0706025449c8f09011a02244d882390d423e326cbc019004e031a6cac0e91e69362e05c899e9b070fec1ed91a29b03100c1684d7f933e02d44b1414385d25d32016cf0b005a050c78980f51ef51fde08187f70be935ee166964f0db135de00e8013018926664cc93629ac7358c0fa4d6da1d247c42df4d6985de0dec1974523816e148a0edc11903b6111c4098811113a229426f859f0a7535961f582d92c2e09026afc1590b1209e26adc3eb1aaf1af469c4d4d8a222cca6a5d5bd0a06054436291689a8753dc46246fd87b61714a4186fd083d34fe2f38d3da2e65afc3304d038a52060c2bc4025804a007c6814d3b8b1247ba37ec6fd1a36535a69cc3c929b6106a69bc3c7016a57c447e4d358b9e1f7e3ef94e69a6711b44794d3184a202fc06e95169a5b0e240e14d29a2d645423ddc5e10f7534961f68d2387865ce2690c3ed1dc914f608e853c9a3f00dc0308def26a1) (ReplayFast.packedGroup 6 0x122cb85908480d3010482c8e27215219749f88f9309b235e2020c041206a513c03790a500d2189425c9093045e421484f848b0cce010481a865d00b208c421890b10c721a3c46e924b27fe1a0e9f790148c8749b48214625808237a2118d213046108be034804110c640d2034cf3300de4294020903500d20da447291f108f61822034c041206a3fd407d90931d6e47c4842847b213e018c9a7404180d23f2403790a51fea0104117862511be47b4a2888cb1f260974029928e8c4b3ccc85286430c4a4212321cf33214a190c27e86828c87128427890928c4b123c708422fa14a08bc8f688df111a189432190848c4b42a485284fd0c49223631e86551a56424ca14826b210908bea2888cb27b23e4a034c06f214a01a481a863d045e03bc79984af097242148498a0d25c650a2341d0ad0cc64f5a321c63d0cce1a42117c069206a01bc8528ff5008203ac7c99365045e42a4842864323da237c079909309de189631290ac845f199c31e93652152276c32140698cba016403790a51c3a03bc7998deb00ea08bc88690850d0601a485691f108f6485c075888d1f2623b471e94b3215137ae0778f3300de42948219349106622444319085141a35e684984b923e112ee2558e0880df01bc7e48d7920b212ec6f590849bdf355481a4deb9b6e03bc79944bb9af2416425d909328763e4c9c980f51e6537a68f89034897712ec037850b277935e638a90b480df3fd4037807900e201f403d90151e66421482180351a32427a037c06f213d12ee37d90b480df01bc81a8d55097642126aac059285912ee037903509763ccc70e8d7920863fd40d4803500c2123497844bb80b212eca9648258ea21e6a037cff500de410c9899059104a424ca1d84b71f2603d4799804d2a5920967fa806f20864c4c82c882501f64fa47994825a626416425d80fb1e6501be037908509e2023c849406f80de3ccc02088251aaa4c52412c1a9213d023e03390a500de3ccc01b864f1c0620942569085213e346480a8de91fea015c0478559219a51f419b819923ba178c2ba85212401023e01e905900ce42940378f33006e20942569085213e346480a8e031bd23fd408580611c3a387c6f587e701ee023c7c981991bba4b8494e8193080a468a6f5c067214a01bc7998825095a421470193ae9bd3019c852806f1e66427c03090d0904b019c852806f1e66193c07b93191f2501be03893de80cf019c7c9805300de3ccc038911500e2014c334863d0d2623749d78de9210901be0338f93007a416405292e92152014c01b84a12aee237c8f6943d1195019e03380f71e65019e033908500de18f494c90ad007a416438190b480cf01340388de8807b019c83c8e0b1e6600f4842866f809a37aa033c067104a424a033c0671f9200f48428e1500ce3f247058f33007a42143378dfd09ae3e4c0238dee9c2b13f48564dfd8922427a412c0671f9200f4278908480cf00f48428e0b1e6601dc0338f93008e03cc9ee909280cf019c01e908528f620948bd84d725be37f2709c4f11c1937f66fe90ac9c17382c706c0ef1f91382e01e908509e2382607d90929c07127c84f4dfd89de424a41ac4ef215900f601e88351e663556246909e906b00f441a907908fe427a41ad393106900f66aa803d1e65355607d9093006e20d49d788250c861c248544835a14a3acc245909e807b00f475990a4807b49cc7e48071007a3e4c02393af104a35549ef9078807b20d48569407007a190c379c6f3215137dea06909e906319d403784291062222c9a89129208d37c62bd8677182137be9ed93e3214937ae03b8de9895e02626f2d1c12029378e3338e2f260e23747fa924b1bbf340c95190149bbb06a40d18ff51a3640523b7c76f05ee0d926edc69d2ca1376635e90669baf1e6c00d87a09bab0b7c8d04dd389324cfa6e8c0170026064a6e7ca9113332664a364dcdaa86513c8614dc98db61f6a6e2c77b2e1937063a891551ad936fe3e28d6f07061dd436a86db180a1e6a1a5c3c30695272620189c8934b0df44d24db98f9636e26dec3c3226536ee0119456846f008c11b4db387ae3dca6cdc1d11b35368e1d58f169b170dc47a54d818ba248d26bcc02328710d4e01183529a77008c9fd4d058b86360a681c04911e132ce2f18d02804b005c0124a1f86fa41d2506c48721f11a5e1d6869693fb008ca0a49f98ca25c523f1c3a9228d0a2e1f7828a873b0fbc3f14397872e0e723d9c3ef0f6527be0e89194869f0fbc1a7434b86de0d2a4f5c3cd2ce52726b2789c8936356c483249a58806269245fc5df117d266e1ef8d0484ab217c12a410f8786043a1c8c3912e4926561e995848ccb0df433242b380460aca4c8d49d207d261e1c497768fa70e0cb9a46f584321f4a34bc3bb0d2d19e63e286788c075c4c43845cb90e247e2162c4010f8e0b3a151d1190be509064cf82410b960f6416985250d5e0b143d18dc513221bd44d885ab054627ac4fe83cf0f5a248444f8603239e27e2151c6f507f60a8a4c0c511087d1bd616986af058a1e8c10a86f513d627f44f783cf0f5a245c8b589250f9a41149dc89812e56256237ac21505a60a8c1ff905d130e1bd481c899a93230b4ca744987a08a0a847e547a3842e08643d18401077d172e12089ad05b2268a151c2d30d5e0b148d182151bd2389415186f5130d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e4a041c0590105010682580408107424c79980fb1a1a4c4c82c406d80b23ccc01a8ff5034e066c83492f52029016602c8f93006641e403690930e12136c854406d8066135c83c4059806641e470e89fd206a192403a921b0cfa5a342018337006a3fd4023809b00b24c4c92f82bf0c964f8c9ca8095210a11ec0b8909f202a01b4041409b897a4e5a02ccfc9008e01d433e968d006a424c02c81a1210a12d404d83830385068680a8065006641e470e89fd206a192433e968d066e00d47fa846108fa427c041c67710fd0166023803320f238744fe90350cfa5a3403a80351fea4bd48349475210a11f40198df720f100d601a855900b23ccc9c6909f1a0619da02cc083212600cc83c8059206a135426b90a91c7a3e4a02cc1a1202a020c8498059011f019c8344059806641e424a8039011e01620d0c08321260854019907901e23f2468d8040810700d40199079045e3ccc04184b1213e421433b806325ea41a46e98058811f10ac0d04083a13e08bc799803320f200d42ac8915210a120c38490a9042a387433b92f500fe41a411b808f035a40d47e48555010508be01a8559097a4e3484f84790ced07f601990790f26427ca8890b0815b1e4c8584035806a019e3ca90b4806b00d40338d0d00ce3f2401a808f1e65025e24c909e811f03bc037c71720b1019e01a8f33006641e470e807b2626497c11b9059215a40d407d909309e21c2484290a90906018c3368e53249a11a202cd0b1006f1e3c85a40359a06427c8349015034a00d423d84bd096a424c842806d006d010626b8f92806f119444788ad0a22165a01ac049272900ce0198f33006a4e4c8524035808240d401b908500663ccc02c84b9212600d444888e5064100d60198f3300b2427c23d8037210a199c6ef8034808300d402094552161010602c847b006e4214333909f0082405495188911ae901060198f33006a015c478403780663ccc6db84af00b24292019c041214a00dc81a80331aaa4212019c0350082429401b9035286a41a470e805700ce40541a990430216427c0d682131c3e12340378fc900f2346c21e8f93015a00cca21947d0fce15648bd92f7066e065c0fe8549289d01be02090a501de416438b80f12125019e01a8041214a427c01b9035286a41a40d6808702a2071c033857b0cee2a32033c041214a37bc01bc037006a0104852909f0c9e015ca16845b210a12dc84980672086346480a80f11f9201e40474067806a0104852909f00ae50b4842854b2162019c834864f08b611ec97a90150cee068c031932b012d019e32380371ac20c24a2e4041806a016423d8041208601bc84286670a9642c484f8067206a37ec46a81ad034623748349015249601fc1aa8d072411019e01a8059213e0104821806f210a199c23d865d045e1b44a27807f20d214bc3eb90148083018402c847b010e00d4020903500ce12ac84f90850a9643ac8584067a126019c68640418462010401a423180b211ec83482310512416481a823905663e4c14192a5289e527406442bb835a427a11cc66900b211ec11c8034856700cc23d823f986e427a118c2b300b211ec01a823f00de08c211fd06920860a2481a821328aa42c431c8d911ee2405468d8fc8846342148348215046242b492f8e0c845f08bc82c806f042a00d432e86d120d208fc159c0f51f2508fe842866700b211ec11f9015213e1f5c297944e847f00d468d8e0c84730da42a588e5274e42c2118c66700b211ec01a909f035a480c46e88e524960da4951930f288640540418fc8845f08bc93090ac845f01bc8428667042a016423d803500ae387484f822f20d20acc81a82311f2608e480a81a32546496c04b4239842a00d402b810b0f720d5411f86d901d23f22118d09f00b211ec01a854b216223546fd88dd1bba492c9878fc8845f00d40d68dfb206a19749f88e231f2642a401990c080df0164255909300de41640788fc90572022a041cd1b1f2501be25d805880d303ec82c405980b20db4346803522fe1e7202cc03520d20164020903480b341a4037904300b23ccc041803500ae427c034901523821ee415b807f06aa186c904845d0bc615148024083833237ec1c19329210901be02c8f33006e00d48bf90b10c7201840378199213e128c968946680df00f482c80591e66018401b803522fe42c431c868d213e128ca33823911be0cdc3cb91ed084e4edc11040698946068c5444059806a06fc04e40418cba1b4201ac04120b201bc8528ff51c3a427c0348f33094600d4842822f20d2020c118903500b237d46dd90b1208618e49a0423180de42940209059006a4214041909f00d23ccc2518ff50c7a08c49a09042846301bc85280691e66010482c8035210a08bc8348ff5213e06a425191c103822a2404584ab05723432041c6690cc6410c856808324c108be01a908500de429484f80691e66128c02090591fea08bc81a828927da22d48218663066e42b415d91c8845f01bc852909f00d23ccc01a908509463fd470e8dbb2086503c9e940359fea427c0348f3300de42942518063006a41a4444911e806b01bc8528ff5213e01a479981a9006a08bc81a80591bea42c431c8908845f06a46fd4069a13e01a481a866f210a01bc8528667045e18f47fa93ed20d24b9403790a50cce01349518682845f013403790a508f6) (ReplayFast.packedGroup 6 0x177c28b84f109d653042e0818d0b8e35b4a23828d1afe098202ecf9520b642cc85790a70c72198c34888df11ba47b447494510d9a40dc351865706bd01662ab95b3005d011629093712ae622fa021c5c708c645c201fc2f10ec900e6994852a806f1c8c3548724806b084c017825706c2506c7da4033806a42940199079006e125c84f4037806a00dc0198039098a00e4799803320f200d4852863b007e1f9c1b4924b11ca35f402c403f80723ccc01b8035214a00cc83c803f09e211b4238909f1f920174a3490911fea06640d19343202900fe019907900723ccc01a806d214900f66f386e6807300dc01a90a5006641e401c8667210a12cc849803d09aa42a201ec035214a00dc01c8667210a12cc849909f0cc642b401990790d52182446f91c323da135c7c98e3d206a01146a7857d04ba5a548584039806641e401a90a5007218ec349803f2126135c7c988df238600f482c909f1ad642c4031903527b603cc7e4403f806641e401a90a50c76237c8e1844d0a5e237492580370966427c8428d6b00864a8c8588ff5202a06e4214810b105a40d201cc037006a42940199079007e01147c990351c7a42a426a8039212500f6019907900be42a401e84d52125017e02f86f92159017e01990791c4e40d40228035214a18ec331869311be23748e191ed249623a46a7825d007a424c26b8f93008e4f6c55080c71f92009c9878d93210a410c344968d27ce427c7da84031ad6010c14c90b11fea1b3432981bf08521a8c1af873106c900f601b8035214a00cc83c80398966427c6f19084806f00d4852860900ce421401c803320f200dc7998035214a23941b4805f1f26018484984d501e242a47e484fd215a198c034803320f200d4852863b007a431c1429091206a013c6878ff480c3018482c87192169018603380612109017e0199079006e3ccc033908509ae03a402f909280cf00cc83c80371e6600d4c0790a4807300dc7998035214a00cc83c8067007201b6c07908480cf00d4a0790a48073019c8499069006641e401b8f33007200d4852863b01e243f47e4901509fa42b4331869509ae237c7c991c3213e518c61b8ff52086085468d4067a0d200cc83c80371e6600d4852806711ca449c842836909e23f2402e82bb2121019e0199079006a429431d92a700b31a5402c908480c300dc7098f3280bf13c47e44059806a42943318834807b018402f8de5208500de84f8035214a00dc8428667006641e46f88479260e3fd201bc03d20b2427c02c8037272a410a02cc035214a00cc83c80470092012c7c98ff5206a14cc133403d806e410c48a85590d12599c03a8215006641e401a90a50c762554121932901163f2419b8da1213e00f47fa887d110e1f7402c804b206a48fc83491c1202a019443f405980ea08549ae802f02fe010617a9524807b012423c802f021a15e201bc037206a00f4beb9084807b00cc83c80352756429201bc035214a00f446f8036807b00d4852803320f201148f688cb007a1af4854403d807a416401a90a50cd200cc83c863b0df21c44856909309ae364c7c993db1f9100de01993d520f100d60208f3300ce3fd402c81bf013a00d48218037206a00f482c80411e66019c7fa8059037e00cc83c84bd2126135485484d71fce3e4a02cc0671fea00dc81a805900823ccc01a9043006641e4834909f00da12d484288d910624052036c035208641a40338ff500b20104799847927224052033c037206a0164019907900ce37dc8344037a13e0104799806d006e3fd4a1a806f1a0615ea01bc03700b200cc83c807b20d242c432288b30ab2020a03dc0411e6601b48428059006a410c0199079086201ea041c0411e6600d4821806d210a0164019907900de3fd401b807b910242c2037d069006a410c0208f3300da421433a947713f20f7402c803320f2387ca2a90b10a621f5c80a8d9928f24ddc0a3406d93f251dc3288213271a19ecb65825480b30104799803320f211ec84f847f210a0164beb903480b300cc83c909f0922424c01a9043007a01ba020c08f006a410c019907900720164020883306d208fa020c035208600cc83c80390082020c4434063806641e402184d509ae3fd485482331f25010601a904300c200cc83c804100f6018c81a909f2a2242c4a2a8ff5044a1904379404180da42140319035006a410c019907909e213f484990ad1aba010482c406d806a410c0199079007201b444980838fda08fa036c0350c85018e01a904300c200cc83c80390c9201642da8ff500c61fa43f391c323da492c6a782210d9e0bf4182806d2126020c278926d2109020e01990791b4a492c8bd80352086192410684351c363f2403d86f72152098c35a84ef210a19d4a38904711a20aac28f886d0e5501ee82190ad23ea50c2036c03320f200d4821803d20b2135c26a8f932152013c14280f11f91018e01a9043006641e402c8039047d0166019809720f100d60199079006a3fd402c8f3300f640d4031905926263f2402e806d20d2025c2da406d80f640d403680591e6600d47fa92f503fa1e4c80a8883213e42c408387fd0245018e03d903501060164799803320f200d47fa80ef1f9213c4842848300c616d46c680ad20d101ee02c8f331c3a026c82c80f501de3e4c7e4805100f634ea04dc0591e664c4c8258fc901d2)) (q (ReplayFast.packedGroup 6 0x60047c78d7280c7073c1f091a280c3144491740598b8617f201fc511048900ae2e88d64804f24948b585d7005607d200cc0590f9a0164170862d0c52188c31880190fd60b8c17089a312ee07344cf824b07a6035c16980891b0e36244d5839d101a55344b183db007e468c4e1842113f60a2c7dd401980b20ffc0e882e30032009c71291a307b6018202fd4ad29cd01664d6805f00b20b4c1e485111a9a09144e18ea712ed01860618d7f1f29017ea7689bc80b353b44de89ad0e321c3c381871505a6085410983c90a22422c846908f207a40bc12286690c7a56ec34840458b8a49f438c8e60807f073c1ed87a280730544acb402ba9be4f0a010c05d0bbe1b9401082df007e00ac38b87150e16141428193710dd6132c23b8039019201a201cc043042e006410a82d1018e344a015c5210bbe01142ba8477258a008401c92dd06361b9401f806b05be081402e953b00b2073c2e3929109da132c264802b00873014021402b80561784030818d0f22590202cc2df05c20b4c03388850a161c6438887970dd6251c6024045807200fc01082df0dca1db43c5805900c2011438d40598bbe00fc01082df05c200e403680c900ce1e1c3c5876d05a60174a9d85170e221bac02f835f00b2197c22a80631f9636547ca406d8f0e1dec290966925820e32031c09900ee0c6ca60405980b25ef411540398dca008401f803905be0b841698067040a0174a9d80630eda01b46ed87a10d2e0b441f2806f0a161c443758935180901be38d8e87117d01b603185210bbe1c643c185050a064dc48b8854d099611b423b8057018e0264be8406385a61e7c3ce87190e921d3403188be8073017429085df042a01b401c91e3056e0d6c3cf879d2e321c643a688be80db148496e85070aed01ae37285df076216f41dd83150a1209cc16885170e321c5c3bd806b0f3d00fe01082df05c20b4c102803f00c725dc4cf8d5b13590186743871a80bf142c4a3403f80420af415a80e301ba0b7c170805d0a42017c23684f1007e1d243a88c050f4e1bac031870b0e1e0f8c064806d013a02642ab87d3002e01342a782f90b5a0efa01fc05f09e2008415e82b501c6037416f82e1008600fc3d3861d0dd61c2c38787970f4203243bd8d4500c2154c135806d9f2a3cd407b909480c3155c03a403f81ba038c021805f09e211b401082b9019e0b7c1708067040a54ec2ef8299007e1dec96e8185005e0164064806080b34fcc02a8552807f019c01082e1040a0374071805f09f213c423682b9019e0b7c372805d2a76177c14c805925ba1db41af806d0cba154c02a803f290d01b696e804305be148403682bd056a0b842ab80010d3a01bc2a6865f0b5a1c3c6ed8075863e0e32037c54908aa1882036c69d0aa6115432a80990e3607043c58fdf14a65ff453f4059808615cc02c855301924fcc030c0610f3a1c543cd406186da0c6c03087150e1601a67ca90ab09b24252030c2d32f660184288902f1e5a40f4845863d0946196a030cc2118163c445ba405f81c6037401080cf05c2019c10286e500ba1484a9d85df2eca15d4a60877b02a201640308c0506be43ec2a9869d08aa13fc02f87650a1605cc1c680fd00de01a2030c6e52dd21baa02fc7a121f61c6427f40598aae4772010c6e500ba177c01080590a420b2c02f93290072530202fc2cb0ef6100c96e82cd056e368c1d283b9077601b202ec5210bbe11d4802405981c60374010805f0aae1b9414c80610eda017402c81c90126155c2978059038607242b98047009a012c29b87830f0a24f202ec7870f1a1e2c2a987230e3a145c9b2805c80c3038c06e802100be155c0678067040a1b9429085df25ba15d496295372e1a054401c84f1005e34bc03081bd00ea1e443ca85532fd24dba03ad05b1e6a03ec84a40619ada01841d083ad07fa0724beb8047051a5d0c143851103e65f04826406180c257941d983a500db0964b8c86ab180a1a743ce406187620eecaf2405f8a42017c3bd92c50002018415f85df00be1dec96e835b06aa14842ba84f108ea100c07180dd0042018c8cc807526de01b46e34075ae321a7403a835f077e600c37540758d3a0d7c12a86eb07c61c1c412406da6de1e7490986530e9209541f140618a42017c3bd92c5013a177c2ba84f10042100c07180dd0dca46c416483bb00c65eaa02fc6e50bbe017c03083b107760b22030c5df00be033c0108067040a1b94290953b00c2142c2789765200a53040a8806d00ea1c2434e86eb06bd01d6034806f18422a3c6008b75079226ca037c1f31e1e2dda034cc0b16da10fc5fc40678b865342030c6e500ce01a401080dd01c6018c030406d87fa1f348cf950280d3038c10285210bbe47c403692dd00d215da036d2cb23ba154c3a8942280d311d4010876d0ae601a42a980550eca0bc4b8d94c726dd01a63a6875104aa517a031c5210bbe073c2e3804308c64a4499e854f099215d480288cc80c308142ef805f01ba1b94033809d00425e9c06480c51a224b2c5e892dc80bf148499490052bb5008610286e50a42177c015802100320854b2789c905960e841d783b107fa017c033809900c6063496e857709f215c42e3806080cf14842ef846d258a1a8426194c125121c8c681878322e1018e31180190042026422d951300c3511cbd3405f842e008401582130a42) (q (ReplayFast.packedGroup 6 0x4cc6964431a4620b5448c436986d226741cdc5e308550da6a76831f149d04ae294818302564e6215ec6db04fd08de1b4896b29da25cc11b85cf02ca25c421a843b086e10e49e585f3039a23244b0889528fe24ccbca896d057a145c2888ec086d353b44b982370b9e118c4b0816512e210ec21c8d2127960e6c1b68369126611541b9896706a625a21b4c5e302f246046e5834112d10c7e2e88462846f25d40b2953d12e105964b2823708a60c7c1b485cd033210d421c81650a2217bca9c88c513ae22641f0952909bd05962e68617001e002c21d86130c2a10dc23185f30736230c46788a910f615942b395a306820594401880511da24343b185110d9a4cda1b4c31f29da28bc1b489e30d7a02e418a4369a9da476451f94ed06d210c218ac43508720c54bb343b985be4dba18fc45329da10d421c8f390162117423884e30d7a278cb4d80c1017e0b8c52783b92366174c4cb8a1d039a058c18f4471a9da525451f84350876225c44d8925114a14e439d8745223a282c5278fb9266a287222ec4530b9a3ce405884350872144426f8899118a17ba229c133026a53b422e8453147d0c6e21a8439063511a621a8439063625fa1dcc20d07710b2e21a84390596275a232c409024607fa11bc2371275118e21d8439039a4f2a1cdc3c9073508de11b845d8b9a116e21d84391c0a4f2a22ac3c306ea0e6e21d843905460e6c9e542cb8d7a138a15cc5e9085508de16594ed12e628fc11b8a4f2b96265c0e685d502b20c7a11bc5d329da08dc15c8996889b101412042378bce53b4a4e8a0b085628bc50d8d8b13c628741f08405046d10ae1ed83ff046d0b2e165844d0855114e1b48a0a885753b421a843b1c0a03f42158a0b1142046c29d444d8596381421588c323dd10f63e68db287730ffc04193a085970b2c1dc899d29da293c2e6843b086e0da422691ef141e1d5446188a90ace05440ad8a21080a0df4a1943b9a9da10ec21b83b9132e17341b491ef130a230c454856702a2056c50f898887730ee4768875506d210f4226c43b086e15948df91ee87731f1c1b4843508760ee429d88a3118a47bc21ed4ed086310f450543b986d253b421d8437087210c45018a0b079217342f993cb1186233c1cd88a910f60ee2218c43d0b9a10c42f9443da9da03f2218c43b086e10e446188cf115221a443d856707360e540a8815b033a106450f8a12885710ec21c85d310d10ace3aa82b285730fe415c917c8853128c79a4421886a10e4a6c9230863f10ec21b831e87c7461427e95a68777176496e43b98ace067420c43b78ac24f0a1d7c77b04e50e7600085c0873310340d04369886a10eca73874524a5016e838805b1e5d0d9e43d95a286bf04940ba435b887610e42e9949b26690d561e38375269651b21a9c2ef13c90c8623688f32bce56f429385290df613d40d4845302890c7e13688ab0acd0c6e91886bd062b247c44e84e2860b203cb6942cb8baa073421d84390b0a213c16542f9839a10ec21c85a3104607d2178c46d26065aba15cc81d0fc20ae2168c95903ea0fac51942cb91560ae2164c2d902d10b061f586170c2624a440d8873278607d498e8e64857f073421d84390bae352c42780cf1036053a15ec46d12e10aee2368d4a857310ec21b81590acd0ade2f194c0856b0d1c68f42b38bca1f0a155c2ef06fa577c061943280a309441d182f5051e3754028802e851745ac49289b68513473c142d1bd1271006602e85c7039e11b400c427380ba177c2e381cf0a4215d4962801988ee000494884c909960062136c4390876213a0ecd6e503b109ae2c794e71d5e24842cc889f04d101b603e891280d301a403642678bba099610986e684c7173c2e88bc084c30e64132825f2c36077a12cd3850b1e3c8a12bc2d9245909561e2824483d70f840f542438ebe3482110c2210486297c08e8ad68487045c08d8b5484432ce455b81191961010e47f8220803300640214241803234fa11fc0191b7d08e600c8d1a812300640484237803234f2119c0190df9075600c81d48463006421e422f80323422115c0191335089600c8254843b00646804219803232da10bc019181d085600c8c04842700645fd4175803205d2106c01917d5080e00c8bd083fb006451841f3803226920dec01912f506e600c88e28353006442f41a7803221620d0c0191099067e00c89ee833700643b2414580321cca091c0190db1043600c86868217006433c40f780321992073c0190cc1037600c8632818b006431340c3803216ca056c0190abd026e00c8556812f00641db408f80320d7a017c019005d02260f281e70742020e2d286e680f715748784075833e06a479040638786091200cc019043201ec04b89ad011e37b4031896329da026c4de83e707d226ac4d180891b360512031c019012e26b40478ded00ea0f941f38063010501d604b89ad015a01d44cf40ad812e26b40478d568137025c4d68019042601d44cf8203252a40a469c887304da456204bc01901ce01ec1ff895d04ba09046f6408f85b6090203dc977003201ec4d680e704ba09046f68951043901ee1f58075133e01ec6ad4083811226aa03dc3c900320b544d182c113862804201868b135501d61e48019042609741208d3908361abc43985252e960f844b1406f87860d9a036cf8f1f0d01ae08a8e7680d3) (ReplayFast.packedGroup 6 0x143068fe920ee04842a389010e8d088e0b28167023e05aca8a80b1293a290c09983df05f6066421a800f000a183439d83291be63fa4090854710560b2cb3d94fd144e27741118401205a0a0c8d342cb886a10ec21c8917123e21a444e85ed09bd05ae21a82cb0e7605ac52187c520f6152c210416b886a10e48ec9495263e02c4168891f113a05aa168d67b29fa275a165c43b087226e48ec9495026a4c7cb20855301624a941688a2b059628cc2e68587112e288c434844f039a042c4c542d1862a1af44e789e90f8a4ae208fc16502ce14bc2c6811f05a20c1ca9e8a331eae28e218dd44f07120cc2183c16502ce14bc08f82d1060e0c6a194c05325010c6ea9e8a3328fe0e2c4ce81c31ca217440a88a2107e20be2183c73b086a10ec21c81150266152c29f8df311422294434891d0ba2539c4c290bd141d047e0b285810b1a059c21a831b023e04540998307141228143b987c50d4241ec2a58796860f10d421d874529ce494429f411f82ca059c18d83c90b0216342978199086a003c002843b0c2610e41b48917123a247c49188a5113a21ec194853f086e047c2108e1720ee0d6c434944f0bda40cc26f830713421072210c4630cb2108490084570e5a024c02981c903ca079c3c883a10b4a1efa231c4350f8a41ea21bc617086a184c30687f90ff6240c46f87610d1e00cc1ad872d08421e0c83d44218cb24804bf9875286b710d421b908320ee0d6c85143298b1a10d421d843708721cec3a28535065236b47f588690bda137c7f680b10956545450243698a5e0014309860d086e48c43d594e70e7614d41948feb289e3f8c11191ed11be1a3c7f8835b895a481218dc3c90a5e0c6c3d594e70e7614d450781330712373218dc4350876247448f88a5113a286c4f483e1063654540f28463141d0c6e21a8439016205ae28884de8017003c005843b087207341f5886905f221c40b5834108310b461b4911d149a1604521416782ca059c168835b0b0e10848ec9495263e02c418d89d713b211e6288847c88430b441ad85870b0228d42888479084211f63508f0e8843289c8ec842113ad11e6a4a84210f9a479c4ee435b8b12161c4a686a106b6252c234c5111e1d0d6e1ed87cd295238841ad894888c704543a2853e85a30b4451585cf086a10ec21b84390a22473c46188c510d222646fc8df308c637fc26f8953095602c4a4a92251e71116e35e957485a30fb421a843705a237e46f9846308d228ec2c6845a88d3254c21a8df3001e0014297949d23b204d44ef92a51b5a0b6c6f0882929c5118e21a8df3086e37e42c9845b946e12ac2888dfe86d328ac2c08a2685a3173c21d843910d20afe46191ce82cf0da42e7843b0872059c0f491d9263e59041d083c101621cecaad87ab122e21a40e6846882cf0da40b281670b1a0afca3f81792ab6558c1f2845305a211b45028a23142a1d144be42d18b9e10ec21b84390af61d543da89291bf2213a160c0a503825864023802e857f16342e782bf026611bca8a80b105820e140e181c902a205f4023802f017e0b441fc82f885a310d44bf85111bb10b068c485a50b4e11bc16882c113190b462e787b1087610e40e683f9109e24a440d87b50eaa15e40a882d085835454058813308d20e2405f809103910afe2e782bf087610e4502898d29ce0734a7042bf8b9e0b0446189170bea539c285898508da0afa160c43b086e10e4231416786d2173c21d843902ce0b04513947f131e073443488c307350b060cc85590b9e003c005843b08720fb41e4845b131e073417c82c110d2213c487887112524cb420c87b5068205aa22dc3ed0b9e558c2298a17140e0dbc20c8879113e0e6e28985f482cf0da40cc855902ca165445888b71002240c4728a35033215642e78435001e002c309860d086e0e6c51383c90582263c0b3817920164034256868f20250b0621d8439039a213c160439b8b9e10ec21c947f07350da60b2845b0b260da423c439b931e07341fc886911860e6a23cc58f13710e6e2e7843b087217d4285839b109e24a4178c7b50f6e1d5436282f0873710dc1cd446390d20e6e2368df886d3173c21d8439073607341fc884f12520da21cdc39b07e60fb4231898b131211ce1ed950888c7558c0548a148737118c1cd949d0a42173c4c2898d0bbe11b4139877b13120dc41748d5288c7173c2318871124a0da61b487b488c7527423180a9140a47e451140a98bc6527429085c7039e11cc8b8841f0a9e079c3a683a1075211442a186e7015202b2239c5e30a4204b409f84712ad602b40178473056d11c62f185210b8e073c10091731a2e02b41d8934688c726148fc898a88431af4210445b8b9e10d421d8437087214448e788c3118a21a444c916f1be638846fc8dff09be48c4255870d016224fc8f88719052105960b2831f0b9e116a22ec8ef0ecd0da63aa8272863f53b44df4237ad7a05120b2c165046e53b418f953d148d0c7e18f953d2b96264a11bc165046e2934a768a4f0a2210d421c83690162137c44c8db486d30da408a81e51e720f845198a1b13d10da6a768a4f0a2210d421d843908ba137444d889d114a247c29d8a4306d25d9c519445da9da293c21a843b0d5e1af44f483e103d637542e389ff148614ec45088a722d621ec104899d08aa568c51944558f9a0b8c9dc445382f2)))) (q (q (ReplayFast.packedGroup 6 0x8ae16f825107c210240e889c12b6e5a1406282cd1af6037c06c822b2c6914ae2c9838e89eb132cb6a425585b60952115c5ab04550ce626c831f2b9613d410285070a4a0ce40f08c988a4b0b645f2450799da1416b69880f118a473a27acb4f16c212dc1028b3089b3307426c8205063d1366b4d831f09b22abc57383ff09ea298c22a9527153d13d62e784f505122aea27ac7cd070e0d1454f95572c3a144c39d915515b1136626c8455183e14442e785f5118a203cb698b0e89b310f43e684d907b652a460f85111c42173c2fa88c517ca2f545f98bff07ee5e0a26cc43d183e14442e785f5118a203c26c954d28da30e226cc4d916610d163e6834489b3549c59044b38f9a4ee2152c105054a03fa1a2c2e31b090c7e60e831f068a472c546831f068a2dcc259844309b20b7c60f8511079226cc12885f5118647942018bfe89c7286c63044d98a2244ac25ac2db17a912ce18f834516e6110c6768ad1053212cc627825105be0afc8b591e52d06100c66444b3945214441bcc00507a60fe42fa921f11862314492916f278653f43d687270cd618fc35988d2868b0de425a84d9068a138c1e4802b0f8a551428884b289c71744641820922d6230c2fa84bd8a1610d21a2c5d1097a0f2450d8344897b313c6c08c82896b0de45d88a7917220b641f48d392752568c43c889f0a2217dc2c984350a2e2ee221ac7c508690de622184bd06f212d226ccad1155e135e1e4802a896b33b41e484b486f30de45f240eda2da03b426ac0eb01f25e9225ecbb117222f1425bc3c9007f0b6401f44b599323594676434598563594627431f983a0d14a838345096e12d4573831f231e298a18fc3f905c25c4454f954d031e0c7a25ad18f096a1f34a4c44b585c2174425a8c6116c25534406916b24660adc66c44b585c212d225bc4b7068912ee8d688c4896f1f34a4c8681097512be20087c72a1d120e177939c868b5a6c5b98345155e2b9c1bcc4ad13f50d165b9834505c60de464c8d8118c10de65b9837905c60f6c3e694a9032212ac80b881b02ae45bc9188c44868b12bc5b9837909060d121bcc4b705c612ec1bc8a63155e2b9c54f83c1add655321bcc4b705c612ec16983c1183d0c1e1bc830687831f341e081910956405c40d8157101e2d14aa68c4487831f341fd838129522f541d183c107ae5214157880d166251b463644bb95f62e149d48e8a896f2dcc25b8a63155e2b9c25cc9fb060a206a25bcb73096a32645b082091036203ca3694e9198112d61fc87cd29d2027c82d8381031e064480b8157168a51b465044b3a3ae31e2258c745255512beb4d8c1e8907120c25584ada2d60afa255c9fb2d0631e2241c2e3076b0f6c7bb42af87f207344fd80d70496529c3aa82ae868b0f6c3e68f7703220ed453c8a9f155e2b1c06b83d304960b5ca53839f068a407a1dac1910906407c1da8191203e12ac0ab8b728957549c622448397ca0b5c5ea447f970a0b5c5c8447d924a59c2133c5c52906107c027840504ce029496944718f8e52da231c40902ee0e0c3b7823d06ca115e06e805081075af48c495150266169c05f820d01060eac08981748877206c40e884b10b65d7a21cc76b044910de1c48e36886b4af4370876b0dda0374112869d0e35108616a920a87c70fe40e6916b124a5714432430787ae0bbc9ce8306875f1f348e286a10e4a4dfc391867f01b90da63aa873b0f390d6e1fe87cd238d0ca64068917228a359a18fc7cd20b50c6e16e83871a290c561d09484860f206c49493c312b21d540a891cc85a30b8c7bb400585a22714ae5800484db20344618917060d00164bc831f0ba200140e5843b08720f542d1886704da205c49088c5060f279c0ef42d1800a0f54002831f05a2205c0ef85cf087610e4ab388c50bea072c43389212d010be63aa816685a3001418f81cb087610e42e785a285970e246e042c98eee1db404742b98a425daa0dcc1a903710ade1c0919884730f1c0b185d51ac507861f482c8800b53b400289be81cf078409f84710472039c03e82b6845f3544bb341a587fe0e2c11781a0800b00144b24167aaa655fa0b2c47711e503360f483a12ab5002e13980192a9e23ca002c16502ce0014066800b034a163c2c48a43058a28ea0d2c95f129e0b142c089528017033430b8613034a257c4a5894f079216044a98773044624dc2e880330ec2201c00542238ee6274a0d2c58f0b12290c5138a3b0ee606944e9898e834b10ec21c81cd0ba20fac43482f910e205ae0d297f0819b52740b583db019a164c2c482230572267452681cd0ba209b440d9233075e288215cc2c50f8e264c71094a90ba209b450c881b246503361ed895f058a1f1c4a98e21019a52a42e6826d126e252440d959484470ae4111416b886a05ac183895f0596254c2c382d112990c1e21a85930b12088c1658a3705a31f14085844f20f50b2e2f480a90ee614841f18574844728e40548a4c82d7527421d843902d626744af8a33141e07342e883eb10d2172a0b5d49d02d610ec21c82cb039a1744434826d10e2206c111894b12a64544aca856112921dd401942cb926e16244c942238b1228ac50483752fe105ae3b9827282430f24870967a823f48a47d5400f8ba20f241f585f5083603cc0fb4005823e05940b3816b293a04cc111819906360bec30b8435001e) (q (ReplayFast.packedGroup 6 0x11bca8a80bf005e05f4696455f87c2171c0f580e7083d14de1b889408a4b2ad456785110b9e539c02f8917159a2494178c51705e1141e09596bd03fa05140c480ad09c70d8427a44d589ea02b211bc12b046d117612d8412814b096caae81790af632cc961807d0b4e00bc05281ea8827556c1d5955d02f2036c0ba835f2a490c8628b8320803f17443f282088027007c009814a881b1504b498d96865703247d4416f85a61c72086c0c1005d01b61be941e807705bc08682d308261f3c08682d302de10343e585db0a321b94a688db900761c8c036928882df104c086816f031f0b4ca5c416f821a05bc195845d096a30748e5855f16e6063c26a8e5b161d12d6086816f065611746758b4f2396141a22ecc0905b22cc464b8b9109aa45b2195c10d065612d4604432b983a0434195840d02de472c16982510abe0f245b98c1f239e230c46791e510f6100c20c895717fd0cae206825102de0434169841319d62ec42e885110bea230c46291cb22d624948b78ced029e54648f28931019e03bc36283ab080633244ab951d26521b2c1958cab079e539c3d58ce50e764b02195c51719be0f84128810d05a6104c09989c10712235cb42832b240233947b184471e9108363e286ed257a1b843b580dd0e3905be102840c807b102412883e104b600f42328123041a16c48b9403d82de049401e440d821a1494604433987fe077e3e6950482730f340ef410da9da0432087c139038504360878299021a103452283391786472c2b98cfe881b04341e48339081a110c2af8140881b472c0874339840a043a159c45d0d99099e3e29154821f104c0868267192e043c1f48339178603f465f83e929c61d1467c83a719fe07a437087c507425912087c267021a104c64b83e901fa32fc0878cff0f8221cc8b794e719f20acc19cc16916bd0ace8ec8338821f03f465f840d0bd24bb48c0815119ae0acc0874267821a104c27185b50792099c29b8443028114de1e48267083621cc40785372caa2c3a29bc3c904ce106c43c889f29c647646a685110b5a2ef42fb81330f8a14d47fb44e3ab9616cc29b8879113e473c27145b3ab9614dc439880f0b9659542d945cb8a6e21cc8b7967b07924764288824519f6020c3a28cc084b70f8412d45b58792099c69c8d4d275116ce43c889f2b96473c5b045ad973a1d145de44b9a356539a089c0bf0b4e05d41068112821b104c25c810d05c252e22d1c3d90aab0e2cb8744ab85ba398a097c4ab0aa9043667584b9082614440868bb10ba204bc62785579a8617d2097cceb021a2ec42e885110bea230c462880f22de5b4c5a783e10aae33b409783891956539c8ec8ce4825f45ac49293c312b20b7c49882512e2633241a090e321ba1c4c386851721be0a3c66f891523e23d8c097455785be56e2086d1e919da473c462880f22de5b4c9188b4f189e0f8408681e91956539c6724297901e0a5a155c3dd03a20bbc0bb84052abe432410e82aa849f0f8c12785568503498caa6427b84f60a041df44b9882612e460445998b4a575225cc38b0b46166425c85ad192e2d7c62f96d32c5615122d6d69b0b5912e61ec82e32dea16b464b8b5f178612e467f45ad8a2216b48e78bc516c23264298c0b701ae14c22d6c8c3118a45ac40796d31662082457d45998f9a0e2ca4a83db223a5414a5b83ab05c60d0c2cc8c97197e317c67c8745124d166622185990a2217d4461916b04122f922d1c7cd071647ac70780c90f9a3e5405c80b7164116665c895271709165e09981c28afb226426f441388262a322b9c5d707d60f2469c94e308361adc3588871124a53bca8c866b0e4e15922b3c0b70a61159636688ed0aad15863d2921488270c7c3e585192566304404e84128abf0fb41f58bc480231d9c45e84d8800b0014008455d800a458a006c0050019155e002886a8aab001445d454b800a4c1229fc0050c31136600288b8895700143ec447f800a4afa1d7c2530425099e1f583e91721076e1f08266805b2a3426c8c09063e2c3c0ed82e10fa20ebc06485db0a321b946dc87230e42027434e802d0d8601b48a643af85c20ff43e8825105a2146437287230d3657920edc7d12da602dc4068813102e45ac42189230a965a6c1d7847f07020b442aa94fd0e7615148aa8c8b00ce076c64842d187b20b4223fc4ab19b232641f8959c875f5b4c40b89231026210c3e883d5172214640338bbd03b62ee41d78b8508fe14fa1d7c6a105c61c941d786af070e1ebc3a28b9c8aab30ac4fd8c608a971f442ee83ff1b66327ca4780c90292152c7be406980d260022a5c117023232e22a4c7452ea9151e28d8f5a8a8b0b5c29fc24b1329076e05b850f0b22076a29dc08d2eb514c68ab8e5a89b30c7ca588c08889b1b14726431f863e307219cca1b18bd09061f08240863f136418f833915a214c4557957b089914c6ad18879113e572c8e78ae6889b286c54f43398672136418f85310a22113229bd5a30f823262226ca1b089a55ec5ea444d8792572c2268c610a6e30aa226c52507c20f241228c9907d2568ca71922d10e221e439d859d113e17dc2c7859319f633d4350949d089a33041f48cd905d22194153834b8eaa0e343ce42a786ea043c1a581a3054e1f5229bc2d9048914ce35e80b9123e248444e889f1b521382298c4d918110c3e08a9247061d) (ReplayFast.packedGroup 6 0xb645f44613a1ae300a18cc0230631183692a892c8bfb0fb42f6c3f7198914fe05f853e8afb15f4565836f157d17a68a18f6b034640922f0c1450a524cf4479445d88ba2afa2ecc4750eee15ea2d6c6c1040615e429380dd0ea61a6c3cb459d8a4e15e22bec37306ea3292135c11b04d515de2c685f68a9b008c14a453f818202b2292c5b90ae9141e1fb8524851b16a40574269851a09a226fc5270e7112b61f697ac857f11b4b3142578d9623ca0b9c17f24b9003e48b8921124645ac44f887b001d05ae1e1825682970f0c61a412182fa05ca086c0bf021900662ef88f32a9e15d2005c0190242002c15f814b293a00ac29085d1095900ae1e4802b00422aca0a5c0190242002c15f814b2d7a0fac2e88a911d3a230c467916b10f64544104923303ee033c0b544d5ad960c3c3bb86dd182d0c3e06e82250d3a236a0b5c5df02a205ac2bb93230d961b9463e416b8a2205aa0a5c14b0ba20c3c256c5df1d3a0fac2e888c3119e45ac43d9151246647e40a8936d19490c3e55f830f15c50afe2e881cf15aa14442fa88c3118a45ac8b782092466321c666877b01ee09cc65794e719d1002e00c82bf0a42002a189c66b2cf65d9c3938906857f00640908313057e5af415385d10a22473cbd288c3119e033c8b58ef910f645440b5c16b09a90afe0a585df28d60afa0a5c3e10b4e14a40f5841f0182052a189c019062614442e885f50572230a189c1210032473c461916b124a053c4ac93c3019e1d54189851109bd0c4e8e788c3124a546436293c30cd61d548b5895902a2053c06788c9112a23148b78559062612b226fc15102425af42bd84d508da2b3226ad0a121121c644d380772e8912b66548ab526b211b42308ca7088b111cbca4313879e539c3d587ad159e289431f873f0d62055c0084121803204842d6851107c207a42e885f5118a45bc5fb94e718350c3e28885d8824300640908199054f1564127c511046f473c99b97a5001b230c46288cf01a645bc43d8925278645ac8a8967b2ece5fc4393863f12ae0032090c01907c207a41fc85ad0ba212b4090820912b217cc772803102a2230c3aa825105be24942bd91e51262100c99441218b5a096c1f081e904ba12b4104814f019e00c412884f502421dec1c196ef0b6a00ba090c4ad12b205440a780d104120fe428891cf243e230c462892522de4f0c3aa866b0af60484654858d08da329a090c3cf29ce1eac3d68a25198e1d0c39f86b1049d00c663385e11901006600c831300620f840e7823714fa14441538bc10a42171ca4e81eb083e2e84058811506ea048439d854d088a0c3c0108b94861f0f2428882d907d2568c91688730b3615f2153c58f0bee2314467916f10f6539c7d595a317422eac07b8b94846f0f8411b949d0a22473c462916f054e3c3cbb382df2e3d08de5348237039e473c467887b08fe0c3c14c91cf1186249474988cf10f623148b78511266e1564159c66b2ece59ec7d586b10e7a0aca23fc2a7239d0c3e5cd8fab01ee2e9a153c8cf10f65ea43e0423787da47e4095c879113e473a00cc31300622ed48e788c522de226428881cf025614842e3949d03d62e5c05883cf0f561cec2a6844509be131c2ef801900ba4a44bb28225089e0002095c51114e62ebc2f4858f172e04ac28b9088825729cc4c88bad011a111c04e8f28806300c4187855f2ac608dc09596bd197a2afc652858f247904ae091812b197a31c455f95a30b1e3b3211bc55f2ac60f8411781230182079402a8236845f0f0c2ac89e108ba47e44388879113e367464a8a4119aa08bc4be82d90a220ba435b86b10e7e17d42fb859d0b26219467982a70d42145c236847f2116199c83e445d95662b8c56582d92ef10c3e018855f2ac60f842ac830f01825af40f2805508ba0814134445d87c208dc146438f871a41aa187c03102460c3c091855f2ac61564095826988ba09a425b8c6a84d30fb42e7858f04d2348456f88c5119e19ac8b7887b2b460e3a22ec4b715490f2e1e48244871f0f243d587ad1f561d0439e86b113da0042187c55f051b17840dbc3c307da14448e78245119e0b6443d91f9155900c62af956300622b546748ccd0a6e141c65740318062173c2af956307c2473c4618925036e0304b5e81e519522ad464e804900ae0fcc1788ca7011a5b0a11bc25105be0a320dbc0310abe473c461892502560c3c654412b8bc604ac11b81fd036e1352187c5cf2ac62ad464e858f07e60bc422c8ca7088e41c20dbc3ad2d7e0d82091c5e3081245cc3738183024500c62af91cf118a45bc42888c3124a173cab183e104ba0f3ca7387ab0f5a2b3c6638a250e861cfc358837107e60ba43da875d0a7e1f740db803101820c3c0f241b7a39e173cab185e311862314463892522de202ca738acf198e0dc41f982f1159a3374046838f036e054408a86e703fa0eaca92431387c207a42d6845d0796094412d85ed176a2f045d083c929ce1d1416f891d12fa214c5d5877b08060e0cb778d27062639422f6c5ad16d2173c1f081e90a222dc42eccecb0be90f2e1e597a90bb117a65d785e1a9ce176e45791ce8bb32db45b38b6916d65de45b845cb88ee15ea189c2e7062505ce0b9802e86270f8408a8125062600bc10d80bf051916d60b98125038516b6b5e85ac8b670d841df45b1a55205f4af345ad8266))) (q (ReplayFast.packedGroup 6 0x13cc90186a1214d00c6005957b000e54f40748009056a00c411081790bb2024c1fb85110202487c2c68ee522861d542bd847709e23f7412382ad21b5088615a81490a0e3fdc08c811b166d03a6abd8007001603a411081790bb2173c09581b70a2217d446189251d261d54961879f0a4e1a7411242218ab2558c13440e9aa7a088431680e902f23ae44628341012711b428b8d332dce598c294809302890d06279822f8a2215da074d563045d001e005800701d200ae010953d00560c8e29085df0646473c46188c528d6203cbf64323976a321c127c511003d00ae0158199067a0084a9e82910a0a54f401082910ab20c8c127433d8042177c23685170d4216c4bb284bf089e06a2191d53d00420a4419182b910e2082a191caef15ee143416c8062849f093c5784291867a03b40f08b9480570084a9e802b0a22173c148402b8a42088419e802b1a460c8c4c189e0864718c42888322805700ac53e433d966a135c57f4221867a2cf2074c00701d21484ab780212a7a002c02dc05b25861d541a08511181a173c110434186820d1e2e794ef125a227c74e4341962607845f4433d83c231c202dc5212ade016c288833d0b9e04042f685f5118623144638925101e202c3da87552ee20544b698b37167e29741b8852a867b338c56a8caf16a60c8e2c9918281d311b428b86a10222114425f405b80b6173c0748513052317d446288cf101e21ecb2a820bab462c0a074c3c90a22173c2fa8245118a0b644078aab165a51b4634405b93c218c4288857d2f5a21cc43c880f113e17dc2c98abf1272299a003c00b000e03a40c6953d05225524288820b0bea2314464880f112a0a9c15a858d21121c64389904f212e016c83f84f11f8203bc22384a4856b14145a642a7ada62d4a148d53d05220a9c28587131e1d0a9e09581b70bbe0ad42899337054e1b1419184ff0f124c0a15ac12b036e0fb42e783c9083214442fa82a7118623dc77c8ba506de2e62153c5cf0bbe42242fa88c3124a3a4c3aa95370c7605440bf856d0c710a461488228831b177c23685170d42598c25f8093031a0b7c38185b0852313cc288858d21121c6438687130e02413c84c909721360b6431b860f0cc618aa114cbc101da2d72110c5f50bda3b82105ccdd16965cec653400999d232bcb9d8b52800f03a411081790642000400585eb0b92001c38c870d0e02190c00441018a0a2d2a004c5d9064207442ef97650af623cc11287830d961784114829128a6197a003c00b0bd61724074822102f20c8400085d92af6074412e8559000e173c2348511006217d41fb88c3118a232490f89250fe61b1436386c90f6a579c3aa92c302ce147429380cf0bc2037411282290e3e18d481782d30206040404580090416408415a90d28417082c15382b51cb24354269884e854f408c80c84a30aba239a110c1790bb21e2434e92c30a4e08920dbc36d0959001e00585eb0b9203a40bc832100021764abd81d12a7a177c27985110c5a16342fb88cf10f6001cbb2857b2b7a579c06e82250f12036c2f087031c0208a4b988290800f05e48108321000255ec0f781d12a7a001c1c1878b036e47246669141068e434a003c1990ab2445c00382212281001e1a08611100e001a110c47704061dec2b8928d227a13dc27c90d3067a44fc3698fda836f0db430a841c81d3177c00580e908da145c3509663097e013408881ad835a0636a2792010d8206320d6c703012a579c03c8502831b4dbc14896e30a01044628b846d0bbe0c8405680db220503ae5db858f14e903a600581ad2a7a03ac56680e9054e1d54101878909e604442e7860d29dd03ae0a48fef08ba088438c8713209e425c02d907f08ee13c47e089a701d65aac7c5405b8902123c02d40e9801606b4a9e85df159a0a9c27980e90bb215e429380dd044a1a74088850b1e1d04461dc81b681d30a9c11080330292177c2ac80e9071e15d47f581110ce206349278337111e224445e88e51e6e182c393868f1fe61e3c7f8438f829208846d785eb0b920004276838e854f16342c98ae3054e29da1c7c149071d06de5668149036e0e3e11085111fd906de2c685930c5a06dc55c41adaa7a1564abd9563071e1e2c3c181ad02923fbc830909d06161de21c7d57b071d11760a48fef2112144c110438faac6074400081490bbe15642f585c9035a3fbc110851321121c4c3809097071e13c42768200871f32cc2ef857520fe1b2c240848f028a41c40268f2e835b2b34134845d0b2613ca0c4c521258a1dec699846d08f6017429785591f7e060c0c490a1040a421c8f0904524da223c4568595071e06ac0d68ff72bc23cd224dc64509361204798449ba102126c7954645a0da41cc2478f288c8713c4aae464183a652fa31ec04d00ae070231dc1c71a3a070a31cc6390b1a098c2fa88c3118a45ac407863b28d62ebcb2a8af88c772f048a88ce88c7318e45dd843f19a118e62e785f5118651ac57b8289173118ce1b78db08c63338c64781e116b118b65ae8ce903c23252074cd7700f201cc07446298452197a280d39b0a0103a67d88f1901d23df219ed0d3067a445a02ac293052201541b046278a7e0792312c3e1083d188e2e897a2801754f400545b18a2e11b42d8462187da230c47a88ce86a70df41a9461d8b4e507230cc3ed23f1185e3c6857a8c2b) (q (ReplayFast.packedGroup 6 0x35458d8273189a111c22284a908c211ac284888b098e152c31b84dc815354f400480a92f260b6c16c8c2f184a047c8e740a9879654f44f08169143654f40048b2505ee2a8c89588791712227c2fb859324d602a462c431daa4e2aa2187d0f7190d0bde551914f18910a368b983ad051a345a167d6cb0e9e023a15acc872a4e314a088c6a10222598a159ccdd04d6329a156c3c9054506161288184845b472411688f2852345bc148429785ee023a148d4c5052d08ee39a85b2845b4724bf742218f4e592a0ecd1f1284a0a3a0dbc1211a65061611d8185045a0efa0c2c2f7047a115a020c1850081038e2ef86e703060512004c00703b25264003822103b2027c0ec8221035a001c0ec83d90442002434e869b0f1a1e4c11284df075610ba035d71d052500262ef8007071602740ec83d90442002416280e300ba0ab4148871d09de10bcbb283ad00d60a3c0db865d09350a4635f8290855b1c9401b8291840608543cb40e3800e0e2c04e81d907b20884b9983872e5a038c4e389a6809b01343d04253a1e6439c24c8f40815f0efc05787350af1013625f84c3009a1102110c2e3000d06ae4e390a0832b065478c8f2703563cba105c5bb015d077640d916b101e45bc46181dc83b31f3400341b79616141460a4009800e0b8c3e681ad295600220d6c5df0d42145c23687230e4a5d9436e80dc8013001c3e682e30012027a0c6cbe329ce2f6a080d37f1cf5038e2ef818c8013001c2ef87cd05c652dc1688455039e0f640008101001209441fe86e5077e02bc2b491f701c64bf499491df0afd04060e785c704e6080c948878d0e3a13a43924009800e0b443e682e3296e177c22a82c5020214444e385f7118602740048f6f035a023427884eb182a35045b741ada2123dbc0778fdc8013027400488c10bd1040600387cd05c652dc22a81ad0a1604020d6c0070f9a0b8ca5b8455000e02742ef82d105c61f341ec8009031b23042d696b12e7e11dc30b40098012271c4884123955a16345554079a52601e42e541019502007c53440af8b721cdc1df4093805e0434057402b84a613d2014d1c90f1219f4572857a8017128c24b8f54800f002c049802b000e54f40108322800f00a47538007012600ac00596cb00ba082c03590a1061e0e2434e844f013a429c214810081e30f540784093805200ac003820b071242840498acc820304046714029844200a2078c929104e24b2014c029000e03c409d84372d9601aa078c0070052002c0ec8389031a3ff2014c007005201740db40298016001c07886a10bbe00a428b846d024612fc02681ac81e303c40034269897e013426142478e461c8434d80dc8443001c0058220844f0f24310422193825b2c06282df04a217ac2ef8021005208942e496970eee11d429293030a1219040cd420b844e5b2c110820a844f1d3c34e87a0844705e4aae821d1a5908863bb822484171e6c3cf874f0d3608920c6c6a102460cf4350812303190766b6583dd0bbe0c3c2ec86dd08ea40140bc817d25521b2c38687192d6106deb65802900d60c3c227809c824711b401481118a2e4da408840f1813a00a2040c46d2bcd00ce290857501024b72015c02b004200ca035c05d044900cea9e800b00d60a44282953d0066233c43d820a80d700ac00383dd0016178c035825108120b7c0919173063a5014228942480d7088c1a989e101e20f1cb65875107ba017418780dd044a13ec11386f524fe0ccc169806a81e3088c01988c3119e249443d80f11d261d5429092c306a65b2c3a8805d036e0c3c112809d0c9e00a43cb40338a2217d42e78b12805700cc110802b000e0f7416f81d9097603b41e385111caa02dc8e785f50bee204c5e0859b1236369a117c3ed07ce2eaa019c221005603b41e3800703b208bc02d8b9507da00ca117c02b0453062443941d9ad960f1c1ee87730f8a0b3c3dd82bd07560eb41f286d5011e089c3a7962520760ccc058836d022a0762110d57b000e0d4c11189e1006700ac0058033118a0626407965480670f1c019818910e6106c16c85110bea173c5f44189901e45bc8a985110bee14d4b3d4033a39e18b2015c02b1186001c005803303121a84492916b08da54f428b9663097e013490089c10442173c1f682f084432bfc1048b34836f088c467887b11862494abd89e101e2173c1784033801600ac0038189036e1444a9e96cb0ab2088414c89c1044a1ddc0198b13266e23148b783c9062618845754221919e21ec462916f1186249407893371d26088457782b3046d08861b388ce836f0004467887b118645ac1ee8b5515f2144ca9e8209079244acbf88229165e1884169836d03aa2d0a0c4c02b119e21ec005957b041503c6ad18b348057002c01585110bea1744575402b8056001c0058511239e17dc288835301e2163c1118a670a2e4e8c1c48179064254ac30940f184462d72015c00b01e214442fa85f70ba200aa078c00b239e088c5ac822f16b9016e16c914a80631484ab7402b95f2163457b4009a1fe3f4c0788f46800f00240108521000e54f4005802b031255bc02d40098016001ca9e803100120ad4850858d0202024e28b8511212900c6003800b0062024c09581b70b9e14442fa88c3118a24948b78e930eaa1e6c074c73b2cf5024ea9e822905220a6437290af0c1e23b447090a10b1a) (ReplayFast.packedGroup 6 0x16ac0f54069800e00ec8e788c3124a4cd45fc8007030a0f840e7840500d2094416f80510ac21b0406e80c52d1d01a60038185048210148e788c7101614441f08007007616242f391730dce5afc06d81510302025c08681e5022a483402481b1011a0acc28b90952f4e1c3c0344185807609cc5b640df86fa0bbc20294332d3e061c0c08213028a138a028c2df04a210141f081cf1baa0a3c3f180bf030a0efc16380df00a10906202824087c70d8c2828b08877b0df4241438faa722f621b1c00700761624225435b85c20ada194c00700750c8e6a185f2862709cc99a8af284e70fe46af426b8f3e0d941b1869b2c0d09861f68215079239cc1f182611acd08564388329252906ae07b8153877a054a013c51d10d1003617084b2800f001c1028027001a06ac5398009143629aa0d5c2c5000e00340138a7d0b9e002453582e10a22555c1ad8a5080bb017410a400d800e54ec00640ab85b60f146a6400d804e02ac004800d15aa286c551400d8012156428883f90ba217d490f8623001a0c8a055c027000e0ff417089b50f9a5e1c00485d1015600242e8800701162a5454b91cf079e583c46140ab9546022e2888556804f009ca9d8006804f001c0458027001223148b7923116c9009e2e88e9d0ba2009c00480070532156446188c5119e45ac492916f10f648cc0d5851104d60e3c0558e9306264cda135c26b24622f62135c77b12b20544036845f246230cc1358021189906ae2e888c322d648cc00482e10f9a0f6cb9981aa84b324948b5895912620544b0641ab8a2224948b585d1035602aa0cec40324d102ae2ab8c48804f001c013808b8a2217dc2fa858f0042098a013c027001209ca013c5d11d3a001c00480271186233c43d88c5101e02ac288808a81570a9c50d80aa811717448b5923300120fe44ac808b07920674732841b06da0b4cb8982db1631022e004802104b1009e2e882e1136a1f34045802688bf0fac8fc84488603008c0c24273918a203c8b7827324622bb2139d54d16c909b6a9d954882a70df40a941ab92624ca401c408b918a57b40d5403387aa09b2013c7cd058a174404585f30bea164c01380212c41009e28583f90066009a045c8c3118a45ac8b7923324622c640458b248357230c462916b101e48cca368c3d011630c202fc58d00bd048e1e986bd2a9a02f44068813286e2194421830081d7072c40a954c8067173cbfe83d324621af448b916f043e249405487b505e21d5457b827301d5001e2888006804f143428580a91ae2009c52a8b1d0b1e004458f40278bbe1f3416881ad1682297c0ab858f22d24b1c5aa86c50eaa4b74019824723be5c62003c009000e06ac162802708ae14cc6174027800e00240d591cf118a45bc91885df239e230c2e787cd1526117c0138b79085610f484a8c291846145c0918d34804f45ac91983f9004e309222fc505162906ae0048007058a11d40d5845f0022549c935445faa4e117a0d5c00708ea1f3400485cf07ee473c7e688c3118a1d54492880f05e211ec13981aa88f75b4ca938b1d0b26295223ac44b000d11ae05c97ea88d348c45c4445da1121c648504457a46230ba227c46d0071009e1c0802688971f34850408b87f60e04b9983a32909009e013808b007111269188bca86bf48c45bc4041831601040d341238246164c2c78c88807324948b585df1a8225649e185b700710446236811081270d8404941d383a65d7211cc3f104710c9e098835e82db0dd40b64319864e0c621c2c3850b2d11163e5915485971f1416544418b0a46a20a1c3f3028508be1f5822e8863002401d42bd8f8a0af2214c3d7095d0b2603896b4851719642a1423786de3c720eac3eb1ac505561ea882e8287056c0a1415387ba0752097c5d50be102ee1f483ed07d62e52059c3c7054502a6494881b278654644ac814f0eaa1b140a880cf02cd001e2888006802314842ef846d0a2e1a849629765097e113c16481a92299001e05485592a7a001c00880b316ce2fa479f93370cd60fac2e885f5118645ac0fa8153119e21ec8fc9233118a45bc0e6855907925d9cb3d86b10d6e1c9c3b3890505da152c107886481672acc11b8a6c8023001ca9e80a90ab2321caa489f115522e2c1fc921f1f9a17d433588c3118a45ac407916f246607d4639815502a602cc59580bb18ce0f3c3d687ab0d62004205dc557184e0fe42fa88c322d607d40a88623019e59a41be82ef20765a7c90084d481674de43938e5b1ace02ec05986b10d6e04ba003c429015210c42e785f51186233c43d8421000e0a2c1e54007800e2d92218c4292a7a02a45bb85d10bea233c43d8421000e2f620cec3c722a6067473240118d6e1cfc0084429803e02a4a9e95490aae001c5bf441d8896112409743b9919e21ec7d58b6a871f17442fa88c322d623148b7832324660d9e9188c3e8683286c617433d8aae48c435e859b29150c8e2ab8a9885ef314cbfe8b5284b309642e785f5118a203c17b8557163509665a9825919d102a6ab180a886430db4169829085ef0f54aa696df189904f605686e6823f0f2421840d587be04f40f240a980125ec4a9e80a900120ad42e785572a7a177c2ac89d5153230fc6138c5307de173c8e78fcd243e230c46288c90eaa19ac3ac86c50d8e249444c87f3112a0bc4625808d0b2614ec3fb80b7019e))))) (q (q (q (ReplayFast.packedGroup 6 0x553440788c507123f5c01d961d0e760cc485d821d246d04ee01480df0a0a0422093c3dd071204ecae08751130e38dcb188d6d07560bcc28b81b8821310f40848b530b9e0e240fe800905562d3c59f93350ebe24ac49687e1113e14442f785810bce2d343a88b23024e45ca0fed5271635049e1118b4f07120eac1d08987169a3b6c0a88d49065e049c0fe4109871204cca8a81090dea011c0e4410987be0e24041834281bf0424014843d004a297456a83f70b9e17ac003803b063a144454c80df0f6a24b444f949d09b1037e3aa875f01be2b0226ec799282642ea26cc4670bdd135699a8ac0821300a4282810889a71444aab443b8b9e0e662f98345860a2312084c025000e2b54573851107fe1734aab8345154501563a8805480ff0fdc12583d1039647bc56f8e69043e230c46288cf0d8e1d7c35c8865101e36ac03f810923190d1e0128aa4867f553454f41378ebe3f32085c3ed1a6d00a6014813702162f6a07cd3350ebe24a479f880f01f2609219dc5110795042e19d82ab010610c4085829193c22fa41c482eb05a60f745ee8b03266a0a44494433bab960cec01d834107120fb417582db067e30948838755068d0cfe3af834686770e241a9845313c20c7c6178d3716690c7ebcb82eb8b9e538c69c87c107961cec31f88710a2624943db8e930d4a1d5433587270d9a597447589f30a9504de175806180c210c2085c10b086e04dc1cc406185b20fa403042eb863e572c20892bb00b621e444f82eb239e30f218fd5cb005212dc1e482d907d24414229803b0b9a050201fc75f1fa900a601480252d1600fc5528ab3239e2314467916f10f659ec3e0873b00aa5e4a01fc3e92d160b64ad18879113e00fc8e78abe807f17ac1a98061063d00a6ae5802907920094553803f159500a6ae5802882a717341f38152805300a4150c025150100a61f3802505422a4419d82d929c61cec0148a7e867710c43af82d91fa900a61b683e7079217ac21082d5049621c449293351d260c7c3aa833f06761e743cd88650e2a00a472542a187ce0f242f595ef10e2249421d9335054110ee16c95271546018421842a1800e0c7a0abc1cd02ae10ec0f882a1053a542a266c3eb230d0e5e067839684cb101413244939e9a3d442498f48898f131c005c4cd00160aca266c491093a127c7ac448b9ece38042458f5c898f26bc7b24075a03a01d47f081a31e3512be33f808e858747f4161448385d2120a17ac3832d45050e17a8129299503de2e981430ebe056c07b44ad97ea0ba460044a986e6117a241c375232e061a11bc157046d11f6301841888f721bcb83447585a65c4a22fc3ed22ed11260bc81c684b311f412c432585de0c921f1d6e11985084640c9594817b314405e8b50841f083c1088864878b0f541e98a5487735ae491843af90c20dda1c7c7cd23d501ae34d80dd00d50d8e37187bd0ee2579209ec5e302790d8652d875f14c50cd6a768a8e804f175c0e6802728d50cb634e86c10e490c663a2853c848f06a4123431393f659dc2a242c7878a1a2a161d44f05290ace890913b09323d9a149caa32ffa299a083c107000908ae39d805480ff0fdc734886d0eae1d6c03f418786ea0f0c20a40c3901a030c40841478fb638fcb048a1e81ef21748c940c3914a072c266405587ba0744202837d05de53946a4832d219240ec18c80c300a90096003802501ee1b8401d85cd0b1217cc46188cf22d621ec1618fab2b9635bc5b5412f8f8a292207bc0250a221f1484a96570a2e0274721808d1e69025e1f2833480d3565461f40358f8a5432012c035000e00ec28885890b9a00941c74051812e2fa201ac069000e00ec2888eed119e21ec0978035004a014407b81870456051a0c3c5111dda233c43d812f2af608bc8fc8ba081ef00ec2888eed119e21ec07b83732b4631f207bc9e101ed014603480070076144477688c522de04bc01a8025030e2ddc4a18050830f01a4003803b0a223bb4467887b004a568c5f44185878a0f0c61e41538b120dcc15641479f562eaa07bc5cd0b120ab204bc42117b100d60128069000e144401d8eed118a203cb2a8b12804b01a400380970a2200ec79f82550ebe051c0128bcd000e01a404b8147004a00ec2888255096e0bbc1ef81cf1e7e1d54097837d16ca10149e7920f0302061c01a8bc8804b473c288803b1e7e1d7c0978025096e2f7411583b8804b00ec288812f0b12473c467887b096e073c79f875506fa03dc5b393cf0302061c0868024828f01a48e788c5101e59542888255160201a48e788c5101e5954467887b11862494003803b0a223cfc3af81470626568c1028b28828f01a48e788c5101e595404b84b71606031607b82df02a500d63b481f3065a53946a48035063101fe41d84d880ab0ebc9e74025a4f223148b78d210eaa0fb42e787c105a60f741e4967b0f5a0a8c39d86af06da5394012829300aa0eb49bb807f2865025e03491cf119e21ec30c88c522de112403483c900d2473c467887b0c32231440796550a22001c01d8f3f0ebe1624097805b160a025c1dc957b18c9025e5b48bdb043e1abc028406986c630340038363007601a4ab085890a2254e45e7406986c60f8c003803b239e230c492933517f201a4003803b07c2073c139837d05de5a7c81d8b6d080a432406193cf030e06041b0810d028e) (ReplayFast.packedGroup 6 0x29748d6881a80db03b4150400585f6027c8e58147004a041c6858293028e041c685827d00da161c153802502c207341be82ef05f6027c2018007088614bc1fc9485000a245c2fa83c50f5a2a6c35086ff0eaa4b1c9e1855b125a133c433406d854e00940a381071a16058417d809f136a14bc036825e82c329acbfe8a50820f0bec04f89b5004a001c15381f3020e161c11382a102c211e45518acb042248c2113c32114fa5ae45384107800e041c573826115a107ce0128007054e110c03685f314fa2b9c8888aca828f0bec04f91cb004a001c15382fb013e26d40f9814714f907ce17d809f136a001c1538443004a17ac03684670686089c0e783df058e100c177837d0ed252140f98871118628b417387c10bea0b4cac642c7800e0d0c1a38261953e0b1c5634227854e0094003806d06860bec04f89b50bd6119c113840305de0df4a42827d11860c72113c00706860d1c5318a9f04c22b1a036c2fb013e26d400382a7088600942f988c3118a24948b7832107f209e49e181510eaa01b41508227065d0ac656f8ee513960ac413c43478b0209fa1a1ca770b0229e20a3cae315aa2b9c0a38aa284bf2b544ad8a6707d6097a1a0c45d209d0cfe57f954d17110a861508ad086632d74b528b42865f48c454b4321a46229aa18fc007067e298a187c025061d0c760128fd714c25ff454e430f8aae2a8a13ec025000e09f453142f5891244d2175c76903e5012e0258fbc85cf1934afe42bd952e4cd455142ab89aa2b5203dd10900f6443a153c2fb040a027e01282a70212020c01484290f9a0e1c1eb8559013e52a421682e305560eac3a88d492bfa137430f861b0f010aae13f8fd7118645ac492820914e24cd453e416195ba5a945614005918623148b59485101e07d4acf895b14ce05840af800484ff09fc53b42a781060a9c26b8025005229a2153c025150d0a8656096a515a90a465399595158109fe56296a515c509f601297fd153d042601d81090052020c127827c84df48c41e986bd04dd09f6004969b052209f4282827e8523002404b800684fb549c5764109821200ea137c917123e219442182e72c5e09da084c083005209bc1278009021209f213fcb892ffa2bfa13ed79b241621cc43c916f113e473c234426f849e2db212fc3d50ba2272c13c85f3237a037a0eec3d503b9088e5c1858d17010426b6587c50ee60af413f86d5059e023c34e8796820f009453c408397b600ce15080290066020ca5d8097020e174408482230dae30a464a89f506f25874289873b1eae3222111c097020e04241118505185d088e04b8107021217443e6838904460fe407887b50eaa5bfc3cd4223812e041c08485d12aae5874289873b1eae323a084c5d1012e022c58a410796f2041c57795572c3a144c39d8f571719025e1eb83890266077ca008f38810710a4019c2a10052042404180330446025c1ee825f04de0bbc4c380ed165d09be148843084bf0f74099825f1ad21cec007967a84bf10c409980b318fa31dc28891cf1d8e43a43a890fb27d63c3c461942d1a8102ce0b18980812f0e2421880970b023f5c17780b3118a45bcb3d873b29462c0a111c02916cd00ce1ee8b8b2a92321c1118c811d8e1d44783827d2cd21484595946b0065088e64383f9039a27c41ee8389086200242c08fd70a3e09f47728adf04f2272c46293cb05de1d5c3ad86a702c2057c06888a3077a2caca51873b03fb107429c408380520a840848b6701060e2421882cb03ae025c63b8163097a10fa04bc43107d6160413c816317b9020e5b3843103fa0b2c3e28c811716025c2c0808283fb05440b18a1f18e5051e1f583c90ba207342c08fd720220ab413c88c3118a058c0af916f06ee59ecbb388610e7a097c9244109854200a4084814717be0fac1c4831f068106e62e8808a828f00a4150810907122e2c5ca80bb028d064e2a583ae828f2e2cbcd82ea82131b5c0c9814707121f1408481d703722f8a0ebc7c505de1dd4203826a83730fac5f285811fae09e4462816322de48c46124147828e1b5c64041478f8a04246418fd7118645acaca814718e5064e0c982cb171d064e3e2810917223f5c462916f06bd04261c482bd1d0209fc36a82ce820f173cb4d8b9481670f741e483eb0ba217cc80880b30642231206fc065020e4632041d659086500a608480df0052020c63394bb0052037c084808318ce51fc63683ff1846064c593954d101a24941c587cd2dae0e8c17a8c65266a5a6c638419381be00a408480830672319a041c43d2b96321c0c980830371064eae58c87184e064c0dcc5051655064eae58c870b9e14441ef81e908a6320401d85812a71042606f8109087a0d1a084c0df0052009455440dfab96064c004810901be00a4a5d8caf195655840dc8505166d06e68ec8ca90a2216042f796f911865adc64e41938212064c1ff80df03be1f3406481b92a4e2c5a0dcc0b71f29064e06f80292a4e30ca084c0df0052042409dc0252d362ad2093c3ff2271042601480df02120e3c01480df021204ec1c0812707fe179cb5f86e7000e48240c989bb1e7104ee01480df02121f347078127804a2afc2828a588213009455a40dfab9610f401480df021204ec0dc843103ae049c6748fd7118a203c15341b98212314c18783d10496553405a8813108609bc10d85bf19d2)) (q (ReplayFast.packedGroup 6 0x2cd204bcb53266a2cfa03fd33522c2052a032c36f08bd0146ab1803a807f160401d403391862314492916f266a0cba007c09700a200fc17d80050712003c08485cd005200ccbcd807f0646161c2c082cb175e2edc1f4806480ff0bec0078029007e025cbcd8051000a0e2408485cd006601fc1ef813301be17cc7eb86d70b0e2ebc5e08bb707d23f54a7186a106d1037e46188c5119e24948b7887b08422ed4a7e93350e7635a45d1407f85f6003c014803f012e01440848033000a01fc2c086d7175e457457c407f8b9a17cc46288cf101e21ec19f842100fe2bd204bc429000a1b5c17d800f0212037c2c0858700a200fc0148005176e025c7ab96ff15f1037e002809705f6003c08485cd0be6231440788c3124a0f5c028803f000a00a4019833f266a1f3403f948115e5014601f82fb001e04242e68029006600140288b7f2f360fa406f8b89079248ac2c082cb1705037e17d800f007e00a40288b7f2f360cea028c03f05f6003c014805108522e22028c03f05f60014007810900521b5c04b8b8315da160421d403f85f6001401f813307be003c01983f5039a0e24028824b2a2a02c4137405180a2055417d800f021200142ac80330dae135c1114051800a025c01fc2fb001e00cc1fa80050712042402880df01e2041c2c38581007e1b5c5a68b5505aa0196a71873b04cd00fe17d800f021216042c38033000a0e242e683d50dae0fd40cc806526f21cec01f826719b9041e07880df00a20bec007803307ea04242e682790be605440b188c5119e287c8b7887b08420d9a078c0052bf2037e06f805105f6003c019800502120c5c36b858107ea58b407882d722d65db45a6403f8842466c01f40df80a20bec0028389001e042401983d702ba0bbc1fd8987020e16040788b5d07a6037a083c2fb020d057602882fb001e0424019800502aa160436b80f10661055617d800f020f0c5c0194051801e00141c4815503ae055417d800f000a04242ac815d00a2160436b810680a305540ae82fb001e00cc1fa8005071204242e685f3119e21ec0c983c9072601420c9c8c511860bbc58d8c53062a0ef20aec2ef05f600141c4800f021215641eb898702ba47bc7eb8227060e2c7a0aec3fb07ae0bbc46188c5290a0ef4592415585f6003c01983f5000a0e2408485cd0ab206640aa82cb0f8a5a6c18b85870b02088c62a8b1f0792455403280e882ab0bec00780330212001436b8155062d006600c8cc682ab15641218226820f088c0768b1e81e30a04b1640df85ae0aba032c917124245ac8ad8064807f0fac2e88215007e34a2032c1f5007f45ac0e681f7041e037a007c0050dae0814007800501e20754032810702aa00ec0ae8fd7174e0b6c8e5803f178105760ea91cb119e21ec117415580ca041c102800f000a03c40ea813302aa08bc439916f0a2209542344107840a003c5b24065840a003c00280f1012e2dfc0328bb1010317340454065801e081400280f1012e2dfc136808a804f1f14a99401987e25a940b1836b19d1003e0dc80f105f600140cc80190076075401391cb07d6174403289d11886312400783c92cf65d9c2c08d2115be0a8c31f873d0eb61a940c94065ad4a058c1138278804f00648e5819680330014078813308de0e240ea809702aa009c083806518863124007858d2cf63104372846d00321cec28b80810ade5972032c00501e204cc237838903aa025c0aa80270ba22f6474e88c3119e01944e68258820f00140ea85d10be6230c0838bcd00cb255c5ec4027989a30fc62980270b1a312c350851708da09a40cd82ba804f177c1f889d50ba217cc13c89cb1dca2b7c46188c902a201940ae80d10eaa1d743ac8027007222540e286df0d4e118428880871896107425241d582660f7c0e782ef08060bac6b4419781e200ec1028005032e314c11183f91dca5a9413c875503aa30fa0cbc38902663ce455089bb064a065c1c242438b025a94621422798ba16046304223989a160462741d582a24972034c069189d06f61ea880f22de5a248c6417388161f14a7a836282ab0e24b658773240e1bbc37481bd059e5bb43ce40f182aa03c40b989b503aa2c6c1e48147202107562e8839881e30554002817301e22c7c2c0858d16422c74237846d03aa598a078c0ed01e254ec01d85812a0e3132078c0ed0ba226d46268c530b02163407883f900760bc46254173837205560b989b502a905ce4da8227040a472c0b98a1b15e905ce002954d0446203c2c08873007605cc1179549011508be16d822f252905ce3bd817284472ebc0858bc082ab0814113800507122e0c576822316fe16041ea803b04862e242e783ed02aa5f0420d4243ad961dcc1219206844f08141138aed136a2bd416d852d23962bfa113c227016a47ea121c69f0379089e1028b64842353d45c441f385b640420eac091019236820b0d37929fa2bb20a3c2db1601041e2e883eb055903e60b181d4818b1cec8ff406d9fae147c9ab4005800a0bec04f80c5054e0bec04f8005063610c4012812f00da527413f85811fae230c8b58291028e5654542406d800a0bec04f812f05be0c6c0048431004a0f74153810701f205840368a5a82c3009400282fb013e04bc00482a708620f7418d82df020e03e4b52806d14cd03e653e8a7114a203e419d414794fa090c53841078522) (q (ReplayFast.packedGroup 6 0x171cb0040eb849603aa0fac3cd05f6086c9fb8fcf0389078616f91b083bf35bc36a8dc907061dd420394f50ffe09ac34e829683bb0f0cb8441d785ca1c8a0e2d5d11d45069606781a4837b147c18c407b80f64c7a0dccaaf15522acc03f8aa68333203448b969122a5017e63f805f1901065e2fe8c8707de33320c2c3cd118a5cdc46741738a5206da036c58100d90586a2982c28287100ca9a40ab804609ea020c405008102a60418c6e81470974051409f85f6027a012c199004901a616f846280c707442f040438c8e010a01fc0ab0146018c01f8069292a02a42e881018a220d142fa40ab8146018c01f8069292a02a42e8800f162e0f3c28885f5118a45bc3d5873b07161f347ab8dd7163902a6b4d800f16f62bb41448b88814706e401f806300d252540518aeb1eae1cec0b0892122b65532051c0a32d36018a051c03f16de018c3e6838b1bae1cec051892129f9028e0318069292a00fc8ad889f0736173c19f406980d22f4c03480a3015202ac03180a907b60e2c3e6911d295241ac5ec8bcd0286539a055c06307b6155412780828153018c05480ab0b1a160401d82c502025cec0e28b1c82035cec59240ab815602a62e88063001e2c5c0ee820901060ff42aa82e1074a05cc2f985f51fae06f42858c392d3602a40804173918647940b98c3c82032c942888184814701a401f8b6480d30404031800f071601a41ed911d01461f34a54906b2cde40dc1e98c1b17e20c243d58bfd0287255c48b40a3820200fc5b840698202018c01f800f00d2174426980a32d362d72051c3d312de1f341c580a30a262d540a1915480d32e6c57c954d2c3a203c39d969b118a3d5c13185f50a2601a20a1d1c50e761d540a14101832e018c01f838b238a3d5c3e687550e7604040ef911d0d020f9435d83d30f56245c8b589250f6a2ddc1048be88203065c0318f570f9a003c1c586a10202194c06480b91f5d0716a73844f122d065e031803f001e0e2c0cb858d038a0f6c88e87cd0d0241acb37903717de2f845b78c1507a60bf4125839e838b00fc0cb858d0b02018c1c5800f0f9a00ec16284f3069a071476c916b124a25649e181510eaa1e6c3cf869d0ea61cbc1ab41c5801e141459c41978896018a0a1c5ff0f5502ae2e887de80d3093457b406380c602ac01f800f02862dfc61985d10a22093c2fa8c27118623148b5916f079e539c3d58c4d0e7604d496090fb2c8216bc6278069004e0e0c2018c53290a0fe46a080cd05620d74b2e89148287144405c833c81d317342e88bb08147174400f837880c7018c2e88e9d1436050c051803b015623148b7819701d25902051c0630ba23a7400783c900c6174450d814307d6073405588c3118a233c8b5916f10f645440fb8e65083605441b68197026a0714b3d97670e760bfc18583090d62154c43692a52726028c14e88371ff23fec46e85870c11018e50d803f00c6173c2e68b8903ab54f401d4063943600fc288800f16f60f0c2fa88cf10f6052c02d8b7d16f20844be08062834b1b1417c41718b9e05c20cfc46d04ad065ea738bd2832739cca73417b8e8a4a820b8c3ed054505763a294e724a215020a3c80f118a3a720a1c00f1795042e0b8814281f3539c5a140ab807e003c05580f902162dfc61985d1025314440ae410baffa03e2062c9291036231406285f281f302ac01f8b1b03722bd2055c03f001e02ac1e380ed08d660944078873118a016c07c8b7b16f21444144814b0bea042c5c440f981da00fc23580c91f2a1f1407c410b96fa1734378803a81f303b40858b76815700fc06480f9001e02ac58b83c3028e353207ccaed08d6144416d8f951f061c647c440df870605ec0e240cda2d62494062c3b712b102061b780f8807f572c00ac015018a020400a803f0076178c0bc92dd2b3614443aa80df1f99020600a8081018b51fc01d4081802a00fc01d80cd2b3602045928c5303c230ba040c03f002a00ecacd80cd0252553440b892305ee078422b407b826a171c960854f0e9a4c6200ac081007e4c7c55081e90746381c1d483a1026a171ca4a85e7040a067c8b9801500a6011c10c85530f261d243a687910f0e5ec417281a900f613c439140818a22173404080c50a0a06160078c3d02bb0a142fa40c581022c940ae800f162e00fc1c587cd079e0694062415d801e2c5c58d83c3028e0912062cb1d0b9a161c6eb80c50bdd04a6a938b348247119409481c281e3092c044c1cb024501961e18064807f572c01f8339007e022400b803a8113022410280f10b9e057401496f92a4e313462183c905b201920aec08b185103c662e952719290226078820502ba00ec01f8017aaba05e4209801702620b04044415d8052160469a40f181e20574a3f959b0569057601d85cd0b0208143ef802881e3003c0c2815d0076556cacd83e5005209c4078415d840a16042e696f913c2003c0c282712455055625c9334807f572c01f4109820e00ea01fc03f02120574a3f820500520a240aa8ce882bb042401f820500520a2467d8c5d0b9a134a0aacc5d22ba3252084c03f1619037e3bd85fc807f00fc102973b005100fe06f8205005200fca3f8b53163634d42c68b4b0a2202e428b8111065500fe1028029021200fc69a410996c2041e7658fd681bf081401480df07861044bff80f1a0de106a06fc3e907da) (ReplayFast.packedGroup 6 0x5654565801f061d006600c80270066001c01f803d002a008c28883ed1f9a1d7c5b5402380c2001c01f803d04a20f845b481cf004501860198015000e00fc01e807f00522daa011c13306f64f24011819c8067001c01f803d002a00cc2d1801b0c5e48448e740278032001c01f803d00362dda00cc1cd002a173400380a30532009c1fc96a50032144499b8f3f2f4a17d4030866b0eae0344461916b12b2057c2b188690d4e1b3447582ed10720f244324061802a0fe42e68007053205bc2fa4019806600fc00382df002a009c06288a307f25a940e685cd04a20a6400d85a3142214448e786231f9a487c461816f01a603443ad875722d603348f28c9d12b20eac1c4815f0ac6235ca51886900321cec35381fc806700fc014c01f000d009e003803f002a007c059801b1805007e1f081cf1a621b9416f8251080615840f0823d060203741474015886200fa003c025003e01b400d80070862002400a8aae800f001c00f8029004e01ac03040278b9a009a014c5cd004e01b40148289000e007c030806d00522cac03f851116523cfc787955f0eaa3a640584027800e007c0d04007804a01b401385e7003e00a400d8007155a10ac0048aa90372090450d8a92800f01b40148033000e0422019c01f00da009c00d8ab300522aa401984312f2605ea019c06d020e00a200fc02500da027c0148289010600cc00f8009013e0fdc2e7851101163f3452a82d106c1020e00f806ba97600fa00fc09f00da00a4035812b003d01ae019806b013e01b4014828914b901ae04f85cf00da00a40418033013e01b4014828900da00a401f8431013e0f3c1fb82fb0a22473c7e688c50eaa1d7c8b78b3f0f5610140bb83830ede1cec1b2879b0f3a0e8c1d9871500d5037e1448b4c816305dc34c403380da02c4003803b013e009c8e7845508e600ca058c06d004e027c2e78029001200ec08380b101be090404195271531037e1fb85cf0106002401d80df158102c60418ace800f51fc003409f804a01b4014809f001202ec01d85cd025202c4041c511010504a603687cd043103a600d8009007617340808b5c8177006c0048a67042a04a2058c01b16a65a840a38138813f01b404f820d0052006c00482150a22020c187845515a9027e03680290036002401d85cd020e2b8c2888083067233a2041c3e902d501b6074806d01060094536408380da03a400d8b950106027c1448aee813f03a40368083007e10c40838b8f00362e54a4a847f171501b6074806d0162027c09b80bb0283006c1044137804a294205dc025051229ba058c06d01d202c41fb803f086202ec168850502172bcc06fc511026d02ee28284b7028102c601f84310b9a01b4074801b02022bfa036c0e9017601b405880252a4e08ba058c3f70862009428891cf1f9a233c3af887b14e2568c1688a7280db02ec1fb85cf01d200fc21883e100da171c09a81f701620b64ad194e3079621c439d850b124a154487d87b70b5e1132058c03f07c207dc0588135292a0fdc28891cf243e3f34464875f0fe62e8c152810b010e037a036c03f086200fc2e7820f1fae233c43d95a329763f5c462916f1186249408385810a3e00fc1f0801b0c5e2e5c1c1813329ca1cec3d587a900da0e54268420f87ee14448e78fcd119e1d7c43d8ba72b460b445d740bb81d2006c05d8209804a29f205dc0e9003600fc2188209178252545da851101760b649174209807e10c4074801b1fae233c43d95a329762ed20d0c01b02022cd2062c5d1018903a6127824301d20fe404191cf02df0f3c2e881cd1186231449280cd041e45bc3db87b5043e1eac3ad875702771a943a1856481d3006c5f440df81be0432030c02501060a2452b401f8786016a00dc01b00c2472c09d83c9003e03a4007413b8036020c00f800f2d36001421885cd0f8a3a74461916b0412040457a81330341007e00d801f00c347a4014401fa396006c041813b0036020c030801e82770094111401f803e006c09d401f807e04bc01f801b0106007c1e480e8803f00fc00d969b172e12f400f4141849e2bd200dc0252b96006a02fc3e70309006e3e2805f0786006ca9e9545007603a401f8245028103a63e292bd0ed61bb4370843501ba0894074850b0d3a05bc59942458b9a0f0c04080ed14b5017ea9e803b0f8a595c8e5969b00be00fc21a90a10a2e161c7214243801200ea106d1d9007d05060128a1b045d03a621885cd025e1f14b4d9657086a0f9428597a92459006e004801b07861f1401d85cd2396595c1f280e9007e17340129793028103a63e292bd0ed6595c1f286ed0dc210d406e82250a161a740b7922c8037572c00d4027803a00fa00dc0090076009c00d91cb2d36017e0128a73049e2aa200dc5c7007e04d41f081ed0f8a10d4b2b92bd0dda145c721876b0036161c112820d20061d341419149061a4312013d69b004a00240748e9d118a45bc013803f2f21009e2f2969b001203a401d8511004e10d428b805f020e007c5d7422f807e29aa004c007001200fa113c03f1532556452e4223801e00fc54a8d8114dd08668f5803e83432314420854516fe10dc95e86ed0871044e1ba887b10aa0c440c3401d822604941938219003a0432089c25b03420eac1f081e50226107a10cc5e7026204941938145051908562e685cf15cd08461cb955e83ef)))) (q (q (ReplayFast.packedGroup 6 0xf84015812100d60d44034841f0382169c0b281b7013101a603481bf010901ae002825b002a00ec0158121007a1dec0e181c700d201dc0b282872b7a1b2c03587012b5e438a01ec25b002a00ec1f081cf014a00f4bbe807900fa07ac0f2923b0b5618740bf81bb2a7a103c040403d802a00ec12d83e1005604842bd95530c3a107c23b803c81274a4c2a6823a81171a743c587872e7e02ac32f40839a6611b4b319265041502061df94590f361e74b8d962680fb05f403e857a80db001406b89f70ae6326a035c2570e0a56f2034c3e1039e04c4092803d0b7a08ea01ec131024a024a00ac005002a54c407e4015a9f60052011c2db0fe900560148069007a525400a911d0046001460083b91841008e00283cf188e316c63187450045005600a85a3007901a600a803d05c246ca01ec069001e005401e806b239608140028ba9170e0ee45e3406b800a0f3c2ea80811436311a01ec005079e00f4097806b178e2ea401191d92ead01ae00283cf0baa02046004069802a003c00f80052af101860028bd680bf286c0028c6318b61d14a73891708ea4a8200ad4fb002900fe00280fc802b0054019c00501fa00a60028bf480475ae43d54015802a370c011402587425752011c0050046009464280332b920becb3a83cf002a007461682db082d00960028023292a324c88e8c9b0066055463d40238052017c019802500c20b641f4803f000a0f3c66d8cfd18c60ba409a802280c30094019805f00521d1416c8061007f019401f4061800a249c631405fab96005201fc0052a4e311a014c005002a0ce40144033adf20052014d527003a3142012c01d002b53ec00a402384961af405c92ab0a8a519439d88450b4211ec2a94015800a00545ba401b800a2dd200ac023004a001400d8023002a00a464d800513ee1044ad7857280530014208823f18f656bc03740258f964acc30085af00f5008ea7d8005002a104400d8c930e8a008c64d95af2541008e00280150036324c00287450f8a25f4aa28c7a803700542ea83cf1ac90056a7d8005001e0f6ca4a94bb0f9a52e488e94a905a6001c5ba800500361d146498cd301ae005200dc009000a035c00a8927188d00660028c00802b0fd40e683cf02c60ba43af8e2b03f2206c40f881d1096212442d82a9069d003e0028c0a801b0b641f495b52c5900260028be6800f3084002c007040a00240028015001e001c1ee801905be006c011800d235a24a499a8b6a801b008c004800f000a001c00682df0036006400a8af307e6042a011c009001e0014003800d05be006c00c801507ba5a9406291ad160d006e004800f0356001a00cc009000e003c1ee801b01060b7c8d6881b03562ddc0048005002a003c00384ab003656540768ccc8013002428280188013008c004801b004a2afa011c007007e168c00c85050032001c01f8009003632bc076957b17410066004800d1609002601180290032002401d85870512002401d80250b9e003452f808b0a22473c52a88c3124a1a8499a8f0f14b60b4452e4023804600a601480150b9a0402014c019002a161c04183cf001a2c2c350803f000e0b7c28b936f0d5e176c3d640278706028a011c00d004a02ea00cc019005201ac01985cf004e17cc46188c5124a203ca36805f00c2008c00d954d0579017e2e785f3118a203ca3688c3124a003400d9333243a089c1558430804f00cc2e785f3118a203c0118019005200cc2e785f311862494035800d266a296c139802715e500ce00c802900d600cc034806b001a006c0128a6680670064014806b00660ca400d899923de2b2c02f8ad4806700341e7801b14ce2d245a98153086200ca035c06b002a47bc462880f1d4645bc99989eb26f21cec18181f5206101ae03580150b9a00342f988c3124a4cd4583406b802a173401f800d000e006c5a485f31186233c492887b0296168c04b406980c201b41944061800e01ac218402980520d6c003402980521414034802900c201a4006802514b901a604f8007007e094401485cf001a100c1c180b107da0b7c2f98d2115be230c3aa86c52e26050cb7782cd15d6036403440b1803200a41c18007007e173c00685f311860b7cb898af5014705dc08781228053020c05180b1086200ec014956301da0502058c01b1b9d028e041809f802a47bc462838326664182041c00d00362c4a036c01b0b9a2664aac8aa280d70b741ec84bb23dd01861e1800d02e20dd45294033801a001c102801b164a07cc57f4029801a006c5a98c532ab2001c00d82052a910066004803b0b9a17cc014801907da0614006810716190066003800d001200ec2e685f3118a00a4030803f1186249499a916f006600641ec82dd235a03e2030c00900760094006810705122982019c009007600a4006810701bd00a6006810701d1008e012800d002a10c418f4019800e462c01f400d804a00640028a83004600341e180290032001c14c8009007601fc4a28511239e4cdc79f88c50eb61d5c8b787ab02761eb2006c5110046173c00c85f50652230c492802900460064003829900364cd4155800d14e20fe40b740298046006401480610a2200ca030c5110052008c2e785f5118a45bc00c80072f220b841da403384aa29fa011c01b0032008c53e8027840a001a011c5d1003600640038009007614442fa88c322d6) (q (ReplayFast.packedGroup 6 0x18e02683ff0066005c0d5801906e205cc08b8d472ffa1abc019801703560064a3682e906e20f3c08b81c5043620340e5804d2d36594c04c809307e6018a0b9c0b728da204c3f9850f011a03fcad69488824f05c40938134829b0234068404d807e005c1029563009a02ec08480a902be040407083d507d20dcc088c2290829013600b81ab2ac6081402f946d10261fcc0a6804d022105360bf8d22809b017ca36880d10ae072c1e79563040a00fc2f180af2b9602ac0a98197009a524c17483710a420a7c14d829d0f6608b47db904106921d5427e9740822302dc00b956d0a76594c08740e181520b64080409b8232041a048c2d700c1018e43283d905c658fa026c10103f2033200bd55d009a05e40e381c30092036c0ba8173043a038404d801702990136a3f959b06da0e0c1c481790bc6013496e861d125e005c007801900be00a4058819b2bea466c0ee404d8f1605e4aae804d292218142d384f111e50136aae878b00c613c427e80170f1a1e2c1c4959b28fe01340eb4063ab3651fc0cd811104e9016e05b805e809b178c0bc85d903c65574aad80db07560e841d680912aba038406d809b009a0534aae955b0756178c0bc85d903c6112408884f109fa016c34e878d0f26137c112405b8892557406d80e101360134aad83b102f2178c38d8f9700b6169c005863d00c50446aad83b12aba178c0bc85d903c615ec47997650f1a1e1c2d3822500c618f4314404d8d4211b40888517009a06fcb3140918382549404895a905820a5205cc0b90d7a19cc2a2421f865a091a10cc217090e3db210bc213042a12742428f60842b128424f82f48427122c70084a3091a44c20f4d44f066619540f4420f841e3cf47a1420f8982126424690e4841b3d1410690ed094643ba106c48d091e44020e4c5d52c5a028440d8087101e363c0e4420980be080e00d80d581aa08cc07184b2824f059429b80a881c70b8400440d588aa03541198060808f01240238f3881ab035416b824b0406178c2158233016212c401440d5840639b41ff80e301aa4b3c6d98209070e049a104c2031cda036c1ff85e32d7e085ca3f81ab084e0652101c03b002a0824bb995b108aa08341ed85e71362080c0f2420d841200ec00a83ff07b637449cf85990dcd08261ff83db07025bc2101c3ff2e0608c437341fd880a084c9f041f9ae7604da0fbc2d1047e02ac6e284b5002a07dcb7c80cd07aa04a40a79643103507de067955f0252035c057825108060b7c6ac41f5807e5cec095415981a2056400d41f38c9e195439241e980ae48020f1c2030b3a037202dc05b012d07860a086330255001600283e283730014b9e41b7800a12b20d5c005066902f600280bc834b00141ac41a3800a0a1a0d0c0052f15067e002877e833b0014b23419b800a56ba0c2c0052df505fe00295c882fb001453d417b800a2e4a0b8c005156105be00289f682d7001451e4167800a33e20b2c00518f5058e0028b4682bf00146514155800a333a0a9c0051995051e0028cda828700146784141800a2efa09dc00515c104e60028cd2826f00146734135800a324a099c00519f904c60028afc825f00145d4412b800a2e7a094c0051765048e0028ad2821f0014670410b800a30ea084c0051579041e0028cba8203001465640fd800a330a07cc005159103b60028ae881d3001453240df800a2b6a06cc00518a1034e0028c5a81a3001454740cd800a2d42062c00516c502ee0028b3a816700145ad40b1800a3062057c005190902ae0028cee814b00145e340a3800a326a04fc00518c502660028cf6812f001465a4093800a315a02ec05d22e1022e16c94dc810700145b18cdb198618cc67e407b800a41847939009038e068c19a405f800a2c4202dc00516ae5cec6784039802a00ec0e780390b8e0174b204039800a008c00a803b0072292c00b8bb2804b005401d955d004a556a01cc023002a00ec0158a4b2a7a00146288cad19ce33bc05c86bd062615246428917123e1b948b5889d12b2053cb058151019e067c670402380460054525803a8047005401d80172a7a005401d80230a42004403d40238056005401d81cf000a5e2c2ef805f00b6024c045887110e6142c28b916b22de000404280830072053ca3582db09ce15ac03685a70682025c12c8719214e1e5c143873b0516008c24b907a812f0e0cb8987190fa5020e002808280bb088402e405f800a286c5c3405b800a0f2492c841900b630ec616836d0296017c62340938bbe21c4439916b124a45bc0428039278654640a7946b0ada0692045d53d0bbe0f2434d869d00fa106c438887322d624948b7808500724f0ca8c814f28d615b43aa86c5019e01b429381670d2e023c38495f6810b001466194e719f9020e61d94e718b502060028c12804700140118c5680fb0014af5400b898e002c03e82b3092a449203ec4a103c501e600288f880d7029c0574069800a5da201ec00519c20b64646402ba976007600e8015007600ac16f820304b634c401e878b0f1a5d1a01ec015007604842da81c7033600bc03b86e504ad00ae00a803b003a096c69895370242172c017401d803a005401d8a4b002a00ec01e877b0ee6103c101876d0eee096c1f081e9039e0894015977d0e6a01a40be9775010611640454069aefa48ec049402b802a00ec01e877b04b6) (ReplayFast.packedGroup 6 0x1403f8018800b001406280a50472051a058c13f2a7a0554010803f0072023c04180df005200fc05980e30c6602c2059c0b30326058a0aad53d027e00fc01c82d30252033408080ab004204dcafa82591019053e095959502bd053600a803a8293022c0a94145a01e03cc7d9413fa9da0b4ca5c8205033504b60cf80c5000a148a071c15f2e7604e2044c2e3028a0324bef814929d6038c0308089027a0ffc35e8545107e2114454886f09c213942cd859f025a3e9c3858fa5027e3e8a096c7110e2e3eb42f38013027e04b43738821007502261718145029253ac07187cd00c21a8416989270e761e84ae58381030a00cc125808900bd0526b4d814505c653ac071805f00c2006c1e08006828b52c407182e3028a0184b4d8313000d0516a5882028287171400a94910075047e030811f0011050639684ae81031264040413f892e020209ec50f010104d62c580808263160c040412d89020202089c3c302250136b2a804c823b104401c411987f211f2087c3ef02ad04361d385728217020410792050419037e09881f5028100be01780de81a30344058816d005103a62c88080811b023404040e7aeb20202005c00b098a0202070c6e51b71037e07c836f021100f6261803d0101032e0a48ff6818f596cba44081a9da020205dc38d1e4d025e04b88708173161408c97012dbd026e00783750051026604c80e90212047409d40998372026c05d406d807e00a403691cb000e367c6de803b004202c2036c411033602e41ba83c307d6061c2668871007645aca9e8099014601b40a7409986ea0f0c266803b07d6061c43b87f310e245ac06b823713f607c40a381510ef61b7c04c808d0a1e040a05cc411007e038405480b90792035c01f83eb001a105401d88712a7a45ac0a780fc817300fc1b9815f24420e9c07e401daa62007205ac3ed08b501de04a809d00ee12fa056c7c503bd025e4929335002d024e1e483d301b1023e0478101078e02ea047c3c3079a033200bc0170075022e0948101019a5e3409b4085802600ea03ec07d001d01d606497df1f0501a606b80a280c70fc40e68865049208d202ec117016a3f949808f82809b00fc49c810080930b7c8e8404185d2068ca7c403d8426085c10a82191ebd004e1028012805f0dcc1ba815e8027572c00b9653009a035401f85e30356012401785c7025a00f402084fd0402005cb29802f007e013406a81ab2b96171c096803d07c2004c3134041809a0f842d380130c4e23ca017c049002e06acae596530026013406a803f0bc6074402e812d007a0f8403181ed0082116429f80bf00ea021432085c1005e149c23b81a90d3a01a2042c5b709ee23ca03ac04d00260f840f683b10b7a0212024c0172ca601d40008048810b004c02685e300c614fc0e981a680eb00fc02680d52b96005c0d585c72ca604b404685a90bc601d4045810701fa03841e484470b22143c3e0808510ee040c44a80cf29fe1292045c017035601342e3803f01aa572cb29812d00ea0dd41e1808d0b52015c2f1850f011e04d409982d901164a8490587d5010a1cec4388877019e14ec44a91b70a12136c09c846105d2129c3d9868d0695023e08d84470b221d142064075807e013406a80170356572cb29812d020204dc08d84470b22057202bc053015e0fdc055403d827a00f4029c3ed07d2028a024c013009a012403a805303cd00f601e80a9020e02e4085403d827a01e40c3837510e6015c420811b0079014e0e885e30b82132c0478053002e594cbb0804d002646440d595cb01aa00fc8b9933d0a9e15d40ca812d0f1a126a047c013009a031c05681ed07460e84a9281a680eb004c312804c80d302740654049802601342db8529009201a41f0806303da0514aa0810c80d3142c00b81ab007e013406a95cb2ca61484096808d00f204f40348103019e1b2c2b6807480d301a4042c7f310ee1fc48b7841b07da021203ac0170356013406a965300f2004c23b84f103fe0e840f696ab05ca01d2024c04d01aa005cb2985290b6e004c9e296ad028a15b4024806387c24692024c1ab00f20b9404e807480270124202804d01aa00fc00b838d0025015e09e8069082a21cc43a88411016365c01ec1350a8a034a009c057009210242028017007e018c0098093264a0eb41d08115009a035401e819d03363cec03dc14d010100f60ce82e502c206ac01e808d09261c647a940578092005c026803f00c6024c02b80930092101400b804d01aa067401f838d00c6004c992807a80af004c99284050812574c08a80d5030602b40fd920d009e06ac01e808d02aa0e340cd819d0e2e3cea024c0172ca6012400b803f00c6013406a80df012e043c0b681428093039c02b8049009a03542f1813f2eca126c34d869d011e06a42648509229a039438b819b041d04fe00b80e7009204fc0a681730a1e3d920bacd9f035505ce02680d501ce012402b8017027e002c01f804f02aa03940cd81730922094c786870b09b63da20b9c0e700ae01247944155a36e0e340ce8f9f1f3a124424f8f48827f178c278917281970e340ce80ca827b02bc09b80b901b100f604b810f028600f40aa8c7507861d14241412d812e043c0a18d9f0131039e00b803f00c6574c09e4063809a178c09f812d028a171c0738d16809b558c026806303de0822049c0172ca5))) (q (ReplayFast.packedGroup 6 0x1b40574031a9860752015c08d0141009e0bd800302c9002ea98802a8007488402c800b040a01e400180270356081402b8013002f017c1aa80328007002c00b852f066e004c018820500ae0364057824b00be072c04980bd11fa1af44068813286e2194421872904ee191c0218747000620f447d403180be002c06c820500ae03c4057400b8016005c018803b00aa009c0d58017080a179cabd824100ae017c06280330dce4d8c1ba81511022203c4058873018606bc0c3851701ea03ec05c400b802e01540138405024604042f382411f86017c06280cf01b651b405b86e704ca204c0c087f30016142c28b80e6801702e409e86a108a2242c00595e11ef9009e01380170062053400281f6804f005c01f8031029a023c02f8383004e5f7c02b80b102ee101472d880d101e211c43980410f8202bc06c821101d5010672d880f10e6204c421805701fa02ac051809f082a0e440754027804e005e02c80158066005400b8041008a004c09b805f2ac600ec23381bc802b005c022804b027600540998d250026017a025c017002a05d40b680ec80830054022803f002e0104102804b028e04e46cf80f88097052c093887105b25de44928133266a0212020c017008a005409b80ab02a6048c07b8084802f012c058803f008a005400b80fd0202057c04b87c0802f00fc01c804b00be005c09b804102a5005e025803f0072017c0588045002a020cb9d813900ca005a025c03f007201ec0258005020101ee0028136809700fc01c804a808b00fc02280df00be005403d816b026604dc0838d25027602c4086407b8066012eb9d805e808b011401c80b30245011601c8045025601b40844045802a01145b8817d1b3e0292022c06d03550056ae5953d00760114025814d244201ec01f805f002a0b4c8e5807d03c201bc014407d82be04e409781652ea257d203dc03f0291012e00a82d3008a012c0074015ab9e0052022c40101121f246c2932f07b611c404c80ca802b011400a80b10356023404e8f2e802b572c01f80452a7a00ec00a804b029a02b402f807b00fa01bc0de813880fb572c01f953d0076053c0c4881a80f72dc40de812a8097572c01f953d007606ac0368b7102561d14aa3811b0226229a00ad221008a54f401d95cb2d36040409b812902a6175404580150d5a048a022d53d0076572c022813116e204ec0a680b1015a017c09c803f2b2a041c40d806f101e04dcaa694bb01a50116074813502cd00d60c881a5071a4022012c7c901124eea00ec09d00f63c9a009c0d5002600d400e85c5004900d600980d500cd004e0098dc3007d004e0d580130096033406a80350089004e0d580d5006a004c06a800f00520f0c00c809b2b96001c25480b501a200ec2af806080270354007801300fa030405f81fc80fb06ac06a809b00c2572c05a800680270354009915f01ba004c03e850b26f501f603e8519209901f68af80d5243101160228f2480974acc046401381aa00d40d5809b01c20f840f581e50b4a003c2e38115040a004c01d95cb00ae01f443a880b01c605440ad86e7080a012c220813881c72a2c0d940e181aa06ac04d8205023e003a06ec2052f61033606680731a065ad495640cd8bba4e3c373807107425aea062c0c500bd03260468f2480a717ec1ce4005800a017c9108fc301ca014cb7c81ab1a4600ca002d2210342017c01f8007005234940d5800502d1031608b8032818704d404681b481770224a5c405981120ada017c02f00b2048a05ccfed018e3e22059c00f00da006a03ec3c9082901debef80c900ea1c647ca4067807e00e202cc02f02a60dc4080405186e20062025c03f02bd00f6a76807c806b081409f819b0bba5fe401a8c070f9600f402c9678806b012c01d803503365ec416c803703b62c0c09f97f9270a16140de881117b6229411596da809700d40cd97b105b200dc0ed8b03027e5fe4169804b180e4e1440b892306a6063201ac037006a0142025c18b236e17740e885c329820eec342877d01ba1f8cbe44035827e5fe40cd85dd006a04d42c2851b255e301a01ac19b006e5ec40ed8b09027e5fe42ee8405006a1f2c606803d0096081c06785d3033602dcb6988130fe603fc09e80c31a0a301a025c19b027e5fe401e80372f62076c584815100960c14404403d85a6021c07a80fb01de023428d803d018a3dea025c19b006e5ec40ed8b0907aa04fcbfc80b90362301c08b805517d900de01b8517016500f63508db909fa00f201bc0e305a600dc0ce80cd20be02ec08c4037806e02cc16980e0806f038c05982d303365ec43e586a1006e019c2a3821f071a1d2c1ee82f303d2002c025807681c702c495980b2819b02c406640378d4236e43e584450f3e0cb401b814081775d0c07982c91f7502ce09e80b301c602ec0d5808d1e59033601f838c8177146405981ab011a0334071803f0175046682f80fb1e4d033605981ab019a038c04687cb1e69038e059809c819b02c40ce40c58f961a84485800b03e6181c6c140b381664ac405840b38a3202c2048c091001102c60c780058336001405891cb000e0e0c01f8039011e04fc169801b0052017c08c9713033102c601f8039019a04fc094800507060b4c8e580ab2e2620340264005816200ec002813f02a604a4b5291cb01550016058803b027e00fc01c91cb0066) (q (ReplayFast.packedGroup 5 0xc044800901220ff4a36880d0f9a5e1c028801b003206dc0314009800206ac01f803300be000c044805d00c1000600180892972000c00580090002011c00640018012002c00187cd0d0202240008f25012206b4002400d813a025403880732dcd002600180d50011002e00180890f9a0354bc38001034a064478f9007008e027404a80710a2e0512002c09d027a3cb2001c00f007e002c001803703460f2420a8873101e003403681ab00720012006c003007e003400880a5002604b2008c01f000600dc1e4800b007e068c20a8873101e004401d807f002e04ba008c003006e0f24005803f0346105400a822900be04741c680110039007e00180370792002c01f81a3082a21cc4078871124a003400a80fd02be4cd401d82b90256005e0098005acaa017a001c03f000600e40024003800602cc0d5400da442572c01f81a32a7a003402f811d0069003601b83c9001600fc0d181108017002c1f583e907ce009c8f494f5025d002e0d08003033d000604480d50016053400083b5032100060009007001605340d5800101f6023428b900e80030004005814d007603540ac400b810e02ec0d582bf011900060439497002e06ac0a1800d003e108c0dd814d0b8a490c0a185f9292e0494a98800b23760f6c0e78f152bb20004035401f802e06ac043814d0b8a490c0a1800d031e17e48dd9497009e002c91194952a620f6c0e781c70242029c78a800100a613b410584250215005e91c8515011900360a6837f2615002600d8007800e003400494b8801b002428c8007016200fc01c807500be003428b850b0ace013405b8017019e204c372825100921fcc1d0810503b2021c8248081134d002600482df0a32022400380b1001a142c01f803900be005e2b380d700d205bc08680ae801314640448017000f007c003800901120b92004c519003e001c0488517013a008a003c01f0a32002428c800d0042001a011c0c90355008628c801f035600fc28b850b0bae00ac0cd8029079e0084168801880430ba41b8810e803f14640d5801f018a00fc28b808d013a3c64063805b1e11007e8c78519035600fc0068015003e00bc010806d007602ac0a989a90201007e0d58517011a007c01187192cf1008e01e9686801b472c00640178162019c03b400d8a32010c01f850b004a10441f5802300be48840478017035654f401d803103920db40064031815201bc0b24023804a104401f80230062035c0204031804a104401f80230a2e142c01881aa804b00fc28b850b008a0094057803901ae048c018c08d02061fbc8b58030808b5a6c02f850b0a6202ba020c04102e1010eb4d819a8083) (ReplayFast.packedGroup 2 0x180050f960002002c6050001000e28c8001800600041c7800500020814048400580060224a5c80088003000c04494b90036000402f80030356002c208808907b21f3421783e5006651b4406916b22fa00b400381ad011a0012005c00100be00fc0d58033079a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37804 : (runProg 6 (evenMask 217) (s37804,get4 s37804 0) p37804).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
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
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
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
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 39] [12] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h38 h46 h56 h62 h64 h80 h84 h102 h103 h108 h120 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s37804 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3422,(R Z7256 u64 64),(R u1 Z3 1)⟩,⟨(R Z772 u80 80),Z4422,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1583 93),(R (R Z5358 u20 20) u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z6318 u16 16) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z129 65),Z3633,(R (R Z7455 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z1132,(R (R Z4938 u20 20) u84 84),Z1132,Z1132⟩,⟨Z1821,Z5535,Z1821,Z1821⟩,⟨(R u113 Z2613 113),(R Z6466 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3848,(R Z7667 u108 108),(R (R u8 Z377 8) u16 16)⟩,⟨Z1316,(R (R Z5073 u20 20) u84 84),Z1316,Z1316⟩,⟨(R u103 Z2025 103),Z5906,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u120 Z2874 120),Z6680,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z550,Z4198,Z550,Z550⟩,⟨(R u124 Z1446 124),Z5212,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2243,Z6096,Z2243,Z2243⟩,⟨Z3051,(R (R Z6933 u16 16) u80 80),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3465,(R Z7370 u108 108),(R u65 Z26 65)⟩,⟨(R Z907 u20 20),Z4511,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1637,(R (R Z5411 u20 20) u84 84),Z1637,Z1637⟩,⟨(R u113 Z2509 113),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3707,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R u1 Z195 1)⟩,⟨Z1154,Z4961,Z1154,Z1154⟩,⟨Z1837,Z5592,Z1837,Z1837⟩,⟨(R u124 (R u120 Z2671 120) 124),Z6528,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z481,Z3878,Z7742,Z481⟩,⟨Z1347,Z5096,Z1347,Z1347⟩,⟨(R u109 Z2110 109),Z5984,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2890 120),Z6767,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z573,(R (R Z4256 u20 20) u84 84),Z573,Z573⟩,⟨(R u93 Z1484 93),Z5246,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2310 45),Z6150,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R Z7008 u64 64),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3528,(R (R Z7419 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R Z984 u84 84),Z4669,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5444,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2528 49),Z6384,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z290,Z3756,(R Z7530 u64 64),Z290⟩,⟨Z1190,Z4991,Z1190,Z1190⟩,⟨(R Z1868 u108 108),Z5642,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u120 Z2773 120),Z6569,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z504,Z4066,(R Z7801 u108 108),Z504⟩,⟨Z1370,Z5128,Z1370,Z1370⟩,⟨(R Z2162 u46 46),Z6022,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u62 Z2963 62),Z6821,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4296 u20 20) u84 84),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1500,Z5297,Z1500,Z1500⟩,⟨(R u109 Z2328 109),Z6202,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3261,(R (R (R Z7075 u16 16) u80 80) u108 108),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3582,(R (R (R Z7437 u16 16) u80 80) u108 108),(R u1 Z91 1)⟩,⟨Z1101,Z4914,Z1101,Z1101⟩,⟨Z1765,Z5498,Z1765,Z1765⟩,⟨Z2575,Z6426,Z2575,Z2575⟩⟩,⟨⟨(R u103 Z344 103),Z3795,Z7639,(R u103 Z344 103)⟩,⟨(R u120 Z1236 120),Z5037,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R (R u38 Z1948 38) u46 46),Z5712,(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R u120 (R u103 Z2821 103) 120),Z6610,(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨Z530,Z4123,Z530,Z530⟩,⟨Z1407,Z5182,Z1407,Z1407⟩,⟨Z2199,Z6058,Z2199,Z2199⟩,⟨(R Z3020 u60 60),Z6850,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z714,Z4350,Z714,Z714⟩,⟨(R u93 Z1534 93),(R (R Z5330 u20 20) u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2420 109),(R (R Z6293 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3333,Z7176,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3433,(R (R Z7296 u16 16) u80 80),(R u1 Z10 1)⟩,⟨Z830,Z4447,Z830,Z830⟩,⟨(R u93 Z1593 93),(R (R Z5367 u20 20) u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2490 49),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u8 Z146 8),Z3642,(R (R (R Z7461 u16 16) u80 80) u108 108),(R u8 Z146 8)⟩,⟨Z1137,(R (R Z4942 u20 20) u84 84),Z1137,Z1137⟩,⟨Z1825,Z5544,Z1825,Z1825⟩,⟨(R u113 Z2617 113),Z6476,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3854,(R (R Z7672 u64 64) u108 108),(R u1 Z414 1)⟩,⟨Z1322,(R (R Z5077 u20 20) u84 84),Z1322,Z1322⟩,⟨(R u103 Z2029 103),Z5956,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u120 Z2878 120),(R (R Z6716 u16 16) u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z556,Z4207,Z556,Z556⟩,⟨(R u124 Z1455 124),Z5221,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2249,(R (R Z6112 u16 16) u80 80),Z2249,Z2249⟩,⟨(R u124 Z3083 124),(R (R Z6938 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3493,(R (R Z7399 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z928,Z4529,Z928,Z928⟩,⟨(R Z1653 u80 80),Z5424,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2514 113),Z6352,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3716,(R (R Z7481 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1161,Z4968,Z1161,Z1161⟩,⟨Z1844,Z5601,Z1844,Z1844⟩,⟨(R u113 Z2708 113),Z6540,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z489,Z3882,(R Z7762 u64 64),Z489⟩,⟨Z1353,Z5103,Z1353,Z1353⟩,⟨(R u109 Z2122 109),Z5992,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2902 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z580,(R (R Z4262 u20 20) u84 84),Z580,Z580⟩,⟨(R u93 Z1488 93),Z5253,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2315 109),Z6160,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R Z7015 u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3540,(R (R Z7424 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z1042,Z4676,Z1042,Z1042⟩,⟨(R u38 Z1729 38),Z5453,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u49 Z2532 49),Z6396,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3761,Z7568,(R (R Z297 u72 72) u102 102)⟩,⟨Z1196,Z4997,Z1196,Z1196⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5657,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2805,(R Z6576 u108 108),Z2805,Z2805⟩⟩,⟨⟨Z508,Z4075,(R (R Z7831 u64 64) u108 108),Z508⟩,⟨Z1381,Z5137,Z1381,Z1381⟩,⟨Z2180,Z6030,Z2180,Z2180⟩,⟨(R u124 Z2975 124),Z6829,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4315,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5313 u20 20) u84 84),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R (R Z2381 u102 102) u126 126),Z6228,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨(R u120 Z3299 120),(R (R Z7080 u16 16) u80 80),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3594,(R (R Z7442 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z1108,(R (R Z4921 u20 20) u84 84),Z1108,Z1108⟩,⟨Z1789,Z5511,Z1789,Z1789⟩,⟨(R u49 Z2579 49),Z6434,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3818,(R Z7645 u108 108),(R u8 Z354 8)⟩,⟨(R u29 Z1255 29),Z5050,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2006 103),Z5737,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2828,Z6620,Z2828,Z2828⟩⟩,⟨⟨Z535,Z4143,Z535,Z535⟩,⟨Z1411,(R (R Z5195 u20 20) u84 84),Z1411,Z1411⟩,⟨Z2212,Z6068,Z2212,Z2212⟩,⟨(R Z3024 u60 60),Z6858,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R Z720 u80 80),Z4367,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z5339 u20 20) u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2424 109),(R (R Z6300 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3352,(R (R Z7192 u16 16) u80 80),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3454,(R (R (R Z7300 u16 16) u80 80) u108 108),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4469,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1606,(R (R Z5376 u20 20) u84 84),Z1606,Z1606⟩,⟨(R u49 Z2496 49),(R (R Z6332 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z176,Z3649,(R (R Z7465 u16 16) u80 80),Z176⟩,⟨Z1144,(R (R Z4951 u20 20) u84 84),Z1144,Z1144⟩,⟨Z1829,Z5566,Z1829,Z1829⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z6489 u64 64),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z447 65),Z3861,Z7688,(R u65 Z447 65)⟩,⟨Z1330,(R (R Z5083 u20 20) u84 84),Z1330,Z1330⟩,⟨(R u38 (R u8 Z2045 8) 38),Z5964,(R u38 (R u8 Z2045 8) 38),(R u38 (R u8 Z2045 8) 38)⟩,⟨(R u120 Z2882 120),Z6736,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z561,Z4230,Z561,Z561⟩,⟨(R u29 Z1469 29),Z5229,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2257,Z6122,Z2257,Z2257⟩,⟨(R u124 Z3091 124),(R (R Z6943 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨Z35,Z3500,(R (R (R Z7404 u16 16) u80 80) u108 108),Z35⟩,⟨(R Z933 u84 84),Z4536,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1657 u80 80),Z5431,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2519 113),Z6360,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z247,Z3725,(R (R Z7486 u16 16) u80 80),Z247⟩,⟨Z1172,Z4974,Z1172,Z1172⟩,⟨Z1850,Z5610,Z1850,Z1850⟩,⟨(R u62 (R u38 Z2742 38) 62),Z6548,(R u62 (R u38 Z2742 38) 62),(R u62 (R u38 Z2742 38) 62)⟩⟩,⟨⟨Z496,Z3927,Z7770,Z496⟩,⟨Z1357,Z5109,Z1357,Z1357⟩,⟨Z2150,Z6000,Z2150,Z2150⟩,⟨(R u113 Z2928 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4274 u20 20) u84 84),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1492 93),Z5262,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2319 109),(R (R Z6176 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3211,(R (R Z7038 u16 16) u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3564,(R (R Z7428 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u93 Z1070 93),Z4904,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1753,Z5459,Z1753,Z1753⟩,⟨(R u113 Z2552 113),Z6410,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z302 8),Z3765,(R Z7596 u64 64),(R u8 Z302 8)⟩,⟨Z1200,Z5006,Z1200,Z1200⟩,⟨(R u38 Z1930 38),Z5671,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R (R Z2812 u39 39) u56 56),Z6586,(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨Z512,Z4098,Z512,Z512⟩,⟨Z1388,Z5143,Z1388,Z1388⟩,⟨(R Z2185 u108 108),(R (R Z6042 u16 16) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z2988 124),Z6833,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4321,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1508 29),(R (R Z5317 u20 20) u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2386 45),Z6240,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u120 Z3310 120),(R Z7111 u108 108),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3614,(R (R (R Z7446 u16 16) u80 80) u108 108),(R u65 Z115 65)⟩,⟨Z1117,Z4925,Z1117,Z1117⟩,⟨(R u103 Z1798 103),Z5520,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2589 49),(R Z6445 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u8 Z360 8),Z3823,(R Z7659 u64 64),(R u8 Z360 8)⟩,⟨(R u93 Z1286 93),Z5060,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2010 103),Z5769,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u103 Z2833 103),(R Z6636 u108 108),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z541,Z4167,Z541,Z541⟩,⟨Z1416,(R (R Z5201 u20 20) u84 84),Z1416,Z1416⟩,⟨Z2232,Z6078,Z2232,Z2232⟩,⟨(R u124 Z3030 124),(R Z6877 u64 64),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z745 u16 16),Z4377,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1565 29),(R (R Z5345 u20 20) u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R Z6308 u16 16) u80 80),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3393,(R (R Z7196 u16 16) u80 80),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3460,Z7324,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4491,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5398 u20 20) u84 84),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),(R (R Z6340 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3672,(R (R (R Z7469 u16 16) u80 80) u108 108),(R (R Z190 u72 72) u84 84)⟩,⟨Z1148,Z4955,Z1148,Z1148⟩,⟨Z1833,Z5576,Z1833,Z1833⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6502,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z472,Z3874,(R Z7711 u64 64),Z472⟩,⟨Z1341,Z5090,Z1341,Z1341⟩,⟨(R u120 (R u103 Z2064 103) 120),Z5974,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R u120 Z2886 120),(R (R Z6749 u16 16) u80 80),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z565,Z4236,Z565,Z565⟩,⟨(R u29 Z1474 29),Z5237,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2302 45),Z6138,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z3100 124),(R Z6975 u108 108),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3519,(R (R Z7411 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z960 u20 20),Z4587,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5437,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),Z6368,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u38 (R u8 Z263 8) 38),Z3733,(R Z7500 u64 64),(R u38 (R u8 Z263 8) 38)⟩,⟨Z1180,Z4984,Z1180,Z1180⟩,⟨Z1857,Z5632,Z1857,Z1857⟩,⟨(R u62 Z2752 62),Z6556,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z500,(R (R Z4058 u20 20) u84 84),(R Z7790 u64 64),Z500⟩,⟨Z1362,Z5117,Z1362,Z1362⟩,⟨(R Z2157 u46 46),Z6014,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2942,(R Z6817 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z593,(R (R Z4287 u20 20) u84 84),Z593,Z593⟩,⟨(R u93 Z1496 93),Z5271,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2323 109),Z6188,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3237 u61 61),(R (R Z7070 u16 16) u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3574,(R (R Z7432 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R u93 Z1083 93),Z4908,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1760 u102 102),Z5472,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2556 113),Z6417,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z340,Z3773,(R Z7614 u108 108),Z340⟩,⟨(R u8 Z1209 8),Z5015,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u38 Z1940 38),Z5697,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u120 Z2817 120),(R Z6600 u64 64),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z519,Z4103,Z519,Z519⟩,⟨Z1396,Z5156,Z1396,Z1396⟩,⟨Z2189,Z6050,Z2189,Z2189⟩,⟨Z3012,Z6842,Z3012,Z3012⟩⟩,⟨⟨(R Z692 u16 16),Z4331,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1528 93),(R (R Z5326 u20 20) u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2409 109),(R Z6268 u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3325,(R Z7136 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3618,(R (R Z7451 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z1121,Z4931,Z1121,Z1121⟩,⟨Z1815,Z5526,Z1815,Z1815⟩,⟨(R u113 Z2603 113),Z6456,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z369 8),Z3841,Z7663,(R u8 Z369 8)⟩,⟨Z1304,Z5066,Z1304,Z1304⟩,⟨(R u103 Z2016 103),Z5838,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u120 Z2870 120),(R (R Z6652 u64 64) u108 108),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z545,(R (R Z4191 u20 20) u84 84),Z545,Z545⟩,⟨Z1440,Z5208,Z1440,Z1440⟩,⟨(R Z2238 u108 108),Z6086,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3034 124),Z6889,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z750,Z4402,Z750,Z750⟩,⟨(R u29 Z1569 29),(R (R Z5352 u20 20) u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2469,(R (R Z6313 u16 16) u80 80),Z2469,Z2469⟩,⟨Z3412,(R Z7208 u108 108),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3425,(R (R Z7277 u64 64) u108 108),(R u1 Z5 1)⟩,⟨(R Z773 u80 80),Z4427,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z5362 u20 20) u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2485 u80 80),(R (R Z6320 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u65 Z130 65),Z3637,(R (R Z7458 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z1133,(R (R Z4939 u20 20) u84 84),Z1133,Z1133⟩,⟨Z1822,Z5536,Z1822,Z1822⟩,⟨(R u113 Z2614 113),(R Z6468 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3850,(R Z7668 u108 108),(R (R u8 Z378 8) u16 16)⟩,⟨Z1317,(R (R Z5074 u20 20) u84 84),Z1317,Z1317⟩,⟨(R u103 Z2026 103),Z5938,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u120 Z2875 120),Z6692,(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨Z551,Z4202,Z551,Z551⟩,⟨(R u124 Z1449 124),Z5215,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2244,(R Z6098 u64 64),Z2244,Z2244⟩,⟨(R u124 Z3079 124),(R (R Z6934 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3467,Z7371,(R u65 Z27 65)⟩,⟨Z908,Z4515,Z908,Z908⟩,⟨Z1639,Z5418,Z1639,Z1639⟩,⟨(R u113 Z2510 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3708,(R (R Z7476 u16 16) u80 80),(R u1 Z206 1)⟩,⟨Z1155,Z4965,Z1155,Z1155⟩,⟨Z1838,Z5593,Z1838,Z1838⟩,⟨Z2681,Z6534,Z2681,Z2681⟩⟩,⟨⟨Z483,Z3879,(R Z7747 u64 64),Z483⟩,⟨Z1348,Z5097,Z1348,Z1348⟩,⟨(R u109 Z2115 109),Z5986,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2891 120),(R Z6778 u64 64),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z574,(R (R Z4258 u20 20) u84 84),Z574,Z574⟩,⟨(R u93 Z1485 93),Z5247,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z6152,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7009 u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3531,(R (R Z7421 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z985 u84 84),Z4671,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5447,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2529 49),Z6386,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3758,(R Z7538 u64 64),(R Z294 u72 72)⟩,⟨Z1191,Z4992,Z1191,Z1191⟩,⟨(R Z1869 u108 108),Z5646,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2785 u102 102) u126 126),Z6570,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z505,Z4070,(R (R Z7802 u64 64) u108 108),Z505⟩,⟨Z1374,Z5131,Z1374,Z1374⟩,⟨Z2170,Z6024,Z2170,Z2170⟩,⟨(R u62 Z2964 62),(R Z6822 u108 108),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4310 u20 20) u84 84),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1501 29),Z5298,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2356 109),(R Z6208 u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3263,(R (R Z7076 u16 16) u80 80),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3585,(R (R Z7438 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z1102,Z4915,Z1102,Z1102⟩,⟨(R Z1786 u39 39),Z5502,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2576 49),Z6428,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3797,(R Z7642 u64 64),(R u103 Z345 103)⟩,⟨(R u120 Z1242 120),Z5041,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R (R u38 Z1949 38) u46 46),Z5716,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u120 Z2822 120),Z6612,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z531,(R (R Z4126 u20 20) u84 84),Z531,Z531⟩,⟨Z1408,Z5186,Z1408,Z1408⟩,⟨Z2205,Z6062,Z2205,Z2205⟩,⟨(R Z3021 u60 60),(R Z6855 u64 64),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z715,Z4351,Z715,Z715⟩,⟨(R Z1552 u126 126),(R (R Z5333 u20 20) u84 84),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2421 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3337,(R (R Z7188 u16 16) u80 80),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3434,(R (R Z7297 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4451,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1594 93),(R (R Z5368 u20 20) u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2492 49),(R (R Z6326 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u8 Z148 8),Z3644,(R (R Z7462 u16 16) u80 80),(R u8 Z148 8)⟩,⟨Z1140,(R (R Z4945 u20 20) u84 84),Z1140,Z1140⟩,⟨Z1826,Z5545,Z1826,Z1826⟩,⟨Z2626,Z6478,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z434 65),Z3855,(R Z7684 u64 64),(R u65 Z434 65)⟩,⟨Z1323,(R (R Z5078 u20 20) u84 84),Z1323,Z1323⟩,⟨Z2030,Z5958,Z2030,Z2030⟩,⟨(R u120 Z2879 120),Z6719,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z557,Z4211,Z557,Z557⟩,⟨(R u124 Z1458 124),Z5224,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2251,Z6116,Z2251,Z2251⟩,⟨(R u124 Z3085 124),(R (R (R Z6939 u16 16) u80 80) u108 108),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3495,(R (R Z7400 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z930 u84 84),Z4531,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1654,Z5425,Z1654,Z1654⟩,⟨(R u113 Z2515 113),Z6354,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3718,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z232 65)⟩,⟨Z1165,Z4969,Z1165,Z1165⟩,⟨Z1845,Z5602,Z1845,Z1845⟩,⟨(R u113 Z2720 113),(R Z6542 u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z491,Z3883,(R Z7765 u64 64),Z491⟩,⟨Z1354,Z5104,Z1354,Z1354⟩,⟨(R u109 Z2128 109),Z5994,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2916 u61 61),(R (R Z6784 u16 16) u80 80),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z581,(R (R Z4266 u20 20) u84 84),Z581,Z581⟩,⟨(R u93 Z1489 93),Z5257,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2316 109),Z6172,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R Z7021 u64 64) u108 108),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3553,(R (R Z7425 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u29 Z1044 29),Z4690,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u38 Z1730 38),Z5454,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2549 113),Z6401,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3762,Z7570,(R Z298 u102 102)⟩,⟨Z1197,Z5001,Z1197,Z1197⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5658,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2808 u39 39) u56 56),Z6580,(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨Z509,Z4079,(R Z7847 u64 64),Z509⟩,⟨Z1382,Z5138,Z1382,Z1382⟩,⟨Z2182,Z6034,Z2182,Z2182⟩,⟨(R u124 Z2976 124),Z6830,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4316,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1505 29),(R (R Z5314 u20 20) u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2382,(R (R Z6233 u16 16) u80 80),Z2382,Z2382⟩,⟨(R u124 (R u120 Z3307 120) 124),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3595,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u1 Z102 1)⟩,⟨Z1111,Z4922,Z1111,Z1111⟩,⟨(R Z1791 u39 39),Z5514,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2586 49),Z6436,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u8 Z356 8),Z3820,(R Z7651 u64 64),(R u8 Z356 8)⟩,⟨(R u29 Z1267 29),(R (R Z5057 u20 20) u84 84),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2007 103),Z5738,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u103 Z2829 103),Z6624,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z536,Z4147,Z536,Z536⟩,⟨Z1412,(R (R Z5196 u20 20) u84 84),Z1412,Z1412⟩,⟨Z2229,Z6070,Z2229,Z2229⟩,⟨(R u124 Z3026 124),(R Z6862 u64 64),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z721 u80 80),Z4370,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1556 29),(R (R Z5340 u20 20) u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2435,(R (R Z6302 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3357,(R (R Z7193 u16 16) u80 80),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3455,(R (R Z7301 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4471,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1611,(R (R Z5377 u20 20) u84 84),Z1611,Z1611⟩,⟨(R u49 Z2497 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z182,Z3651,(R (R Z7466 u16 16) u80 80),Z182⟩,⟨Z1145,Z4952,Z1145,Z1145⟩,⟨Z1830,Z5567,Z1830,Z1830⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6492 u64 64),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z455,Z3866,Z7691,Z455⟩,⟨Z1332,(R (R Z5087 u20 20) u84 84),Z1332,Z1332⟩,⟨(R u8 Z2048 8),Z5968,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u120 Z2883 120),Z6740,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z562,Z4231,Z562,Z562⟩,⟨(R u29 Z1470 29),Z5230,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2260,Z6130,Z2260,Z2260⟩,⟨(R u124 Z3093 124),(R (R Z6944 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3505,(R (R Z7408 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z934,Z4551,Z934,Z934⟩,⟨(R Z1658 u80 80),Z5432,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2521 113),Z6362,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u38 Z256 38),Z3726,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u38 Z256 38)⟩,⟨Z1175,Z4978,Z1175,Z1175⟩,⟨Z1851,Z5611,Z1851,Z1851⟩,⟨(R u62 Z2743 62),Z6550,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z497,Z4051,(R Z7775 u64 64),Z497⟩,⟨Z1358,Z5110,Z1358,Z1358⟩,⟨Z2151,(R Z6004 u108 108),Z2151,Z2151⟩,⟨(R u113 Z2933 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4275 u20 20) u84 84),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1493 93),Z5263,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2320 109),Z6180,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7053 u16 16) u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3566,(R (R Z7429 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u93 Z1076 93),(R (R Z4905 u20 20) u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1754,Z5463,Z1754,Z1754⟩,⟨(R u113 Z2553 113),Z6412,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z305 8),Z3767,(R Z7605 u108 108),(R u8 Z305 8)⟩,⟨Z1201,Z5007,Z1201,Z1201⟩,⟨(R u38 Z1934 38),Z5688,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2813 u39 39),Z6588,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z513,Z4099,Z513,Z513⟩,⟨Z1391,Z5147,Z1391,Z1391⟩,⟨(R Z2186 u108 108),(R (R Z6044 u16 16) u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z2997 u126 126),(R Z6838 u64 64),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4322,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5320 u20 20) u84 84),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2394 45),Z6248,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3318,(R Z7117 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3615,(R (R Z7447 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z1118,Z4926,Z1118,Z1118⟩,⟨Z1800,Z5521,Z1800,Z1800⟩,⟨(R u49 Z2590 49),Z6449,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z363 8),Z3824,(R Z7660 u108 108),(R u8 Z363 8)⟩,⟨(R u93 Z1287 93),Z5061,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2012 103),Z5773,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u120 Z2867 120),(R Z6640 u108 108),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z542,Z4171,Z542,Z542⟩,⟨Z1419,(R (R Z5202 u20 20) u84 84),Z1419,Z1419⟩,⟨Z2235,Z6080,Z2235,Z2235⟩,⟨(R u124 Z3031 124),(R Z6880 u64 64),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z746 u16 16),Z4381,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1566 29),(R (R Z5346 u20 20) u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R Z6309 u16 16) u80 80),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3395,(R (R Z7199 u16 16) u80 80),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3462,(R Z7331 u64 64),(R u65 Z23 65)⟩,⟨Z883,Z4494,Z883,Z883⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5402 u20 20) u84 84),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),(R (R Z6341 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3674,(R (R (R Z7470 u16 16) u80 80) u108 108),(R Z191 u84 84)⟩,⟨Z1149,Z4956,Z1149,Z1149⟩,⟨Z1834,Z5580,Z1834,Z1834⟩,⟨(R u124 (R u120 Z2659 120) 124),(R Z6508 u108 108),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z475,Z3875,(R Z7734 u108 108),Z475⟩,⟨Z1343,Z5091,Z1343,Z1343⟩,⟨(R u120 Z2073 120),Z5976,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2887 120),Z6752,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z567,Z4250,Z567,Z567⟩,⟨(R u29 Z1475 29),Z5240,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2303 45),(R Z6142 u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R Z6981 u64 64),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3521,(R (R Z7412 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z979,Z4651,Z979,Z979⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5438,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2525 49),(R Z6376 u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u38 Z265 38),Z3735,(R Z7505 u108 108),(R u38 Z265 38)⟩,⟨Z1181,Z4985,Z1181,Z1181⟩,⟨Z1860,Z5633,Z1860,Z1860⟩,⟨(R u38 Z2753 38),Z6560,(R u38 Z2753 38),(R u38 Z2753 38)⟩⟩,⟨⟨Z501,(R (R Z4059 u20 20) u84 84),(R Z7797 u108 108),Z501⟩,⟨Z1364,Z5122,Z1364,Z1364⟩,⟨(R Z2158 u46 46),Z6016,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z2946,Z6818,Z2946,Z2946⟩⟩,⟨⟨Z594,(R (R Z4290 u20 20) u84 84),Z594,Z594⟩,⟨(R u93 Z1497 93),Z5276,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2324 109),Z6192,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3258,(R (R Z7071 u16 16) u80 80),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z88,Z3575,(R (R (R Z7433 u16 16) u64 64) u80 80),Z88⟩,⟨Z1091,Z4909,Z1091,Z1091⟩,⟨(R Z1761 u102 102),Z5489,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2557 113),Z6418,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3774,(R (R Z7617 u64 64) u108 108),(R u103 Z341 103)⟩,⟨(R u8 Z1215 8),Z5016,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u38 Z1943 38),Z5701,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u120 Z2818 120),(R Z6602 u108 108),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z522,Z4117,Z522,Z522⟩,⟨Z1400,Z5173,Z1400,Z1400⟩,⟨Z2193,Z6052,Z2193,Z2193⟩,⟨Z3016,(R Z6847 u64 64),Z3016,Z3016⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4332,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u93 Z1529 93),(R (R Z5327 u20 20) u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6276,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3326,(R Z7145 u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3619,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z126 65)⟩,⟨Z1122,Z4932,Z1122,Z1122⟩,⟨Z1818,Z5527,Z1818,Z1818⟩,⟨(R u113 Z2604 113),Z6460,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z372 8),Z3842,Z7664,(R u8 Z372 8)⟩,⟨Z1307,Z5067,Z1307,Z1307⟩,⟨(R u103 Z2021 103),Z5842,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u120 Z2871 120),Z6656,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z546,(R (R Z4192 u20 20) u84 84),Z546,Z546⟩,⟨Z1442,Z5209,Z1442,Z1442⟩,⟨(R Z2239 u108 108),Z6088,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3035 124),Z6893,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z767,Z4404,Z767,Z767⟩,⟨(R u93 Z1580 93),(R (R Z5353 u20 20) u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2475,(R (R Z6314 u16 16) u80 80),Z2475,Z2475⟩,⟨Z3413,Z7209,Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3428,(R Z7291 u64 64),(R u1 Z7 1)⟩,⟨(R Z774 u80 80),Z4431,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1591 93),(R (R Z5363 u20 20) u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R (R Z6321 u16 16) u80 80) u108 108),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z139,Z3639,(R (R Z7459 u16 16) u80 80),Z139⟩,⟨Z1134,(R (R Z4940 u20 20) u84 84),Z1134,Z1134⟩,⟨Z1823,Z5537,Z1823,Z1823⟩,⟨(R u113 Z2615 113),Z6472,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3852,(R Z7669 u108 108),(R (R u8 Z379 8) u16 16)⟩,⟨Z1318,(R (R Z5075 u20 20) u84 84),Z1318,Z1318⟩,⟨(R u103 Z2027 103),Z5946,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u120 Z2876 120),(R Z6708 u64 64),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z554,Z4203,Z554,Z554⟩,⟨Z1451,Z5216,Z1451,Z1451⟩,⟨Z2246,Z6102,Z2246,Z2246⟩,⟨(R u124 Z3080 124),(R (R Z6935 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3488,(R Z7376 u64 64),(R u65 Z28 65)⟩,⟨Z926,Z4525,Z926,Z926⟩,⟨Z1641,Z5419,Z1641,Z1641⟩,⟨(R u113 Z2511 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3710,(R (R Z7477 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1158,Z4966,Z1158,Z1158⟩,⟨Z1840,Z5597,Z1840,Z1840⟩,⟨(R u49 Z2682 49),Z6536,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z486,Z3880,(R Z7748 u108 108),Z486⟩,⟨Z1349,Z5101,Z1349,Z1349⟩,⟨(R u109 Z2116 109),Z5988,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2892 120),(R (R Z6781 u16 16) u80 80),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z575,(R (R Z4259 u20 20) u84 84),Z575,Z575⟩,⟨(R u93 Z1486 93),Z5248,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2313 109),Z6154,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7010,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3533,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u1 Z45 1)⟩,⟨(R Z986 u84 84),Z4673,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1712,Z5448,Z1712,Z1712⟩,⟨(R u49 Z2530 49),Z6388,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3759,(R (R Z7551 u64 64) u108 108),(R (R Z295 u72 72) u102 102)⟩,⟨Z1193,Z4995,Z1193,Z1193⟩,⟨(R Z1870 u108 108),Z5653,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2787,Z6572,Z2787,Z2787⟩⟩,⟨⟨Z506,Z4073,(R Z7816 u64 64),Z506⟩,⟨Z1376,Z5132,Z1376,Z1376⟩,⟨Z2171,(R Z6026 u64 64),Z2171,Z2171⟩,⟨(R u62 Z2965 62),Z6823,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4311 u20 20) u84 84),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1502 29),Z5302,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2359 109),Z6216,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u124 (R u120 Z3295 120) 124),(R (R Z7077 u16 16) u80 80),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3589,(R (R Z7439 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z1105,Z4916,Z1105,Z1105⟩,⟨(R Z1787 u39 39),Z5509,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2577 49),Z6430,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3799,Z7643,(R u103 Z346 103)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5042,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R (R u38 Z1950 38) u46 46),Z5732,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R u120 (R u103 Z2823 103) 120),Z6614,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨Z533,(R (R Z4127 u20 20) u84 84),Z533,Z533⟩,⟨Z1409,(R (R Z5193 u20 20) u84 84),Z1409,Z1409⟩,⟨Z2210,Z6064,Z2210,Z2210⟩,⟨(R Z3022 u60 60),(R Z6856 u108 108),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R Z718 u80 80),Z4352,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1553,(R (R Z5334 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6296 u16 16) u80 80),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3339,(R (R Z7190 u16 16) u80 80),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3451,(R (R Z7298 u16 16) u80 80),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4466,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1595 93),(R (R Z5372 u20 20) u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2493 49),(R (R Z6328 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u8 Z159 8),Z3645,(R (R Z7463 u16 16) u80 80),(R u8 Z159 8)⟩,⟨Z1142,(R (R Z4946 u20 20) u84 84),Z1142,Z1142⟩,⟨Z1827,Z5546,Z1827,Z1827⟩,⟨Z2628,Z6484,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z441 65),Z3856,(R Z7686 u64 64),(R u65 Z441 65)⟩,⟨Z1327,(R (R Z5081 u20 20) u84 84),Z1327,Z1327⟩,⟨(R u38 Z2041 38),Z5960,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u120 Z2880 120),Z6723,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z559,Z4215,Z559,Z559⟩,⟨(R Z1460 u84 84),Z5225,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2253,Z6118,Z2253,Z2253⟩,⟨(R u124 Z3087 124),(R (R Z6940 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3496,(R (R Z7401 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z931 u84 84),Z4534,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1655 u80 80),Z5426,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2517 113),Z6356,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3719,(R (R Z7484 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1167,Z4972,Z1167,Z1167⟩,⟨Z1847,Z5603,Z1847,Z1847⟩,⟨Z2731,(R Z6544 u108 108),Z2731,Z2731⟩⟩,⟨⟨Z492,Z3885,(R Z7767 u64 64),Z492⟩,⟨Z1355,Z5105,Z1355,Z1355⟩,⟨Z2133,Z5996,Z2133,Z2133⟩,⟨(R u113 Z2921 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z585,(R (R Z4270 u20 20) u84 84),Z585,Z585⟩,⟨(R u93 Z1490 93),Z5258,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2317 109),(R (R Z6173 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z7022,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3555,(R (R Z7426 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R u29 Z1057 29),Z4691,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1736,Z5457,Z1736,Z1736⟩,⟨(R u113 Z2550 113),Z6402,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3763,(R Z7571 u108 108),(R (R Z299 u72 72) u102 102)⟩,⟨Z1198,Z5002,Z1198,Z1198⟩,⟨(R u38 Z1925 38),Z5662,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R (R Z2810 u39 39) u56 56),Z6582,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z510,Z4083,Z510,Z510⟩,⟨Z1383,Z5141,Z1383,Z1383⟩,⟨(R Z2183 u108 108),Z6036,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z2986 124),Z6831,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4318,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1506 29),(R (R Z5315 u20 20) u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2383 45),(R (R Z6236 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u124 (R u120 Z3308 120) 124),(R Z7100 u108 108),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3596,(R (R Z7444 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z1114,Z4923,Z1114,Z1114⟩,⟨(R u103 Z1796 103),Z5515,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2587 49),Z6440,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u8 Z357 8),Z3821,(R Z7653 u108 108),(R u8 Z357 8)⟩,⟨Z1278,Z5058,Z1278,Z1278⟩,⟨(R u103 Z2008 103),Z5742,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u103 Z2830 103),(R Z6626 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z537,Z4151,Z537,Z537⟩,⟨Z1413,(R (R Z5197 u20 20) u84 84),Z1413,Z1413⟩,⟨Z2230,(R Z6074 u108 108),Z2230,Z2230⟩,⟨(R u124 Z3028 124),(R Z6863 u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z722,Z4373,Z722,Z722⟩,⟨(R u29 Z1557 29),(R (R Z5341 u20 20) u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2440,(R (R Z6304 u16 16) u80 80),Z2440,Z2440⟩,⟨Z3359,(R (R Z7194 u16 16) u80 80),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3456,(R (R Z7305 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4475,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1627 u16 16),(R (R Z5381 u20 20) u84 84),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2500 49),(R (R Z6336 u16 16) u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3656,(R (R (R Z7467 u16 16) u64 64) u80 80),(R (R Z188 u72 72) u84 84)⟩,⟨Z1146,Z4953,Z1146,Z1146⟩,⟨Z1831,Z5571,Z1831,Z1831⟩,⟨(R (R Z2652 u20 20) u60 60),Z6496,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z459,Z3868,Z7699,Z459⟩,⟨Z1335,Z5088,Z1335,Z1335⟩,⟨(R u103 Z2061 103),(R (R Z5970 u16 16) u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u120 Z2884 120),(R Z6741 u108 108),(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨Z563,Z4234,Z563,Z563⟩,⟨(R u29 Z1471 29),Z5234,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2266 u60 60),Z6134,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3096 124),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3506,(R (R Z7409 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z936,Z4563,Z936,Z936⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5433,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2522,Z6364,Z2522,Z2522⟩⟩,⟨⟨(R u8 Z261 8),Z3729,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u8 Z261 8)⟩,⟨Z1177,Z4980,Z1177,Z1177⟩,⟨Z1854,Z5612,Z1854,Z1854⟩,⟨(R u38 Z2744 38),Z6552,(R u38 Z2744 38),(R u38 Z2744 38)⟩⟩,⟨⟨Z498,Z4054,(R Z7776 u108 108),Z498⟩,⟨Z1359,Z5114,Z1359,Z1359⟩,⟨Z2152,Z6008,Z2152,Z2152⟩,⟨(R u113 Z2934 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4276 u20 20) u84 84),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1494 93),Z5267,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2321 109),Z6184,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7068 u16 16) u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3570,(R (R Z7430 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u93 Z1077 93),Z4906,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1758,Z5466,Z1758,Z1758⟩,⟨(R u113 Z2554 113),Z6414,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z306 8),Z3769,Z7607,(R u8 Z306 8)⟩,⟨Z1203,Z5011,Z1203,Z1203⟩,⟨(R u38 Z1936 38),Z5692,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u120 Z2815 120),Z6592,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z517,Z4101,Z517,Z517⟩,⟨Z1394,Z5150,Z1394,Z1394⟩,⟨Z2187,Z6046,Z2187,Z2187⟩,⟨Z2999,Z6840,Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4325,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5321 u20 20) u84 84),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2395 45),Z6256,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3323,Z7120,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3616,(R (R Z7448 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z1119,Z4927,Z1119,Z1119⟩,⟨(R u103 Z1808 103),Z5522,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2591 49),Z6452,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z365 8),Z3825,Z7661,(R u8 Z365 8)⟩,⟨(R u93 Z1292 93),Z5062,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2013 103),Z5778,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u120 Z2868 120),(R Z6644 u108 108),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z543,Z4187,Z543,Z543⟩,⟨Z1425,(R (R Z5203 u20 20) u84 84),Z1425,Z1425⟩,⟨(R Z2236 u108 108),Z6082,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3032 124),(R Z6882 u64 64),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z747 u16 16),Z4393,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1567 29),(R (R Z5347 u20 20) u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z6310 u16 16) u80 80),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3397,(R (R Z7200 u16 16) u80 80),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3463,(R Z7336 u108 108),(R u65 Z24 65)⟩,⟨Z901,Z4495,Z901,Z901⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z5403 u20 20) u84 84),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3675,(R (R (R Z7471 u16 16) u80 80) u108 108),(R (R Z192 u72 72) u84 84)⟩,⟨Z1151,Z4959,Z1151,Z1151⟩,⟨Z1835,Z5587,Z1835,Z1835⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6516,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z478,Z3876,(R Z7740 u64 64),Z478⟩,⟨Z1344,Z5092,Z1344,Z1344⟩,⟨Z2083,Z5978,Z2083,Z2083⟩,⟨(R u120 Z2888 120),(R Z6763 u64 64),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z568,Z4251,Z568,Z568⟩,⟨(R u29 Z1477 29),Z5241,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2305 45),(R Z6144 u108 108),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6984,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3525,(R (R Z7415 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z980,Z4653,Z980,Z980⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5442,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2526 49),Z6378,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u38 Z267 38),Z3739,(R Z7511 u64 64),(R u38 Z267 38)⟩,⟨Z1182,Z4986,Z1182,Z1182⟩,⟨Z1863,Z5637,Z1863,Z1863⟩,⟨(R u62 (R u38 Z2754 38) 62),Z6564,(R u62 (R u38 Z2754 38) 62),(R u62 (R u38 Z2754 38) 62)⟩⟩,⟨⟨Z502,Z4062,(R Z7798 u108 108),Z502⟩,⟨Z1368,Z5126,Z1368,Z1368⟩,⟨(R Z2159 u46 46),Z6018,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u62 Z2952 62),Z6819,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z599,(R (R Z4294 u20 20) u84 84),Z599,Z599⟩,⟨(R u93 Z1498 93),Z5292,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2325 109),Z6196,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3259,(R (R Z7072 u16 16) u80 80),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3578,(R (R Z7434 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z1095,Z4910,Z1095,Z1095⟩,⟨Z1762,Z5493,Z1762,Z1762⟩,⟨(R u113 Z2558 113),Z6420,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3793,Z7635,(R u103 Z342 103)⟩,⟨Z1229,Z5020,Z1229,Z1229⟩,⟨(R (R u38 Z1945 38) u46 46),Z5710,(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R u120 (R u103 Z2819 103) 120),(R Z6604 u108 108),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨Z524,Z4118,Z524,Z524⟩,⟨Z1401,Z5177,Z1401,Z1401⟩,⟨Z2197,Z6054,Z2197,Z2197⟩,⟨Z3017,Z6848,Z3017,Z3017⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4343,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1531 93),(R (R Z5328 u20 20) u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2412 109),Z6284,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3328,(R (R Z7157 u64 64) u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,(R (R Z7453 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1124,Z4936,Z1124,Z1124⟩,⟨Z1819,Z5531,Z1819,Z1819⟩,⟨(R u113 Z2605 113),Z6462,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3843,Z7665,(R (R u8 Z374 8) u16 16)⟩,⟨Z1309,Z5068,Z1309,Z1309⟩,⟨(R u103 Z2022 103),Z5846,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u120 Z2872 120),Z6660,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z547,Z4194,Z547,Z547⟩,⟨(R u124 Z1443 124),Z5210,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2240 u108 108),Z6090,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3041,(R (R Z6902 u16 16) u80 80),Z3041,Z3041⟩⟩,⟨⟨Z768,Z4418,Z768,Z768⟩,⟨(R u93 Z1581 93),(R (R Z5356 u20 20) u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2482 u108 108),(R (R Z6316 u16 16) u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3417,Z7230,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3430,(R (R Z7295 u16 16) u80 80),(R u1 Z9 1)⟩,⟨Z776,Z4443,Z776,Z776⟩,⟨(R u93 Z1592 93),(R (R Z5366 u20 20) u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R (R Z6322 u16 16) u80 80) u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z141,Z3641,(R (R (R Z7460 u16 16) u64 64) u80 80),Z141⟩,⟨Z1135,(R (R Z4941 u20 20) u84 84),Z1135,Z1135⟩,⟨Z1824,Z5541,Z1824,Z1824⟩,⟨(R u113 Z2616 113),Z6474,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3853,(R Z7670 u108 108),(R u1 Z408 1)⟩,⟨Z1321,(R (R Z5076 u20 20) u84 84),Z1321,Z1321⟩,⟨(R u103 Z2028 103),Z5954,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u120 Z2877 120),Z6713,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z555,Z4206,Z555,Z555⟩,⟨(R u124 Z1452 124),Z5217,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2247,(R (R Z6110 u16 16) u80 80),Z2247,Z2247⟩,⟨(R u124 Z3082 124),(R (R Z6936 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3489,(R (R Z7382 u64 64) u108 108),(R u65 Z29 65)⟩,⟨Z927,Z4527,Z927,Z927⟩,⟨Z1650,Z5420,Z1650,Z1650⟩,⟨(R u113 Z2513 113),Z6350,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3715,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z226 65)⟩,⟨Z1160,Z4967,Z1160,Z1160⟩,⟨Z1841,Z5598,Z1841,Z1841⟩,⟨(R u49 Z2693 49),Z6538,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z488,Z3881,(R (R Z7753 u64 64) u108 108),Z488⟩,⟨Z1350,Z5102,Z1350,Z1350⟩,⟨(R u109 Z2121 109),Z5990,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2895 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z579,(R (R Z4260 u20 20) u84 84),Z579,Z579⟩,⟨(R u93 Z1487 93),Z5251,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2314 109),Z6156,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7011,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3536,(R (R Z7423 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z988,Z4675,Z988,Z988⟩,⟨(R u38 Z1723 38),Z5449,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2531 49),Z6392,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3760,Z7567,(R (R Z296 u72 72) u102 102)⟩,⟨Z1195,Z4996,Z1195,Z1195⟩,⟨Z1871,Z5656,Z1871,Z1871⟩,⟨Z2802,(R Z6574 u108 108),Z2802,Z2802⟩⟩,⟨⟨Z507,Z4074,(R (R Z7826 u64 64) u108 108),Z507⟩,⟨Z1380,Z5133,Z1380,Z1380⟩,⟨Z2179,(R Z6028 u64 64),Z2179,Z2179⟩,⟨(R Z2970 u60 60),(R Z6828 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4314,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1503 29),Z5306,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2362 109),Z6224,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u124 Z3297 124),(R (R Z7078 u16 16) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3591,(R (R Z7440 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z1107,Z4920,Z1107,Z1107⟩,⟨(R Z1788 u39 39),Z5510,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2578 49),Z6432,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3800,Z7644,(R Z347 u72 72)⟩,⟨Z1254,Z5046,Z1254,Z1254⟩,⟨(R u103 Z2004 103),Z5733,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u103 Z2827 103),Z6616,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z534,Z4139,Z534,Z534⟩,⟨Z1410,(R (R Z5194 u20 20) u84 84),Z1410,Z1410⟩,⟨Z2211,Z6066,Z2211,Z2211⟩,⟨(R Z3023 u60 60),Z6857,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z719 u80 80),Z4366,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z5335 u20 20) u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6298 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3351,(R (R Z7191 u16 16) u80 80),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3452,(R (R Z7299 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4467,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1604,(R (R Z5375 u20 20) u84 84),Z1604,Z1604⟩,⟨(R u49 Z2495 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3647,(R (R Z7464 u16 16) u80 80),(R Z165 u20 20)⟩,⟨Z1143,(R (R Z4947 u20 20) u84 84),Z1143,Z1143⟩,⟨Z1828,Z5550,Z1828,Z1828⟩,⟨(R (R Z2649 u56 56) u60 60),Z6488,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z446 65),Z3857,(R Z7687 u64 64),(R u65 Z446 65)⟩,⟨Z1328,(R (R Z5082 u20 20) u84 84),Z1328,Z1328⟩,⟨(R u38 (R u8 Z2043 8) 38),Z5962,(R u38 (R u8 Z2043 8) 38),(R u38 (R u8 Z2043 8) 38)⟩,⟨(R u120 Z2881 120),(R (R Z6733 u16 16) u80 80),(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨Z560,Z4227,Z560,Z560⟩,⟨(R u29 Z1468 29),Z5228,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2255,Z6120,Z2255,Z2255⟩,⟨(R u124 Z3089 124),(R (R Z6941 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3498,(R (R Z7403 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z932 u84 84),Z4535,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1656 u80 80),Z5430,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2518 113),Z6358,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z244,Z3722,(R (R (R Z7485 u16 16) u64 64) u80 80),Z244⟩,⟨Z1169,Z4973,Z1169,Z1169⟩,⟨Z1848,Z5607,Z1848,Z1848⟩,⟨Z2734,Z6546,Z2734,Z2734⟩⟩,⟨⟨Z495,Z3886,(R Z7769 u108 108),Z495⟩,⟨Z1356,Z5108,Z1356,Z1356⟩,⟨Z2136,Z5998,Z2136,Z2136⟩,⟨(R u113 Z2927 113),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4272 u20 20) u84 84),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1491 93),Z5261,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2318 109),(R (R Z6174 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R Z7030 u64 64),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3559,(R (R (R Z7427 u16 16) u80 80) u108 108),(R u65 Z66 65)⟩,⟨Z1065,Z4707,Z1065,Z1065⟩,⟨Z1752,Z5458,Z1752,Z1752⟩,⟨(R u113 Z2551 113),Z6404,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z300,Z3764,(R Z7577 u64 64),Z300⟩,⟨Z1199,Z5005,Z1199,Z1199⟩,⟨(R u38 Z1927 38),Z5667,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R (R Z2811 u39 39) u56 56),Z6584,(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩⟩,⟨⟨Z511,Z4095,Z511,Z511⟩,⟨Z1386,Z5142,Z1386,Z1386⟩,⟨(R Z2184 u108 108),Z6038,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z2987 124),(R Z6832 u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4319,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5316 u20 20) u84 84),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2385 45),Z6238,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u124 Z3309 124),Z7110,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3613,(R (R Z7445 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z1116,Z4924,Z1116,Z1116⟩,⟨(R u103 Z1797 103),Z5516,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2588 49),Z6444,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z359 8),Z3822,Z7654,(R u8 Z359 8)⟩,⟨(R u93 Z1281 93),Z5059,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2009 103),Z5746,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2831,(R Z6632 u108 108),Z2831,Z2831⟩⟩,⟨⟨Z539,Z4161,Z539,Z539⟩,⟨Z1414,(R (R Z5198 u20 20) u84 84),Z1414,Z1414⟩,⟨Z2231,(R Z6076 u108 108),Z2231,Z2231⟩,⟨(R u124 Z3029 124),(R (R Z6868 u64 64) u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z724,Z4374,Z724,Z724⟩,⟨(R u29 Z1564 29),(R (R Z5342 u20 20) u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2456 u46 46) u64 64),(R (R Z6306 u16 16) u80 80),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3392,(R (R (R Z7195 u16 16) u80 80) u108 108),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3458,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4487,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1628 u64 64),(R (R Z5397 u20 20) u84 84),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2502 49),(R (R Z6337 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3671,(R (R (R Z7468 u16 16) u80 80) u108 108),(R Z189 u72 72)⟩,⟨Z1147,Z4954,Z1147,Z1147⟩,⟨Z1832,Z5572,Z1832,Z1832⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6500,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z471,Z3873,(R Z7705 u108 108),Z471⟩,⟨Z1336,Z5089,Z1336,Z1336⟩,⟨(R u120 (R u103 Z2062 103) 120),(R (R Z5972 u16 16) u80 80),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u120 Z2885 120),(R Z6747 u64 64),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z564,Z4235,Z564,Z564⟩,⟨(R u29 Z1473 29),Z5236,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2267 u60 60),Z6136,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z6974,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3517,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u1 Z38 1)⟩,⟨(R Z959 u20 20),Z4567,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5436,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2523 49),Z6366,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u38 (R u8 Z262 8) 38),Z3730,Z7490,(R u38 (R u8 Z262 8) 38)⟩,⟨Z1179,Z4981,Z1179,Z1179⟩,⟨Z1856,Z5616,Z1856,Z1856⟩,⟨(R u62 (R u38 Z2751 38) 62),Z6554,(R u62 (R u38 Z2751 38) 62),(R u62 (R u38 Z2751 38) 62)⟩⟩,⟨⟨Z499,Z4055,(R (R Z7781 u64 64) u108 108),Z499⟩,⟨Z1360,Z5116,Z1360,Z1360⟩,⟨Z2156,Z6012,Z2156,Z2156⟩,⟨(R u113 Z2939 113),(R Z6805 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4286 u20 20) u84 84),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1495 93),Z5270,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2322 109),Z6186,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7069 u16 16) u80 80),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3572,(R (R Z7431 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u93 Z1082 93),Z4907,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1759 u102 102),Z5468,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2555 113),Z6416,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3771,(R Z7611 u64 64),(R u8 Z308 8)⟩,⟨(R u8 Z1204 8),Z5014,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u38 Z1937 38),Z5693,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u120 (R u103 Z2816 103) 120),Z6596,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨Z518,Z4102,Z518,Z518⟩,⟨Z1395,Z5152,Z1395,Z1395⟩,⟨(R Z2188 u108 108),Z6048,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3011,(R Z6841 u108 108),Z3011,Z3011⟩⟩,⟨⟨Z671,Z4327,Z671,Z671⟩,⟨(R u93 Z1527 93),(R (R Z5322 u20 20) u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2398 45),Z6260,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3324,(R Z7121 u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3617,(R (R Z7450 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1120,Z4930,Z1120,Z1120⟩,⟨(R u103 Z1809 103),Z5525,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2602 113),Z6454,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3830,Z7662,(R u8 Z366 8)⟩,⟨(R u93 Z1293 93),Z5063,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2015 103),Z5782,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u120 Z2869 120),(R Z6648 u108 108),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z544,(R (R Z4190 u20 20) u84 84),Z544,Z544⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5207 u20 20) u84 84),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R Z2237 u108 108),Z6084,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3033 124),(R (R Z6886 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4401,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1568 29),(R (R Z5351 u20 20) u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R Z6312 u16 16) u80 80),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3399,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3464,(R Z7342 u64 64),(R u65 Z25 65)⟩,⟨(R Z906 u20 20),Z4510,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z5407 u20 20) u84 84),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2508 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3677,(R (R (R Z7472 u16 16) u80 80) u108 108),(R (R Z193 u72 72) u84 84)⟩,⟨Z1152,Z4960,Z1152,Z1152⟩,⟨Z1836,Z5591,Z1836,Z1836⟩,⟨(R u124 Z2668 124),Z6524,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z480,Z3877,(R Z7741 u108 108),Z480⟩,⟨Z1345,Z5095,Z1345,Z1345⟩,⟨(R u45 Z2084 45),Z5980,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2889 120),(R (R Z6764 u16 16) u80 80),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z569,(R (R Z4254 u20 20) u84 84),Z569,Z569⟩,⟨(R (R u29 Z1483 29) u61 61),Z5242,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2306 45),Z6148,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R Z6985 u108 108),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3527,(R (R (R Z7416 u16 16) u80 80) u108 108),(R u1 Z42 1)⟩,⟨(R Z983 u84 84),Z4655,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5443,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2527 49),Z6382,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z281,Z3741,(R Z7521 u64 64),Z281⟩,⟨Z1186,Z4990,Z1186,Z1186⟩,⟨(R Z1865 u108 108),Z5638,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u120 Z2764 120),(R Z6568 u64 64),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z503,Z4063,(R Z7799 u108 108),Z503⟩,⟨Z1369,Z5127,Z1369,Z1369⟩,⟨(R Z2161 u46 46),Z6020,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u62 Z2953 62),Z6820,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z605,(R (R Z4295 u20 20) u84 84),Z605,Z605⟩,⟨(R u93 Z1499 93),Z5293,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2326 109),Z6200,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3260,(R (R Z7074 u16 16) u80 80),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3581,(R (R Z7436 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z1099,Z4911,Z1099,Z1099⟩,⟨(R Z1763 u102 102),Z5494,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2574,(R Z6424 u108 108),Z2574,Z2574⟩⟩,⟨⟨Z343,Z3794,Z7637,Z343⟩,⟨(R u120 Z1231 120),Z5036,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R (R u38 Z1946 38) u46 46),Z5711,(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R u120 Z2820 120),Z6608,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z525,Z4119,Z525,Z525⟩,⟨Z1406,Z5178,Z1406,Z1406⟩,⟨Z2198,Z6056,Z2198,Z2198⟩,⟨Z3018,(R Z6849 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4347,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1532 93),(R (R Z5329 u20 20) u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6288,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3331,(R (R Z7173 u16 16) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3632,(R (R (R Z7454 u16 16) u80 80) u108 108),(R u65 Z128 65)⟩,⟨Z1127,(R (R Z4937 u20 20) u84 84),Z1127,Z1127⟩,⟨Z1820,Z5532,Z1820,Z1820⟩,⟨(R u113 Z2612 113),Z6464,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3847,(R Z7666 u64 64),(R (R u8 Z375 8) u16 16)⟩,⟨Z1311,Z5072,Z1311,Z1311⟩,⟨(R u103 Z2024 103),Z5856,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u120 Z2873 120),Z6676,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z548,Z4195,Z548,Z548⟩,⟨Z1445,Z5211,Z1445,Z1445⟩,⟨Z2241,Z6092,Z2241,Z2241⟩,⟨Z3044,(R (R Z6932 u16 16) u80 80),Z3044,Z3044⟩⟩,⟨⟨(R Z771 u80 80),Z4419,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1582 93),(R (R Z5357 u20 20) u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6317 u16 16) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3418,(R Z7231 u108 108),Z3418,Z3418⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37804 ok37804)
