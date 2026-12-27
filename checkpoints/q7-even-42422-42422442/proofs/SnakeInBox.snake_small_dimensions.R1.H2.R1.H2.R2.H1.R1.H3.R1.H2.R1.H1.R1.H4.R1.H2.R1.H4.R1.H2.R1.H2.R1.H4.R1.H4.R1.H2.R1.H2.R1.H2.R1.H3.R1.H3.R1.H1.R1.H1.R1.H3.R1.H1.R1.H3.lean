import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s30293 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424599) (lf 57349) (lf 57349)) (node (lf 1269899) (lf 109961363914776) (lf 1269899) (lf 1269899)) (node (lf 140750240579760) (lf 1098963531162615828) (lf 140750240579760) (lf 140750240579760)) (node (lf 1876131) (lf 1153011673955860492) (lf 1876131) (lf 1876131))) (node (node (lf 1677860873) (lf 711652308504789016) (lf 1677860873) (lf 1677860873)) (node (lf 3825524745) (lf 9371900839435329765406) (lf 3825524745) (lf 3825524745)) (node (lf 128106595147913) (lf 90170356072484) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315742797) (lf 828744800714293270) (lf 7315742797) (lf 7315742797))) (node (node (lf 96217938911371) (lf 1008913530995081268) (lf 96217938911371) (lf 96217938911371)) (node (lf 91277957943850287122169870) (lf 7896161336625625464904) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102762974726246480931749908) (lf 1130517868833275972) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17248886969) (lf 114362497499206) (lf 17248886969) (lf 17248886969))) (node (node (lf 117108257235077) (lf 711647911062257680) (lf 117108257235077) (lf 117108257235077)) (node (lf 11437512784544167936022) (lf 738675560435449868) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 1663131) (lf 107761266884616) (lf 1663131) (lf 1663131)) (node (lf 3391773) (lf 140748629147686) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 10551960965571011592206) (lf 7379472334386467536924) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 97926681115941660810297348) (lf 1071941933532561430) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 127552879132686) (lf 7315693637) (lf 7315693637))) (node (node (lf 900803498022609030) (lf 878296495806578716) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1400875) (lf 963864884029259820) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 1130512369261789222) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718443) (lf 114360215797796) (lf 17114718443) (lf 17114718443))) (node (node (lf 44531361882121) (lf 123156241842252) (lf 44531361882121) (lf 44531361882121)) (node (lf 8781505959233624260750) (lf 9371909876321398472788) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215151174) (lf 1130533262130511942) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14093884494345342271550) (lf 2097240) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 2080563219) (lf 8264925050528321617936) (lf 2080563219) (lf 2080563219)) (node (lf 1548467) (lf 1062934733606715404) (lf 1548467) (lf 1548467)) (node (lf 123160135106716) (lf 8560036922513145774088) (lf 123160135106716) (lf 123160135106716)) (node (lf 3506473) (lf 9003074058645175894072) (lf 3506473) (lf 3506473)))) (node (node (node (lf 4630814725) (lf 3211631) (lf 4630814725) (lf 4630814725)) (node (lf 1400995) (lf 8265042150715703230492) (lf 1400995) (lf 1400995)) (node (lf 13490512007) (lf 16845832248) (lf 13490512007) (lf 13490512007)) (node (lf 7986815079) (lf 90169885884436) (lf 7986815079) (lf 7986815079))) (node (node (lf 42333143965709) (lf 107212987531294) (lf 42333143965709) (lf 42333143965709)) (node (lf 90673421184014633310388236) (lf 900815588086579246) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14966907023) (lf 882802294390292528) (lf 14966907023) (lf 14966907023)) (node (lf 2007157) (lf 130853024677926) (lf 2007157) (lf 2007157))) (node (node (lf 114910844559501) (lf 1008923970718318659) (lf 114910844559501) (lf 114910844559501)) (node (lf 1482805) (lf 10402988040) (lf 1482805) (lf 1482805)) (node (lf 48934106603545) (lf 1130534363923857512) (lf 48934106603545) (lf 48934106603545)) (node (lf 3260675) (lf 6789194542823244169252) (lf 3260675) (lf 3260675))) (node (node (lf 963857191810515078) (lf 8265096187314162008080) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4094074925) (lf 828747553117241358) (lf 4094074925) (lf 4094074925)) (node (lf 1826975) (lf 8707745983091911983112) (lf 1826975) (lf 1826975)) (node (lf 3391803) (lf 1153056757691367492) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1543626759) (lf 3506557) (lf 1543626759) (lf 1543626759)) (node (lf 843815) (lf 9371720695450234617886) (lf 843815) (lf 843815)) (node (lf 57729259986953) (lf 15973179502) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 936830092259754004) (lf 16577781927) (lf 16577781927))) (node (node (lf 774704907479523466) (lf 963864884028997667) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8707655931444491223180) (lf 139649654702126) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15101206673) (lf 882806692436803640) (lf 15101206673) (lf 15101206673)) (node (lf 8523800663) (lf 108863999754296) (lf 8523800663) (lf 8523800663))) (node (node (lf 46731190509587) (lf 7379382255796850196496) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702322458773) (lf 137997836812296) (lf 134702322458773) (lf 134702322458773)) (node (lf 778315) (lf 6493893499862860808200) (lf 778315) (lf 778315)) (node (lf 3244301) (lf 1153049058962374692) (lf 3244301) (lf 3244301))) (node (node (lf 84122774184073) (lf 8264852997332330070040) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228243487) (lf 747682760227078164) (lf 4228243487) (lf 4228243487)) (node (lf 140752589668560) (lf 1153049057083326472) (lf 140752589668560) (lf 140752589668560)) (node (lf 3342663) (lf 1062977062656868440) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 155655) (lf 3277145) (lf 155655) (lf 155655)) (node (lf 10478164998020038606868) (lf 7896161310237346398232) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 581699) (lf 10403102742) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 8707908114877520871436) (lf 1892515) (lf 1892515))) (node (node (lf 79791760533807327459983364) (lf 83567984533528) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288637449) (lf 123155906297886) (lf 3288637449) (lf 3288637449)) (node (lf 128107132035209) (lf 1130533259848810532) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315497005) (lf 891795195497594902) (lf 7315497005) (lf 7315497005))) (node (node (lf 10671480967) (lf 1144013269854871604) (lf 10671480967) (lf 10671480967)) (node (lf 105015240155303) (lf 123158724870216) (lf 105015240155303) (lf 105015240155303)) (node (lf 1098999269653364932) (lf 1130531062973005892) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140753999036600) (lf 135253218738246) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 117110136348821) (lf 9371657637358869921808) (lf 117110136348821) (lf 117110136348821)) (node (lf 466969) (lf 1130500272888872972) (lf 466969) (lf 466969)) (node (lf 6510321741) (lf 127552476479496) (lf 6510321741) (lf 6510321741)) (node (lf 3522845) (lf 1153051258119880742) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335443) (lf 3228003) (lf 1335443) (lf 1335443)) (node (lf 105014031999119) (lf 94568469331996) (lf 105014031999119) (lf 105014031999119)) (node (lf 1026937276696404162) (lf 1130538756467507222) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15906709733) (lf 1153012773601722382) (lf 15906709733) (lf 15906709733))) (node (node (lf 5033287691) (lf 85767007789084) (lf 5033287691) (lf 5033287691)) (node (lf 11611234443) (lf 7896161321232462676012) (lf 11611234443) (lf 11611234443)) (node (lf 100344827885064449117683724) (lf 1044926383417786406) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17114718383) (lf 130852890460196) (lf 17114718383) (lf 17114718383))) (node (node (lf 10035389073414974177288) (lf 1335372) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 3288719377) (lf 9371954913417183887446) (lf 3288719377) (lf 3288719377)) (node (lf 135804116164807) (lf 140754334302278) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445881521099733975230) (lf 135255768875116) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 87421443301523) (lf 810727102864588816) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564851) (lf 1130537656284774412) (lf 1564851) (lf 1564851)) (node (lf 6510338079) (lf 7674638242969750470664) (lf 6510338079) (lf 6510338079)) (node (lf 3359023) (lf 936856480538820676) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221568645) (lf 3195253) (lf 13221568645) (lf 13221568645)) (node (lf 88255274414894044026257412) (lf 1008892084881031196) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14430036103) (lf 13288128539) (lf 14430036103) (lf 14430036103)) (node (lf 7449927751) (lf 9932832788) (lf 7449927751) (lf 7449927751))) (node (node (lf 81000833945388945089052676) (lf 963877533244899358) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292645) (lf 9371846805035894243374) (lf 97318390292645) (lf 97318390292645)) (node (lf 1071971074081079438) (lf 936845489918836784) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7852433461) (lf 101166881374256) (lf 7852433461) (lf 7852433461))) (node (node (lf 936845489248256140) (lf 1144031961552699459) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 64324987297813) (lf 747682759421771784) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332287332425) (lf 140753058881640) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326211) (lf 9002839860469435924516) (lf 3326211) (lf 3326211))) (node (node (lf 48929945346069) (lf 123154966773776) (lf 48929945346069) (lf 48929945346069)) (node (lf 499757) (lf 1130512367651176462) (lf 499757) (lf 499757)) (node (lf 12986944728738600517712) (lf 8560181037701221892104) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3547567) (lf 1153035867104346182) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4765048839) (lf 3408255) (lf 4765048839) (lf 4765048839)) (node (lf 95668720124038) (lf 95668115193886) (lf 95668720124038) (lf 95668720124038)) (node (lf 57730333745221) (lf 16510050422) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257865) (lf 9003074038853966594068) (lf 15638257865) (lf 15638257865))) (node (node (lf 17043571204107) (lf 11544059948) (lf 17043571204107) (lf 17043571204107)) (node (lf 1433647) (lf 109963242962996) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 138001058037816) (lf 14430150867) (lf 14430150867)) (node (lf 17114783959) (lf 129754720993336) (lf 17114783959) (lf 17114783959))) (node (node (lf 46732801187861) (lf 9371630615761105649680) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 1071941932593037320) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810643) (lf 6124985639985762959368) (lf 1810643) (lf 1810643)) (node (lf 3408145) (lf 7674638259462424887334) (lf 3408145) (lf 3408145))) (node (node (lf 828746454143238280) (lf 94568200896536) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564831) (lf 828747553519894548) (lf 1564831) (lf 1564831)) (node (lf 827459) (lf 78074720927756) (lf 827459) (lf 827459)) (node (lf 3457357) (lf 140753998102616) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1106053) (lf 3490139) (lf 1106053) (lf 1106053)) (node (lf 846763051944411276) (lf 117657945423896) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1630403) (lf 1130500273559961622) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 6789077437138304417806) (lf 1990851) (lf 1990851))) (node (node (lf 84122371432581) (lf 963853888912908312) (lf 84122371432581) (lf 84122371432581)) (node (lf 7046733833) (lf 95669054717996) (lf 7046733833) (lf 7046733833)) (node (lf 1044945627757707400) (lf 140748495478820) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 130307833233580) (lf 8707908120375079010326) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1187857) (lf 954873077803057219) (lf 1187857) (lf 1187857)) (node (lf 131403384971407) (lf 1144030862041055308) (lf 131403384971407) (lf 131403384971407)) (node (lf 9003002017000365523092) (lf 1130537660042870852) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056427) (lf 129756331606096) (lf 2056427) (lf 2056427))) (node (node (lf 7822230220957885309074) (lf 774698305845559312) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12416622745) (lf 1130511268005314572) (lf 12416622745) (lf 12416622745)) (node (lf 761941) (lf 6493992579054663139336) (lf 761941) (lf 761941)) (node (lf 3473695) (lf 8560172056890246201400) (lf 3473695) (lf 3473695)))) (node (node (node (lf 872488965) (lf 3211625) (lf 872488965) (lf 872488965)) (node (lf 999903581552459918) (lf 8264925057125391384604) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1026937276495052932) (lf 11007123492) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443613413) (lf 882783598196326414) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624270987) (lf 10940022812) (lf 13624270987) (lf 13624270987)) (node (lf 8633859947400709554314) (lf 8265105209906579554348) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027415751) (lf 1130534359494672422) (lf 14027415751) (lf 14027415751)) (node (lf 7986896947) (lf 96768163708966) (lf 7986896947) (lf 7986896947))) (node (node (lf 79724190736521) (lf 139651063988300) (lf 79724190736521) (lf 79724190736521)) (node (lf 11879702673) (lf 1130480481410842632) (lf 11879702673) (lf 11879702673)) (node (lf 1108007568553951430) (lf 138004279394392) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2105599) (lf 17181868148) (lf 2105599) (lf 2105599))) (node (node (lf 118207768879239) (lf 9371756716550672252944) (lf 118207768879239) (lf 118207768879239)) (node (lf 1466539) (lf 140754333827084) (lf 1466539) (lf 1466539)) (node (lf 15101321431) (lf 7305739390291907379208) (lf 15101321431) (lf 15101321431)) (node (lf 3375413) (lf 1044942872669519940) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 11074183301) (lf 11074183301)) (node (lf 810742502000967812) (lf 116558702215196) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933166964805) (lf 16846028880) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040927463) (lf 17181081620) (lf 16040927463) (lf 16040927463))) (node (node (lf 95118293049483) (lf 13087522846) (lf 95118293049483) (lf 95118293049483)) (node (lf 97318390243469) (lf 7896161322331974303790) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 1130531061630828592) (lf 1712209) (lf 1712209)) (node (lf 16443547861) (lf 11811881008) (lf 16443547861) (lf 16443547861))) (node (node (lf 1543675923) (lf 1144037463741677664) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740197) (lf 828747552714588168) (lf 101716973740197) (lf 101716973740197)) (node (lf 12691792317210438565912) (lf 140754334613612) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3514795) (lf 8707745998485074772004) (lf 3514795) (lf 3514795))) (node (node (lf 31337759285257) (lf 6641530511643681980440) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548445) (lf 1130533258372415502) (lf 1548445) (lf 1548445)) (node (lf 1585320401457315920) (lf 8560226073697495678984) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260741) (lf 1153051260267364422) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13355786375) (lf 107212048007184) (lf 13355786375) (lf 13355786375)) (node (lf 1035923583015338118) (lf 9371756724247253647390) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933703852041) (lf 2097403) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449976939) (lf 101165136543766) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961448974183116652550) (lf 1008901980485607470) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 61026184060967) (lf 116560312827956) (lf 61026184060967) (lf 61026184060967)) (node (lf 46734814781461) (lf 1071957876786708536) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577896681) (lf 108864805060676) (lf 16577896681) (lf 16577896681))) (node (node (lf 99516071190675) (lf 6641530507245635469328) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825524759) (lf 1107970729612066824) (lf 3825524759) (lf 3825524759)) (node (lf 1827027) (lf 6789077433839769534472) (lf 1827027) (lf 1827027)) (node (lf 3178773) (lf 828753596807315494) (lf 3178773) (lf 3178773))) (node (node (lf 101165338640520) (lf 8264925054926368129048) (lf 101165338640520) (lf 101165338640520)) (node (lf 17114325151) (lf 891797948303196180) (lf 17114325151) (lf 17114325151)) (node (lf 843811) (lf 101164465455116) (lf 843811) (lf 843811)) (node (lf 3211601) (lf 1153056760107286632) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 1597573) (lf 1597573)) (node (lf 8117414155484147122316) (lf 8264852999531353325596) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 46734412161093) (lf 85222218203158) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 96766553096206) (lf 7852597349) (lf 7852597349))) (node (node (lf 684626317392527492) (lf 10201096216) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7046897673) (lf 98967589650476) (lf 7046897673) (lf 7046897673)) (node (lf 1925323) (lf 1130504672680280102) (lf 1925323) (lf 1925323)) (node (lf 1957999) (lf 96768029491236) (lf 1957999) (lf 1957999))) (node (node (lf 26939175854089) (lf 116553870311491) (lf 26939175854089) (lf 26939175854089)) (node (lf 8781505959783715651750) (lf 15033172044) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 65426915254343) (lf 1130517868967493702) (lf 65426915254343) (lf 65426915254343)) (node (lf 2089087) (lf 15838576728) (lf 2089087) (lf 2089087))) (node (node (lf 1237015) (lf 6641611572038928285712) (lf 1237015) (lf 1237015)) (node (lf 417835) (lf 85221547114508) (lf 417835) (lf 417835)) (node (lf 761885) (lf 6494001586253917896712) (lf 761885) (lf 761885)) (node (lf 3195173) (lf 891813887195267128) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409392645) (lf 3195245) (lf 1409392645) (lf 1409392645)) (node (lf 352291) (lf 7896017197248293535772) (lf 352291) (lf 352291)) (node (lf 12027736542807803314182) (lf 11812429872) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443547813) (lf 82473304375316) (lf 16443547813) (lf 16443547813))) (node (node (lf 24740957888523) (lf 774706001822973982) (lf 24740957888523) (lf 24740957888523)) (node (lf 59926672416781) (lf 9371954890327439704108) (lf 59926672416781) (lf 59926672416781)) (node (lf 14027382927) (lf 140748629696550) (lf 14027382927) (lf 14027382927)) (node (lf 16577880275) (lf 114360350015526) (lf 16577880275) (lf 16577880275))) (node (node (lf 114908697059465) (lf 1008922877850550356) (lf 114908697059465) (lf 114908697059465)) (node (lf 434227) (lf 1130484879457419272) (lf 434227) (lf 434227)) (node (lf 1108007568553853078) (lf 138005084799064) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3187075) (lf 747687704002871332) (lf 3187075) (lf 3187075))) (node (node (lf 7895918115861830975622) (lf 8265042144118633463824) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2056363) (lf 738675560569667598) (lf 2056363) (lf 2056363)) (node (lf 1827031) (lf 1153022668803866632) (lf 1827031) (lf 1827031)) (node (lf 3408183) (lf 140750642413636) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1006706695) (lf 3391869) (lf 1006706695) (lf 1006706695)) (node (lf 8412526040113556504708) (lf 123155772080156) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874311) (lf 15570526312) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577847527) (lf 7305739396888977145876) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293049477) (lf 900827139401121836) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915460010125) (lf 117659421818926) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750363153) (lf 1130537658700693552) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023543) (lf 134152230699056) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 5756068777307456864272) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 891797947497889800) (lf 101716973625493) (lf 101716973625493)) (node (lf 778333) (lf 76974940848136) (lf 778333) (lf 778333)) (node (lf 3227913) (lf 1044925280483475492) (lf 3227913) (lf 3227913))) (node (node (lf 10330428896601853558792) (lf 9371648634557661675544) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564735) (lf 698140415546802196) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942032) (lf 1062924286098604040) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211591) (lf 140751447720016) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355901063) (lf 9664225296) (lf 13355901063) (lf 13355901063)) (node (lf 7046750245) (lf 10603823134) (lf 7046750245) (lf 7046750245)) (node (lf 128106595147973) (lf 882795697320525860) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943819) (lf 17181098006) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956871) (lf 900818886352986164) (lf 9731956871) (lf 9731956871)) (node (lf 61026049777679) (lf 123157382692916) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327135043605) (lf 140754334187576) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577798329) (lf 129755526299716) (lf 16577798329) (lf 16577798329))) (node (node (lf 86321931657349) (lf 85771570872336) (lf 86321931657349) (lf 86321931657349)) (node (lf 7986274327) (lf 1130481581190922252) (lf 7986274327) (lf 7986274327)) (node (lf 1728715) (lf 90169080578056) (lf 1728715) (lf 1728715)) (node (lf 3375385) (lf 882796792335859750) (lf 3375385) (lf 3375385))) (node (node (lf 253979) (lf 98966247473176) (lf 253979) (lf 253979)) (node (lf 17248493745) (lf 1044920335634071572) (lf 17248493745) (lf 17248493745)) (node (lf 1892581) (lf 127552744914956) (lf 1892581) (lf 1892581)) (lf 3424597))))) (node (node (node (node (node (lf 90117) (lf 3490135) (lf 90117) (lf 90117)) (node (lf 1286173) (lf 1008889885857775640) (lf 1286173) (lf 1286173)) (node (lf 140750240546992) (lf 1130537656821645332) (lf 140750240546992) (lf 140750240546992)) (node (lf 1925351) (lf 1153012773467504652) (lf 1925351) (lf 1925351))) (node (node (lf 40133852274697) (lf 878288798956634136) (lf 40133852274697) (lf 40133852274697)) (node (lf 7046897703) (lf 8265105202209998159902) (lf 7046897703) (lf 7046897703)) (node (lf 128107132035269) (lf 137999715860516) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742765) (lf 1153022669743390742) (lf 7315742765) (lf 7315742765))) (node (node (lf 10671480971) (lf 12080021539) (lf 10671480971) (lf 10671480971)) (node (lf 91277957943850287122137102) (lf 116561655005256) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134704470319301) (lf 107762542116932) (lf 134704470319301) (lf 134704470319301)) (node (lf 140753999134952) (lf 13288276038) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 117110136316053) (lf 7822131135164449013776) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515577) (lf 747682759690207244) (lf 1515577) (lf 1515577)) (node (lf 9224371956932425629850) (lf 108860778528776) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3440925) (lf 8707908129171172032550) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1204363) (lf 3539297) (lf 1204363) (lf 1204363)) (node (lf 10551960982613777399830) (lf 774704902915325980) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681115943859833552900) (lf 1098963531296833558) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 130851414065166) (lf 7852564549) (lf 7852564549))) (node (node (lf 900803498022609028) (lf 810737553593761820) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 3154485291) (lf 1008900880974053420) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162573) (lf 936839992360697894) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943791) (lf 11006574628) (lf 16040943791) (lf 16040943791))) (node (node (lf 44533509398541) (lf 123151745384515) (lf 44533509398541) (lf 44533509398541)) (node (lf 1450033) (lf 123159530176596) (lf 1450033) (lf 1450033)) (node (lf 103366625961301253300994070) (lf 1071965573368102982) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 141304358953199) (lf 129757942218856) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 47830836371475) (lf 95667175669776) (lf 47830836371475) (lf 47830836371475)) (node (lf 1548459) (lf 1130533258238197772) (lf 1548459) (lf 1548459)) (node (lf 1826911) (lf 8707610875103090622472) (lf 1826911) (lf 1826911)) (node (lf 3309867) (lf 1153051259327840312) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9463472261) (lf 3244399) (lf 9463472261) (lf 9463472261)) (node (lf 1466531) (lf 109961632350236) (lf 1466531) (lf 1466531)) (node (lf 127008023060679) (lf 13153894427) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274567) (lf 91269397528596) (lf 7047274567) (lf 7047274567))) (node (node (lf 42334217707533) (lf 954849988058832926) (lf 42334217707533) (lf 42334217707533)) (node (lf 90673421238059478307651596) (lf 7822320302841473335342) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040648847) (lf 1130511270421233712) (lf 16040648847) (lf 16040648847)) (node (lf 7852679253) (lf 134151559610406) (lf 7852679253) (lf 7852679253))) (node (node (lf 114910844559497) (lf 1008923977362178134) (lf 114910844559497) (lf 114910844559497)) (node (lf 64324987412517) (lf 16845438984) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332287348809) (lf 1130537662458789992) (lf 53332287348809) (lf 53332287348809)) (node (lf 3285391) (lf 8560081973902582349860) (lf 3285391) (lf 3285391))) (node (node (lf 1253401) (lf 116557896908816) (lf 1253401) (lf 1253401)) (node (lf 4094074909) (lf 882790748645785614) (lf 4094074909) (lf 4094074909)) (node (lf 17114587295) (lf 1153029265873731592) (lf 17114587295) (lf 17114587295)) (node (lf 3473723) (lf 936857580050448454) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2617368583) (lf 3539325) (lf 2617368583) (lf 2617368583)) (node (lf 3154436103) (lf 6641611579735509680158) (lf 3154436103) (lf 3154436103)) (node (lf 48933703852101) (lf 16846274670) (lf 48933703852101) (lf 48933703852101)) (node (lf 15503777959) (lf 140747421188116) (lf 15503777959) (lf 15503777959))) (node (node (lf 774704907278172292) (lf 1008900880973979692) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8707709976289488486540) (lf 900818886621462580) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123159329702032) (lf 1130511270958104632) (lf 123159329702032) (lf 123159329702032)) (node (lf 17114783987) (lf 114361557975096) (lf 17114783987) (lf 17114783987))) (node (node (lf 29139004497941) (lf 7822104113566684741648) (lf 29139004497941) (lf 29139004497941)) (node (lf 6936804533563976614036) (lf 1044920334828765192) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 679963) (lf 1152999579059339272) (lf 679963) (lf 679963)) (node (lf 3162383) (lf 9003074047650059616292) (lf 3162383) (lf 3162383))) (node (node (lf 101715094462613) (lf 86871619387416) (lf 101715094462613) (lf 101715094462613)) (node (lf 8523341871) (lf 1130494775867523092) (lf 8523341871) (lf 8523341871)) (node (lf 140752589652176) (lf 1153051256106614792) (lf 140752589652176) (lf 140752589652176)) (node (lf 3293515) (lf 140753058463832) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 548871) (lf 3359067) (lf 548871) (lf 548871)) (node (lf 10478164998020038606860) (lf 116558433779736) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 614467) (lf 738675561106538518) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 1153049057351761932) (lf 1990891) (lf 1990891))) (node (node (lf 84122371432583) (lf 107212584878104) (lf 84122371432583) (lf 84122371432583)) (node (lf 7046832165) (lf 139648580960286) (lf 7046832165) (lf 7046832165)) (node (lf 1044949476249747652) (lf 1071946881670430756) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13429720636300764741676) (lf 1153030366324899862) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 11745222791) (lf 109956263641123) (lf 11745222791) (lf 11745222791)) (node (lf 97318524477583) (lf 139651399532616) (lf 97318524477583) (lf 97318524477583)) (node (lf 990909030104334484) (lf 1130533261996294212) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140753864818872) (lf 17181491270) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 117110136283269) (lf 6420241635954756255760) (lf 117110136283269) (lf 117110136283269)) (node (lf 3825639449) (lf 828747552983023628) (lf 3825639449) (lf 3825639449)) (node (lf 794717) (lf 129751499767816) (lf 794717) (lf 794717)) (node (lf 3359007) (lf 8560118009296671146032) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597587) (lf 3260771) (lf 1597587) (lf 1597587)) (node (lf 855771350710796430) (lf 9371720694350722990108) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 954873085387358340) (lf 140747891458070) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16443580645) (lf 6789194530728616263694) (lf 16443580645) (lf 16443580645))) (node (node (lf 9597722763) (lf 954852741669879836) (lf 9597722763) (lf 9597722763)) (node (lf 15772000427) (lf 8265096202707324796972) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947084) (lf 1130531060959739942) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1144045712696983726) (lf 134151425392676) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10035389090457605750796) (lf 622659) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 3288702993) (lf 139652339056726) (lf 3288702993) (lf 3288702993)) (node (lf 118211661586583) (lf 138002668650576) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445881521099197104318) (lf 17181802604) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 118207768879251) (lf 7822230214356251344912) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564843) (lf 1107970729880502284) (lf 1564843) (lf 1564843)) (node (lf 8523604055) (lf 8560081958509419560968) (lf 8523604055) (lf 8523604055)) (node (lf 3408175) (lf 8560226106682844512324) (lf 3408175) (lf 3408175)))) (node (node (node (lf 10000375941) (lf 3277173) (lf 10000375941) (lf 10000375941)) (node (lf 99517413499013) (lf 10469605404) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486466154191170060422) (lf 13288824902) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798663) (lf 129752305074196) (lf 7986798663) (lf 7986798663))) (node (node (lf 81000834017446539126980612) (lf 1008893184392585246) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 954858784151928878) (lf 97318390292621) (lf 97318390292621)) (node (lf 1071978771065159822) (lf 96767425839152) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 13724904574675183108148) (lf 107763951239216) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 936845489248256136) (lf 15033720928) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 93089501971846011145191444) (lf 1130494775062216712) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53332287332377) (lf 140754334580840) (lf 53332287332377) (lf 53332287332377)) (node (lf 3416479) (lf 7305793448880598712356) (lf 3416479) (lf 3416479))) (node (node (lf 31337759301641) (lf 9371954874934276915216) (lf 31337759301641) (lf 31337759301641)) (node (lf 499741) (lf 85221681332238) (lf 499741) (lf 499741)) (node (lf 12986944728738600517712) (lf 9002902895471056437256) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178821) (lf 1044943972181147718) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9597689991) (lf 3441023) (lf 9597689991) (lf 9597689991)) (node (lf 126455515504802) (lf 7379508364282998194206) (lf 126455515504802) (lf 126455515504802)) (node (lf 48933166948361) (lf 16846340214) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241481) (lf 90170020102166) (lf 15638241481) (lf 15638241481))) (node (node (lf 17043571204103) (lf 11543273516) (lf 17043571204103) (lf 17043571204103)) (node (lf 26941189349415) (lf 954862082686812212) (lf 26941189349415) (lf 26941189349415)) (node (lf 16309215443) (lf 1044936279022436408) (lf 16309215443) (lf 16309215443)) (node (lf 16577781975) (lf 134152767569976) (lf 16577781975) (lf 16577781975))) (node (node (lf 83418980732527781374738436) (lf 5829873768000938803216) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857884217955877012) (lf 1130534357481406472) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810635) (lf 9002677715489687502856) (lf 1810635) (lf 1810635)) (node (lf 3457297) (lf 8560081975002093977638) (lf 3457297) (lf 3457297))) (node (node (lf 84122707067016) (lf 7379481339386699038744) (lf 84122707067016) (lf 84122707067016)) (node (lf 2089151) (lf 1130504671472320532) (lf 2089151) (lf 2089151)) (node (lf 827427) (lf 81373255860236) (lf 827427) (lf 827427)) (node (lf 3490125) (lf 9003074085033454960744) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1138821) (lf 3539291) (lf 1138821) (lf 1138821)) (node (lf 990878240020267148) (lf 9371909843336049639448) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1663171) (lf 1130504671606538262) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 8559964868217642598414) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110510650499205) (lf 963877532842246168) (lf 110510650499205) (lf 110510650499205)) (node (lf 3825606665) (lf 7822230229749414133804) (lf 3825606665) (lf 3825606665)) (node (lf 1044949476249747592) (lf 792724804284579878) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906717868) (lf 1153049058022850582) (lf 15906717868) (lf 15906717868))) (node (node (lf 9346855575561) (lf 13422362691) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015105872015) (lf 1008923970718318668) (lf 105015105872015) (lf 105015105872015)) (node (lf 1098999269653250196) (lf 1107993270875504708) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 208914994659388) (lf 135253889826896) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 7822230218758660702340) (lf 7822194185559232315408) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515673) (lf 891797947766325260) (lf 1515673) (lf 1515673)) (node (lf 6241820701) (lf 738665111585325064) (lf 6241820701) (lf 6241820701)) (node (lf 3490079) (lf 8707746009480191049784) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409359877) (lf 3228009) (lf 1409359877) (lf 1409359877)) (node (lf 8191210140077751713934) (lf 95667980976156) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630279) (lf 16845668388) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 140747018534926) (lf 15906676933) (lf 15906676933))) (node (node (lf 7453250302387237781643) (lf 10469531676) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1417261) (lf 117659287601196) (lf 1417261) (lf 1417261)) (node (lf 16040730827) (lf 1098969578946330662) (lf 16040730827) (lf 16040730827)) (node (lf 16577896691) (lf 101166210285606) (lf 16577896691) (lf 16577896691))) (node (node (lf 97316511015053) (lf 963886874261880867) (lf 97316511015053) (lf 97316511015053)) (node (lf 11879686289) (lf 698136016694919176) (lf 11879686289) (lf 11879686289)) (node (lf 999917328870719638) (lf 138004547862616) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17249067233) (lf 17181884534) (lf 17249067233) (lf 17249067233))) (node (node (lf 118208171532435) (lf 900799095412162576) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466523) (lf 698139315632504846) (lf 1466523) (lf 1466523)) (node (lf 1843423) (lf 7674674271766769500168) (lf 1843423) (lf 1843423)) (node (lf 3424565) (lf 1062957271447437380) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221666949) (lf 3187075) (lf 13221666949) (lf 13221666949)) (node (lf 1026919682631049378) (lf 9371900838335818137628) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729259987013) (lf 720923) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 8707601874500905631764) (lf 16577798375) (lf 16577798375))) (node (node (lf 86321394720901) (lf 1144001175226966046) (lf 86321394720901) (lf 86321394720901)) (node (lf 130304007577765) (lf 8265096203806836424750) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750395977) (lf 1062946279485440048) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443547829) (lf 127555160834096) (lf 16443547829) (lf 16443547829))) (node (node (lf 10134659219) (lf 17046986878) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 1130504670667014152) (lf 99517816152213) (lf 99517816152213)) (node (lf 12691760790363645214744) (lf 1130537662861443182) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3547567) (lf 9002893903664964468772) (lf 3547567) (lf 3547567))) (node (node (lf 48929945329673) (lf 7379400274593406222360) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685058221) (lf 1071941932995690510) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401323098192) (lf 8707800026287440527368) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3293509) (lf 1153056757825585222) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10134610055) (lf 1008885487811190800) (lf 10134610055) (lf 10134610055)) (node (lf 3288653861) (lf 7896107270340352737310) (lf 3288653861) (lf 3288653861)) (node (lf 57729796874249) (lf 747687708499165220) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742763) (lf 108861718052886) (lf 7315742763) (lf 7315742763))) (node (node (lf 87420906365067) (lf 1008913530592428078) (lf 87420906365067) (lf 87420906365067)) (node (lf 61026184060943) (lf 9371900851529957670964) (lf 61026184060943) (lf 61026184060943)) (node (lf 64327403610181) (lf 1130534360702631992) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577896633) (lf 114362363281476) (lf 16577896633) (lf 16577896633))) (node (node (lf 117108257235091) (lf 7379400270195359711248) (lf 117108257235091) (lf 117108257235091)) (node (lf 7986421799) (lf 1130538755527983112) (lf 7986421799) (lf 7986421799)) (node (lf 1827019) (lf 7305586267904576503816) (lf 1827019) (lf 1827019)) (node (lf 3195157) (lf 8560118003799113007142) (lf 3195157) (lf 3195157))) (node (node (lf 101165338624136) (lf 95667712540696) (lf 101165338624136) (lf 101165338624136)) (node (lf 12819308721) (lf 1130512368053829652) (lf 12819308721) (lf 12819308721)) (node (lf 942187) (lf 107761535320076) (lf 942187) (lf 942187)) (lf 3244369)))) (node (node (node (node (lf 1138823) (lf 3440993) (lf 1138823) (lf 1138823)) (node (lf 1302559) (lf 86871887822876) (lf 1302559) (lf 1302559)) (node (lf 97926681115943860034904130) (lf 137998776336406) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047258181) (lf 101164599672846) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379382255801213173892) (lf 13087473688) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10920724719606016802824) (lf 900814488574951468) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 1663115) (lf 882796796832153638) (lf 1663115) (lf 1663115)) (node (lf 69826438324271) (lf 101166076067876) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 44531361898505) (lf 116561319460940) (lf 44531361898505) (lf 44531361898505)) (node (lf 8781442908838841073806) (lf 1144037459110920268) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48934106488855) (lf 138001997561926) (lf 48934106488855) (lf 48934106488855)) (node (lf 1720444884563640414) (lf 15972810840) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 2080579607) (lf 783705505100316688) (lf 2080579607) (lf 2080579607)) (node (lf 417819) (lf 137998105247756) (lf 417819) (lf 417819)) (node (lf 15101305045) (lf 6789149491433807593480) (lf 15101305045) (lf 15101305045)) (node (lf 3309861) (lf 8560181064089500958776) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630618117) (lf 3244397) (lf 4630618117) (lf 4630618117)) (node (lf 417827) (lf 98966515908636) (lf 417827) (lf 417827)) (node (lf 98531217821732469624815622) (lf 16845766704) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369543845) (lf 6789077440436839301140) (lf 15369543845) (lf 15369543845))) (node (node (lf 42333143932939) (lf 810734798842003486) (lf 42333143932939) (lf 42333143932939)) (node (lf 59926403915789) (lf 139649520484396) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040730767) (lf 140754334040102) (lf 16040730767) (lf 16040730767)) (node (lf 16577880243) (lf 11140792358) (lf 16577880243) (lf 16577880243))) (node (node (lf 114910844559503) (lf 14227767363) (lf 114910844559503) (lf 114910844559503)) (node (lf 12148170899) (lf 698140414741495816) (lf 12148170899) (lf 12148170899)) (node (lf 9076798001593970114710) (lf 17181139032) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195139) (lf 8560036937906308562980) (lf 3195139) (lf 3195139))) (node (node (lf 963857191877664914) (lf 109960827043856) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 2056347) (lf 1130494775464869902) (lf 2056347) (lf 2056347)) (node (lf 17114587351) (lf 7674728314962298044424) (lf 17114587351) (lf 17114587351)) (node (lf 3424567) (lf 1153049061109858372) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1543577607) (lf 3416479) (lf 1543577607) (lf 1543577607)) (node (lf 1368103) (lf 139648446742556) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 16846225512) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 828743701202665492) (lf 16040911047) (lf 16040911047))) (node (node (lf 6346382602072256233604) (lf 94563100622883) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739076749) (lf 9371909855430677545006) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513254010118275088) (lf 1130538758212337712) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 69826975260759) (lf 135251742343216) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 14161207443) (lf 5829855753602429288464) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025317) (lf 1130512367248523272) (lf 134702591025317) (lf 134702591025317)) (node (lf 761939) (lf 1152998479547695112) (lf 761939) (lf 761939)) (node (lf 3260681) (lf 1062939679261392932) (lf 3260681) (lf 3260681))) (node (node (lf 10330573028832560988180) (lf 6420178589958019465240) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 516143) (lf 1130485979774369812) (lf 516143) (lf 516143)) (node (lf 123709958095056) (lf 1107960283043397640) (lf 123709958095056) (lf 123709958095056)) (node (lf 3227975) (lf 8707908152260916215888) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13356032135) (lf 13087408144) (lf 13356032135) (lf 13356032135)) (node (lf 3825606695) (lf 1144001175227039774) (lf 3825606695) (lf 3825606695)) (node (lf 110514274869385) (lf 1130511269615927332) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943787) (lf 1153012774138593302) (lf 16040943787) (lf 16040943787))) (node (node (lf 96217938927759) (lf 954862087988478004) (lf 96217938927759) (lf 96217938927759)) (node (lf 91276186993368266130636814) (lf 139650057355316) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 102762974726248130400632900) (lf 891820488761327684) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17248985321) (lf 134153572876356) (lf 17248985321) (lf 17248985321))) (node (node (lf 99516339658901) (lf 9371648630159615164432) (lf 99516339658901) (lf 99516339658901)) (node (lf 11437260579666500304918) (lf 698139315498287116) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 2056403) (lf 91268592222216) (lf 2056403) (lf 2056403)) (node (lf 3408153) (lf 9002893904764476096550) (lf 3408153) (lf 3408153))) (node (node (lf 1286299) (lf 7822320290746845429784) (lf 1286299) (lf 1286299)) (node (lf 104466222612656) (lf 1130531059751780372) (lf 104466222612656) (lf 104466222612656)) (node (lf 1925349) (lf 129751768203276) (lf 1925349) (lf 1925349)) (lf 3490133))))) (node (node (node (node (node (lf 286725) (lf 3178841) (lf 286725) (lf 286725)) (node (lf 10478020865789331144716) (lf 10201169944) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 140750106329264) (lf 1107970730417373204) (lf 140750106329264) (lf 140750106329264)) (node (lf 1990887) (lf 1062926485121859596) (lf 1990887) (lf 1990887))) (node (node (lf 4899086345) (lf 810737553325326360) (lf 4899086345) (lf 4899086345)) (node (lf 7046750217) (lf 117658348077086) (lf 7046750217) (lf 7046750217)) (node (lf 114912455598217) (lf 1044925283906158628) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315693645) (lf 882787996242837526) (lf 7315693645) (lf 7315693645))) (node (node (lf 11745222795) (lf 12080144436) (lf 11745222795) (lf 11745222795)) (node (lf 97318524510375) (lf 8265105225299742343240) (lf 97318524510375) (lf 97318524510375)) (node (lf 134705007206597) (lf 138001863344196) (lf 134705007206597) (lf 134705007206597)) (node (lf 140753999134904) (lf 127556637229126) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 99516339626117) (lf 8264852992934283558928) (lf 99516339626117) (lf 99516339626117)) (node (lf 466997) (lf 1130494775330652172) (lf 466997) (lf 466997)) (node (lf 1810525) (lf 114358336749576) (lf 1810525) (lf 1810525)) (node (lf 3473693) (lf 1153049059096592422) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335435) (lf 3162467) (lf 1335435) (lf 1335435)) (node (lf 10551960982613777399822) (lf 7895981168451274506268) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 117111478853765) (lf 1130537656955863062) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564517) (lf 135249460641806) (lf 7852564517) (lf 7852564517))) (node (node (lf 1138699) (lf 878300893853155356) (lf 1138699) (lf 1138699)) (node (lf 90068884478223274941366282) (lf 11543347244) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928551661581) (lf 91269867700262) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718439) (lf 127554355527716) (lf 17114718439) (lf 17114718439))) (node (node (lf 44533509398537) (lf 123158389325900) (lf 44533509398537) (lf 44533509398537)) (node (lf 3288719405) (lf 139652204838996) (lf 3288719405) (lf 3288719405)) (node (lf 103367511432038939215151126) (lf 1130534361642156102) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445881521099734106334) (lf 135255500439656) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 5838659603) (lf 9371729694952907980816) (lf 5838659603) (lf 5838659603)) (node (lf 1548443) (lf 1071941932861472780) (lf 1548443) (lf 1548443)) (node (lf 6510338135) (lf 1153012773199069192) (lf 6510338135) (lf 6510338135)) (node (lf 3375405) (lf 891820484265033796) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10000343173) (lf 3285391) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 954848888547278876) (lf 1351717) (lf 1351717)) (node (lf 118210990497927) (lf 13154607172) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274535) (lf 101165002326036) (lf 7047274535) (lf 7047274535))) (node (node (lf 42333143932933) (lf 963857187447529502) (lf 42333143932933) (lf 42333143932933)) (node (lf 90673421238057828838834188) (lf 7896107279136445759534) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1071978771065159878) (lf 891809493645049904) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7852679221) (lf 135251071254566) (lf 7852679221) (lf 7852679221))) (node (node (lf 792713258540826760) (lf 14362001475) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 64325255864357) (lf 738675560167014408) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332287348761) (lf 1108013062084804712) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293443) (lf 8560118002699601379364) (lf 3293443) (lf 3293443))) (node (node (lf 13745439023113) (lf 9371900831738748370960) (lf 13745439023113) (lf 13745439023113)) (node (lf 499765) (lf 1130511268139532302) (lf 499765) (lf 499765)) (node (lf 1843297) (lf 7674737322161552801800) (lf 1843297) (lf 1843297)) (node (lf 3506491) (lf 8560226107782356140102) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4764852231) (lf 3359103) (lf 4764852231) (lf 4764852231)) (node (lf 6912598055) (lf 7822203200455068467230) (lf 6912598055) (lf 6912598055)) (node (lf 57729796874309) (lf 16375832692) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 8707908119275567382548) (lf 1908841) (lf 1908841))) (node (node (lf 774704907479523460) (lf 1008913530458210348) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8707709974640019669132) (lf 7822320306140008218676) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839167571) (lf 1130512370469748792) (lf 5839167571) (lf 5839167571)) (node (lf 16577880279) (lf 12348751928) (lf 16577880279) (lf 16577880279))) (node (node (lf 46731190542357) (lf 7895891089861657165840) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424759972) (lf 1130531058946473992) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12765570287955020955674) (lf 5534689829625983565832) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3211535) (lf 1153051257985663012) (lf 3211535) (lf 3211535))) (node (node (lf 101715094462601) (lf 9371657641756916432920) (lf 101715094462601) (lf 101715094462601)) (node (lf 8523341855) (lf 792718756500865044) (lf 8523341855) (lf 8523341855)) (node (lf 843877) (lf 1153055654153191432) (lf 843877) (lf 843877)) (node (lf 3375437) (lf 1099008059235991640) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 548883) (lf 3391835) (lf 548883) (lf 548883)) (node (lf 85837127663780156267462668) (lf 9371900836136794882072) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 680003) (lf 1130494776001740822) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 1153051256375050252) (lf 1925315) (lf 1925315))) (node (node (lf 110510650499207) (lf 954852741401444376) (lf 110510650499207) (lf 110510650499207)) (node (lf 3825508361) (lf 7822203208151649861676) (lf 3825508361) (lf 3825508361)) (node (lf 936859236700815496) (lf 1130537657895387172) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906717924) (lf 1153035863883120662) (lf 15906717924) (lf 15906717924))) (node (node (lf 11745353871) (lf 109956263641155) (lf 11745353871) (lf 11745353871)) (node (lf 131403519221927) (lf 1008922871206674508) (lf 131403519221927) (lf 131403519221927)) (node (lf 1098999269653364884) (lf 1130534361507938372) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2089211) (lf 13959364688) (lf 2089211) (lf 2089211))) (node (node (lf 6641530511650192507012) (lf 6641602564839673528336) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416622745) (lf 1130504670935449612) (lf 12416622745) (lf 12416622745)) (node (lf 6510321693) (lf 135249057988616) (lf 6510321693) (lf 6510321693)) (node (lf 3408159) (lf 140749300236336) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7158066364012550996100) (lf 3309923) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 999886538786652302) (lf 783712102170083356) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1026930679425286276) (lf 140754333909014) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241477) (lf 8560081961807954444302) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624254603) (lf 963856087935901724) (lf 13624254603) (lf 13624254603)) (node (lf 11745452171) (lf 116559775957036) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939107644646129676) (lf 1062940778772611099) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1990771) (lf 135250937036836) (lf 1990771) (lf 1990771))) (node (node (lf 10035389090457605750792) (lf 1597516) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11879702701) (lf 139653010145376) (lf 11879702701) (lf 11879702701)) (node (lf 135804116164759) (lf 1044949473161969744) (lf 135804116164759) (lf 135804116164759)) (node (lf 9408965512754617893054) (lf 135255903092846) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 87421443301511) (lf 8264952072126085890064) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564827) (lf 1130538755796418572) (lf 1564827) (lf 1564827)) (node (lf 6376054815) (lf 1153018270757289992) (lf 6376054815) (lf 6376054815)) (node (lf 3457327) (lf 8707800059272789360708) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11074117765) (lf 3309941) (lf 11074117765) (lf 11074117765)) (node (lf 125906229502117) (lf 1144000075715411996) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 16845946950) (lf 1646665) (lf 1646665)) (node (lf 7986798631) (lf 134150351650836) (lf 7986798631) (lf 7986798631))) (node (node (lf 86321394720907) (lf 1008913529518686238) (lf 86321394720907) (lf 86321394720907)) (node (lf 130303739125925) (lf 963865983540887598) (lf 130303739125925) (lf 130303739125925)) (node (lf 1071978771065127054) (lf 138000521166896) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16443662549) (lf 108863462883376) (lf 16443662549) (lf 16443662549))) (node (node (lf 936845489248239752) (lf 15033172035) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 93091568025198314593337364) (lf 792718755695558664) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972287513) (lf 1130534364192292972) (lf 48933972287513) (lf 48933972287513)) (node (lf 3449251) (lf 882795692824231972) (lf 3449251) (lf 3449251))) (node (node (lf 48929945346057) (lf 139647641436176) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548469) (lf 1044920335231418382) (lf 1548469) (lf 1548469)) (node (lf 1585320401457348696) (lf 1153030365385375752) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3195205) (lf 140750776631366) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10134560903) (lf 3506559) (lf 10134560903) (lf 10134560903)) (node (lf 1035923583015338118) (lf 7896017198347805163550) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259970569) (lf 2097179) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108541542600) (lf 91269531746326) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 25840603766799) (lf 13087637548) (lf 25840603766799) (lf 25840603766799)) (node (lf 26941189349391) (lf 12080218164) (lf 26941189349391) (lf 26941189349391)) (node (lf 14430134419) (lf 1130531062167699512) (lf 14430134419) (lf 14430134419)) (node (lf 1144050111280365782) (lf 135252279214136) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 83418980840614172431630340) (lf 6346382602065745772560) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424645268) (lf 1098963530357309448) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056413) (lf 1153002877594271752) (lf 2056413) (lf 2056413)) (node (lf 3490065) (lf 1153018272770555942) (lf 3490065) (lf 3490065))) (node (node (lf 101165338640532) (lf 783709903146827800) (lf 101165338640532) (lf 101165338640532)) (node (lf 12819226783) (lf 882790749048438804) (lf 12819226783) (lf 12819226783)) (node (lf 876647) (lf 90169349013516) (lf 876647) (lf 876647)) (node (lf 3539277) (lf 1153051262549065832) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 990895282651873428) (lf 123155503644696) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1728707) (lf 882790749182656534) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 90169483231246) (lf 1876069) (lf 1876069))) (node (node (lf 110511187370117) (lf 1008889885857701912) (lf 110511187370117) (lf 110511187370117)) (node (lf 7046897713) (lf 7896017206044386557996) (lf 7046897713) (lf 7046897713)) (node (lf 1044949476249731208) (lf 1130500274633703462) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 130307833233580) (lf 1153051257046138902) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 26939175854093) (lf 13423370312) (lf 26939175854093) (lf 26939175854093)) (node (lf 131403384938639) (lf 14362001484) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 1130538759554515012) (lf 1761367) (lf 1761367)) (node (lf 208914457788476) (lf 17181573200) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 7822230220957683957892) (lf 7895981161854204739600) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 499755) (lf 1130512367516958732) (lf 499755) (lf 499755)) (node (lf 761933) (lf 8707601867903835865096) (lf 761933) (lf 761933)) (node (lf 3522847) (lf 9002893914660080746552) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483101701) (lf 3309929) (lf 2483101701) (lf 2483101701)) (node (lf 303139) (lf 7379508363183486566428) (lf 303139) (lf 303139)) (node (lf 12027736550504451858498) (lf 11141341222) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906676901) (lf 8707908115977032499214) (lf 15906676901) (lf 15906676901))) (node (node (lf 1155085) (lf 13087506460) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 9371909854331165917228) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966988999) (lf 1130537658029604902) (lf 14966988999) (lf 14966988999)) (node (lf 16443662547) (lf 107763280150566) (lf 16443662547) (lf 16443662547))) (node (node (lf 114908697059469) (lf 963886881576763476) (lf 114908697059469) (lf 114908697059469)) (node (lf 97318457409680) (lf 1130481580922486792) (lf 97318457409680) (lf 97318457409680)) (node (lf 1108007568553951382) (lf 130852286480472) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105569) (lf 6494001601647080685604) (lf 2105569) (lf 2105569))) (node (node (lf 118208171532423) (lf 7822320286348798918672) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056371) (lf 1130485979371716622) (lf 2056371) (lf 2056371)) (node (lf 17114603743) (lf 8560117987306438590472) (lf 17114603743) (lf 17114603743)) (node (lf 3506485) (lf 1071964470836396100) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221798021) (lf 3219847) (lf 13221798021) (lf 13221798021)) (node (lf 1026915284114751620) (lf 117658213859356) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 1269848) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 6789149498030877360148) (lf 15638257863) (lf 15638257863))) (node (node (lf 95117487743109) (lf 1144021518340046878) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915728511117) (lf 116559910174766) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388905489) (lf 1130533260654116912) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443416757) (lf 129754184122416) (lf 16443416757) (lf 16443416757))) (node (node (lf 12013707411) (lf 17046683715) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573477) (lf 882790748243132424) (lf 134702322573477) (lf 134702322573477)) (node (lf 12691792317210438467608) (lf 1108016360619688046) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3178761) (lf 1153029267752779812) (lf 3178761) (lf 3178761))) (node (node (lf 48932092846101) (lf 8264843990133075312664) (lf 48932092846101) (lf 48932092846101)) (node (lf 12685058205) (lf 1130534357884059662) (lf 12685058205) (lf 12685058205)) (node (lf 141302345490641) (lf 1153035862943596552) (lf 141302345490641) (lf 141302345490641)) (node (lf 3342661) (lf 1044949469739286608) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208351879) (lf 1008913528579162128) (lf 11208351879) (lf 11208351879)) (node (lf 3825524773) (lf 109961766567966) (lf 3825524773) (lf 3825524773)) (node (lf 57730333745161) (lf 792723704772952100) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040960235) (lf 10067050518) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731956875) (lf 11678277678) (lf 9731956875) (lf 9731956875)) (node (lf 61026049810471) (lf 117659824472116) (lf 61026049810471) (lf 61026049810471)) (node (lf 48933972254741) (lf 1130537659237564472) (lf 48933972254741) (lf 48933972254741)) (node (lf 17249001705) (lf 13154058308) (lf 17249001705) (lf 17249001705))) (node (node (lf 99516339626131) (lf 702640711807500304) (lf 99516339626131) (lf 99516339626131)) (node (lf 7986421783) (lf 140747891343368) (lf 7986421783) (lf 7986421783)) (node (lf 2056415) (lf 675614716802023432) (lf 2056415) (lf 2056415)) (node (lf 3277077) (lf 8707691956389057855526) (lf 3277077) (lf 3277077))) (node (node (lf 1269787) (lf 9371729699350954491928) (lf 1269787) (lf 1269787)) (node (lf 17248542897) (lf 85222083985428) (lf 17248542897) (lf 17248542897)) (node (lf 942147) (lf 114358605185036) (lf 942147) (lf 942147)) (lf 3375445)))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 1204359) (lf 1204359)) (node (lf 34636696838159) (lf 9371657643955939688476) (lf 34636696838159) (lf 34636696838159)) (node (lf 97926090784102505085681668) (lf 1044920335768289302) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047258149) (lf 114358739402766) (lf 7047258149) (lf 7047258149))) (node (node (lf 900799099506311300) (lf 1143997876692082712) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 10920940892388130586632) (lf 109962706092076) (lf 10920940892388130586632) (lf 10920940892388130586632)) (node (lf 59928551710789) (lf 1130511269750145062) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826438291503) (lf 107763145932836) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 44533509398543) (lf 117653516156995) (lf 44533509398543) (lf 44533509398543)) (node (lf 8781505959783715651726) (lf 17046683724) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 65426915254295) (lf 1044943975603830854) (lf 65426915254295) (lf 65426915254295)) (node (lf 1720444884563509310) (lf 16375513176) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 47830836387863) (lf 7822203192758487072784) (lf 47830836387863) (lf 47830836387863)) (node (lf 11584834534455200006170) (lf 1044920335097200652) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101304989) (lf 7674593206973476683784) (lf 15101304989) (lf 15101304989)) (node (lf 3375401) (lf 1062950674377670712) (lf 3375401) (lf 3375401)))) (node (node (node (lf 2483200005) (lf 3309933) (lf 2483200005) (lf 2483200005)) (node (lf 1351843) (lf 900805692481929244) (lf 1351843) (lf 1351843)) (node (lf 14430052551) (lf 12348489755) (lf 14430052551) (lf 14430052551)) (node (lf 1892455) (lf 675621313871790100) (lf 1892455) (lf 1892455))) (node (node (lf 15944059559941) (lf 900806791725080606) (lf 15944059559941) (lf 15944059559941)) (node (lf 90671650296583557193433100) (lf 8264952088618760306734) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 16040681671) (lf 828759098861748272) (lf 16040681671) (lf 16040681671)) (node (lf 16309182643) (lf 127554489745446) (lf 16309182643) (lf 16309182643))) (node (node (lf 97316510998665) (lf 14228676692) (lf 97316510998665) (lf 97316510998665)) (node (lf 16308936883) (lf 1130485978969063432) (lf 16308936883) (lf 16308936883)) (node (lf 53332287348821) (lf 1130533264412213352) (lf 53332287348821) (lf 53332287348821)) (node (lf 3219847) (lf 8707610890496253411364) (lf 3219847) (lf 3219847))) (node (node (lf 963853893275631750) (lf 954842291477512208) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9224227824150015983770) (lf 792718756098211854) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14967038111) (lf 882780299661443080) (lf 14967038111) (lf 14967038111)) (node (lf 3473719) (lf 9003074065242245660740) (lf 3473719) (lf 3473719)))) (node (node (node (lf 2617319431) (lf 3441021) (lf 2617319431) (lf 2617319431)) (node (lf 385063) (lf 7895981169550786134046) (lf 385063) (lf 385063)) (node (lf 57730333745223) (lf 15838961772) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911015) (lf 8560117993903508357140) (lf 16040911015) (lf 16040911015))) (node (node (lf 702640716170477700) (lf 94568939356204) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 6936768500368374268044) (lf 123156980039726) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15101206729) (lf 140749300785200) (lf 15101206729) (lf 15101206729)) (node (lf 8523800691) (lf 17181311024) (lf 8523800691) (lf 8523800691))) (node (node (lf 7748434236364146507923) (lf 6420151563962208682000) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025301) (lf 936833943771676680) (lf 134702591025301) (lf 134702591025301)) (node (lf 761931) (lf 5534662808028219293704) (lf 761931) (lf 761931)) (node (lf 3326217) (lf 140748494929956) (lf 3326217) (lf 3326217))) (node (node (lf 10330573028832560988168) (lf 7379409281792660979736) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 516127) (lf 10403086356) (lf 516127) (lf 516127)) (node (lf 140752589668572) (lf 140746615881736) (lf 140752589668572) (lf 140752589668572)) (node (lf 3260743) (lf 1153049061915164752) (lf 3260743) (lf 3260743)))) (node (node (node (lf 7305658333200028598407) (lf 1143993478645571600) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288653833) (lf 7896161313535881281566) (lf 3288653833) (lf 3288653833)) (node (lf 128107132035271) (lf 891802896575283236) (lf 128107132035271) (lf 128107132035271)) (node (lf 9224444023324234301610) (lf 6789194535126662774806) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671497359) (lf 963877534721294388) (lf 10671497359) (lf 10671497359)) (node (lf 91277957943850287122169894) (lf 954873077803089992) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 102762089264516544363790356) (lf 1130512371275055172) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17248985273) (lf 135253084520516) (lf 17248985273) (lf 17248985273))) (node (node (lf 117108525703317) (lf 6420178585559972954128) (lf 117108525703317) (lf 117108525703317)) (node (lf 11437512784544570687526) (lf 1130484879725854732) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 1728667) (lf 96766150443016) (lf 1728667) (lf 1728667)) (node (lf 3424537) (lf 1153035864956862502) (lf 3424537) (lf 3424537))) (node (node (lf 1302683) (lf 7896107267041817853976) (lf 1302683) (lf 1302683)) (node (lf 1153025970829459632) (lf 1130533258775068692) (lf 1153025970829459632) (lf 1153025970829459632)) (node (lf 1990885) (lf 135249326424076) (lf 1990885) (lf 1990885)) (lf 3359063))))) (node (node (node (node (node (lf 548869) (lf 3211609) (lf 548869) (lf 548869)) (node (lf 10478164980977407000588) (lf 1143997876692156440) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 565315) (lf 140754333892628) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 140746884317196) (lf 1892547) (lf 1892547))) (node (node (lf 4899151881) (lf 900803493190197272) (lf 4899151881) (lf 4899151881)) (node (lf 3825606693) (lf 9371909846634584522782) (lf 3825606693) (lf 3825606693)) (node (lf 128106595131529) (lf 1062939682415673380) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315693613) (lf 1153029266813255702) (lf 7315693613) (lf 7315693613))) (node (node (lf 96217938911367) (lf 13087703092) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318524510351) (lf 117661166649416) (lf 97318524510351) (lf 97318524510351)) (node (lf 134704470204565) (lf 1044942876092203076) (lf 134704470204565) (lf 134704470204565)) (node (lf 135256306679992) (lf 129755660517446) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 117108525670533) (lf 86871082516496) (lf 117108525670533) (lf 117108525670533)) (node (lf 3825639449) (lf 792718755963994124) (lf 3825639449) (lf 3825639449)) (node (lf 6510321749) (lf 9127526408) (lf 6510321749) (lf 6510321749)) (node (lf 3490077) (lf 9003074048749571244070) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597579) (lf 3195235) (lf 1597579) (lf 1597579)) (node (lf 86441664369572064459407374) (lf 8264916049926136627228) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 125907571875973) (lf 1107970730551590934) (lf 125907571875973) (lf 125907571875973)) (node (lf 6778560549) (lf 17181032462) (lf 6778560549) (lf 6778560549))) (node (node (lf 1006739467) (lf 900805692213452828) (lf 1006739467) (lf 1006739467)) (node (lf 11745468587) (lf 1144008871808434220) (lf 11745468587) (lf 11745468587)) (node (lf 100344237589254090412032012) (lf 137999850078246) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911023) (lf 129753378816036) (lf 16040911023) (lf 16040911023))) (node (node (lf 10035244958226898321416) (lf 622627) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 26941189365777) (lf 123159664394326) (lf 26941189365777) (lf 26941189365777)) (node (lf 103367511432038389123694614) (lf 1130537660177088582) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9445881521099734106302) (lf 17181769832) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 5838725143) (lf 7379508356586416799760) (lf 5838725143) (lf 5838725143)) (node (lf 2056381) (lf 1098963530625744908) (lf 2056381) (lf 2056381)) (node (lf 8523620447) (lf 6789194527430081380360) (lf 8523620447) (lf 8523620447)) (node (lf 3457325) (lf 1153030369411907652) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (node (lf 3557138469) (lf 963856087936237596) (lf 3557138469) (lf 3557138469)) (node (lf 15503909063) (lf 16845930564) (lf 15503909063) (lf 15503909063)) (node (lf 7986864231) (lf 107762072190996) (lf 7986864231) (lf 7986864231))) (node (node (lf 42334217805837) (lf 963857187447791646) (lf 42334217805837) (lf 42334217805837)) (node (lf 90673421238059478307602444) (lf 109962840309806) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 999913480043151502) (lf 1130512369932877872) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7852564533) (lf 17181229094) (lf 7852564533) (lf 7852564533))) (node (node (lf 936828446616682632) (lf 14362894422) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64325255864341) (lf 1130493675550572552) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106505241) (lf 1130538761970434152) (lf 48934106505241) (lf 48934106505241)) (node (lf 3318163) (lf 8707691955289546227748) (lf 3318163) (lf 3318163))) (node (node (lf 31337759301653) (lf 117657408552976) (lf 31337759301653) (lf 31337759301653)) (node (lf 4094009373) (lf 891797947900542990) (lf 4094009373) (lf 4094009373)) (node (lf 53332690018385) (lf 891787498916200456) (lf 53332690018385) (lf 53332690018385)) (node (lf 3350935) (lf 8707800060372300988486) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764917767) (lf 3383707) (lf 4764917767) (lf 4764917767)) (node (lf 127005338427527) (lf 8264925058224903012382) (lf 127005338427527) (lf 127005338427527)) (node (lf 44535120437257) (lf 16846323828) (lf 44535120437257) (lf 44535120437257)) (node (lf 1621353597059760200) (lf 1153049057888632852) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1171471) (lf 11543085091) (lf 1171471) (lf 1171471)) (node (lf 8707709976289488437388) (lf 7896107282434980642868) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5704933395) (lf 101165472350264) (lf 5704933395) (lf 5704933395)) (node (lf 17114783975) (lf 127555697705016) (lf 17114783975) (lf 17114783975))) (node (node (lf 46732801155093) (lf 83572547584016) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759956) (lf 1130533257969762312) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1827037) (lf 81372987424776) (lf 1827037) (lf 1827037)) (node (lf 3244303) (lf 6789194543922755797030) (lf 3244303) (lf 3244303))) (node (node (lf 101715094446217) (lf 8264916047727113371672) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564847) (lf 1130500273425743892) (lf 1564847) (lf 1564847)) (node (lf 876645) (lf 1153056753664835592) (lf 876645) (lf 876645)) (node (lf 3440973) (lf 140753461166168) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440987) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 121506572181645) (lf 8265105198911463276568) (lf 121506572181645) (lf 121506572181645)) (node (lf 1614019) (lf 792718756635082774) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 81373390077966) (lf 1925283) (lf 1925283))) (node (node (lf 110511187370119) (lf 954870333587488792) (lf 110511187370119) (lf 110511187370119)) (node (lf 7046897701) (lf 7895990184446622285868) (lf 7046897701) (lf 7046897701)) (node (lf 8560226109437932765320) (lf 1107975678689460260) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 130307833233580) (lf 140747555405846) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 6420178585566483398790) (lf 109964249628744) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403519221903) (lf 14227767372) (lf 131403519221903) (lf 131403519221903)) (node (lf 1098995421161226388) (lf 1098986071620747332) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056435) (lf 127557308317776) (lf 2056435) (lf 2056435))) (node (node (lf 7822122132367603810436) (lf 7379472327789397770256) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515701) (lf 882790748511567884) (lf 1515701) (lf 1515701)) (node (lf 6241820749) (lf 17180983304) (lf 6241820749) (lf 6241820749)) (node (lf 3440927) (lf 7305793459875714990136) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1089541) (lf 3178857) (lf 1089541) (lf 1089541)) (node (lf 999903581552459926) (lf 7822203199355556839452) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8412670170696942895236) (lf 11006148635) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241445) (lf 1153022669206519822) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476787339) (lf 1008913529384468508) (lf 11476787339) (lf 11476787339)) (node (lf 15772016811) (lf 9371900847131911159852) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939109294114897932) (lf 1130533259983028262) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7986913395) (lf 17181212708) (lf 7986913395) (lf 7986913395))) (node (node (lf 10035389090457605734408) (lf 139646433067075) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 97318524526737) (lf 698134917183275016) (lf 97318524526737) (lf 97318524526737)) (node (lf 135804116066455) (lf 127553751547992) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249067233) (lf 135256305746036) (lf 17249067233) (lf 17249067233))) (node (node (lf 118208171548823) (lf 98965710602256) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056383) (lf 140747891376140) (lf 2056383) (lf 2056383)) (node (lf 8523603999) (lf 7231952413996934955016) (lf 8523603999) (lf 8523603999)) (node (lf 3506479) (lf 1153035866970128452) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13221601413) (lf 3252619) (lf 13221601413) (lf 13221601413)) (node (lf 125905692565637) (lf 7896161312436369653788) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453701) (lf 13959913552) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912794663) (lf 135249863294996) (lf 6912794663) (lf 6912794663))) (node (node (lf 95117487743115) (lf 10603749406) (lf 95117487743115) (lf 95117487743115)) (node (lf 103915728511141) (lf 11677564974) (lf 103915728511141) (lf 103915728511141)) (node (lf 1071978770662473870) (lf 1044931880975925296) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16443662517) (lf 114361021104176) (lf 16443662517) (lf 16443662517))) (node (node (lf 1204243) (lf 15033983072) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593222676) (lf 1130500272620437512) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53332287234073) (lf 1130537662727225452) (lf 53332287234073) (lf 53332287234073)) (node (lf 3482023) (lf 8560172045895129923620) (lf 3482023) (lf 3482023))) (node (node (lf 48932092846103) (lf 6420169582758764707864) (lf 48932092846103) (lf 48932092846103)) (node (lf 1548461) (lf 1130531059349127182) (lf 1548461) (lf 1548461)) (node (lf 1585320401457348688) (lf 936823495189987336) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3227973) (lf 1153049061244076102) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11208302727) (lf 711647910458277904) (lf 11208302727) (lf 11208302727)) (node (lf 126455045701766) (lf 98966650126366) (lf 126455045701766) (lf 126455045701766)) (node (lf 57730333810761) (lf 2097307) (lf 57730333810761) (lf 57730333810761)) (node (lf 1925227) (lf 96767089967126) (lf 1925227) (lf 1925227))) (node (node (lf 9961376916589078724614) (lf 1008901984982138926) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 26941189316623) (lf 7896161325630509187124) (lf 26941189316623) (lf 26941189316623)) (node (lf 1744981) (lf 1130533261190987832) (lf 1744981) (lf 1744981)) (node (lf 17249001717) (lf 17181376568) (lf 17249001717) (lf 17249001717))) (node (node (lf 86321931657363) (lf 6420169578360718196752) (lf 86321931657363) (lf 86321931657363)) (node (lf 7986421811) (lf 1130537656016338952) (lf 7986421811) (lf 7986421811)) (node (lf 1810587) (lf 82472499068936) (lf 1810587) (lf 1810587)) (node (lf 3522833) (lf 7231952430489609371686) (lf 3522833) (lf 3522833))) (node (node (lf 828746454143238280) (lf 7822203197156533583896) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 17114325167) (lf 1130511268542185492) (lf 17114325167) (lf 17114325167)) (node (lf 942183) (lf 96766418878476) (lf 942183) (lf 942183)) (node (lf 3178833) (lf 1153055660595642472) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 1335429) (lf 1335429)) (node (lf 990895282651873420) (lf 139648178307096) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1613893) (lf 1130511268676403222) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 91268994875406) (lf 7315726437) (lf 7315726437))) (node (node (lf 110511187435657) (lf 1008913529116033048) (lf 110511187435657) (lf 110511187435657)) (node (lf 7046832137) (lf 8264952087519248678956) (lf 7046832137) (lf 7046832137)) (node (lf 12175328511995280900106) (lf 828753601303609382) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 15906668716) (lf 91270471270436) (lf 15906668716) (lf 15906668716))) (node (node (lf 44531361898509) (lf 1144024264971190339) (lf 44531361898509) (lf 44531361898509)) (node (lf 7010555477762724118670) (lf 1144031961552699468) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48934106587159) (lf 140754334285892) (lf 48934106587159) (lf 48934106587159)) (node (lf 1711431637323710524) (lf 15570108504) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 7822230220957885309060) (lf 94567664025616) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 516139) (lf 936833944040112140) (lf 516139) (lf 516139)) (node (lf 6241755165) (lf 1153011673687425032) (lf 6241755165) (lf 6241755165)) (node (lf 3178789) (lf 1153029269094957112) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630585349) (lf 3178861) (lf 4630585349) (lf 4630585349)) (node (lf 319523) (lf 7822230220953321111580) (lf 319523) (lf 319523)) (node (lf 12027664485213765386246) (lf 16845684774) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16443547845) (lf 1153049057485979662) (lf 16443547845) (lf 16443547845))) (node (node (lf 15944059559947) (lf 1144000075715338268) (lf 15944059559947) (lf 15944059559947)) (node (lf 59926672416805) (lf 123156845821996) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040730823) (lf 1130538757541249062) (lf 16040730823) (lf 16040730823)) (node (lf 16443662515) (lf 108862791794726) (lf 16443662515) (lf 16443662515))) (node (node (lf 97316511015049) (lf 1008922871206674499) (lf 97316511015049) (lf 97316511015049)) (node (lf 1466419) (lf 698139315229851656) (lf 1466419) (lf 1466419)) (node (lf 1108003719927611542) (lf 134150821412952) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3162371) (lf 6789149506826970382372) (lf 3162371) (lf 3162371))) (node (node (lf 711652314142883974) (lf 7896107262643771342864) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1400987) (lf 10403037198) (lf 1400987) (lf 1400987)) (node (lf 15101321375) (lf 8707691939896383438856) (lf 15101321375) (lf 15101321375)) (node (lf 3359031) (lf 1107993268392230980) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1105927) (lf 3375485) (lf 1105927) (lf 1105927)) (node (lf 1026919682161262724) (lf 9371909845535072895004) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48933703852103) (lf 2056280) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638257831) (lf 7231952420594004721684) (lf 15638257831) (lf 15638257831))) (node (node (lf 95118293082253) (lf 900814488306475052) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577741) (lf 8265105211006091182126) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750395921) (lf 1130534360165761072) (lf 53331750395921) (lf 53331750395921)) (node (lf 1103514964915290292) (lf 130853695766576) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 14161191059) (lf 17047249022) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447589) (lf 1130511267736879112) (lf 103916265447589) (lf 103916265447589)) (node (lf 12691792317210304249880) (lf 140754334679156) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3211529) (lf 891802892078989348) (lf 3211529) (lf 3211529))) (node (node (lf 48932092846089) (lf 85772107743256) (lf 48932092846089) (lf 48932092846089)) (node (lf 12684992669) (lf 1098963530759962638) (lf 12684992669) (lf 12684992669)) (node (lf 141302345474257) (lf 1044909887320686600) (lf 141302345474257) (lf 141302345474257)) (node (lf 3162439) (lf 1062963868517204048) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208417415) (lf 10939924496) (lf 11208417415) (lf 11208417415)) (node (lf 2617548809) (lf 963857187447865374) (lf 2617548809) (lf 2617548809)) (node (lf 114912455614661) (lf 828752501791981604) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726091) (lf 135249997512726) (lf 15906726091) (lf 15906726091))) (node (node (lf 87420906365063) (lf 13087653934) (lf 87420906365063) (lf 87420906365063)) (node (lf 61026049810447) (lf 9371909858729212428340) (lf 61026049810447) (lf 61026049810447)) (node (lf 64327403610133) (lf 1130538758749208632) (lf 64327403610133) (lf 64327403610133)) (node (lf 17249001657) (lf 127556503011396) (lf 17249001657) (lf 17249001657))) (node (node (lf 117108525670547) (lf 7822122127965194256400) (lf 117108525670547) (lf 117108525670547)) (node (lf 7986372631) (lf 140754333794312) (lf 7986372631) (lf 7986372631)) (node (lf 1826971) (lf 1153003977105915912) (lf 1826971) (lf 1826971)) (node (lf 3293461) (lf 1153022670817132582) (lf 3293461) (lf 3293461))) (node (node (lf 237595) (lf 7379508360984463310872) (lf 237595) (lf 237595)) (node (lf 17248526513) (lf 137998642118676) (lf 17248526513) (lf 17248526513)) (node (lf 106994141370981130044981282) (lf 9395961868) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391829)))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 1335431) (lf 1335431)) (node (lf 10551816850382935736334) (lf 6641602571436743295004) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 97926681079912863791333380) (lf 1130531059885998102) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 9530179598) (lf 7852630117) (lf 7852630117))) (node (node (lf 900803497552822404) (lf 711654507528044572) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 10920940896786848186376) (lf 954857684640301100) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 59928820162629) (lf 891803996086911014) (lf 59928820162629) (lf 59928820162629)) (node (lf 1648378493627318318) (lf 108862657576996) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 26939175837705) (lf 117660831105100) (lf 26939175837705) (lf 26939175837705)) (node (lf 8781505959783715618958) (lf 117661971955796) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 65426780905495) (lf 1130531063107223622) (lf 65426780905495) (lf 65426780905495)) (node (lf 1720444884026638398) (lf 16509747288) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 5838675991) (lf 7895990169053459496976) (lf 5838675991) (lf 5838675991)) (node (lf 1564861) (lf 1130531059214909452) (lf 1564861) (lf 1564861)) (node (lf 14832803997) (lf 747672310840082440) (lf 14832803997) (lf 14832803997)) (node (lf 3457321) (lf 140749837107256) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630683653) (lf 3162479) (lf 4630683653) (lf 4630683653)) (node (lf 1368227) (lf 7822320292945868685340) (lf 1368227) (lf 1368227)) (node (lf 15503794375) (lf 12349300792) (lf 15503794375) (lf 15503794375)) (node (lf 7449944167) (lf 1153003977911222292) (lf 7449944167) (lf 7449944167))) (node (node (lf 24740957921293) (lf 86866519416862) (lf 24740957921293) (lf 24740957921293)) (node (lf 90673421238059478307651620) (lf 98967723868206) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13624729743) (lf 1130504673351368752) (lf 13624729743) (lf 13624729743)) (node (lf 9224480056519836713138) (lf 129753513033766) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114908697043081) (lf 1144030866671910996) (lf 114908697043081) (lf 114908697043081)) (node (lf 1089970077883973778) (lf 9127026696) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 48934106603593) (lf 1071984265065775208) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227907) (lf 1153012775078117412) (lf 3227907) (lf 3227907))) (node (node (lf 963857191877664902) (lf 9664299024) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1548349) (lf 1130500273023090702) (lf 1548349) (lf 1548349)) (node (lf 2089183) (lf 8560172030501967134728) (lf 2089183) (lf 2089183)) (node (lf 3359035) (lf 1153051260133146692) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764803079) (lf 3473789) (lf 4764803079) (lf 4764803079)) (node (lf 319495) (lf 94568603549726) (lf 319495) (lf 319495)) (node (lf 48933166964745) (lf 16846258284) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781959) (lf 8707691946493453205524) (lf 16577781959) (lf 16577781959))) (node (node (lf 774698310208405636) (lf 107213927055404) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709976289488486564) (lf 9371954891426951331886) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027399313) (lf 140754334122032) (lf 14027399313) (lf 14027399313)) (node (lf 69826975162455) (lf 107764488110136) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1220629) (lf 6641512492847125954576) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 85221278679048) (lf 103915996881045) (lf 103915996881045)) (node (lf 778323) (lf 78074452492296) (lf 778323) (lf 778323)) (node (lf 3195149) (lf 8707908128071660404772) (lf 3195149) (lf 3195149))) (node (node (lf 10330573028832560971784) (lf 7822131139562495524888) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1040447) (lf 738675560972320788) (lf 1040447) (lf 1040447)) (node (lf 1153045214564942032) (lf 8707908112678497615880) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3293511) (lf 1153051260938453072) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1122313) (lf 734172511369134104) (lf 1122313) (lf 1122313)) (node (lf 7046832167) (lf 116558836432926) (lf 7046832167) (lf 7046832167)) (node (lf 114912455614601) (lf 1130512369127571492) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941613) (lf 7305739397988488773654) (lf 1941613) (lf 1941613))) (node (node (lf 11745239183) (lf 1008905279020490804) (lf 11745239183) (lf 11745239183)) (node (lf 91277957880799342247591950) (lf 13422395464) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 102762974726248130400632852) (lf 936856485035114564) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443580601) (lf 17181474884) (lf 16443580601) (lf 16443580601))) (node (node (lf 99516071190661) (lf 6641539514444890226704) (lf 99516071190661) (lf 99516071190661)) (node (lf 11437512784544570687510) (lf 10403020812) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 2056395) (lf 101164197019656) (lf 2056395) (lf 2056395)) (node (lf 3375389) (lf 1044926379995103270) (lf 3375389) (lf 3375389))) (node (node (lf 1269907) (lf 8265042148516679974936) (lf 1269907) (lf 1269907)) (node (lf 140750240579768) (lf 1130534358286712852) (lf 140750240579768) (lf 140750240579768)) (node (lf 1876163) (lf 17181016076) (lf 1876163) (lf 1876163)) (lf 3408215))))))
set_option maxRecDepth 524288 in
private def p30293 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a422f2c5e5087144ce3ae87c70fc210de2048436a263011404d503b847e40ea289c1e1013d143e28785690a2544be29586caa25b011404f442f881e10ba895c439225303c43b387daa24f167c109510d8af215cc29847cd8f9a2154034910ca24b15e42985123881e013c216512185d21a7a88fc6710d1544761859070a237181c304802ca233192434f51178c9210e288ac05f0871444e02f864aa22311e433647d390aa209c2fb452b8a561f4a887d0a1011144363ec90aca207440c044510b880e00dc210506b83c641aa884c76d0f19428685087cca20f00dc29c51058cae1d1a881c75d0f8e1f84856464b8812192c28c843aa2030c3483850ff87e2170c11742d585aa0b2c1de50fda07a1f6287dc7df21f6199a39cc7390f95182e30586aaa1f7205441a50f9a12e20ba29cc4070c4613cc21045378a6e15c429c50f789d214d287ac4f50841402e207900aa1e7192c28f843aa1e3197c038844aa1df010c09890c08ecf213c3b350ed802a00440db436d8dd206ea1b4c36d07420da2875c1f90b4e0f9438e8fff044543a62dc843d0a61439e2cd90e58b62176a81dc07b2075438e0be859f0a1943862d985dea08b0fbc82250df8086026400d80de9c8b06fc72281d31dc906fe0e881d71c9106ee0df801d0375437686e90df1d4a0a3477350df85220a6474d50dd9b1235fc1478d78a1b708f402682508d2f054c0c646938d2e17ec34950d98b2a030c84086890586435e42f87a7908e1e9a86ac4cd098a02c408750d385460c0212cc63b04b14346081802ca19f054c0dc50cd8bf217ec35550cb8e6a17823f6c76f09521f243f650c98aea131a863c0c314914316055810ea18716e42c150c18156037a85fc33910b30e7442c885682b707f40ad8582a17b05dc85b4271847e198413844af87ce12ba2f1c5670ad613122f0c5e30ace178285dc37f217321ac3ddc8510f7542de2cf85d084630fb4118421783f6085a85ac0ab01b942ce3ec884990aa2122858c241055200b2391c7230d551f5e1f383fa8e731ce43eb8438a15f007c30950ad8c9e10e6204843890971024034843a908b211442550ab874a0edc16e50a980a6063a853c23f0cba184a852c65d00de09b2851c06b2115428642a8756a13f1f5c4298754a13b0a9c18b509b89f621743fcc8510ff14266309870f0d72160a42cc8670f7d1e6e11a879b04911d2e42c874b1032173220fc407083d10d620484348f2f1e5c84bc8530fad425684a90971d7a09cc7525097851609fc74b50959d323b4c13c8eb0a1270594723509180d601c426346b58e1e1ad2847c4070c36119420f508d8b66176a35ac6b50b05422e15380af021d42268448123022a3872844cde9023a37d2072c5c307e21caa070c0e100260392843c1f907ba066c111508587d61c3437187310e5142061e486890e2908be0fe822e8abb16d484044af854e0cb418e44a98952157425750838b0e15242e450818e1a1ccc83fc3eb0e551016292874d0f1d065e0fb85cd09ee08220c8c191002a065a201c23d008e18e41ad8256814710141cf84028143028c00880a0a0fb01b4050473d80a610aa39dc00f0e7a1cea83dc5cf20f31c7c817c865102d407e196901e8efb21443be400b80160004817507787de1cb283ac62d085141ce317866c8eef200c3ad4747847e09ba282c7470eed140e28185050b0541c611f865704d941be36a8706a0db104423e86550895202602981928e871d0c4048552a0d7054c0de472d8e1a1cb2834c23f04d110c62078430a0cf103c11e805500592f5631984288ee700240008772907f214c41f452b8e8e213225ac4b1096a14ac2c14bd397aa2f4c2c150658c7601542165063902a1f4a3b9c16d0ee6154a3ccc80710aa1e62830c5150aa5417e27a89faa0bb05541de40b3840202ca182c309060a0ef2817c553205e1082401c84510111e2e401878aa0b712e425b831c8ea71e542e787531045412e825878aa0b31a6418e50578e1a09c432e86610e594156330826ea0a708fc138505182b206da827c153036d41361eb8214a097219c40b5049830e05dc016504782e6060401642158b3e0852118c5c103fa043411850458e1a16fc354872aa08708fc3318270a0830f4420047618f9e213c3b0503f8e662c62819c1fb206540b63e88775908a1dd241dc84f10751dce8168772a07b21543e6503b8cc609ba81cc83b109e1f3a3fec8670ff940de3b68818a06b400c40c480390ce215a400c82110051d363a68800a0670f4410b479b8fa620543cd5019879e4062818c553205f1f34816c855100d1c9e3868726a0571f3442a8830a0531ecc428885ca04f0a9c18c50259ff22182811c0b50cfe4062810c86510ad407e1e783faa03b0e347fd501b8482090c1de5019854e0b8a3c0c2791d591d3e3a7876b02551db642d87808ea31d443b6415b82b608ba80bc413082a160a80ac4e50a49404e15383d3077940460fb85990411403e1ea817b0ba140362cc8712a01718dc21748258e7220942fb47ad908e1eb23d4c8670f5140260a9802ca00f07f4118500589d21432801c85b10b14006433878a9fff21b43c9c8210f25219643388649ffb02d41714ffb879a0fea7fcc7510f0d3fde09585d38f02216c3b4421583f605f410a45d183f608522acc5d30ab217427fac67d076e160a7f9c4990989) (ReplayFast.packedGroup 6 0x1f2c20e4f458b86401a4eec03b2311213e427916f1e8a39ac8c989dc93fb188c21049dd93fa069c4ee5193a30629ce0cf819b14e527768c189dc8e7f1cfc078519180923cda8c7c11d1d31459e1e885d0909f213c7a2916f23362c1a7abc33b02b93d3e0d38ac4909f01c44298851109e3d3c09e8ea51d2e09fc74c4f4f80e23d36021809c9e8b3a848b38f4c9e8301bc04e4f3b834e271a79bc62d085926de79d8f451e6e09fc7a0473f8ece1cfa427ce151d42213c8c591931e9a45bc8b29175231e18ac2848ea31d3e3a74755919909e62c0239cc6430e71213e42781e71d4226e47ab91931e9a45bc264919d136d213e8c98f571d4226e47a6916f0992213c7a78149214b0c348524f57a32645bc03888531e9e079c8cb4f4f9cd63a8c0308ea51c823a746f68e970f92054401c8407014e08dc8c84f4d9eae01c44288f4f1e9a11947ac51939c2a464c316918fa316463a8cec08b0292415c8cb5193a32646740f38ea11372459c8b789b701160524264919f20ae3a5a8cfce9f081242b43ec8063046e39046f68e6b02a200e4053873aa33b3a844dc919322ce465c037919d20f605228ced16f136f26dc8cdce9f23333a8c28d8e6aa32f3a5c8cace9b05063a92805c5072015464e038844b0bf2012421646fd8dfa3aba8c5c07110a1459e8c5807122ce3a828c5d18b10a218b48c7c811099131fe63e8c7f0b05462e8c58ea0a307170411645e58bca107a8b7d16f231d45de03681bca2df464c036917710a245bc02280430092460c750519380da45dc428916f00923d5c75051918e6e1f2a8c7c06d22de463600a81bca307024442789b99c2a045c6f6484f936e45948ba884f0a1626e44da853d1d4545de8b7801500da06f403681e522ee3a6a7a7c46f08c63d3a8b7d18300da45bc74d518b9d4a11bc75151898942423a359c70b0d661c228c1c06d1d42027c0f0917710a213248b2916722ea19443368e411d460e0c316862b1d3a142c1b48eab09ea0d1c57251779d4a460c264917720ae0a5474c5187807213d4250841ca30b00e439d518390a63a948bbc2831d2d45d62b88579098d459e75184571d3d458e066802ca1eb1cd405150f38b6e401a86cc72f0bc13cee86c8f4304f63cea86cc283052a3cd283dc4c920af0c347fac65d20a53d5e7fa8f57089e3d327fac46308ae3d2a433c5c107e2401a007c775001d216e2e0900690ab1bec05148538cc6112a428c6550895213e84685b322c5065e2c68196908f103c83d482d80ee41a207dc07701f520ae1e490d8905308fc82b48218e223fd240fc07522ed20560219174902701ac8b348118ca219b2407c40921e508260fb8208843f07e410f422583f20892124c2350491082e0fb820a841b07dc106420583ee0812103c1f7040d106e203841a883b101c20e4423880e108a113c1f9044d088e0fc8222844307e4110443b881210ea3e4c46921e91e563e487948f131f243c4476f8f921dba3e1c8210f851fee410881e8fd720843fd47c790421faa3a4c7c70e911d763e3875c892f205424b4745902a1d123efc8150fbd1fa642387e88f3f211c3cf476b908e1daa3d9c8510f651f0642d87c08e83216c3a047c590ce1f123dbc8670f6d1fce42787f28ebf21543af473790a61cda2fbc82d0bed203641585f6901720a42fb4565902615923f1c80f0ac91f1640585648f8720442b247c1901a159224bc7e3092d0e763e2839c8f471f0c1ce47418f820e72152c7a30549003e3a0800e8e7f1cfc00747378e6e003a3a2c745001d1d263a4800ea24f07ec893511780ca445a878c41121e1444e22f911284b308f412c50a5847e4292856c06921591cf6207873ca03f0f9c80f507f8e1a41fa5eac40f17a941d62079074a30301dc3a3415d83fe057235fc70f0d7d0ac612082b08e4b1c3439247298e1a1ca2395c70d0e5509ae11f826a842307ec108421383f6084a10cc1fb0431095e11e825684a708f41294255847a0952215c40f085519f6388867c88971044225433f84860cfa128c23d04a108b60fe822c846707f4119422b83fa08aa806c3cb201910b6207842c8853103c214517f80ee415283bc5bf20ed210632f8840a2fb01dc882511d80ea4472072c70d01c9419603d904284db103c8324269805a181c13640fb847e06ec07d8268a2f713a42985179835200b28bbc137013945d609e8098a2e71994383517180da45be0f2809ea0fb079483e516d8d661bb28b5c06f047e0c2c13642e78936160a170c2e107460b9a8b4c56b0995459e09b8098a1eb00fc87a51658ace458e2b584c6a2c318cc89147878f0e0e7441087c4a2bf01bc137c23f0cba09ba8aec06f20a9456e2b48530a2b319d47f9515780de027a8aac73b0fb1454e2bc853aa2a30ba4078514f847e19841355055847e41523fbc85b0fed43d6203861b21e9451e20491468843101c210514d80ee09c28a5c64308714526082802ca28f146c21d5145815a160a8a1c6770b05450633a868ca0ef1aa483b512d83ce44b2260c4c10b05210620880790a5e112a413c69f0bee210442a8826a0f7014c21648398b4e41ea266c855107113262648573099944fe31184f90d951d8e42987629087213c421513d85721884252911e8f7f219c3df839ca27705440e4913989ea00fc0b6513783a613dc2a95133a266022289ac6290cea)) (q (ReplayFast.packedGroup 6 0x158c27f528786624072942c6890b2a1c5a941c5b50e5e1772840c59521014a0619c86c924d549fe3fc84fea4e7126c939527d8e8a17da87ac39321e949ee1e286c90e2549e64008524a4b30f5c06b821102de05e4907856b011600b48589259026e02ca93ac0d524e949de153832f01fe1aa41f7831ca4eb033c016527381ea02ca938c7c310c149be1bf90b9a1721c72936c1830a1949ae1e292350e2549a63dd878ea4cf1974135526584ee3daa931c39307f5496606b821124b20b8a930c2e324bf495c16e525d87d61cc41e7925b87260ffa92cc2dd02f2495e31a8256a4ab0f2c2cc867f0e29494e0bd8366a4530f3c1969228a4a313a4299524f8d820d9a1bec25d06f949361c980a2a49713842f0524989c24382923c18306cd49162ce92438e6a49062d985dca47f1cd41c780a2a47b1cc4200523b80f2413a86bd0d7057d1e8e19c825d0f461eb417e523987ca1c747ff8224a46f058c1045235a0520d32919c3ab05bd48c61f58733080148be0c485d089f71fe427d522d883214fc7db522b866248a61f38400a44f0f9c18e52258b3a459a911c6e10e39488639a9214a43f0ce43df521d8b62177290dd211094d48661e0858f018e485e0b4820ca42b166c2ee521384b60c62906d20d03b148463f487849003200443647c78f8e2182255c85f0fd212aa907c0d7042d48363b6877aa4170b74904c2ab0d19481e0288250a40b18bc12952038b3a40ca900c59d042d47fe3b58790a19f078486751fd83aa13d401f9031084147ee31791f9808e09528c5c481231547de025819503f6083c2c148478c5a211a804c073201147d60ab802c82ab055419f51f38b7a08ba180c3db06021eb43d149fd89f227f2754c0751d5147c6019846b236147be0268254a3db18e412951eb87ea0ef2888c62d2221448e31d9122a3b701448ed51e98b7a401a35bc01104ad1a5e35b833e86bf01441af825107ae1a5a8f3c0510c720d8412b51e58ffe14828f1c04f0855478631d867b80aa10c2158c67b0561474618591d0a3bf054c1ac8192a3bb0d6c12b512380aa10ba815d02b083d402e316848322451306029900a88f318b423c44bf897e13028edc62f23b30d6412b51d78c4e107a8eac4830cd9474e32a866ca3a304ec19a51cf80f61d1a8e6d1c90e8e17e412b91cb86a20c1483451c9859e0d5c128447988f210b28e3c2c90779471601881132381470e324805f0062048484f8438a383016488b909fa13e02228dfc7f90fc546f631c8256a377159c29a51b98bf209528dbc1ab02b946d60379104a36718bc12a50c389d2430a2edc5710bb546c627a8420a35f01b404c51ad8daa143a8d5c1e1013146a6036809ca34f146c22b843aa34b18ec12b51a3879e0fec1d582e2a3431224336519f8092121404e519d8c7609523b0c61b0ec1466e1688254a33307243eec7f10a361d0e3a187dca2ab0544053803922a9465e03681e50131455620491550fe146560238250a327012404e518f807e101c0a8800f2275461e0378098a30b16e4298514780e2120404e51298b8208ba83dc049090e02727fac06b01313aa618a8ff48fe3019c8a34003800638522f2c03b094217923f7c5cd0f8220622f2c4db0fe21fbc81e90970bc939ae032911705e644a2617c5710af2132a4dcc8310ccd213e2bb8581098d1bf687e91168bcf01bc83d45078a0e10c2001c9b90866000c037884f0bce105c882848a8bcf179c4278e9d090e3a922f3c9b900ca000c427844d0c8610e484b882f0bce213c22686430cce186437e8eaa8c2b10cc26445e78bce0a5474d45e78c86019421c9097105e155c3ed884300de30bc33385e70c2a446475382e920a63906301868c985f01bc75490571d3126e6001903b1d3d1d863e48517a056199a077c3e90801000e0018e1481271b5428440039d2e3a84049918f01de213c2268517090e3a6474e8ea300ca42b417787db0ece03c400187d9207a14e413d8e9b0dfe3aaa28bc51704fe3a9228bc0931d31032e31080a700760ae40658761083d03be42780ef0a2d216e1f4885a8a2f024c84a416b893e423a054c517211d024e70a8e97015246147518ea1109e08dc031844d215a464c72087d90ebe40f42048481137205ac049813d1bda461c053803b0942032439d841d0406053c277818e937326e440a806d1cd6466c7578a11039e1c0474d416b909e464c720848102d630bc735919b1d36073c4b24e41889a3a8c85687dd10061f6481e81c31c820784735851b0aa613cc75586fb1d5d39067208eaf007e14e437d8eaaa30f39048c38deca327121c74e416b80da05aa8c2c84f015203be2408e9e8153385474b80a9232a3a84427844d232630bc036881513723a7c20490ad0fb21f6c3b38063046e37b405380ef043606e4867814f230a39028c9c1e5185d45be30c8666985f39ac1bc8ead0dee3aba2abc6170ccd02a674b8e15232a3a8c4278071089a3a842ab80a9102a26e47528ded13ba128428bc7cf0fe6136a1aec35d0a1105ae8c680988153213c0f281e71d4a018c11b81c3080e11347508517016a39ac6178e41007e1f2427a81510f961f4439b8775100602a40b54517889a3a847358ded0a2e39022abc84f08f63a7228bc03f014e12848b7416ba27605ac2ab85530786163410585c70a2e46263e2877ea2df101c0a884f50e6e) (ReplayFast.packedGroup 6 0x31da88dc20103fa446626f810ea0c71a4c15b4cc1874a0ecc90292ef00a20d9a659c2b70cea32cc6608e6b8c521a3a664c03500622e02660cc8718b132ce15b8675074a0edc16e8c8f8c6a1a32643cc39052e2d025d7c125023e2e5a5d0c5810aee131254fc0a7022a39aa549c0652255288613c8c749323137c0a648df881e104424848db838240ec298488f83fe15bc2be820119820d745f2850b09ea0724447888d00590d760ff81fb0ade15f40c7835d0319017602f805d198a40ec649483d85320a4465e91d918e920860ff820122351ab62c085770ca2195426246038c061a5215bc2b7187118f609184a113210dae4c78a2101822a6a15bcc5d074a0edc17188df0c7a2d0415b8049188a0ae464342b7965e01240238045056e2e041458b9d06d61bec5d7436b96f62e045c783a50ade0ecc2be8ba706d61444549463d96fe18f446f86ad104220f446d829709762f3246dc29711b6341c02a89958512321246dc11f08aa032a41ec4b7052e3472410c6ad023e0ae403f83a5076e0b8c410814d1321208625182971a591ab6356807f25d60ae446f83a5076e0b8c0ff856f0afa080483380510c5e0a4c41092e30a2209f464d8be11966129427c8a9e904309f464b46ad8c7a19443a340cb894a032a31ec8df002e00641d283b705c616042bb83ad0ade0ecc2be882117420c6431e8289052e0a4c46d86ad191634fc41e8cf091b70ecc2be8b81173a2e2c41ec62f0cae415488c46ad8ade160446f85770afa20841db83ad17420c6431e8289052e0a4c4ca831d005e005c00c83a505c6047c356883d094a332241ec2b901fe2642356c6ad1a0e188489e84a508aa20de41e9063083d1ab63248409057219c432b8c8f18ee33843178621227a1294309883711b61ab44124c8f8cae0ecc2be917d20aa323c31791198c264b8c35f4c8f8aee10cc2be853b18f2302c64784a50a3e2a824cac01700320ecc2be8055190a446463b463d876e0eb45d083190ade15dc2c0857d1042237c00b8019076618f44ca841719fe0a2c1438b6316a2446632b862d20aa184c37f86be932b18f459782b9074a0edc17183ad17420c74630867105d22d5489e84a5106e20fc07f899122324b9a31ec3b7075a2e8418e80ff11be011c15b8049074a0edc17183ad17420c6463081fb0aee15f431e8cff171e0a2c683915d22fa344c60a8d030a6a14745128aa10182265231ec3b7075a2e8446f8047056e15bc2c080450ce20c6417483a505c615dc2be863d170244f42528837132220fc091869f1d42192482d8c7e8c7b0e942b783b30afa0a2c143863d094a2e745bd8b8b0dfe2e9c286836b152713e41a48a928c7b1884338868b106e20fc34f863d0e8d4b9e1db83ad165e2d64091905b16b933fe67f805500922d1267fcb55008e31e2664ccfb097233fa5d0cba119924b9c5a292eb052e414c32b8c84a5cf33245d092eb05120a2c829865716c54b262d492c8999333245bf4cd3840207f49734cc991be0e941db82e317420adc0248cc9190e31e2664c049051609cc55284a51a0e41c464d4ba1840207fc83388df008e0e941db82e317422cbc13e8b8320a6195c14b8b9c97430ae45d08c87894a2a925d0cb5504fa326c8298657052e341a46fc3a5076e0b8c97783a5076e0b8c46f82b7174109a611f8268974307fc10092f0856f321c15b8ba0990f0ad415c8c8691bf0e941db82e319a62e1c63a82bb03fe080446f84a3094a3324660840f005a08fc3008c93085a121413b8b4ca5e323b4474802ca5df07fc1008255047a17fc01648df83fe080446e88df005933fe67f84a3093e2e3a67fcb97094a33fa976d2e9090e4bae975827305122d22975cc7304fa2d12974d2e9051609fc63952e9990a09cc65452e78272043a972c28b17390ade15b8b808e8714643a1864aa5c70d6c12952e1818e082a96fc415082214ca96ec6330c62142233cc7110cf2160a058c59f016202ac2c183a7042d46b62c692368317062c8d652db836606d401652d98b4e07dc2c687c0a5af0cac040812ea5ab16f40d7822ca5a716f40d7822ea5a3163496152cf8b1a4b0c81b85cca59b16349618823a06e173a3b7c76f10454b2e2bc85730a694b2611282c7a0961732160c2c7072a0b02963c86520020f9495082250d32039c26751538b72454c26752c589d216e421e90e90a6643ae36c819921d54b0e1e380bf04154b06073814889ff13942a084fea57f16fc39450299b2a3d7c1428f3c869f40a41a752bd8b721124267431f8dd216ec394431b863e0eac18d51278b7206ac29a417d82fa449a94cc3d5253141de3749076a57705f428552b9836207c295bc59d201d484e1509212a56b0fac39992a2a56702d410852b185460c9c41552af89da0572956c3e706694aae022809ca5530f9c1e892a587264a92953c39325154a9639a83fea5470f341c683fea4ff01d4834485da4fe2172950c3e50b5e1c7a94fc5b50bb94a7624d80b2a5370f9c19883faa53305ec10852978c6a0952943c7352495493e0af924ea50b0f9c9435219878e4864364878910c64a12305c6050c1541661e683fe8f4b039c82c42bf8f7e1e9415f5295871e0ffa949c63504a54a463a087b906f51ebe3c987aea51f166c90e50b787a242da946c73120894a2e1e883fea5133fe41064563869a1ec43da87bf0fd6))) (q (q (ReplayFast.packedGroup 6 0x9d45a84c3985a61a4a301c1fb0402180a5eec5770b022e5c2654bbd97ba2ef45b1452b8a5644fa5dccbcd05222ee2605cc1d0522302a5f8c00316812f1e169868e97272e4c5e34be197c20a341408c7297c3325c13b8c7697bf33ac1488c7695370a6454d4bdd97ba32a413b8c8497bb0a141488c72978f33ac1428c96977b2d2413c8b4497270a641408ca896d30a3c14c8b4495372d8c1468c849443195c31e488f840207f4185810e8c070b5c06d42db8c6a0b6c12a4003911e46d461a8003187e09ec13a86029413122c04e488f800630fc62c828f052a180e61882b51871000e1c9800286bb04dc2634003800607fc0fe8c09056f01b40db42b5808e321a054c62923a5000e001804500922f74622856f0afa142c62a84f50392282a046c5770afa0664299856f0a16312c5048c548007000c02b868d03fe080415b405783fe0804306860f0059000e03880031026015c427400380ae2a6c510808d00ae06642bb857d013e02640548131056a180c240853306ba2f840018273111e332a15ac58103fe15dc100823f0569288604680571536027c5b4823f14412a6e2c085772121180e97486029443121c9768603999e2884649408d80ae16042bb8635190e095416d90910171015e5de813f028602e4046806f0c0618d412b835900ad180e8558a9b0c52180c3364057977a04fc0a180b900e201bc09c826f0ade15f431a840304ae144405c8057033215dc2be853317c208dc62a834114122f1c67d8bf11726029c8c74a0997ba28246224bbd84de06642bb856f0afa028404c844d091211fc02b806b00de14cc1ae850b17c22f7c31a8c8704aa0b6c5de8d0717f234745048d2e977b08dc322827f177a2e1c6658cc522aa2f925efc57d0ade142c2bb81990a662f7c63c8c7d1412320413c8d2e98fb347413c8c7c98f331e413c8d0697bf2fe413c8bde990f0b4c94b4be18afa15bc2858577033214cc6528c9f19362f84504c51b09ea07245044c7f8c724772630c811099d313e22a8438984304fc7a64b97861601d482b8b96937b07fc10089bc976f477412b8baf86b214325d0c5af04492e5e2c0857720ca13125c1c59907961c525c0ccdd04fa32e25bfcccf08c23312568c46d08ea340a54dcc3918b209fc61a490b9216324c14b8ca8921709f41428cce90430a4c64b46ad803e00843288b82801f003c0b6463d8c5219b2319c6e90a61123e05c8c3916fe045408f8bb700d62d0215bc5ff0c0200b2137c6330092121421640b981720adc023826f091e30e215bc26f187209fc4108747186909be62c80a901720adc2c083b70aee0eb431484890cda194432b86550632334c26740a98d5a09bc054448f851630c215ac02d0822131a054cb9701721ab411f8c3903fe08040548d2d17421044016804705163a82054c0b90d5a08fc2c081ff0aee08040548047056902a661c80b90d5a2e5c054823f16d20edc1d283ad05ba2e84821831d1702123c07f863c891f341c1458c78856b00b420884c481530acc4858ad1047e2da454d80a908ca2e7415a8c84815308fc5b48a9b03fe08042478c21082200b40178b8102460ad425080a919092e069728b80972f44143564ad1972e0ad47504a9b95a22e3a4c7c04503d91ab605c8c39056e2a6c4c78ba125d218a435689b3890219b24c7c9b3131e2eba610c5810aee15bc2be8b93056a31fa5d7c4c318952da60ff8201081e012401649b398720edc1d28a9b05ba0adc2c0857725d244d4265498f88662a6c61c8ba116d24ba24b9c9b312e6031c4c74b69856e19d41d283b715360b747354ad1856a31e254dcc4f017230e45bf820103fe08f4023802d20ce31142b7857d094230d413f827b18b230fc8ed850b18aa2f7427a891a937b08f4023802c9217011c977448f88662e8205cc2b71872321c56889bd017218a48a08ba0883b45f461040b983fe07ec10081fd173a2d8c6968d1d00622ebc22d840900be2da454d82b5190a08f4833848f1a0e28f4485890f017200b40288bf902c21d5c04481c3038a31820b0d03d0e76058420e4a9b973a2d8c6968d1d175e2da402f845b006207fc0fd82010512321411e9067091e341c51e8a9b121e00b4028824b17f22b8c0b181690112428420e4b6983fe08042508d0720ce26524ded03b13792d7616e8692937b26f45a48ad116ba2cbc7208655056e104461c83b703fe0eb42b7857d040209ec9758b51047a419c8ed8b55166e142c5af84a109ea2e0c18c8b6905e22b2a5c1c629076615f433a86130dfe1be435f49bd9c822b4461c81ff0ade15f41008baf04fa0a4c9758b831946325c83391db1936142c5f08ca5094213d40a689bc9c83321c61c8b6304fa32a2659c29319d531868768c1c95a3321c62c8cb318720adc1db83a50c52418c16e8c61165e2b447208b5916d20edc1d6866d089a2a7c599911b0e8e0c62568cb69040207fc83383b7075a195c32a865310422d2418c805105e22cdc5b88b5916aa15dc2b7857d16be14c428584f50a322b42630cc61196616042bb91150caa133a88acc6119660adc31492f11c8311f43364c61856e31842268c658c5239043364c61840207fc1d283b720c60b748338cb31872311401b8c610fb240f41498c3f0dfe476c9738c6498c3318425c8c4b0c924452978c5810aee133a973c9fd220e2fd2895c2890526) (ReplayFast.packedGroup 6 0xf2c35646a58b7e1a922b7c0710add2d3602091d69693164493d4b458caa44425a0c46b220d27f601f89fc967701b48674b3787ae483a599c59f245d203e033880e965f0fa487946498c920bcc338869e95a30f4410a48258b822092283c6370a0d2a6e02a919c9443121c8c8485380f6214a12cc05504b125c61f2900110ca25c24cac3e925a525c62d788db04461b640cc853492b3165c97049338b6e1772485c26d22c20b72470c5d1042e02ac82448db87ca1c72462c3cb0b321db48018209249e4032456c59102ca0f2c104488f8b56488a41ec5af2002219411183750e3917c62cb85f0904b0fb408682329043035c94c47e18b4a16342e6479797362e642c14405880a088a01cc22523fe04b2007c0a70072003a3bbc5ad033a088a3b8c33308011d9e2e0876581fa401a3acc5cd0e9340bc38e473b8a7a405239bc5c307e21ca2373c6d524d91ab62cc820a8d4b1a9437387248d431e2443187148c9b01d413846038d42184a2f8c0c10415160627b834902d915de30d8517220d15be23f8c208a0f014c283448f8902464220ec06d02a607840de43b380e6070216dcc4518aa114462541f5804242ba078c70107f5038e0e9905e817302e44af816512e102e60b4816712b101763cb8438806340d438a400398ba038c0018bf11216017410e80b900f6000c5f8805d043a02e448580750061017602e8ccf052231d202ec297132900c65f885810aee133c33a8003076615f4485865d03ea460402e8297051234745e68c1d190a102402f81190c6a087405c8b9d0042004401880a7214e095c1ac835b17f21afc0e28151229e0ba407887650ece1cec3ed87590be2313c0448d0705af1134136405d80062dfc6078cc5199e0174148864318ea10e431a821d0fc202e42478b870eba00440188089107a07145f241f583ea0a6414b8cbc83eb32cc66740038c5245040fa821d0172000c5a082db05ae01d403d92f085b71be416d80031682195c16b870117010b6e0fa821d0172000c5a082db0e021ab45c083b7075a01d418e826a85b718a40fa821d0172004412b802100062d0411e83b7075a0ecc2be82d700ea09ac18e86750c261b3c35f42d785ae208464942d784fa0a0465e421d809a0b6a0fac00303ea2d345a28003050e180c5a841f583ea31d48958701192107d61468289197a1c0466e40e398ba07d410e80e3187230c413b8c3481c716042bb888f14421dc416b866f01c50b5e3b882d7043a1b6437c86f10c9a321c16980111981038e16b87711a46000c51080e31a6a1604447856f0aee15f45e9844d043a1cdc6648749039a10723b8c6570ec70c34135474980b22e946aa8113213e192a39bc657190e00443a342d78aee1a64510888f0b020b5c337c47d09950b5e447873681c707ec10082d70cde0504246804f01c51cde2c085770d32133a337c1fb171519366458d55051a1be4678421d843a195c44785810aee40ec135830d099d08760018b49043a2cec326837116a1193659d8b490df20de45b8421d800608743268be100a2321a326c6f903c615dc2be81fd209e06ec03c8530843b000c10e852b17c2180e3808b748a570154643421d80062d5410e86ff0de22d445a4837316e1087610e800316be2cdc01f8407169208dc3148b6d0c4614e43e587d1108a14ac37c8b710c9a1abc89f8825069219bc5e38b448a57000c1d283b317c20d9c1699204843b000c5af844d08a202a45ac41f598ba000c0ff81fd0c06091431a8c8705a60144008802f04a60d040fa821d19fe2d8c5af8b370c3611a48d884f50fa21dd4401913b167606dc0e081c320c1087662c8285186907d662e86030c6a0b4c12983410ec64b8c643805500a2143c0178011009a091419180030aee15f446d888f20aa14d439b852b03ea2f345e58bb317ae2f0c568821d220d14ae60e8c1517b230646138c230c3647c427a86af225d07d602c81f51a5e340c5cc8bf51a6e2b4408981c5221e4b9a0fac1f50a3a35146898c050c3647c410ed02d227507d60fa81fb03fa14ac11c823b11c222b446283c7043a0afa295c52b180a1dc45d5452b80b2143c0fe852b17f230045f68b7b15a2441c2798407014e1f5453e81a10e9114ae3b88b9d174e2e3c56891070d5e14aa3b8c1cd00b2044c053918f1a0e343c56891370eee022239bc5770afa14d40178cff16be2cdc5978b3b16662dc4203913b09ea054405380610a3a1dc449987368c07180c5f8488f972e01d45b4460380062ef454d888f002201d45dc8b930222044c3018b9c9727000c5de88db18162a6c697888f00f6347428d845f190a00d40e6805b2265223e0018bbd11b6302c54d8c85006a34bc0e6805b0aee15f482a8d450a6a223c5c987550112113422f88531a392e4e84b911320763472447c003177a2a6c0fd8111111e2ee40898b9d17170b5c07048db83fe15dc2be81fd00ee45fc46d4b698276223a54dc29118611d8e001876316d22a6c5ef4b6996a22da45b1476380062e4c64382d300a20134008802f00aa415c5ee91d11682000c5c98bc118e601645c58d2f19d62e74683846b03ae029c089808923821d5468e876322a241925c5c05915a20a645f48b8b19c2339c0e987c90226443a5eecb930022415c5ee4b9397262d8c5a4828316a131ce67882991a7d2f065e6829917812f865f08b451692)) (q (ReplayFast.packedGroup 6 0x33062dc84c499170ec416e402f805e0f4c1fd4b3b8086026a518cd371b4900be1c7802e902701ac0878013102525466628950805f00bc5188bc304d6195c834807724fe453c12d8cc51aba2cec6454c3f90d2223a59dc3751c4928c67ff802e92a3358c71b82991c5d23be035805d01311dce035809d00bb004c087402f805e0174301c1110c0627c453380810e570e240cd8e711afe1a9687691ae8c07097475983891429155639883fe80bb00bc02e443b89ee003a1aac5af07ca3a0c11183730f2621b446d429f8b7e1a94301872a80bb4a8c398805d03da057c0bd829f15be299c51883e50b5e0f2c808877f2002219441e822311b60de4759429f87a609747598c37186a39b41ba8ec50dea2cec75e405d92a214541918111033206ac0d8805d04ba23cc56f8a6707ca16bc11187910f261e7c43688db0db20dcc61f8c4119820a7c0f98d7f06a609dc74d429f80fe078414f83691d361bec13c8ee6853f09141aa9173053d01761e98eb3186a3aec02e88ef2121017661a805d1d66070c0f0809d1c26390c2268555100e201481e8849212e10ec7088368887711341a082d306aa3afc761861f09ee27f43b986cb1d6a17bc23d843b1d6d254684f895104ba30d284fcad715be299c831c5ad07ca223c0d38ce692a30f4c4a8825d1d6630dc73683751d8a1bd475e81ed16770a3c8318e9692a30f4c4a88e1316763214848c26105920ef45a18281186d384e1e9836706c61bec16483bd1a5f30dc620828318b5254619d81c100da3214477c1f306a60986130828d05023a5a130cd7b04ea35e212fc25f05060a046c4425f9d7a0a646bd402f805e097c4ca8ad711e623bc951873115be1b841308eed0dde326c687426191e623bc6878c9b00ba1bec37782831e49097e1e981fd04ba30dc80d92a3132a1cc402e8d0f0c22181c4a889430dda1b84762405d9d66092c7088c9a805f0acc1a081111c2627c404083891afe3acc050912904c2097c2268d2f00da0cec04c9177005e092c0248e9b1dbe10f4313824900ba3b82844c3cb241a4042709ce1320862852831c2c906a60ef2830c7b70efd410e04090429c270f4c08883ff225201b404c824b008a0da412e8eb31c233a5c14786fb1d7935766ae8e110532384a697c3d300da34bc04c4f779eee36941468f3e9a1f17041178d0f200d417e1478e969a5f092c697504384ba0e246cd503980860b7281ac3eb07fd40b603b905699830f4c1de8cc102fe42c23fbc2a7062e409c07386991eda2e82393d267229e1c9a3bdc7f70ef5405603787469fff41a493f807704553db67ff92a09e8b4acc0974e6b8f6e1de26d6cadd010209746d68bc31ed939062a090149c57066c1bf4d3fa4ce34fa710c5af210d38562ca84a30e2935568ba85329a8b453c832906900ee14da69fd06524fe132269bcd9704f2378269ac2fb07320dea697c04506c534b669681bc93ff020404289fe9a5b0cec0a983629a470cec1b24d1d8b72214a689c6d503060da25ccc3d317320d8a687c1a919710abe157867c9a0f10f42464d03977a44242f8420582be060c10482050b2602fc555482987e2170c4144cff87560b9267dc43d099133c681d853699d706c4222853699cf3ffc1114c05848630123d2d2a10f4a2e82412c1af1049338681286ac99bb16148074cd38e220aac1de424d87a60934369836497b316bc5ec4ccf835a45e2665c06b0139332655b8ba514b1331654480ed15b933061e983bd06c6092c858474f8e9e1e4265ec53f202932e608490d0996707cc8d481ec995313a48714ca58b321c52651c3e10449042e0859148993f16641e58c810411308e0838c229937092c0bf8368992f38ac93f8f6699270e246424c91848a0d8a5dec0ed07c22ef2645ce1b24fe3aca642c25d1d653206812900c98fb092c85a4c79a18a00448604c77a0721a2a63ac175030a00b2639c3b10742085c5f6801b01561d1c1904c59a5b608ba627c1bd045d20a641480751e89312e05a86ac987301dc8294c318d821b5438985911645309e50781a713c1308e080802c983b05c40164c19867a1afa60ac94b129e184a607c0e70259302e2ca8599149119f624c867c980b0cec01646a1879216643508ba498030c645f8831c97f33c3c75082791d712fb62e88bed042d2fd602691b297e301d43a34bed8096037a5f4c2170ba2012c8604be584ba0ca47584be19c2a388414882791abe2f0c70b4bdfa11237bc76781171c312f760908dee97b303b41124bd7877a406c155861297a70f4c1a891c6979b008c0de4bcb81ce06641154bc7816a04ba5e1c06f20d121161a883bc8e5b170c1f8872c901b1b2c422880c91c3167c4704bc1a01a057c360850e977b16b41124bb9833207b25d9c04d23352cce1ea8b329757069c2d68222974f060c2874ba58b324b0a5ceca9b04aa011c24a4b9987620b925cbc35305c91b0e36187d297270f542e84b8f8b72132a5c5c43d0a6d2e1e41092588bcb113c2f24581807a16022bbc4750aed038e23580e2816307ec0584b818c6e10a239dc5a50e752dfe31f855696f7017c6274b7189da449a065c11501952db62d7923896d30f549294b63878648da5afc45b23852d6631691d480cf019c8d34b55807e46c25a8c15903790a9611c82a4892f102c24b4959878e256246dc5af11b5223e1ef888e8d5b) (q (ReplayFast.packedGroup 6 0xf6c90f52ef87b60ce43c352ed87420b8a35ec6bd09da0cfa91bc32d07ce0f3c91b51698ace45a28b6c70922da1c2a975c023002a0372974c02301b91e9680088650f4949ae364859102ce49aa808c3c320222852973c387069544ae0b1912a8e4316ac39052e5a31a40945a4526387d2498a971c5f90d554b860cf90baa023058c808512b878616648959010a5af0f3c20052b3833a076a594c5ad16514a5e072830f10cd49f632a8612a4f70f6c1ef8adea3631cc43944ba18d762e82188c3cb236102be18880aea1770f7c37090bb111d49b634c86d90e3549a616e92658c6a48e292cc2df24a70134927c62f04ad48e60238256a46f0a9c81188690f1a1e921cbc0810607058c84442ff86060e5c17f51c38b7243da8d8c76d200640441a3900ca35f195c5f851a58da21c2a8c6c3c30b2605a41045023879616643b6900320451e961f287a4a2571e0c3c487b310c60d2c38a82450cfe0b7a5d5c3dd1755408e35690230e293d0e1e28f431749438e3b682089edb01548d24f4382c631ce3c187b3069530c60d385ad06fe49a41114ba1802a0cfa5c9c7b30f1d0ff61f3832d07f92c4e00a801d01312ac636886129493009400b80dc944f44ac77349e7882a103c2844925823635f2490ca151c422cb241ec72b231a037a415c4cf087a138a33bc677099d1f1e008818e8e57006c00880de895316bc1f2822287df0f9441e432180863d02183c3e5174100be4928231005d0ac68d7804706c50ab60bd91b1253100be1c7802e840b12a43e39080805f249401783ef079a1552017c02f1511042e1c48e70805f0f3449283e707fe08141fd82b11eda1a64513818502ea0ab41a9824302ea0614492802f02220c1c4a7810a860f0ec41909187060e085c2b3856b13cd0c1e1d88321041e31cc32b90dc855b00bc395892503f60c8c08882ad060e04141de856d17d90ab60fd81111492085c2b3856b0996279c26784e305420ab4220882b1241292606f82ad015a0ef42ba89e6944f00bc492811104222e4c86f85670ad646c41d889e72182469c02686fb21b9279e7a18320856300bc0888a89165a0f9407082b11be220f43bf8cc88e5704444f391c30e5508161029299201e15ac2b3856902f600bc5968a8903da06641f285af04461e343c9900310da236c95086d9144e223c58990811561289e34c853103e615bc8778b8e840b00bc5448b2d07ba16bc524819904461e3480087930eda400c43688db0db2289c01783cb040a30c41b481f323f61c1a524c1111492236c44786d9164e14dc0f881ed087a01c48714a49805e21a4432876d03da0814513ca49144d081601783cb040948ce3448b18a45f1dac96b522381022852907c43d1aa929263bf8857174a42045244d558b723552541c19f03362a0a906c69901ce0c6a8ffc2ad253947c624c90c2a3df49a41bd51af86c646bc12a4f6d965a28545448f6d1c41477631a868e8e431b8439051d78d461a9c30951d190ca474434c92a0a3a30f740fc900110ca2e841bb80e723a21efa8eac17106cd4746150831c86ef0f7c2d788db06ee088a88dc32b156d431e88d831c9af327fc551cd891af609e46bc42b1a18e2a8c51340af815e0ac28e3c08113a9470e04089e6a18f02fc863516189da160a492c02f15ba458449282a310562c62492c02f156d248649089250059467636a859f233946c68d791ef06c546be1b1863906cd1fb6061868909aa10643f6812ea3531a4c76a453b8db214ea8d3c3d5030a0da40268210880b16b42a08404a33b0624802519b8f260e72160c0c30d120b0269ac78f0efa0762132c19b04ba0e2469a426384ca098c93e519180e606da8c7c3eb22f31cc49515177866a0fea551c0c1154545ce1f49006a2c30c9c55b4c8199022e928a8c28f1ed545262bd856d0a1540ae252902aa2831dfc1f1900117b144fe3d382bca277097c6bf8eb3050a3b9a78ac4e31e2944de862801121693d0e81d84ce9e6b06b48c14d919b223d0c9328daa9b23364414282911e6944d60369050a25f20ec419512b84f23aca893c2d106c50c5e035806f062d446e3538747062d445691983fc859b0f4c1a882cc9b23364413c8d98a22310c48f0804f05b9443e1f483fea20f197435550d186522b72337c66f099d325e2b9835581a202ca017c02f07ce0d5260cc3cb0be12f96149829704fa3dca1aac02f07d60d52533c6d50861254665c918286e30f2c8084355871e00bc1b8835507d22f0c64b80a28c0713ac37286cf18310dc61aa8be515b90d5601783e907ea0d54135927f1786195c4a84355805e0fa41fa83a907a63b1c1aa825d15bd0d5676386031dde434412e837105060a047998a6706aa3c9c6c786f103c20d9a879c25d1d8d438e0bf809c880b13942024ce787ca16bc67392a0a1a33b1c1b98eeea19f46045f8822aa15f02041c48db2805f0e3c01747f787ca1fda017d01f071e00ba855c06d00d608aa850c1c91ad90b3616683bca13f1704848c22f00e6401a845c3d3030a03641084fff813239b402282109daf215c75ac865111d3a0e7588e1905f23b5a736c0430131390e65c822a9c5b35845a9829516c9384e2b3856b099d35865a78cbf0532334264bc25b04d649fc32b8c970e62351484f4c97865233146b08c97053238b2708ccbf192a0a045a74d5da11643141714d37887a) (ReplayFast.packedGroup 6 0x470e0bd81f28047008c00a80de9beb12946fa45118daa14428dbc157031d38b613982891b39364611e91b698fb0f4c16f8c7d05c521166c8884519a22d3c1428c949ac338b46b04fa98aea15fc26247d7879a1f5a558c46d1f51258655889609c5b38b4149829719d9366663a85d097cb2f946cc51b784820b7a769c54f0a92258a6becd7d1da60a14758512789da449a85cc9590f12218c8404da184da10a439e863706d1366e6cd842a87030f7c85c8380948b16342c485871489256e4ad854b13051d662d387589b370f540c2804f04212f766d58bdc97cb2f946d0827f052a366a6d0cbe51b4209ec6da519187aa30141b38365047a31d289fd14d0a6108862d48753044144ae31a91f8a24f0cec8db499f9756267a868c26d21a144964928119023a3612513ca271d35446e54d90d18a160d84284504b80260044087472d8b7e1cb41f88841045d2f5e1e98bd69f873f0c7ea84611b9d40d689284c4983b011460e809e9ab33b4475d82731d45045608c81151ab1386e70d8ee3022e37c270cce19206a412c6fa507f834e0b1a825c1131b0940d608b811b1ab13dfe0388f6b808e02727acd04b0445386670e8de90242357a492ce19124a3b3a163c5a9058e088a79cc047199521161ab88449b3f05fc0b88cb89b273d646c982790522367a6c9cd93050a3ce27accf591bae09dc7bf4dab9b5637d408f8d849b57048c0928d5897bb3b3c5ee8d7c9b3336ac7b38f6b053236626d5d0351b560a0c6d35035850a0a047c545298a5212fa0d7c1af0a653a6613a8e989d8313a486184b10a6537be75d8ee505063c5a6bcc2f305de3b0269ad003210133162e7904b044930c61f092c886fb0f6c1be4bcd8af2133a558c54b1369286600d8bcc8ee3167c59b46cda31a44245d54195803a00440ca434b8d9a2ac217ec0fd10cd0afe57c82bf208a2b742df907f1ad61d9454483e107d61ca436c869918620e1419c837d0f7a1eb417e8ab7079e1dc217ec32505f908ce0fe8cc504650afe57c8b2d06960f4404689c90eca2a2491581f907ca2b7419c82bf01ae0ccc108904107560b743dcc2e300a2495a15fd2fb156e0f0419282a314060afa1a5c34b15f10bf615182fc86971ee46b58765165a296454483850696493450a47b99ad61d94199833124f628645968a5915122adc56e83c30b5e0a8c1c2833925ea1efc3c687b90efe2eac111837d231a2c9c0cc86d923862c8a5c9d04703e52a0e1c58a1486970ce40b1834b150609dc69a434b86720f0c0b18e2117260d2a541c3e503362a0a6b5c08d139132961e5876d20061ab465280b525e102be05792328ecb17041f48764950747bc710473786724bd2132d0db240e0842046c26507d616fc394808d0726099439b831f06da2a0c73c48cd87ba4bda04dc59f042d0236132808d07a240d2012c025119a184a02ec06b00ba026a662cf4307790ece4a183b2984f250c8c84a839506309a39bc08d0e6e48ca618c25d15b930260bc821097c30fc418f81bc8e6f099404683d1221e0e3c057c73707a2443c1f885c3045e424443380e503f61c347a183bd015e0b54108831f20d52e8636481691ad50e666f78d7d02263862046c08d073209941f592d696a3334c5d0825693c3011c04c494380460074087492184ea3a82466c1f5004e043a409c4c30976122a127c2751d7102361cc826507d60cb45a890d110260b2495f823d07d60c7c1c981bb070600bc36c86e30df2233414f83cf07d600bc3868111049e18ec046892109221254479c5bf096e41fa046cb1301320cfc0c68071077a0234604481384ca0fac95f826507320cb41f590d10e4e0e4c5a8831f0df2204c55191c701020f2c4f048138222204c6628be0919b233448088f312860f846184b5184ca0fac18f8399065a0f3c386811103fa1cdc07285c31052434437c839310ce424411784bb098606f45a88015077a026416484931af143461328399079e40d2618c33918613d0e0ac86bb8d760cfa180c2a306010e6613281110732028c822833487330e4c0178a1515f20e2c1cc4cc9a45e1e121ccd11b14b2285457c8ab719924bec1e58f43017e1e141cc913ea1570f0c2c99216a02341a45e1807703d128660fb81f9143118c631886d69b5b05ec893929898b31b549234bd9834e42ea507c1b100d607c24ffc5bd18b109961328b2c93e308c419a4265805e099457c4921822202844ff8d8e872f0fa492d426584ca0e4c1c28eee84cb28541c58a0f079e099415383e7065a0ce41ef912b14b248cc54489210fee066c3c7825b13e109969118a15141e0f3c08890d1072e2f6454482651b592f661f48d8f21563ffa1cbcadd07c628541c58a5920220e5c3bf819920022f64544930387d244a2390c69907be1c82980c0ed00714bfe1f18bd884cb283c1968add07c62f643c88323198a1e3c3dd87ad04c94bf61c28c84a5f7091c55b52ada55a0ffa69ac3df0b5e066c69a8222a46b014416e49718b7225c238bd2350e2d4be637284eb0a610bae175837a9e6b32e479a802ca133197c84c44ff82ce13fa97bc78f0f7638aa97ac2a307821d02919c3d101dd38ae19c83871c551c5e1e28716905716e44158b8e9a070e1c1a64a0f8d263cac501d233156d27c63dd837a93c3280c4f889e11a06283a012c025003e043a979c38706fd4bc633f82e0a43f))))) (q (q (q (ReplayFast.packedGroup 6 0x28146e5884103e12a0e8e38ae90a5b1b241c28eea849f065431686290c5e19ac2fd85fd0df21bc432986f5049e14b496e80a306660cc46d28aff0d122a723f6cdb91b8514b696e852d0a1e057c3f68d1315a2491c6b5858b15062ba452183c504121db440c8ba10b9e169c2d28b0b0dd22c1a541c7ed248e35ac0f8884122fe2a0c6cb84e31742367413a8db2950711ac22f8f8f051a3d2a3f6c7ed1abe4afc50885431505357e5008b070a8a2a0e9238d6a810f2a0c043808113752a0e4b38085810a28023f6c4e90a12166c6b584e317422a0c3f68fd89507280485789ba8fdb153c4b380851ba914b658189c3010a377429692bf141514b658186d90a5a35ac2a18b1f0dd21fb2296d0f5238e07c454183cf065a0ffc72f9241075e16c4296856b0b3a3e82127c1950c5a18a4317866b0bf618042ff85fd0df21bc432986f5049e357c0508d6b21ea3d449238a829abf4b846af8e010bc22c8a127c1950c5a18bc33586010bfe1be437886f5049e357c7008b031416153c1c48f9e9c03143c022809f003a028c09e91c7031a36561e8809a9abf022c0518333026e04f4541850f208e357c05983ab07460ffa6afc5790ad61422541caad0d122c3a127c6290c5e19ac37c86f10dea028495d8a8307ce4a9c1278af11abe0cb488a4d5f94a2270c5568d95048e02fc700424f8cd6028437a83e7254e17140ca862d0c5e1be4378850f030239a4665809d1e820f3c6af84e317423a841278e1b937e1a244cb424f849e386a541c66b00fe1be437a8db71ca62a0c7344e5395aa270c1948f4c9b6f443c541c0a3079e0cd20cac62d0c5218bc33585fb0bfa1be437886530dea2a0c0518323032a0f3c1968db700fe443c7348f511ad6394c7a64f5181420cb41e792a521960fac93d856b0b3a4bea734c66b014218b42fe86f90de2194c37a850f030207848a38e5f24a213a42b385089ca736dc37a86f10df219ac31786290c5a2a0c7298fe51ec639a47de4f4d96062b544e18a7f09b20f8407685a90071397e1ff83eb0dd9394e37a86f10df218bc6db866b0c5218b454180a125761b247a64db78dea1be4317862901460654196914f1e7906560ca86f10df218bc37a91c697432e844dd84d3137d2e8626c84d715fd1fb658189c309b2162c7aa8b24832b1bd437886f90cd618bc314862d15061fb47a88a8301460cd41f3928b174202846db8195255536de0f6917f1b6e3ba41a28e529b6f3e1c7b14ba19eea06446db838b12ce28044eb8a0b010a2e826dbcf931cbe3e740718db69ea318b437886f5248e18a4317866b0dea3d446b584e31f46091c7b24fa3954a2a744cb84d7010a374a7a8c62d0de2143c314862f0cd61be437a8f508fdb1bd437886f90cd618bc314862d150626bc57480850fda143c6f18f51808a3d0497847ed8dea1bc437c866b0c5e18a43168a83135e2ba404287ec9e9b1bd437886f90cd618bc314862d150626bc5748af909b215242718fd69ca70d1c7294d959abe3d323f6c9af15da2a645748af106561fb2541c0a30666471c5418f75260e3e8c97b8a011eb63d442358d94a60f2ba44fc8087260e377297bcfa3048e27a27d1d30707163e72541d1c706620ccc97085e125ee3e8c5419309071628144f48a01048e134c750530995da2ba44fc84d30a9e3f5a541ca8315f14bde04592f69eeb07c48bf8f3d9e7a36546db82751b453cf67ba828d05023cf27bacf4704ee3dd2983cd8b03ae3ba2982ca0b142a15245004f979996133a7aac3df0e93169c3a44da59b4a11ac6dccf55051a3e5a6d2cdc31b2e36e422882751b9a41946d2479b86664452211c79b08453e8686590f5066a4bec1e781f303e24a940a983ab23ee0b92734c4f309ea3e1c73480451e813e1e7d082751f0d4bee87a85b3066a0f3c95283ab07d60fa417286ab226e15bc26752f784e24bc67d18f6504ea3e22970c14301454b767cf8f5d051a377296bc06f04e20cc433586f9131f45fc4c78f408f8f00743e352c7984207ca88ac3cf22294afe95f81d708d63e5a95fcdc31b7211440e78dcd108235da8e3c3cd238e0ffa95dd1c72545491e2cd9246a4f7487437652478a1215c42ee49ff87d227fa917c19b07ba0b1a915c59b2009004e0098011012a2e4a8a1d2dd0d1a1c448a1522386e24424111521786724b828ffc4dd211921765a486c910b947e61e18208a0e301d483851f587ca089a8d6c3e30eb11ade13590690bf21ada8aac25104a600442fc87469817167c95d4321827a0c82499c3d1221d1a8e2c58c0a876f166c49943a5878646b2082c10523fd0abe35182ae80070edc001867f074a0b8a0b0c40702c11e8e1ed87a2a24f16bc963507980ca45520c5c5a720f21732049c6d513ce062c04991f50a1d40d62dc90349b7b36f42328dd6a24b0f24389403180621732689c3911a253da60b891269b5336a413b8f68950f169c2d485a5150d18de31b84309ffb03b46184f9b8b4e16a44c4499f918a1ab41d88ffc92fb267c4be4ca381da328a265c5750afe132a7acc5b90a652f362b88bcc9da701e42254d5f8036004406d43999eb2173a08fc6630c2504561cc81151abe047c6f449619da6258270ed17f0a61249649291251abe049470e4daf9b5e114c6d84f919f2211547cd50f996fe43e45bd51ef8bf2112a3a4c7490b9d471e1d4839f06c9) (ReplayFast.packedGroup 6 0x21c3834b799cbe011c03183a7076a2dfc88b8671106213345da81e106ce095c12885f905660b448b5868b16f212945e24bb5976a34ae1858bc29a33338c68582951e95345e0e787dc991f397c32190fa8f9b1f344fe4c61808e0d640f38c1b9626064a609c0630ccd301e5b78b390a2e27f2049c09316dd1f4e30d86af0cce20c481e8f6b0842106c3e98b66976320c45bf4baf8f362e7a0a7c14f19392eb6655828119d90c36388870d061a441a5bdcb671ea22d3a5a1c711191d1e5e6ab8d171eea301a2f7c05123b10b5e677829916cd04ee7a88c5e81270a1465a4087810e137c04382d7027617bc2ba84330af61b64298862f0e221c3c2b6823d0cd2184c0fa80270032493c04987971986333428c893509ea13cc5f391e719b11e5e2ba84330af61b6429889470a32147c60d827d22fa329a2f7c13b010e0b5c31780630e221c3c11e86690c2607d400c924f0bde330c68a86f90526338a2f7c34100fe1e5c37886f90bde45fc708829304fa32622f7cb430526333466c8c1103ae188c27985ee968733d46748c130c4613cc0e685ee8f2f1d1c66d827d196d0ac65a087cb212e2dea09dcf51010e0b5c31787110e1e08f433486130032095492782d1086615fc2ba856d0af621ec4968081113604ec2988947056214646998d05094a1e5a158cd151e5212945d6413b87220ed437a86f116d222d40608bb0810f0b5c09d83af074e138c952808682770ee4158813b0c5e20441d790730cae0c6416b8c3b20e209f461b42d78c5e09bc5a182d716cd2d0e31784330afe15d424491fb10221b9c79c84ce856315d4219862f10220ac2373c3b9074e1b9a16bcb570c420b5c5a18b730dea2dda5a1cb6f16ae18bc21980630e221c3c2ba856d0af608f436c850916c214c42798519160224d4334861285af2d5c03191e716722d8437f86f116a62dcc28c91fc84df1c44346406380c60b5c6268b4308be315a031c2d7008e018c9278f6d04de3d0468f46e7827e050c171426f85ae018c7b68047249e09bc2298c5a84df3d04684414f8506338a031c06300d615d401082d70e2215fc387823d04de1b9c68f862f029e184a373c06305ae01bc65082830dcd09be031806f04de11743738283194d1b9e16b844d0ada15ec7a08f4d2246100c5d7426f84de316a158c57f099d09be031806b05ae11342bf85750c5e31820a7c651099d018e16b844d00c6103c2ff86071e8219b46988d1f08a23422031c44d008e02741dc857f00c61b9c61081390165018e023844d013e070c04e82d707720e9c1d783b50af608f4016814f1a561b9c6108139082e0d0460e815d03ca0ac486382e3202209bc0318ccd19d209ec65340639a3232845ca8bc919fa2fcc11b8063080e13d40074d1988a23274661827b19c51b9e2268047013e0b5c2b6857b1a323db437391229a570b5c226814304da34667d08d191a36113c6954d1988c6114468c4fa199fa340422b8d04882f0ee41d3825104ae18d417142d7882e0b5c6234f9f9f0e08f431d811f1f2732ac13e8cd09e973d446614417882e3e4c232846908da11347a58b609f3b2d2c13f8b4e9e9708f408f8f7f1a56050c666827f194d105e7c9846908da105c2268f4b1f3a01c45b04f9d9f3a011c5b04f9d8bf212e431a844b16863e5620883b90afe0e9c11e8f7f0ade027c0a180b305c600b47b482509f273e1c62d4f8d846e0d0404f81c3080e0ee42bf8139027e2f3c5cf80b300c600b460e814f17f6003c27a8d309f0f08f43178f62823f1c443878411023d3dee28c84348fa71a0400287d29eef01448ef4f7588a627f27b5c61b08da442a7b1c7110e1e104493e4133809a0b4409990c09eab0a0c6574f53894a107a7a8c71105a647727a5cf4b1a0a11946954f4d99d211746724f4b88d211bc6804f498dd614c27a0cf4108a611746824f419a3611a467e4e978e221c3c11e840f0c76184a734c61f09e6127c20d4e5f8c3618646884e5380de3daa700c3d10421372e1a981548873113c24f86210872000420f4db986b2436a6d9caa305220a1474b4da590a612c48614d9d8eda400c3fd8197832e4032313c3f122f118961f591b0884716dc1f4822e8493189c211403d807a189412445ef8fba146c2f785530d962124403451380da01142894d6b832a357e329866c97eb3ddc14082751b2d2a0e1688a9a931f073428d855290970b445fa48378c9e212a3f6c6f50df23bba3cdc4a5007620dc89e45fb9d363acc13b8d7e8a9b050c04e42718b361422127c5a90b9e40bc46d41958c5a18a4317866b0df21bc432986f5032a093c27787ed150617ec92582710f361534982479b9f3e3d7413a82871f0201bc82983311f1909c63cd808b01460cc41388a030a923e7c7ae82751f0117ee1278a830dea1bc437c866b0c5e18a431687ed1abe263c20c80a1257626fc57685fb222a43d45528d6b09c6091c26c8ea0931f02847a98f9504ea263c7bd45fb9abe1bd437886f90c5e194c2fe85fb0cd618a4316824f0fda02845418d9d1f3e3d7413a92d71f01367605092bb15da15246b58f51154a091c1c28f489abf1bd437886f90c5e194c2fe85fb0cd618a43168195049e1fb405092bb15061b244d78aed0d12106426a8a991f5e44547a884e295071bd437886f90cd618bc541824e8fdb4b743f684f31506153420c845108d6)) (q (ReplayFast.packedGroup 6 0x18c2b6857b0aa633f46638d1b16fe20c481e800b0f922e545f982d123ce436c88d8d2709e61ce620d86891559179681e8bb08aef011c34c857f0aea3e5a2a9c30d187514e6628813b0cfe09bc29c804700e211fc7bf81390dce3e548f782548a7309bc14b827f20762d2a20bc6651ac10c3e17482f120ca2d2a137c001189904ee000813b1686348209dc23d08223e1c09d8d091a7a18d47a8811f19a232ac13e8b65008e01c423f8f7f1f1a095a09dc13b04dd0c3623f81431efd09be1dc83af04de30ec13f8c3684df416c832408798ee002a000c087061a000421987110afe1c3c2ba870d047a105c29c862f0ca207d430980192366095c13786ab098e03fc754830f021a154c66a8caf04fa09ec5b38cef072202622a9c3af0e1a127c49887f7118114e61868553093e128429c8d3d043a2e7a29cc577082e0c342a984a10a7115de1868553093e12840318f511a7a2e8c5d981330c722f4464782d68aa70004219806309162bfa29cc001086615fc2ba84c7000210cc7548439009a154c64a82970a722d2a2a9c04d000210cc142827f169e14e60358131141110e65c4827f1709045e03281170bc90d6e5e78bbf04fe2eea186c711061a3424317835b0d1a342a1adc35b082f10cc0008fa886b70d6c33f830d1a1218bc0008d010e221c3c11e86510c26105c5c884a31259105e1868d090c5e08f438787110ca2184c00c825704aa3aa464e81f5077215b45d98cc304fa2d5c09889e1201e31f21adc001086615fc864430d80c6190c1868bc505ae1f7c41a835b19863d442ab8d0a86b7018c14a829719c62d5c2018e5f0ccd0c363218063061a330c14a829704fe338c5ab8c9d00d6100c82a8e5f1a2a199c4179097086a1464682430d8cca0004219830d16ae0a1464e8ea91f510c36023806b026e282216bc06522950ac63288fa883df429c7d440e385a204f486f4093874e15b41ac81e718c2064409e8216810f0004628400b80763d4a004c831105e40f484b84388003315c043843300c61c3c0008491001234245b2805f001618e48f3914917f61b5c07181d309ea0d6c0f7874319da351c140917f1955002e04380091a1200045b28c5700c6350c2798b410f961f4484b88032226263c6a38c1f22fe32ac1408ced0dee352a004c6430002315c031800916ae0a1414b8c9d19860c347a88d0d1a162dfc417909722261fc468a917f182d00260048643010e315c219800109221c3c0058093029f18e48f3835b22921b5a049c08718ae000421984910c860024005861b00c6024c31a8f510bde301c14b857719b1024e62b8087000210cc24886430012002c20480630126053c5b7829719b1053e279857716ee1bdc3e98b728127315c32180010126353c1588b668127315c2bd856d0a12021c00084330922053c049806305ad053e62b857b0ada142404384330922018c186814f16de0b5e2798b02829f190c031814f21f2354a0a7c6430aed002e6b08b531ea20b5c005857719e9002e031863923ce2ecc8a48beb00162e32004c643010e315c21980010922018c1c1829905060a546b08b5716962dec004863923ce2ecc8a48b391662002e27a84a515f900265ab838316de13cc68b8b3d22fe1c1a000c08700c6011c000863923ce100c12a8c5b0016186c0048beb05060a545f18be71ea242941688bfd17fe2df45bf803b2055002e031808718ae00042018c5b0c86338c68c8283052a327466190a51a1a2dfc41790970fe2305c8bf8f7b1a290026031808718ae00042018c5b0c861f243e590970012002c3778cf880173dec67b400980c6021c62b8047000246f41a08c5b0f921f2c84b87d10eea075489c8009229500060438c5b18ae15ec2b68509008e018c1dc83af0c86397c0008d1100161fc4612814f1a66465c65a814304fe33620a7c00118ae018c321857b0ada142472f8d1100161fc40238cf505060a5465a8cd91ea2050c8528d4f230e2de46a9400b80c61f643ef903d106a2d54601800b19ea0a0c14a8cb519b23d448528d4f16fe354a005c5ef06b2318431a86e7240d00060058001029e105c37b853919be09fc65d453980c6190c62b87f10fb240f42bd856d0a12050c6308796882f315c03186430fe21f7c41a857b086615d40cc85330e1e1c343768659082e0a0c13f8cf3197e2dfc7a88cee882f326464e84f31a2d053e005857b0ada14240a78c37050631020a7c04718ae018c0a78417181a01a413f8c11028631845ed87390f91105e023806d03ca465c26f809e829f305c64e919704fe050c66140018016315c2bd856d0a1224d400084f309ee305c5f7814f03ca3dda000c00b126a315c02380870e0e30a40008c17082e465a000c51900c6154c4038805207a425c29c80010c95154e5da8552985330a465b919704fe050c66d4553808e018c6ab8552976b01b4606827f18220fe438149358aea10cc62b857b0a62190c2b68509008e021c031823d0332146c7a084f30fba24d45da819b003a254453e4f419a2a0de464e400b98ae190c043806f22ba002c5da84f309ee34545f78375202a338c2fc85ee976b011c03187dd1aae1c1a005cc571cbe4574037804700c60ee41d78bb51a6630a460b84f30016355e0e18099082f050c20b400b8a32002c3a14417808e04fc1c784169a6701bc8cb81390286431c5e14bb5a2ba) (ReplayFast.packedGroup 6 0x38e33280011eda038c7ce409389a2000474b863b0afe15d411e81f504de0cbc0498b65169e0d74262865d02450d765a78b65023e048a049c001153619fc1dc83a704de0b8c268809306ba000474b8f6d00aa103c2bf8575076a15ec11e84c70d4e01ac09880ab021e02648338d9f199e0572049c09306bb00041adc47b04d90cbe00084d1065e3a5a137c4d100023a5c137832f9f0e0ac2137c00109a209b42bf857504de0cbc1ae8492865f09bc0008f6d09a247841368055074e0ed40a7849318b2461c697430f8cb23ea2137c00123c23db431d840f0e2215fc1dd85750ada08f484c814f20dd07d600084d123c2053c13681f51d2e18ec11e826f1f0e1944049426f80fe124c08f8bac83eb0014332807f09a2000474b843f0925053e000863b00aa15b42bd8bb6827717bc28640e380fe0ee41dd83af1ac20a5c422409389a23ea2002c26d000309bc81d800104de3e1c0028f93050a30da002c00504de3e1c000813b00c6024c68480370c42127c20f87cf0fe6136c1378f87000204ec08d8121179e04cc5cf40938002024c1428c9c812704ec0028001093e0a1414c8c99029e07d2002c26f1f0e00040498d3d000a0a146574005812609bc0718d4d00f6415c00240e3800a024c09d826f061e32bc832869909a2038a187c09304de3e1c69e82850001024e7a88004810f09f46554005800a09bc7c38001047a334466a82850c6a047c64a400584de3e1c0008297168634f2000c13b09a2000411e80050c5e3e1c67e8b431a42127c7d487110e1e19444968612800b000462680050126021a091c27f1695024e0498c5f08221c44387823d0c6a3d4408f86130cb60c3a049c23d0126342c31a8f51023e14e4661409380c618fc09d861b0cce20c481e89dd047a317c10e86351ea2047c21c4087800a104409d80630e220ee438783af0ada15ec11e8d3d1a122d9410e86351ea22e7c08f861319a21284655865b0246350418c82f11582266c221809704f634c456689ed19da15040a7850915950016002808718b6024c62340e38616132a049c09301c608f408f863918cd038e11e8093023e18e42bd856d0a1204ec24f8b0f09e6315a049c13b093e104403187110e1e15b42bd823d01260c3c32d86130c720cbc0718cb4865f191413f8cd9199a0c763618e68861f32c413f8cd68127318c09d849f0c2e024c61b41f5996a15b42bd80e38a120cbc65340938c8a0a0c11e870f0e22104432d86130c7204ec03180930a2e423a049c063007e00ec28b8063083613bc04984f31752300c3e9813d18c1024e674809317ed021e00284110276018c388870f047a2d945b58b570cb6127c309863916de021c59880e30aae20c4419903d0fe627f459c81f5169609fc5a782d121b60d641418b5283eb01ec82b8ea9169e2cd408e84da81c72d94322864116962dcc03d9054810f127c30b89dd0f9e40f441d88310cce17b4322868b16960ae403d9057169d001609d8063000a2d945ab863f010e2d3c0718b310d862772071c13b0d32134409984ca810f04ec0028b57093e1a641dc83af06460c3c567903b0631001609d841100c60e9c2b6823d008e01c40438617000a038c24f879b063a07d42a98b9b0c7217945d4431d86461a641dc83af063a419456782f306b5038e19180710d3210441dc83a7075e15b407181f5063a419429cc27f193907d609880ab216a0264016816f0ba1038e191867f07720e9c1718b9109460ae45524005988e018c09d85770c7214e4043863f03ea018c09d80050bca15ec2b68509093e185c02383b5099a40f488f89dd0f920acc5d48c0304a2038c09e809316d203822f2c5e51cd1001609d849f0c7e185c0318d39000a106c361d03d03e90016203863f0c2e19c40318b7f106240f4361800502d514e62b6857b1986336424f8539199915de04380470276104403187110e1e08f430982550aa60b44661849f087e2bfa2a9c04704aa0acc30b813b00c6154c5c884a316fe44bc88f4553808e0954159863f0c2e04ec031849f223e13340fac8310aad021e023813b0ce2018c6848621093e07d4668855304aa2ecc1598087173d154e31c8d430276342424f856d0af614e469841f59a1215b42bd8d3103ea18e46a185398a120cbe2798b0e83eb018c09d84d115fe0c8c34c83af047a047c5ce8cab204e0bc4567413b8002018c628813b0cfe14e40fa832f1a3e34245b286210aa615bc5d78738865f18bc7c38b5b091247ec40886e70aee34920fac53918a200043a18d1f03ea1c0469441f580022014334800119ca04ec11e870f0e2218bc3098019236600ac01381f5000233f41498281198e328488e8bb304d22f245ca832f094a044c4384805a0e6339432b828119411d0e7c38c5b0a7314e43a18c508f2f01b48d547438002313439cc4b718c514e662886650a721d0c3cb87391ac11f4e6718ce919ea1f248f38bea8e73314429c87970c7e1d0c39c829918811ce609d861700c626e45ab813b0c2e018c2b6857b207a002c59882d1176618e45b08b6f09e6142439c479784de1d0c31f813b0ce2185c0318797106220bc81e883f1876053c403880516ae2dbc00589fd16621f4c59c4807a2424192402c14f207a04ec30b8063050a327465a800b13fa2e145f187d385a236e20a7c70f029d1e5e09d861718251d0e09d86170002))) (q (q (ReplayFast.packedGroup 6 0x205c35388070a8a0674292855b0b99201e71588fc900b0fac39892a68a23062428847f387e20c7a3e9d03707491f3e1f093008ec31b545d347398e723e446da4511881e10542cf85108e870fc496947399b5e11842368f8e8e1f11546c446e7812e07ca361c3e925291a9e1c790588d1740dc2ac45fb87c6062a296cc7118de405a138cd8f04ee3b1a0d7c5fb0682018c30385ff00420064308840f082a0e4c12b81af04e222bc60589390dae1b247758eab050e09d41238ed91d86239419690528997091c75341af8bf60e4c0d783eb0e624a9c1ff83cf0bfe00641a0825704e23abc12388a0835f0ac42ff85fb06820e4c308840f082a302c36b81af0a5a24fa0d7c5fb082a103c60585a7035e1b2449e41af8bf60d0430885ff082a103c60586d703f6162c1e28c671e621c4c0d78861202e1fec2dc84ca8bf717b415882710d16241c1c9900f02f606bc0f992a7249a025c1d483e71b5a0cd2130c2610bf51a2e1e883cd114919ee40c864ba0062d22265c4cb0b99190629e85cc8c67135c2e745f384ba3de22f6c43f1229179625d85e08bab0cb480c45bb8002322469e828b19a9155e46880ed11ed154e496868911d914e62d885328a2f0fa48f444f9871a1f5a278c3e7213910fe21f84f908ba13c422686070bfe103c3368ef689f3103c27884111de113c621f845108d2104429c8f04893b16742ee44438ace174221fc5ff089a181c336840f1dea155c2088f028493066c0cf88c88083010412443998b7610fa16dc5a907ba0e62107c517001506be2c2856700c6183430385ff0822184420784150562167c3468c15125a24f40d78ef518a63c6424f84a5093a15646fb8817041e392427884f90f8a3c742d286ef0a62251a0d7c411082a152c29e889b128e06bc21f853125be23448758956856309c445a406384e2018c2ce88b480c7423426e89150822103c158844305b6018a221c411189a114c29c8c5a80c7110c2a984110a72018a2a9c413082a17542eb858288870ac42088f0b08a23c82158c2b10822103c221427184e2104420785390aa63bc477b845d1de9154e13885390aa611442abc4531e2d154e13884110a723c142348f028a73113426dc6070bfe19b2221cef108ae3bd220bc41706e1106e26d8c1886bb08e411d874084e3245420d855706ba09c4221893925ca0c3c29c85531272080c208802b0032103c2468097112e063c0b28e608aa70d74221827112724b9429c84df1229110e13885570836110c2a9830f1279154e78685d71e41110e2ab8443061e315c62a85b3202d110e49e827184e20d742a9443f88221054319435d86ba155c21f88190eda400c35684a5170510fe20d8599087e173a1aec41b0b320d742e785a30bd90d762ab840f10320d74221891a8aaf106c48a82b10aae137c2a985e5125917b620884150b9e16942d3891f0c6624c22f2c59910f6306406087850eda1fa440c84a70ac2173a26dc0c124350ac626d82b1081e17542eb8c47188a405a2bbc15f06e1155e20d84db881e3bca20dc41b122910e63c187f909f9106e21c84db0aa6080c015801904e2063c207892d127a226c20d909289b713442078411091a025c101860d0bfe0064013868d01ba24b420d84da8aa7183430385ff0c22305229cc875005e240226dc40f09b614ae2518ef889b7103c6f94439887e10e440c8477125910fe2d184150822136c29885a7087d136e2d28946887313442078411091a16642e684390989132e4a3853d12791316496846589ae251c43d8545012e226a21cc43908c911de1e5876d200638543564465882a43a421fc6e912ad10e6268840f087e24f421c84438eda400c5e08370887f10fc1e5876d2006065a21fc4d1087321a4209841521d249b469b441b8942127c1974417a04a2e0a1aec76d20060dc427c900c84e3103c20a859b04e2142c360815f193d09c6207841504e10cbe6708b82861f13cc27a8c9e8563103c77f426f93ba119428b41f58c8211a43b041ef827e39b20a7c831099a212434585f30d9504ee037912c82473b446c381191c3d002e310800a80c7018c78b8f0d08b23c0a08fc11f1ce61474784411f8a36146473b40e38126391c2798e4c812713dc27a8efa810f3c5c76882951dc9018e0318f0f08ba3c02031c46f08ae3c12002c67525c61a32000c08718a200047b680050c76015453340058002001431d85ef0ada15ec286867a800b00048f080011d2e3db41a0806309de0014242848308ee024c5a98ced19d233d4672861900be038c67b8661050a3262049c001000a120c2428e970126198462d829905062d2a049c001000a120c091408780023a5c043865f09a20c3a043c087023e024c3328001024741bc7b64087823e021c000863b0ada15ec201813a823f478400040e38d5e192c85986ca8127021c0008005090e316a043c0870002053c8f04087810e000431d823d0126038c5ad8f8706b9038e04980870002038c7cf8cc705263392071c4170127021c04980010c7608f42958d2119de3e1c08f8f551a79021e137843309a21c44000840f0e1e18ec0f7809300023a5c0718123010e3354668821d0ca22e2466b8b5f1c22476c5f381d31999021e0008e9701c6048c0fa8651010d07d6049827d195632bc658821d05262e1464c8b5f23b62f8c0e98ca6824710cc26882b116c9) (ReplayFast.packedGroup 6 0x4d248fc12d12371dbc2e749158f4a205a06ec01b00220372487c76104da344a483d2210dad24062c887c0833b06742a282c691fb03f48c148f78b3a4a0a476cd550992066434c8ce691cb066490748e19a6a206246fc5450b9923663448f2a91930f442ce92011192174246ac5c10a23401c848851091a3169442e47e18a8a1f82464c42300962cba3a5c5a70b0e1d2c5a448c1887a3d6245ac39103d922be2da873307d61ca2452c4dd0bc122862ce929e880b067420247af8f5e0bfa44dc5bf2109225e04a808f0059224e8ba90e88843190c30d84530ccd00ee01d8420809702ac02580189107401c438c39f042d1ad635a85030dad174e7898e2502363632093c1270ba6082a42ec5870b99003e1b8800f0d591d8e32e8762803300648044855803227fa009c0190025201e00c8d988d4f00648c8464180322f5a319c0191809188600c8b928c27006460e4611803231d21a5c0190695183600c8f348c0f006466745ff803225422f6c01923ad0a7e00c829e8b47006472145538032343a296c0191971149600c8c228a2300644704509803226f2262c01925b5119600c9046887f00648244415803249d2209c019170d104600c90b0876b0064309402d803200b209cc139199508a603b8229209d00c62c585a700610d16272830b8b222172158c049085506e618581b905620a3c620430b837231c462d86fb068a0ac41858c40868b316c1a28a21076a316c638834503721bec8da8001074e0d942b6857b0a122bc42968411082613cc67a82751969104e6748275194d104667182751939103e54c868915d90d1662d8c71037200041d3856d076a15ec2078b53168e2d8437d836516de0d1420886570cda18b42848b5709e62bc2208c001168e2d4c13a8b4a881f06e40008c33051a3102185c34518cd06e60dc830b18760fe463843c7826e41f20dcc1b918b50e6600083b9074e2d72185c28b0563000461941b98e0231c20adc15702b60e7c2e841af832a19b2078c01901a6458a031cd7d00c6362413e8ebc80c70a5c13f8d7a8057449c40b40258ff21f9a010c0e701e1006600c8063129e00940dc89568033008400c8063129e16142c68b371169009601288d107ca018c4a785a900560064010833308ca10442e78839102e400443282250446236c07381990db212bc47b82f322a6251c28f8ecc805700640108465082213442f18b37056100963b28021856200ac031894f100e149432084650c1a181c2ff84130c220084012882b0b16173c40c9003035e241c288893d00c6253c01585250b16255c47b89470a7a0e620d7c3c516921c4c49e86c10d4d008600c84650c0e00843a381348057018c4a781b90056018c403894e8057255c031894f0b4e0fa40d7801908ca181c49685890b9e205c432802b11ee0cb41538c008057018c4a785a707d210440158021082a0f8c38e86d90b8208bc29881bc84d30cb416e413587ce0cb481340f19af23a0a06fc0d705b9009e2d3863280330ac42a9860d0bfe1a3c07883d1035e00ac0108019004e04d413480df0c4238040c9838f066a0c2c12a80991e7909a630685ff0d1e03c40d783c70056008400c802702860cc40a0825504d2380479e838f032504d62f683d1078e04d426f8620826b03c41e881af078e00ac0108019004e04d47008193071e1f5c1fd83e9223103c61e388710b3e40cc09f814103f603c480b840f082a10fc28488df0dfe215221fc063129e162c2d183c709a2173c40c9003087e1312438c59f07a2009c5f6479b946209dc1488f8484e309c47574287936e1e6c143828b04e63dca3cdc88304ea454234ac2751dd919be95680a28c43119420880271c262fb21ccc3e311a20e6496445bb97ea3bba262c8d92102243a1e3c063129e13142dd83c7122916ee26286070bfe19b430685ff0d2a154c2628411081e3f1c7d68fdb08a62452262c60d0bfe1a44262887089b718843cd44c5881e1044246848b23f6018c4a7880708ca104c20884c91a6e103c2468063129e00ac0108019004e03fc09b8269098a3562078c46508223ea430685ff0d1e03c400085530b76322469e8d5107f2224a078c4650aea104c078866f09b514b6000889681e3136c244860d0bfe1a3c078911d0aa614b244bcc8318f613cc646452d800232245b38277195d03c61d383af01e215d42b6852c826b0064013813501bd224e1478cee90670ee4419488b9d4238b46d448839ece09e47c5471b8b4e1c6a43dc3df107121d634583a4893f128424f8dfa90e3154c7884849879e48c2422cef31bea3c42419c00105bd1dde04b814a878f134c496420782be02d410342b9878e0ae410546418b4e16a446a44f1865a13c2232c6990a4a183430386ab056217b41188063129e1044209840f108a169c419886d0f261fec32085890b9a173c2688807091a03fc23285b9098d1906031894f0b4e1044207841511820f9411181991eb2247c3bb888b1816246c2c38640908b14944ab4833a5422342403c87b09ae24b2353c59f13cd155e1e883fa8a4b018c0dc894e8733155c43d424983a238f20dcc39903720fc42e181af0056008462741b9804206bc015873107d60c7c0dc85251106092473c45258e620fac18f81af0d4e0f7429246a79126156e0d38e788a4b16a42df86250db21cc41f5831f210e1e3c80087bb0e9a)) (q (ReplayFast.packedGroup 6 0xa1473b8ec500ee2d52033cf1f00ce3ab403c8f0900663c9432180fb0c3a0a3c77690fb00663c94321804900ca3b6c3f88e7722e2465c24281371e260b5c712407980ce3ab40198f2500ca3b6c024847b00f2027c1478eec813f01c404e8137013e09e476290a51a3a214c6178acc81f701240328edb00663c94226845d08de3c24789807980e21532033cf1f00ca3b6c0198f2500ce11742378f09061a3c4a033cf1f00ce0d6c784406780ca3b6c15a8f290c762ecc6fe80670092095c1a08255056600cc79286171c9e190c03c8f1301f63bb42018f2f09ee053c8b740fb8c86185c3338831105e133484b911f05ae3cb47128ea905063b1203cc0331e4a190c31d80651db62ecc6fe80491c9e12140a181391ca602747128ec500da08dc83c8e7680cf128c30a406580663c943248ead00f21f6c784864300ca145478f845d086a1f7c41a916f1e5e100c14a8eec80cb192475691e100663c9403c811d090a3c4c3ed8f091e3e117432180651c4a1924756863b00aa2d5c2018f2f0c32199c417909700ce39dc8cb81e501f61d5208ec64902392d5e83782568fb701e4324835b1d5901e603c8d8c8c9300cc1458f2480cb00cc792806505163ab2032c0331e4a01e46c68b5700de40ec3a38f090cba0194796826d089a452c54f87db1bfa210c10e86491e512d5e0198f250eab09fc76246159e261214136407980660a5c792403380f23b6c0198f09091e36345bf8614806701e476d80331e26120c510826d1b1a18561448eac823b09b4756403396ae389403280791db618b4727811d0c2a2044219844d090e363478f803304fa074c76280890eaa425c21b917d023d18565ab84d10c2901e603c8a211b1901e678f8b571c9e00cc0e98079168b38943168b592016120c4088b451bfa3cb4784845f23892d66712807f1e26174c2388b59168a3c225acc05901121d5484b90ad23823b148808f2c80f3393c78f81d300662d5c712805900fe2d6473b807900ee3c24762845f16e6174c8814b738c5a402c24188111bfa47147964b599c9e3c7c0e9803316ae01fc0cc81eb1e3e051c756847912cb09dc76244799c4a016403f865700f62d64784811f0ba6117c8994147802201fc78f8e25109637f4089847900fa14dc08f865712ca2d640a34b5796ee004403580751b1a3b145b98ead04fa2d5a5bbcb791d5a4414762805516ee36345be8b579db646cc9278c6905023bb41f98b5696ff015423c4b7d96f23ab45bb8d8d220a09f47624b77a20a3b1402a848716ee027c5ae8edb072209ec7764b7996e63b145bc911d1db62df414491931b192df688e8edb090e0a246c64b7b9d523cb25bcc0ff20e12dce1398edb16e62dde035813720f52dce13b8d8c96cb0124038847b01392a0e14c8d8c907f20fc77640098012108241fc28f1d5a0ad4794844d214a3cb440a848515062a6c5bf8f131bfa0acc41884a3099a2d9240acf1f0cca113477e88151e12122c321814306b23b148528f2d107e3bb41478ead056a3ca45bf8831105e40f484b87c90fe2393c3cb8e76907f42947968643107e011472787c90f96425c88b8d2b1c4920fe8c391970386079c73b87dd09ea393a1acc64304f20a0c7568eed008e0ad420191971e523cbc73b84f30fe21f743ec81c9207a393c00583591bfa0b448ca4815889a11fc78988151d8a191413c82831d5a3bb415a84031e520c74797481580e2186c85290651e5a0ba431f826f0cce37f4418882f102a40f441f87c90d3e393c33881e71e523bb410e828f1d592dbe0ca91a4840b1a241024871845a08ac2b3887096d7005400881bc96d3011c8ab400383fe105400146c3879a1b0a5b2c617223d2d861c392168bb3166c2ec4797808a1e5a1fec3cf07f9078e0f18f7685af116416b403d869200f25afc5af23e92d76317923890670e9c4194b5b80023222131c23704c5058601f8160907b286441e480787aa201a166c00105992d5e0008bd296ab00048e64b539666366a5a7c39118b12d2e27488c0863f0fac398831e968f344c54d876092a3254447442438482090c38683eb0779254619183cf12a1037e1eb80de9687066419c90ba85e70c1c17992a092a3183c3008950967b112c2644b3980423a0c71182f11c2d2cd61e185f0912710f44494b3189ae24a23a7ca4901da1d3a566c1e50a692b2e11f823d136e1c041304ac1847e09041218c351d8e30dc8f54aa387f23b1a49ac23f047a24d484a87011db923ee19c926a91570c1c90692a09147377474781c51cc522360cc85228bb316c42ec485d8a96217243fc8a310fe2232451c8a3115623ea533c6fb050d29262d48ca290b30a8c42c4a0984ba0dea4f3c9e711d127fe242850e910b23a444289e78d1224a2442c60f0c0222144f3868f1da9279e3078601047e09cc3478ebe910b08f430786010d1e3a9a43fc88502d221fa4eec4dd219526f62d992209373183c3008241047a292434682e49157058c45549578e6a255a4dbcdb315463af413b8ea492af17843048601047e08f47578ec704f209dc79391a11b1d25463468d90929f16cc90a4947977212a2339c8e9210224a2152c673054924fe3708930914705940b388a2927314c429986d9033249ba49ac935127124f60898d8e927308fc11e8e9b1d6609cc7644935847e08f474c8eb092630ce4979492da076) (q (ReplayFast.packedGroup 6 0x27c756403f80763c9414b827f1b1a457c762400980763c940198efd007e3b6c14b827f05160a546c68ec51d5a3bb40048dfd0196136c5bd8e248013100c797806f006e00ec79280331dfa457c796863f00123c2423f8066801300ec792863f00663bf40048f1303de3c7c0e181e509e61f7473b400980763c9431f803300123bf201fc037006600ec792803f1d8a0a14032403f806e00cc01d8f25007e3ab41488065902a363201fc037008200cc77e803b1e4a186c634803f20ae3cb431f8b55009a083c6fe404180763c94776883f150500fe01d8f2500663bf46348c6b002201d4037807b1c4a363478482991dda00fc1688dfd0ec60104005403fa392094412a83510bf20c14135403780663bf401d8f250c3631a4635803f1b1a0a5c14c828505223b6c7768ec51d5a019401b8f1300f23ca43338831207a002c6fe804d05a205043958b5480f318d41698c8704a600441ab91ca806f0224784803b1e4a0a5c76d806500663bf401b861b04de10846fe883100f240f40b58f28811300ec07d8f2480f300ec7928291043a3ab2032c03b00ca3c9201fcf1f007e3b1401d8f2501123ab41478eed0276393c1458edb214a3cb403c8f090c8600cc77e87c90f96425c3f891171cee0f1c712408980f23c2401f8ec500763c94019804701123b6c14a8eed1e3e100c8b8813b023e143c071853716010226729804700663bf4190881f028637f471281171e2501e601f903b1d89016e0228513005a055c29a403f80763c940198efd0c8a00fc756828304fe3bb476d8403056a3cbc794805b1e120c34033cf13063a3c7a02dc0331dfa00fc756803b1e4a09fc76d82b51e52016c6fe800b0f96425c02382831dda45c473b86450fe23c7a02dc03f1d5a00ec792827f1db600cc77e805b027a3c241ac8f1e80b700ec7928f7f027a09fc76d403f807609e4792403b807e3b1401d8ead02721a5201dc03b1e3d010637e8f2c8077016c6c6805f1e1247ec11e8041007e3b140198efd00f2393c8ed91e700ce3cbc28a85370c4613cc41b806d02a61e5c3ec8415207a00ea03cc079008200cc77e80891dda3cbc31191fd0a2a0292044c05b1b1a017c7848041007e3b140198efd0806022201dc03b1bf9029602d8d8d007e3b1402f8f09008200cc77e80671c9e01e4044c7cd1e5d019e776803f1d8a016c6c6805f1e12193c02080331dfa479c79784f31a2e107473b405f8c5e19544d9404180663bf42268f1f08a23c2432a811d00b636340198efd1e3e114478484631e2615bc6fe844d0caa18f479484a5007e3b1413982bb1db6050c8d091470c56011479780e31c9e0d24020405b84520a2401fd1b51b1a00fc75680a5007e3ab416b91b51b1a019c727917d03ce1bfc73b87d11e3e3cbc0a887750b0100fe01f91b51b1a016c76d8119235e389202dc03f236a363488e884b1c4a044c6fe403f80b60b5c8da8d8d00663bf40338e4f007e195c02f911d1c4a016404487570eb640f440181e71dda0a347569073089a11f478f8f0909ea263c8e08e77205a3cb2044c03301123bf2052c28d1dd9017e16b91b51b1a00cc77e80671c9e00fc02f8e2500b202943ea875d011302242358f1e814b3b6c8da8d8d03ce0a4c776405f80b60b5c8da8d8d00663bf40338e4f007e12e4784845500be02243ab903d13fa029202dd1b51b1a3c4c092805b1dda053c0338e4f00663bf48da8d8d1e26119c092805b1dda0a3475682d7007e44744258e251bfa016405384a101121d5c81e875f083e03242f58160824b3c4c6c681250ba6447476d405ba36a36348be8e7700b600cc77e846705ae019c727803f01121d5c81e89fd028d0b5e8da8d8d00ce393c0e2917d1ced08a609c8eec83cf00cc77e86ff1e3e2d0479741478dfe3cba033c06702731c04799411da0e63ab2052cf2f00f31bec79940678cae09ac8da8d8d1dda31a4635828d05263ab476d80512366493c1848353202500ce08e8d8d006628847924033823a36340338485027200cc03c8ead05163b6c05285e71d89029603c8780806701e4756811d1b1a019c1458edb0066014c0358279026e3b1404c81e7107d01e6019807923ce3cba03cc067089a04e478486431e3e01e473b87f10fbe20d48b740798c7604746c68067089a04e478486430066014c6348c6b02a601b40f09067014a01e4762809904aa095c1af811108220d4c1de8229178638941748a9280f300cc14180791dd904e608e8d8d091e11ec0338f24823b00cc08e8f2502723ab48ed8eed028e39dc8be828985023b120a3c033023a3c9478f81391d5a476c77681d700fe06640f882811d8a441403a8147029f0a4c76d413992ca04747928f1f006a45f473b81cd05123b6c88e84791689047608e803300ce3c7c1428ec520763c24321844d0c7604e42f791e100ee3bb42778d171ced04e609c82971db504e6019805318d20a641488eed16aa3ab208ec2911d59019e01980671dda01e4756829104f2363409d8ec480f318ec2f740678066014c14c828f050636347568ec516d218ec891818304ad019632180791e1100ce0198f2500ce36340328f0901f740ec1428ec4813f0a446c640798c8a18fc7628f2d00f6415a032c0671b1a00cc792806505323bb2032c0331e4a190c7278f1f00ce363423a80651db631a41488ead00aa31fc79784f72332) (ReplayFast.packedGroup 6 0x1df41a5447f8d1212b223cc88f125d10fe2e1827c883f00944a6441d8b2a248a13ec3d107d209f2209c4071de90fde1f4812522cd0ed636180ae804b104c1fb83b5093e11fc20e88b70b3a480c8b380b502be24bc203840d0816009220ec4130e6a10242f088f31e05104e1fb83b50e6a11fc4ee841f0a7e245c45088a687ef107c1da83f7083a16b40d3847f0b2607dc209441d88fe277429f8541122e221c95a86cd11f10fde1da873513ba0fdc48b88bd0aba179459743f788fe14fc46783b50e6a127c23f83e9083a0fdc3b292a3125e21f448480c108f24844855441d965e27742ae843f0976127c2048f0087ef11fc1fb889c876b11fc20f85ab091e07dc2c984c5076a14fc370841c876b16ac18287ff13ba22f421181990769131620f85ab08fe123c2c981f7060a12863c68baa891f131420f85ab08fe2774247890d115214fc2ce84a0891f131420f85ab08fe2774203840d091e07e426687e50fce1ff43fc84db0b3a09e48b388bd02be14fc27e44db88fe27742068409114e227c29f888d0845133624f840708161332247c4c5083e127c203840b091e1f94266c4a7016a480c45944c58e6a1614920449f8e6a127a250c47f080e1034204916702be13f43fa87fd0dc2148224fc4d10bc1107e20f8944891f103420585ab0f8912162c884fc88ff26f449d441d881a102420e40258b1e129c01284fc88f3101c20580c10b2e129a232c7350939107e20389dd083e1cd47908eff251e41d42158f27009211d46c7441b880e102c20d444f86e216648c4444d92322b444444443917e26544444413881a1024209443f90ce130c39644398a3a236a21ac1b90b051086203840d16921b2484d441f93ba244a20ec30523c910562ca85911231104e18287ff0a45100e840868910be1fa425643f78b32101c2068165087222b21e3c5b70b3a177a1dac40d08121b84293435f83f2103420585650f2a088a1adc43d221a34da1acc1f9081a102c2d788ed1202039c3c6830686af10f4476435389f61f8a1a8c5bd24a10d2e040838b03bd0c86800886505e50c760c68313a06e2cd2186cb6320c224c200bc0790b3e07ec21e8016861301e42dc859f03f613a429890e9002f11240dc90c30932126c00b4305881610343e042d78a962d2418588610abe1fec42e40a59dca0dd473a403b814a00ea166c5a70b522a020adc1fb02b6160a15ac8ad0a961a2a0c6c589004d026e016818d0326034404d429f80a2493a14bc3d7042d0a561c2928085270a4c14a89d302d227ea14ac16302ce28fa149ca3513ee0594572428b8cea19da032c1311cd9005e00b806480b7005c02d4289802e2352001c0170005012e00b804a84ff005c44b427d802e144213cc017119103c600b80f08033005c00c4273802e2152009c017002509be00b8f6284ab005c4034253802e1882121c0170c25090600b8610847f005c1a5423d802e1832114c0170c0d087600b85fe841f005c2f641ef802e0a7a0f3c0170b45079600b855282d7005c2964161802e14920a7c0170989051e00b84648283005c20a413d802e104a09bc017076900b60168017826e0acc4a88017126904de00b8884824b159c117411f8b36492207dd02901f63e0c13b8dde81f70a4413c8da28193066c053c25d1cf500ee24f8df2802f03ec3078601047e005c01d833307ee0fd434789e718ba032480d40a5908a127c295403b87f2005a00fc6f51125005e07d823f047a007c0a08016803f03ec3048601047e08f40a184df0cda045a00bc60f0c021a3411f823d002e051c5108028802f007c052823d04820b941e980a701f608fc11e8137002e00a60ab8eae802f18243008017005219b404b8481031a45948ba8e510a1621fa00fc0fb0c1e1824300801f0052051c0a18137027a053c08f866d012e12042438691024a09d43f68893037a279c7ef8e0d1f7e3f44794803b1d29047e08f814e82af3c9c13c8ec6823f183c3008691023d053e11e8eae828f08f411f8270828304f4138411f824a09e47ee8e0b023e3fb2092c23f024904ee7c08f5d04ee377209cceaf04f23c9a092cf891efa380c08fc2bb0946237208ec3c921021a2486b41199ab60aec6f141178f3628c479f82851ec103ee07d8957129503ee43b8b310c02183c346858b0646090411e80fb03f60f441218ac112a6169c2e78819103a400c3b58673065a0b9447a80b502560f8c17c883881f724a445890b911d20f3c4dc40cb833214ea064cb5b195e09d467740a7847e08f45658270814b090411e83d705c901961a58064813f389c49e8dfe811313a481d853280f72a6c028850e80f313a42dc806f888e3d22033c0630e023b746c7827d1d8d01962cf843f2009010681d8e1c807f499c8a78724807712842278b4d21fa203a019c061014e1cfa004c0331dfa00ec792800908d23c7a01bc443045d00260048f29007e00dc6c6403f80823b1401d8f2518d231ac14b829905223b6c77680791d5900de01b803b1e4a00cc01f8ead0516205476d403f80123ca40208ec500de00dc01f8f2d00763c9463482b5043a18d4023912b1db637f412b8747052a198c7768f09059a2a7c5e183131c49010601d8f25050a09e413f8d8d1d5a0ad476d403f80763c9401f8edb00823b1414282791b1a0ad47564041807e3b6c01d8f2518d231ac0208079214a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4932175d08b201e4a640bd856901a208a409283a902ba08f215cc0c71bf509663c6878f0e821eec17541ef8b7e07ba128c8cd210d07be39486e303dd077e1f281f9200221941bb87be82ef21b40738793060d01ee12891ed00f505b62cc877f10ae0ae45c1411b865a0e3c3eb402581e23022006c77f102e215c3568e150b9d001e1a8841f004a1634206840b03ee001c3f785a507360962003c259063e001c1828351118d001e012825902ee070c20f858d03ee17d40068007081a17a420585a50a7a077c3e18861201a1b041c987310e161c143f68347023605b212cc30504b20d7a0bbc25902ee24bc0bb8259060a234c1a9851282ef0d6c182841f06a20c7c0bb435186a224aa1cdc305063e231a1adc30504b20d6c1afc8d30eca21f41a9892e86b70c14467841f004a1634206840b03ee1fbc2d28351063e24721a8c35106a7009420f858d09ae106a182c025083e163426d8305083e16a41a94305804a0f2c012841f0b1a16a4205840d03ee1f0c4308b83004a107c2c685a9081610340fb85650f12082c18288190b9e128c1ee8025083e16342d4840b081a07dc2b2878904120d7c0cc81c911120d661c981ec86a7057c0ef425986a6070c20f85a7004a1634206840b25b220642e781f70f86218412c878910d21c641ac820b1c2a0d6c221847912390d6e012840b081a107c2c6835906a60e4c12c87890412057c96c878d128d0d661e5802486a700941e58025083e163412c878904160d4c2d3840d08164b6440c85cf03ee1f0c4308e1511110d4e1ef841f0b4e00942c6840d08164b6440c85cf03ee1fbc2a787e109a221a44a2818712250d463b2887884b3009420f858d03ee103420585a70ac908562df889b03de2dbc39442138dd61b9409b420589d225c20efc02503ee1034205844e83b70f7c18640f787d216f42908516804b107c01288b281634b2c5c740af88923d62056c309002e43ac7ac4025804a02c407b80ad1132152c49d40ad9666162c057854f0a8a02b40ef88d303f2076a0efc31f0e62231c63681db8b520c140bec78d210d02be44e831f0e62224463680af0b4a0c142508880815b10fc48b80ad129105de4408545118d046e282884d0d9503de058880512a902c601280b1128a151429e844d0b16251407b811b209a05f405a840311d5046e4a2853d127503de2a28898816302c42d3858b081a102c07b8215209a05f4654839f077e02d436092d30e26215c3e281f906a503de058802501ee26542a481c30b4e162c0bb811b02f63da494c80b5071a07b40f981990362010c01680d103b60f941af41db880e21bc22188b909ae081208dc5a70b16046c206840b11f222f45a481f924e1046e2d3858b0236205c42b85cf1692134445d843d06b105de2a485a70b16071c1e881db02ed046e20684090816046a0edc407012e04f404888f911ae10ac13282471d39071e0bd8f69253203c40d8808b03d505de206840b02ee071c3e281f9119d071e42b8b49120905de1c691c281ef02c42d3858b081a102c07b8995118607e43e288170b9e134c48c40f7816224442d3858b081a102c4ca80f68163169c2c58025081a102c44c854f0a9602c4488817701ef230c0fc83e50f8a205c07b41778a960f7c2de854f1222169c2c58407081a102420583e9045e066407b88170f8a05dc6248c4303ae11ec59f40f78b4e162c206840b0b9e134407b87c110d2061e38e871f0db21a641ad40f7881203da0bbc407081a102420587b70f8a0e6c6248c6d187a310c1bd847b07f2096c033411b8f8a03de21e8c488163169c2c5840d081603dc0fc83e50f8221a405840f787be13ec59984e90b4e22ec45e85b9087a0e1c19c89388163046c38e40ad8b7a2ccc274859f03f602c480285d10a16084c368839f074e109435a822f015a053a058c5bd09d205dc0c380f70162053c016844506a103de2de84e90b3e07ec11690071106053c1d79144804b13f4012858b0b4e1034205848e804b13f4459849f004a250407b8383080e10240e3889515a224dc21088ff005e3da443988212532280c34980f11df23c1c2228da0838f009407b81c7070e23fa0e3c0f7004a0f54017919d10e624dc2c88383004a4a6c47883e30eca232c0fc85af06be071c242411b8db20c2207bc02503b6232c2d781f90236225456880f7071a3b9208dc02503b6232c2d781f9080e1034205811b03be24dc291816711fe00bc4398e011246105405a80d70f8a238c3f2847e83bf42dc08dc02503b6232c0af8523126e167c0c488ff083a104c08d8873166e238c12c82471d45046e0fc85af060a1e34183840b081a1f143bc81df0fca009420381130236129c491441d804a1072291c5af03f21216206840b0b2246fc24241db804a16f4291815f132a0fa413e8895045e24dc0cc84850ef6076a242c407081a1212291c4070a2e38040558273009e3bd2290c04b045d144e3b2887c8a23422c0b544fd9166127c012895509fa0c7c4a044fd8b160c7c39884db076a231a27dc5bd04f9136e206840b03f216a43f7417589da06cc0ba8f56899b03cc4384403880e102c2014353880e102c45c8403117d03de012893706a623fa079c0f701e600b2262c3e903c912b61f68161045510862c8842086a7101c206840b0b221b241a9449f883e1694206840b0b16123e62987ee8697) (ReplayFast.packedGroup 6 0x1b404f4629927a389a311d1e1136d02e605c897712c6058c4d546219c1e359c0898dea8c3b0f5c114841102f2086230cc5c50c31186e2e289610c33138c5d08f0c8c1f16a46624607845208420f3d2f90c0e0cfc30741b5836a079a308c6110c81111680184448c2f26ec2a489c2888b260c5a4897e852f25a42a589c484ab14dc30a844504aa0a5a30ac5692375184e2748f5885af25a44e289b102ce25a44e282d7136118461d88b968c1f334c2ff460da49e182e7b684908c131bbc37b83668ba71aac00285d28bcb03442f244bf82d613b425f8f588bdb15ac1eb81fb09c620ac8b2865b0c1617b435546079012180602284908bff19a433581368bef111c37585368beb059c16b45ef8ab21dbc09745ed867e334a2f5c445091617a637a85368bcf15e469b45e581b2053a2efc56b0165174e15582e48b4713ac35f4593889235522c7cbcd1eb1160627480171eb114960d8852484530344114456f8b723d64875853082ef0d5c0bb81868acb135c588455f8b9e154e40b854da002421a056c4e90159064e1eb856909da0a5c2e880d9032514ee2d485cf040a205a26dcb250a922c2a10ec5bd02ea12b410e84db07564244208452d889214da295c02d19d61bdc288452789a6420a292c1ab0059148e06882dc8a4306ac0b781ec8a0b422c282451388220ef2288c02d04fe4ae2285c6f9092114160bd8f692532034401681b1116913f616e82e10c52482227dc38711f50956068825489f305d4845821d036b05ac0da814f08220d5226dc355029d12b60ba8510894f16a43a98a48803b0074008819289471a645e64407808a306a195ca110a962c7a114c0d90059079633086ec8193271c0f280c906562aca064c0c9080e07944e3832915b1063630f803282c3306481b818c806f0fb415383d7084200dc25681610452325c8034037835205bc01b44a1879a4a92105c3c30415110e02481f286db1c146b5870a83cb0db4251820303ca03244e383930e6a0ff407084430d2612846fd436d83ca128c4e384a709b62b64542836d1655136e25380c92196080c4e383eb0b6a157495a92a5244212ec1e780e10886136c6f480ed15b1136e53b8a7d14da486452e44a78e6a03241c98db6894707949228a54806700cc88f44978726407a1afd021169107961af81e488170cb427c435f86be2c9a1cec497073910261cd839c86bf08c40648409138e0324203840b0462162c9468a870b9e20643b6835f14a910264e3840b080e0e4c5688805150e162c4e385cf10322074801876b094610245548b491529128e0bd9299016a04bc03f81f289432c543448ab2880f0e4c1f383cf065a0ff493185570e62101c542449f8b1623842e7448f94921e2c5a444858eda267a23dce291c5e11ec14084891ac511fe88492d088f738bc71482831c6d11e61c987311b6d0b3e16482cf0779113e2b38be8889b450460c44438886030c0608a2488872a8405f8a4683cb03244e38b2715b22c5426b81e5150a29243a790010182205c52a818d100a2caa0f2c9c7164e135c56c92b11566079452a80c11832100c3b680e71032219c0c68b2a83cb0fa40f280c8887f0fa40f2c42103c910ee0bd81ec884305e406c8e00883f1cd4914441b8d3e210c20d40339076106a003c0070065003e003800e84c7001c131441d800e10ea20dc00710150e7600385f68737001c3a240c994220e74064403b80762112064c9c714aa00e4064873508362a141cd904516550e6e91b835f0efe400471040c9938e295401c8ad901920db420d8a8486db0e6c97f40c994aa00e459585b315b2106c5428735115e0db401f80c8883716dc39a86c3242a0644728816302ca2bba20ac3dd0336059491144039fee1ab21cec39d080600e2209c1cd1cf1100e54287350376066c73c439d84f200e21bec59916c50dde1ed893086ab126c1aa429b86720df201ccb27053608c401c435f974a3064550429b80720a6c1ad8a110b86189436c8ad906be100c57a877f06720e1c3db837c86bf1cc4361429b807228441f489c705360ddc1e7839d06be2caa1cec40b0b16104c52b8af70fa60e72209c5a70b9e20643b6840395ea0e9452a4377938e0a6c1f48ab308060f441bb835f88160d7a1bbcadb25622c5a1afc58b0b4e173c57a881920062d241448b1e86870f8c39b42bd800e219419383e305461efc38f871d057a08ec358869d0686203214dc40b071e0fa414d855706462cac1bb8081103a17043b58c0f200d0a6e1c783cd14aa0d7c1ce8819103a1db480188c50f3e1ab41b88b83076202d40af867f17320b8c122832315b20e2412e808105350e762c585cf0b4e2caa1afc38f079a0f2c0fb858b06be104c2d392cd0b9e2a3c40c881d0ff60f8c04088c50ed620e4096833705ee0e72209cab5174a02fc664440d800e0f2440b881910ca400c95088db224a1c5435786470c3e1a0c4134039964e00e494689c700722a141f3840d054e0cb4595891506ed10364e38a850b522acc204840b89ae2c52204c58b0b9e206480190811629101e595923714a9100e52a90b916290ed6398922880732a145088ad90b52271c01c8b14875f0fac398929487371e341e5876d0be22c5201cc4d701da0f84040832900710dde0c68b1486bf0ca41958a8e86b71cc41da4353a4fe41a403b918286a30f4491e43058e62)) (q (ReplayFast.packedGroup 6 0x35147718d8505023ae2299c3fb07d2309a042c533010917468e985368a6714cc05087011a8a018a299c3f9010914b689d86f5184e14da224c54b1605021605085c509c62e8430c8d851dc6075c042425584aa35141c984488a0b3c5c1418eba889317142718ba11d723b8c1418f0f0dea0dcc004425fa19a204212ac0a10b8a138c4928ba10b8a138c05083f91c32361477182d1051a3a820ffc1ff20b9093e90582e0843b24945ef80dd167508664f7854913d5055621e85b902a9079e8279051200a334c11f41938c1a0b8c145868c82ab224c30384c922ea1bac0434123887a16e40918c271eb249440c94123887a16e40fd83cf07d2040c117827d04e617940d981e71c0100762dc9173087a4be419681fb063e0f3c00e84e90b3e01e485e9033010e0cfc091401d887a16e40fd8193003a3d647a490e905963d0c1de8cd30afe1aac4154123905615fc16a401d8b7210f497c81fb0246086400e8155209e334c7ac85f70d562f32091c43d0b7215a47098f490bda43a2043c6790d5501f638287090c561742013c07d004e0e3c051807d004e0e3c8ce811b079e171484583fb043a0ea41d5824d2222112412f84e3087a021c862852d00d61bd424840878b8a097c2718027023601f41e7831f071e0fec1d483ab089210f426880d1049a4674888908b043a14142c581231ffe1224036825511821b645e68699049e17bc2a58086824710f4845821d0a0a46742c5849102461bec37a86a704aa443495e81990d3218442a5862884bf1714013807d08920e3c1e783fb075209348ce83ab2222422c10e8505023634fc29989251a0e14b45d086f504be3b8a299cfff014201b42f54449879e0e3c845821d0a0a16e408d831f2346085c00285690ad620ac6138533089212e47ff8bdc8bdf09a4314819b14c9093e2f784a7049e27d2314c2690c82339c53246118bde129c67389f48a5b4314039852c8c0f15a421e88c1184e4592142c0710a6501f603e8027071e046c14282d11dde3abc6a282751d8d0a16013838f00fa24cc2dc811b079e14146ff82171c0235142b48607050a309c3cb86288bdf21ec4f242858b8a23042718ba1014235ac6ea8fdd050a3df22e8c5b90e1214c487484470cd901f6013908b043a14141fa919d0b160e3c1e7861101a20b442e8824105a202d4191838f02360c7c6a2807d00d6098203ec4490c6a01f46aa807f09a217bc097876b103a173c2d385a9059a152c4f2463580da09822e8c5b90ba20d8c1b485690c661bbc22485308c230f3c10b856d0ad615a4700908b043a14142dc8603023607ec18f85c50c0e1bac31a84490a66309c4158005219a184231ac5b90a0a422c10e83cf042e380430386f5023635141c78fff2275181e2b48615247614c2013c0272452181a306c2e30c6a0b72303c027079e181c1c984210a4235143248eef1d8e144406882171c0215a446081e10502363a303c5b9004e07ec04d860709d2167c184914316de084c15586790cf9181e013809b079e192477781931182351476382811b1e01b47ff45ed8ba643345a886aa8137026c6a28649036a13a40c941b5887a16e429990e921da1be48cb860d022d026e0fd83cf0b7a0fa44ca827d045e19242f281b31c0206d421e81e6804f07ec1e7809b004e0a9c1f3901f0dee0e4c247c4070b7243a429a81b90779101e2bd86bd0779009e01383cf217a167c81982290b020c2403b806d0dea1bdc89d4355879e0fec1d58f6d05bd009e2dc802715aa07ec1e7840707261084290848f087a14ac97c80d105520d5419f82171c0215a42b688c121d20ef40f086f50c9a0fd4031448f8c32152456344078b72009c279809b15aa162c1e785c50bda064c2d485cf102e2074800876b0c0e101c1fd83d90c1e088c07381990a66112421e8fff09c62492203c31f079e0c8c1fa84070cc61ac424782608cc744ec35b90dc880f01fc2038f448c0f16e41fc86f70e02351429890e9212a3dfc03145ed94c617d44ed44eb89d61af4669813689e7135c567448f8dea17b492740278136009c26b8a79161e123c5764027863e026c2c584a7004e0e4c290842104d207ec30391e1237a095c92785fd06520cfc3258ed9010e13cc765464b80020f3c16491ea8c0f0e4c2908421079e17146a282610c0e192c37a8bf909c6230413f856901a240ca325cb8b0a6e112404e46078362078430340278b1609a453c8663004e20643258a6e8bdb005406c904b21da014410c8b8b0bd914d635e85310a6a112482846b1a0ca1bd432b8c390a6d09a616685cf102e40045248a7e81370f3c2de83e9132a08bc84885e50366380404d80510d620a9c13446b187d216f411785e51c020f3c84889950366026c028804504fa401c0fd85c50d620fe493f82608d6301141e78bdd09c612e40f3469f8672058c681469588ea11a46dd469187961a42037c5690ace01ba348c8691b3a21b2347c85d206e22b2345c4d7149519de50d8a49146519ce30285f90dd61b5c381404d809a42d205cc19101723942333c4d7094d193e32789c48cc72a0453885f513c9196e0a3850c8c931714324464f92f64b944d8464997423c52322c6450c92114c38746499e0a11b46c146459de23bdc2308d808c8707fc8b0464185b62a0231fc9e30a9629fa31ec0dd00e601b46fb8e1f0226361a04fc0dd00e6) (ReplayFast.packedGroup 6 0x374736804f0bfe494c14582de81331714271405d8726001400f8027063e0f3c03e8401075a01740aa904b216a3fd45ee407d803e0f3c00280ee80171f6481e800a800b00142748099003e038c107807d024223043788195042612646a280790cca0c8c01387ed021e122424185bb0a1e0a7c0a98761013e06da087c31f004e17ac2c5843d0b72007c1e78d37098e039c82590b50ba6043c122891f025a13cc12e829c825b1e743d090010ea204b426b84f3149229e2090c6eb035d043e1408f7d0242380a002c01f01c6026410782210cd2351433585b9087a4be409b8027063e0f3c002831f004e038c2f58099044219ac2dc843d25f219a409b84990b160c8c03f84891fe6131c34c80e7123e135c279868b021e17bc53c83e10d22061a002c5eb09320aac2c585bb000a0b4c8f084d10cfa09a42e784bb102e206423d90010eda17b433b81131b860c3c6ee422181c60264107801f0b8a0db431586f10cda01f422386510af2138c660420f8b720e3c1f983930dfe1be429a85a3041d0876335866921d215f4275420f803e0f3c6378cd30bfe192209cca2702720a0c82f41399d4a09d475e4115809218da04cc01f013235147778f2705063b1a04cc0e3003e0e3c1c98d450132045427481b4822b351404c843d07260fcc1c780e3004e0c7c1e7804f16260adc460857d080e0b24851820e809f10f43118490800b34dc68380050862478402782e4821f2c3c592816114a1038e1f4801f079e0ffc04c85bd07d208bc28b80e309d2043c3cb91970092143c37990e8821f16f411781b309d210f40b590e9084a142a071cd45013216f41f4822f036642441c7899503fa007c1e780e313c210f497c833f19a617fc09c8aa281c70e3c04c85bd07d208bc0d98517003e0f3c2de81fd087a05ac97c833f19a617fc3398491084e04da04cc01f0c9101762e284e317420874767805d226e36aa042cb830e2a01561e28a3a803f021400f805507ce046c15383cf203e1bdc1c990e90afa123a02ac01f021a145a00fc085004e0c7c1e7801f01ce026402a85b9087a038c03f806b1aba19fc2c585eb000a435426885cf123e205c19490010a0a0c1c53440e3810a007c02a843d0132039c013831f079e162c2f5913701260e4c6a28be50dea19ac67590e91716093c6ae84e90332478433f8d0709a2173c110881920062e0c50d40939a8a019c2964055810a26542de8099003e0f3c21e810925f2015403289e105ba0aac2ff824f0bf2414c84a4055820610f44ca81fd079e038c2998f59171615a42bd86f5097e124402a809281c710f41e786f70e0243a4248827309d247840494099803e0454035807f07f20c8c0738085063e10f404c8995021e351424d80e28bdf2a2c5708a4904ba1eba282ca8b15c2296c524878b17050e2e7878ee305063ae2071c58b0bd6247c26884d709e6330453c8b1d04ba1a646738b6d06ea3aca04cc01f022a01ac03f83f507f20c8c0738085004e0c7c1e789e10132412c024804503fa162c6a280e303571bec37a866b0cd20da427590e881c710f42458a2709a2141409687690ed6400c40e85cf0b4e06ac377850f06d2038c506838b15e506ae38386c1201a296a08ac3f9003e02142dc843d25f204544ca8a0f03e6351408782610402372c3254115810a10f41fc801f022a04be6a2852c822b021421e85b925f20fd41fc801f079e07f411781b31a8a05ac89d86f50bfe43a415584070496098202bce451ace35fc0ea8d86803f015c0428027063e0f3c08a89950726351400f81ab025d007e2f5858b087a16e497c801f17ca13442ff85cf0556205c40c819320021db405a85ed8d5a19da08ac085087a015c013831f079e04545898517041e0adc4f08f59171603745e686f7000a468a08ac3cf004e015c6a280850a2e019c031826107f6045437d86f5075203749298b8b209e0d9a0d5c329159e28cc0b08ae08127013c213824e803f10f400f849280af021418f83230a2e024c02b812f812a023c03f843d0b1617ac0978f59241e13b4268827f0822173c40e876b178e4a72097c5b903561494208849b253a131c05a84d1123604ba2f5c5a70b522a2a02bc09307ea0fe404283cf03e207cc0d88d450b7210f497c913b04c217fc0288dcb00ae334a257cee51b0e0a0475d40938126351428b83f9010a009c18f83cf0b7210f4107804713c201b429b8f5924a2483c37791b723c2134413480e31dca1bd428242698b1609a456a420f895e0374036820e895f2c4c73681b7041f3d642fb85d31799024e6a2851707f20214013831f0b7210f497c858b2276098437d86f50bfe0b4c16482d10a6e43a4449867d253a066487684ed09d246dc26884830d3200b43108629012618f2042c3cf0b8a0214153811b065a0f9c25785eb0bda083c25d85b918023d2418bc57d080d083e04285c5095e0f3c19683e7062e17ac2f683930b722e8497c820f062a2fc466085791e91083e196813511162f94317820e8bdb130c4964317854e0c5c04e8047207117ae27184f107ce0cb415390c7207606c46aa44af810a0f9c196811b054e0f3c05084af07f61bdc11885eb00ce0c5481d90348bd712e42dc848f0afa14c2257c4af09e2197480f82558dee460467840858b8a0954042899507261dcc5d084e30bd5065e3c690010eda400c40b81968bd7))) (q (q (ReplayFast.packedGroup 6 0xa7214fc559102e0c84768429da45e285a14bc2f11d8d0a2e4f18a6f0bea21d453f8309143501561e58054843b099484a41af835e0872141d08113d10a067688ebb05e23c6a10cc2190a9e152c56142738b8a4c142a7844884d329d42a789e28327064c4f9426389a62c2a116ca170a962c9210eca6112b22872065c865200216e489384a911b615e4065421392f225644cb41fd89ae27320dac12b01ce45ca0d7c5890b4e173c40c876d14be256450d41ab8a962b520c9d22f14d1063e26b8966804b0054012410f87ae043a0c2c3c30d3d05d61c6843a82bb14f4468414f87be053a0abc005019101ae1e683ae80cb01ac03241558b723b020a7c19f127d04be434878d11b64a8425483070db21a640cc80e70161005e964818b01ce005a091c5890b0e2c3a084c58d0b1228b2079d00d0d5e1ab45c180c501761a04342840881c7137c67d409b9316266c04d89a48173127c84086890ac212aa04dc5a7093d02660a7822e810f021c3758892811316f40ba808901a60334079814f0459024e36483870672059c2b140898b7a05d402f84cd029e03cc005406989ce098a02fc3d5030a0842005d0070756177c4414005801648a4002849700150016002800b09d201e480f85b907ce0cb415386f704aa300429884c309e101762a589c2800b002c08d831f00160f9c19682a7000a162c16b85a700ba017c2e685cf12c2256c268843d0fee23b42b783150bcd017e40b88190f4a111202ec231001500ee83282691eb10076801801c805714c425c8f0c802f1a6467d400b802e00ac6a28393249a14547638eef1e420a0c14082751e4e363c7578a2100be0b4c1688eff1e163cac6ff806908a2002c21b402b802e0c7c0158d4509d22654002839300f200ec5a590e90db21bd4377913b03c227fc04380e7139a2db44c3403b80f2005c1c98d450b8a02644878ba109c6026c5ae812c805716e400b80b9087a4be42c58d45063e26541e7802b01121bd42ff90e919d6017433a8d5d0076084a044c43d212a4784245803b89a2024a015c5b9002e02e421e92f9000a162c1c9831f132a0f3c1fa802b0dea1bec33586690bfe43a410e8ceb1716443464d843100ba066434c8675011213444e6808719ce431401d8980805716e400b80b9087a4be4002831f132a162c6a28393027244ec02382c905a24784047848b0a121344325802b1b96039c0f6929d0a4902e600286170c31026e2e28ba109c60e2a049c005002e26547cd858b130e00ac2e780e7102e219407189cc81133e6c4c385cf102e449c4e6405d887a005c4ca80050af22f3469b80e709a200ae4c3827307ca0f844d24017879e005c0158d451d8e13a43248b4b00ba0ffc77783e905021a946c7405da1d210f42dc838f0df206d40ab805d07d242444f08eae8057351400b83cf1d8e00ac04483ff1dde0fa414088ef1b1d022600b8005071e026c05c402b802e0c7c7638c6f0a2e00ac77782810506363c79380a109120552015c089000a0c7c2c58017071e0b5c324838f000a0c7c28b8f9b002e31bc2dc8155036a3c84268857912b600ac2e74089802e10f43244067809210c202ec60b022d007692a8484802f0f3c2dc801d012613a403c8089002e019c21e8b4b21d21bdc1fd853307560fa402e819280cf02840338108802f00742dc809300f2022427481fb1666167c2c0827d0612005c8a186a50dee1bd408483550921024e00e85b9063e00141e7858b024610f46a2812f0b4e05741fd816b075a0fa44ad856f0af2449c40b85cf09a20554477809282bb1bdc3808067171606bc84a4123800a007405089611a8a019c0b5401d8b720fe41fa801d09d201e40448109087a2d2c87486f50dde048c613801f084a1804287412387f204245a585b922e61a9489d410981420262044cc390111026689d907304c10076002801d07f20264084904b128623bc0c7805712cd0426091809907ea0fe42dc83cf03fa042400f822f24fe05744f08797035604e20aed13b04c21bd4125821c825f269414b825d1d750266002801d0b1616e418f91731f36048c21e809909a2270c4c385cf102e2194071897b056a25a2091c00507f202844b08d45095d00761fa83cf0b8a07ec0918b330b3e16041849167042e3d0c025801d03720b52091c00502ba048c30d843d11de0fe4097412382ba001425681230c350576002858b03f616e418f91731f36186c21e815509a2261c2e7881710ca0a2c071c0e303320572145c969052e48ba13dc6bb0a2509ce307898684d3419489f424f8e2247c2110c96f02c62662043c43d109e021a109c43d0131083e136890b05bd021e21e85b919f6027c8ba8086836f0fa400f41af80da2782075c0eb01d20e6a026c32d054e0f3c026416b9d763b4413d8ee482bb14dc2c786d90d321c6a09bc3b102ba1042096ceb912423b8a087d0bd045103be036807124a1038e2b784a319cd027e21e9164813316e426484c7221a126432c872280fb1bbc286405da1da0374071401f8b7208bc0d9816a800b007c9148004809b175402682de809f275c2a58a50804f49641714005803e0014051805d07260e3c00f83cf000a009c2dc807d08020eac04c843d013e064c02780dd24a243b4071d2e9036d027e89b904b24c1013e2dc8027003e0e3c1c9805d079e00142008099087a4be41d58d450326) (ReplayFast.packedGroup 6 0x1df440c876d044225ac5b1897e8443037c1108254843b286c5b18a6e83bb077410e802b0192273415bc589054f16942a285cd10361df415342b587122822153c19f015908760ee821c84e71b8493c421d80560874064423f8b4e08fa0eec1dd0eca16240158b2b1516151491742558a8a4aca0eec1dd0eca0952133d0811521095601585a70b120f7c12a85450dc21d6212ac589150a48bc843832b0f1a1dc48019081156508762a285a50b1208720eec765005607745958a87151616242a285530b9907760158a8703ba162411fc545043b17340f3ceb5102d07765438a850357421c800800d14a9067652a90b9156505f634c91688247162447085cc81bf0f840ce402b802e00ac50240ad81020e240ee402b805608c4056831f002e2c72056c0df0056005c17485a7000a29e44938aa502fa02b45878123081a21720bec005154a26fc2d3858b1496046c11f92cc82db1344097411b937e4b0c55240df802e06ac0158017023629e41f383310aae410437b85a703ce205c42e83e70662155c1c780df20821c041e88b0f043a05f413382548237005c53c858b0b4e00ac1988017149615343bf8817074a21742e68aed161e0f3408d838f0daa2a941b8816d02be07240e981d51cfa369c89a8366847f13443b6812e845b25d45b189a881c714bc3814017805608c400b405d92da2d8c4c6401780ba005c4f1407980f208fa04dc15f2511017600b805d031e08b202ec01700ba038c04d827300b9038e01584d301c62802139d2770055017600b805d031e005c02e822d800a026e2d485890b9e2064801828280bb285c02e88170056206480183e706621e94153828280bb16a42c4802b0b9e13442698a0101fe0d5a027c4d7093d005e00b90770055005e027801700ba135c4c3405d802e013c002805d14c2026c4c4405d809e00142c485a70b9e2064801828a802f013c2c4822d09a2135c4e68ba107ca4b1402e8016845b16242d4855e83cf219480084a91156066467840e38d52038a027c02b07ce0cc402790410aae0e3c37b80df03ce0c2453784fb14fd079e18f83090b5216242a9922f07ba21742e7854f045a2ab4268827281bf0cc415380de81c703fc071417d87a2365485e80f0809f00ac198817d143616a4027854d10ae4204514404f863e0f9c1538a5b0b5216241f287a5102e17342e7854f09a2013a0bec331217205f452f833102fa0c7c15a83cf0662408c40c817d07ce162434785cd0b9e29fc2a784d109d229d407f843d00f22304278809f109e01dc0f3417d879642e418f83e70b5205f455d91d1001b0f2c2c4800c82fb16a41e7902302f90aae26b89a284d30664911417783ee1e1c96140df87a2035c06f87b91c0100ae0158acf0b1600ac502802b02ee06ae18f8b1c82ef06ac2dc817700560aac2a7854b137e09a4587827d14f10aae2d385b9000a46b42e686d9103226fc18490031ffa2a94587912514f217d436083e922e62bb400f838f234d06ae0bb802b063e2c7400289bf154a06ac525426987c6169c25392ff015a13443c98afd10da061a0d5c3c90b4e07dc9618c810d4202fc347877f0f0a187c34187a7057905de18f817700562c720bbc58b0eca00ac53c802b140a00ac917854f0a962bfc9628b0e805700ac26884d702ee0acc1348ba112ce386c4d18693043216e485c885712f240040d5898704fa270c2a58f1884d305dc01584d305562b1c21e90810eca215c53480cb04d10aae0bb802b05561d9426984d12102215c800831f161606ac54542ab82ee00ac26984d107c61d94139c5a72102215c8018865025e061c53a41ab8b520f84112822301ce23920bbc02b09ae05dc002899682ef00ac26984d10b1205dc56389f30eca29a40d58269863e2b820d5c3e5002e4b140d541778056134c2688589063e05dc5858abb0eca021c54580e70b520f849648225045a1e3423b877114b505de015876507c6169c26984d10b1205dc52f8a75030e21a443684770ff6286c2e687710c7d05de1f185a709a613442c4812f08ee013c0568177153a09cc19980d7258230c2027ca43002e4b1402740b985c649940a6402b84d200ac04dc0c30113162405c402b80560224002831f013509a60158089000a2a42015c089005609a4958831f000a2aea134c02b063e2732015c0050b12169c1f185cf0e92206436c900305060864253828b0b7a06d40b08a2907a20c248b98aad17d2152c2b4802a836b16242e7881d0ed60c9c06181b4843342044cb4089811209a410c4089863e09a404487650b120aac2e782b58b4e2a2a155c81710ca2a2c2d383e3053d0a2e8408a5e84d3022418f82690b1216a42e7881710ca400414589f507ba0a7e26f8186853b10f406542698b1216a42e78817200202241f0860f0446039c0cc81af89be483a044c1af011208663b28a68835f022418f81af043209a44fa854f159109a62c4853a835f02240c9c5890436064a044c31f011206bc3b28268835f16242d485cf102e40040d78a17051716a484341af8b52173c40b820504e50226145838f053a156418f81af01122d4c59989e314ea29fc20c83891dbd06be40c876d053e0ccc3b281ae853f3fec1e683a907d2231450d428b853a0c7c145876515150a2e2c491ad0db21d94145429d863e156440c9003102e400414e829f06663884141429d8b12)) (q (ReplayFast.packedGroup 6 0x149c0438a748237286c85c8a5e81eb02c400b838d0316009414f80f101e902c6015838d05ae062c08d80b103061b9c48740b1863e0e3407883e10b522c745258b0f032e1a4411282232542236c07381990d321b640d7858f03e202c457f90650286152414040f19ed205ec94c80cd01a603c4292808b03d1046e01582d703160094178858b000a26fc2d48ca3094e1e34345876d02350bc600285c5201e05ec2b5929918f220ac34c82f1116a06646738b1c85e300141c683cd07d645da176c3e1148a4b22175c32721a50b5e0128a788477024411d42c5809607c2155c85710be1efc3d3833719220b1214fc82102ad065e1e5819684d300e4508424b94a2152452141419b42092a07cc00501eb261c9588a5e810f16e41c88f690c0610f426f8087012e03d424980f91a0e141c2ff814123c245645cc424b8832152477a40f5887a137c0438097091a03e407a91e104720da2104c865053d062e55f80e985ee009403580e9079a0e442c58ae10b4e29a41f2818b10420ccc519801d0f1a206425483070b9e066407384d103da07c40a4817d0116033c121418b94d22b84074906302ad03a653480e9152242e4567417d8dce025c0af826903e103a60748b4715a903a6125858b072228cc807817b038e2b841f2820909a21b9c07492c90316039c0be424b94662b840bd81ef041316a42c585cf102e40042548199116903a629e8549158900c62c585a9009e0f940fc853d09ca00c43ac92c90fde1a1c34186db0dbe03a41ce41ef855607ba007c061001e0822012c765004a092c55f89950192189c4d1858b0b4a13cc2e7881710ca0bca012c765004903f654c908115d9009607e89af05ae092c01283cf0e620e5a012c2d7000a092c07e80c907260bac26280250a7a150c574801315e10bae125843f05af03f44d7824b132a03f406485a504c228ec17692cd153109861c983350359092e07e8258804b2bec0128a3a847b44948068a1e835b0fa42ab41a9808607ca07ec06b01f906368d9826081fb1d9407e83e925460e440c68353098a326c12586fb027106361f48335203904ce1c6900f02f64a64175856705ae45ca07ec0fd071e00e44eb802b07d2155c1e685c122e608bc8488103048238040998d2c81bf037c4e140fd8eca06d407e82f0804b0f8c2c6818b235a1a6c34e86db0b4e16342e688190eda4b3c60c802481fb28140b08966804b169c2c685cd1032400c0c581f7079600c4389835d0319002e07e85c10ece23f41cf81a9035a03c4012800b04790bf651c853d146d0bde01c89f285e7223c57042f18072285a177c6e1111e200439d42ed89ae2bb2171c88f13890b5e87781f2831f063c5024259807227e210fc1f90336096410f82ef05da4a4216ac5af034e1b841c042d396921b240b4834e823b04741998ab6823b2be41988323048e2c6408e82a315b90b267b283f91e8d0aa615482bd857a1a5402642bd88c611bc2388dbe856f392471c81cd1acd0ad66e88fc308ba3712154cdbd1b9d0a9e8f38257012207ca14bc0971321037e2d580de84e721a43c682f284e30d0c43442678b5e2ca212ac1a7160900b607c802c847f137c3bb423b811600b211cc17102fe00b2116c2a924e5088611c823b0f7d087626e843d0bc643920efc3c507962742095ced7210102662de809880eb16dc910406585ee077a026cfab1faa11ac6e8403f942a281401f86930e6a23644f4403f940a4a1c4b3803f0b3a480c13c88f713c6285c20f89f301da4bfc3c887930ed621b49508735016a389c87090c509a201d414b812a807f259c4eb8c1901821dfc19790010cfe00fc4f183e9165e013439a83cf080237fc099806524fe09c201fc967007e285c91b92ff13e500fe4b388af0e6648a44f98bbd0dd22842007c151001d00e601c806b036900e601c81b506b6087201cc029044200ac2e280390b1600fc40c876d045a162c1534221843a0bf40da421d805606ec0da80290442067c10e422194ee066c10ec7311cf107be279899a83bb058c0b28aea836b00a458e858b005600a411f8b14833b223c0cf8272815b39ac0564193867206aa06fc19f0dc2390202ec6c909fd00fe2d288de805301740ee803f005200ac088835b0b86135c2c480c90b4a15142e588190eda400c94684d704ce06d4053cc19145101760148111056e055a01fc029007e135c08881dd0b1200ac06485a50a8a172c40c9003051616242a284d70b4a172c40c9003102e40045de928d04cd00fe08881570a8a00fc0ee40298326029c014805c807f1cc4790402983ba4a340ee85bf07a20fac39881ef0c4a0654132803f0051017605385890056037c4e385a50a8a173440c876d2006420402e40df83ba0bf40538589005607740ce85450b4a173440c90030eda087406f8221251a28ca110cb63081e2e0a0d5c3db0569029e053819380d60772053c0a7076a0772053c1dd0056064c0d582210b120d6c2a285a50b9a205c80083eb037625f43988727033e029a110c3eb06660d420c9c02b03ba06ac0c985890a8a16942e688190eda205c3db83cf0442170c4d783a50c4a25bc36c819f06ed08861f58221070615520c9c02b03ba06ac0c98765043b16242a285a50b9a20643b6821c832716242a280df032506ae1f589c706660d440d58765150906ae2d481aa844316942a285cd1036) (q (ReplayFast.packedGroup 6 0xcc40b54213802a084a0b5c01502d5084e1238def240a3a8a0b5c24702d6455475141a1802a1a4c2078f1882470e4c0f840bd834216a409180bc834302ac00a81a11509069e1c9929a8047008c52d40bd834e2c542c580bc83fb05a406541e98b12173c26b8996838f005454c41a98156297a0d3c0ab14f1068653f815d14dd06362c4866682f7014c248408989ae02220bac33923362eaa057c1b1015d05868008865087212a207fd0b915d903ae00a8a6e815708c4005876508f1002e3b2800b132a0322044c3130b9d002e0058ad1015616943b28231004a03ac0fb80ff063a2a940448ace81ff2c7455d81fd259903ae11880ab149628a49588a3281571d94118802512f207dc4e689970112268a005c23100160984055400b801602aa06dc35f111d02ae0758161046202ac0ba8a8c81571d9407581610462009407f83f10b8605ec05f83930e6208bc8038dff0156036c02581a882f703ac0b08231145e05d6398882921e503fe4c98977078207dc07f416182c21d0c0754161846200943b280f582ba0322075c99502c203ac3b28231004a03d40ba80c907d2170411781990672223c85d831110d105d65908aaf0b4a159496640f5846200940b081f701d61d944ce89c701ea264a0b0c99501d6294c2d38015146e293c1f48231145e1704117819906721b8412e838081d703ac11892e5004903ae4ca8231004a1d940b080eb0e95058652b815d8cf60572082c37905f503fe19c886701ce1cc492680e506464a5c34c8301133903d64e2827105c503ae29e80c8819714f41a240b196920f6c052c33910b102261a18c3e8047069c17740158b1605045a38341002a005c044853d0046009453f408980460d0400a80170b4a009407585cc804705040118cdd06820504011817b002a03a41c880170a2a009456880b10a8614f40ba824b0dce2c0a011c58b0282463c1a08015002e029429e8543011205041c880e9168e0f842d281410492008c581817d138502961a08015002e02c40744089868200540748017028202c45a3853d1559008e23f8bbc801f215c43090011ff2088c80081f9044a0884007401582822d1c11880150282029401181c7201e03ac04480b70ab2134407f818c8113162c54380b70b99008e1188015028202942c5839102f6403c4028e01016a1cac01181f321de010c04e8a5f019603ac04485cf09a2027a044c5a70b8e022453d40eb9032400c069c28b14f1032e118801514be1a4c78c868914f100560a08231014a0e440bd83d501964a640e380cd01a60ab419d8633011600540f440cb828202941188cdd0196008e0bd8e010e56008c0e0817481970504052839102f6403c70081750e5607cc0cc90ef0086027404f84d105b502de53f853d1509029605b80a502824a144cb40b7828202dc052928512f101de0cc8076816f02940a09285217226fa052c0cb042616a42c581050b9a205c8008141072202dc0758a2b07ca1d642548199014903ae2d48160817b16a42e680f5102d02de10980cb0b1604140a0839105d20f342d485cd1032400c3b68b8307961ab446280bd016e0cdc2d485cd1032205c0fc83dd058e4b241ae87bf034203ac15240cb842616a42c581050b9a205c800811104d209cc082821302820e442c583dd058e16a496785cd102e296c3ac80cb07de0de481d8f7084e7084c2d4858b020a05862e688172002044483b8268820b0414514928d157605845524105842604142d4804f1495041694682130b164b0c3bf900102220414134cbab01910416109858b0282180c7b485a9259a1344961876d02221a8433f812f055e136c2ff843d020a124a109c23114be08c450d858b25861e244318231210229e2082c27f01c204120c6c6a922d101de81d82130e8d00560e0801500ee0632125d29900461cac0e04015a1ba44ec03b81c10e8e00548dc414184960d0400e826924ee00e40a0821913c6418c50b42698496055c2d280390282063c2c585cf102e40045d589e28497050401c8219140a278c14180f510ad09268318a52843300ac13442138cc214da0d7d0e31031065e22d8fca8307376c6ba851f1b8d05b67db851f1d0905061a08231003900a62fe85f90dd90076012818b002e00e403585a5003a278c4eb8029001a03d68008baa803b2ccc2c5801d0a7a02c44f1401d803a277a058c3e120fd021e1248d7480cf39e473883f91cdd00a68318a06803b418c50640178316009400b8a8507c216a41e6801d02ae0ccc134838d053e40741d483eb169e29545958b1f118a1a440cb827311b6088c1ba8ec8803b062c0128017150a0f840fc83cd00ce00a41c68ab3054642e452a817b253202d400e402980522842033c0171629007684083c90d120aaa00bc18b01ea16a40588017071a16241e68025063e019c0028333053e40741d48b4f0282021c00e88190b9a173c0b684da828300140438d45049605aa033c3e10b52005c1c6806701e2060c5a390b9155a05f40a08a9c830716a45148a5b093e420408dc4d1200604ba033c6930b12199c00b838d0b8a386c08d900f15a205ec94c856b1c9631e44158699219a22d478c81f30332019c6738ef909ea271208dc0050432409410940f99c36400c5c1897881eb02c400b838d079a062c01280f501f20c7c08d8333203a0ea45a78a1b151629fc46285a71032) (ReplayFast.packedGroup 6 0x4bba07ec4d714f102b619c819f015a06aa07ac385053502f61eb81fb05a202f412b82110bfa372a079c3e923e503ae63991f8819b159c10b4023804200e40158a110172008c10d802100561cc40dd855a8173008410c80390042285c831802280cb05745054023804200e43b289e28043003419983cf07260fec1ec8305034e008c05280f30b5202e407a84d1019a01940758bc301fe21a43c6812f0e3e0c1c111869900423d3a075c00d06660f3c07a802301e613441c983fb07b203ac0a54065819a16a42c6820309a62b3c07e82ed0b9a17ec1e58065102d03d607985a9001a0ccc1c980230b1a173c40c80f501ff1db41e783fb0752329435688c524ca03fa07ac0f30b52008c2c6800d0666173c40c876d079e0e4c1fd83d90c1e039c0f98207028902e607985a9001a0ccc05283cf07260fec1d5820f00c20f641d480230b1a03d407c819904460b1c3c690010eda205c2e784d102362ba410580b501720b7208dc4d308c62bb41888ede81f307b40f8808b028d03ce0068333014a0f3c18281a724c6008c53a814d01f203ca052c393047e029414b40f3801a0ccc1e781a724c605341c983fb0756083c079802302362f0c5348a7914fe152420c85f2823700341e79263072616340f9815f023620648418a7e829b00341e7833307260fec1d5820f24c601841d48305034e493407a816103e2094c0d88a870726003419983cf249a069c1fd83ab00c2083c1d480f5029a05860458bc3028e143c36882a714cd05360068333079e498c07980610726008c2c681f103e6094c0af81b1023620642e485431509046e801876d07962e0c106867f01ff02d48d140fd961e14f4972801715d903e62d285a7059a005c9728a7081eb0f4c5a740f394f2134c53a40eb81ce16a42c682250c1e1e34268876d18960532011c00d06660f3c075800d079e0ccc18283932536498c50d83fb0752008c51d83391466296c1c2825d17b229546a28eb28047005c5a7802314a103ae09e80d704221084016c14502de018401640e987860b4a069c5ab0339033e2c89280819b098c58e40cb831e00fa05ec001059d01762c8805c816f0f4494d40ab8b52099a053c18b157901ee159807a803b0d0400e40178682005a04bc34101d1024e0e181b480c3033c1164039838600e2018c3c50125003e26b882318310036055807b001e2b440068a5f0b5200c40f488190eda029c07c403180f62a92006c031016e16a40078061012e2b4403d80bd1576003480084a90332048a006c00d145102f605b85a9001e018403d8ad114462a9c1f2839302f902de03d81a880c3003c05b807b001e2b4405e80ab14be16a45528abb07ca28a44738a9d001a134c80082050b9e20e4307874909522acc40c864700c2068c3b6900301e502f62c68589144501ee065800f002a0e4c03d80ff048e02f2065c00f002a01ec00a800f15a228ec1238393017b0e1474d403187d600c400740b787d600c61c987310429003e018800f155900c6018800f016e20140e380bd15762d240ae874b10ae03242a4829d153902f60078031016e071c40283930b522a9455d8b4907ca215c43088650ff6149c54e86e709be057c0c380cb156502de00781c725ca28a2018c1a9001f003c0558031016e2014166804f161d003e018800f138502de018800f0156270c53f85a914a24b4496780b70efe400405e8a49164a4a3456a40bd82c20a7458f40b7a59a13645814031819a16a405e80b7001e005440280d3009e00c40648b1d15da2d2414e885680630f240ae890300622bea069c3d1002a034c3498e1b04ca132a069c015135d033605e800f015603345a4885f0f4e261c0698a69256229e2069c39307ce155c1918247058229e2066c0ab01d502f606680b7001e02f406980fd063e03d207ec00f016e033405e80d325ca003c05b80cd017a034c52d8b4902ba215c14e80c881a716a42c3801514764b0c967877f0a7a032418f829d15f502f6066800f002a26bc1e080d3063e032429e80bd12f1034e00a800f016e03344d783c10c9e25e405e918d0a7a1dfc14e89c6819b02ac00a8a6f25ca286a05ec58702d205aa05bc00f015602dc2a480bd14ea16a40278afe817b15244dd40b7802a0e4c05b8ee51d460a3413a828f1b0e3aec8da8f16816f481c8ca81f2814b025c16286e6801f003c1e880ab002a20141c9929b014a003c1c9811b0dce057c05e858b07a24a6c40280ab002a14f40d080b7052a0f942d3801515ea03f41048856816f0054055800f100a0f441c9929b017a046c0d085a70dce05e40b7815f0d26162c53780b714f229a406983c10a221a2415183e310ae0334432903306724a0438e85690ace1efc1b9803b195906865458afb15c207e41e08b4905460f8485f411b817a003c1e88393253620140558015023602965788b2514fe2c3c56a83c907ca07e40529080823715240d08ae9161629d457f85a71692046c24f41a18a9214f4583400f801e00541c98247070a3a6c8aa9195240a44ea007c0bd01560054537800f0b520e4c18f8a3b15f62bc41f2854902fa2ba2007c015015602f453782fd0792162c2d481c307260684398924d0662062c1f0817d06da1b0411e800f0a7a2bd20d0caf10b52152429e8ae715ee0f940be416b8b5206bc2e640bd817a0e4c0d0816b1a8a084a0b5c1a10726))))) (q (q (q (ReplayFast.packedGroup 6 0xcc537802101720eda0bcd287004105d69478af0806702e40108033249626ba002c00504a90476002811c807f001401f408d800a02320b7c005140505ae002903e82d300144d04161800a15420aec0051381055e0028b0c829b0014569414b800a2c9a0a3c005152d051600289ac8283001450a4133800a2752097c005156d049e0028aaa821300145204107800a2b5a080c005163103fe0028a5881fb001458d40db800a2b7a065c005161100ce0028af901962bec2ae86990e6600cc51d80db153221249148323157e03b40028af915da030420184d121b1036e0198a3b0b324b0c3bf87a9208a2afc1f080ed05d5032e0888033147602e457680c1089a2afc91480e10d26103c6fd4033800a02e457c859d243a00ca032c065200900ce57a8033000a23dc57c4037800a00dc57c40bd89ba2ba205cc0050e6a2be2056cd8f08263c82054c0dd1841025e2cb80c1024d024e0028add14b22cb4544844d163101ee0028b2c80f304fc9344065849e01e2026c2a9057a019402684671f6101962398ab0803700bc064801b006f16c4232401b800a0afc01780c90726148421083d703f601ec1fa80bd003606e42718093206615a42b3803703620a140914037882209ec1de82e50a621a5c0548706803700bc06483930a421084295801b01a200dc81990e90ada019203dc02f01920e4c21083d70aae0eac03d84e3009e024e29080d104521494507859280f70e4c29084210a5601ec0689257234502261eb841104520b7203dc42107ae14842ab85110756148a032c3d703f61484288801b04f5013e92f91a2807300144d680cf138100de1eb856909da187418b402f800a004c95b802f000a004c95b89c88067418c57d401380664aa40094033800a2be400983d107ce2b440198265072620142ab8037000a1a4c5018247070a0b2201bc005078a2aac55c86c90b22008a019c497002500ae002824714061a4c7534013a48a004a012c005005d004e0028013004a04cc57c4025800a2014010802f000a261483189ca80473b5c3894021800a2be2009c01304f200140108ad115a6201406d8ade8043004c402800f15a20084447886920062d2400a4021800a10fc55c92b1163500760028a88802749140028a890026005e0028adc80272b440078013002b00145914013800a20141f080ed0b5a13945a4885720022194113819906b2057c185851d11b62cb2007c0051391003600282be80170fb4115822f0202041c2b885670cb500160058141000a102c00a400b801609640058005001a0f3c196800f24c6004c91b8a6e8027002c0098a3a801f002c0568afa8017008c007800b003a005c18e80391409005e0058146801f0084005c00f002e163400585a5001a0014012832d079e48dc81192631032052a012c017001e0034002832d079e48dc9318986801f005c2c6800b0b4a02b4007814c802f002c00b80250026162c2d2868b03ce173a012c01312f1008600980390111007601c801313ad005e07e8013815a024c0098017003a169c01089e9009e2812010c0130222055c00e8017000a418c11889e2803b02b450b8017800a125c00640138046259c002800d006e261c0a69063001700340108156800b02b40498005005600740128033002e1d9401580050b4e0074012800b02ae01941e783e90b821314803818101ce0e4c93181f300260c8c03f8ba10212247a005c0ad001627ca032c01d00f5009600b876507d217040128065045e0e145a1407b8056005c0128ad503fa28ca032c02b01962572015c0ad012600ac032801d000a005c01289d7063a2812032c0170eca051c015c01706a600941c992fc803b00740888017005603241e883e9004a03fc1448064803b005c01183d107d203fc144801c805726540154005815a024c03d80ad0172001406485a50b16025c07e800f801e2c7207ec0ad14b5025e05680b90299022604b80ad017200144ec8a0712d204bc0444097815a16342c48a4c80f701ec0a280ad142d01ee00b8025015a02e400280c902ba2c9200bc023002d007600280c9007200744b1815d12bd00ce01c818b13da0c744e74017802e001454280ad151600cc07e8a6907c629e42c486e10e9100ce4c380178066025c00b807b031a418c0568b1c80f700cc0b08016806716a40fc81690066062c0f7858b078a173c40c90030e261c5436386c500f60f943a4883906ba191c338841a80f702b45704033800a00e40568a49031a03b43c68793200621b42c580c9163a2bb4502892716da4a841e2807b0db61b7c34d87130e2a1b1c0194169800a271c0b0d063029b02b44e6414b81fa173a0a3c03912cd0516826800c81ff10fc00640058056001400640ada51a02b2065c157001902b601c80cb0eca032c1ad80ff000a03240a280cb004a0d042e183cf07d61c344b381df0e62189407286990159032e0a289f3004605142c589670222278c06584a6828b497407f411b87d61cc492d40ff82360d6c00689f302360094006801503be27a44eb80ff0eca259a08dc31f001a00540a289f9001a278c00689e9078a0f84151811a828b00344f9411b82362842097c5a50b4e284a056c12f0a8a05140568a32828b15141d2816306961e0a097c6d9068227cc4eb832904ba03d40fb87bd0f461eb415082ff01ce08ca08dc1f902e903fe0fb92d10546) (ReplayFast.packedGroup 6 0x432c1c780b5018e02cc4cb84b9049a137421885311ad619144dd402780d627341f285af071e003c39a805f12ce066c25480550f1e271c3a6802712f248940c480de804f488c0af816513861b541b4850f0e0a1c2c013863b090e357a02fc06b139a0f942d7800f071e1cd495b897903da057c9118f3b009f013c4df405b8332086c4b381bb00ab01ac4e684a90f1a1db41f285af001e1cd42d8849d12f2488c456815f1386014636a922a809f16c4925849d12f2013c4d19229132e03843498e1b0571013e2d885dd0ad20ba412e803b1d8d00e67bc8fb505f238c2018c7cf0f1a01fc3b6857703e500ae39a86c28047005c01c832d005604ba005c02321761b040cc800a805700940108031065a00aa021c73100f500e600b8331001d00c6198803107f202340074031865a05bc1968031232a48149498d8b1dd20a647914031866200b6012800e805348744e34027804e021c0eb81d51ac9009e6b88e8103a638ea00fc5b1019100661c383390d921c5a002c3e90ece001400c83d10a2e2fa42b485bd132a0fa48488fff13e2009a00cc019000a265401f83e90b7a08bc13e827907a21794108815f0eca0e2427c80388033001428b8019005a06da00cc019000a265401f85bd07d2424428b8279003e00c4021802902de1a4c02781030482043427d80a680870fe4046403187a200140888517003e2fa42b48026805300142de827d04f208c40a64027a46606b400283e90b7a08bc13c83d102de1a4c1c7870104ca010407d401f822200141f485bd045e06cc13e909104f20f442f28211003e06b45ee81e309c6022427e843d02f5007e00c8005132a00fc2de827d04f20cb40a684fb09f2029a00cc0050a2e265401f83e90b7a08bc13c82e9003e00b400c802900a60144013808d105a0fe4821402787d200142de822f0bca145c00f802d022209e41e88bdd097213f424884e2803300141f48517003e00b40138279006203dc2de827d024e0ba44ca803f045e00644168147010209740b38d68806309e400285bd04fa049c1f4822f0332265401f83d10422017c0af8147070e0ce41e286c9069a1ec43db8192805b01140218e00804f0c9c013827902de46a2013c11105d20cd200cc0050a2e0fa400f805f21de1b0c00c838f03590066002851702060fa42de90910482265401f83f900ad00163b280c9005e4c0c50c800500aa0f442e0883d00320842002c765019200bc1f483d1000a2dac06c80cd045d00163b280c9005e00fc1188279004e0d4c9818a19000a324c0b4400587a200a40a98019000a0332014c0291c01009e1f4912907a20fa401680d10eca0324017803f046209e442d804b00e6459c0148229021e16140b4802702ba0f6c150854100620e3c0a240558eca032401783e907a22dac8c1844f045d00b610b802d0ace4242027cee91b160744725402d8422085c835812480330fa48b98019045d00a608880d107d2036404c80c9005e459c1fb8567212206f401382cb246606b408880c9005e1c048348b1300c5009e1f483d103f6009c8b9822f02b200641de856d22cd009e1f483d10ace15d40ff9166800b0fa484f822880070ce40b192e68003000c2dc8333079e0e4c1fd83ab00c2029400281ed03e217dc045824300010016292809101aa48d40f940038eca00741e7833307260fec1f583a901464a6c03080290012000c06d86e1020d000e030839306660f3c94d80a300060fec1d483eb014a0eac1078029001202ac1ec8027202241945e1826b02be195c0168109000a488a016c25d005a1ce2013c3cf06660e4c1fd80a507d64a6c0138be504be31940f981f12346012c59c4027866602941e7839307f60eac1d480a300c208ec02786fb18ca4754013404f80c208ec048808b07260ccc1e7929b01460fec1d483eb014a0eac107802900120a1c02a804f04ae04c409f85f9219a2cf202ac25d02e201547b98f6f1ee207d472a405584ba00b61b7814b05aa01ea014d14f00521bd45f282870116024412b82390c11000e210813d01ae0f5c0168210800301840488525027a03e42d0800100c208ec27680910a4a3d642588643074e0ee403c8832800301840488525047613b47ac903b00c2024429280f9047613b47ac81ed027a168405e808b00060a1c000858300b612f418d805500c208ec05e809701720a1a05ec12116e102e6030823b0122149412282d901724abc0b9813d01fe0054010838501d102e61d483fa812f018411d84ed012214940458003027a052404b800124ca016c957813725d9016e276805a812f018411d84ed012214940458003027a0b8404b92af0732016e0b9805b0b4214a47ac40978742322a02ac08b20a500f62438049085d00de27b803d0f320582019c46920621f22010c021006629bc03a803715ea2bc402a8afb09ca02f44fc854101a501560198a6f00421cbc07283f10e1a02f44fc803715ea15042db90ff21222f840a980551476059472440558b6e16741e384b302b500de01080b902ea13bc05e89f9006e28ec02a819102ca00840198a6f165e039c05c80bd13f205e492581bf070626bc57680a30646025a0bcc021006629bc2118199017202f44fc924b135e020484440bd817205f4578803314de265457a802107d205e44d782791476178457680c1254a0f3c349840f01c2381429f80bc82fb)) (q (ReplayFast.packedGroup 6 0x37b200fc01d0726000435980092196493400d85b309c248842ee8907066a18c42b4856b0ada17e431c83cf02364a948b68031015e4bac8fb92c6801300741c9836d07260074926800121964ad4367802116162c1c370800903ca007a010c6d3003a4a8c1f38001219649341c985b1243a15a401d801f00be474c384401f8de204e489d83610286011c659401d8e6a000200dd2450001005e2708000802b057c9128292801f06ec085400d805200fa005c5730bb9001602e836a8003002c1a0800d0016003c09783c100020504002801d03360f740fc83870672005410f92f500ce1e340dd8e21063e01ea00ac00b001e04bc1e080010282001400e819b07ba07e41c38339002e008c1f3873100f6339c25486990f1a1e3c3dd837b24261d02007c00f008600040a08005003a066c1ee81f900160e1c19c8ce709521a643c6878f0f760f141bd874104b60bd409a8016801f002c1a0800c800b003c398807b001600040a08b61000a052a005c021000205041c480250032002c1c783cd1ce24a6c00b882d1909002e00081410332066c0cf801d01e6052a000c3930016005400c811d00d6000200ac0010e620232005c3050003007c011807b0002052c00d802f004e007c00b83ed0032223c43490030eda03fc3eb901f07f6008409783bf067202fc85585990e26005410683470015009e831801c803f006c00c8001029601ec447886b0f761b8407a80250041006e028807b0002052c0958012800301ec00080170036209400e85af07be4a1401183e7016e4a6c80f83a3003e215c80088650e3e1a64913831901ce283c03b8b5e803f03fc2cc816f0109006e000807b000a006c1ca8005003a006400b802307ce155c07f802523a21dfc2f880268037007400c801707be008c1f3855701fe00940108339078648dc2cc8177025d000600d8001003203b400f40018036039c02a8001025e0f2415192d5003a07e4009816f2102217c42b87a7243e0b0c01080c701e203fa02ac00100b5006e00d805500b70c94097405580360004194801880a30004097401f932a007200dc07b000a00740fc83df0036000409782a3003e00841a188690f1a1eac46d810516bd007e002801d03f203c41e6801f01fd006e00c80250032001400e81f905d2024c01083c515a2006c00a80b1025d013e027805500a2016c6e3405d856601744b980bf1479017602e897280c3166c861405fa2b61772016c02d1d123e640e58dc6805b00b473f81cd1b6100b60e781d71ae5001600280ff132a00fc01683870672017c35183c50b7a07dc0b1837d01d61dfc122806102ae0c7c27480fd07be1efc150800f082e05bc33f83cf05be0cb401183f900764bf2007c08d001d018600783e9005a265401f838700c2017c35180cb002a0c7c2748b4b21d201ec0cc86d903b50186060837d0f0a1dac26a808302522f2c181405f932a00b497284fb026500b6016802080bb03040618a28801f1d94007402d8eca00b2019c4f50065016e02a84591bad0156027805108de115c6e4405188e611c40cb404f856a3f0c23a845f1f8900e62b485da80630e7c67f4029856e00a40e281d31ce900a66c381c91add007e1e580130b2a05bc0978b830546031c430809b0555004e0808013007e00a458e801f162a00c453c83e50dc216cc9108405161d00c6080802b004d007e0138101003e00ac53c401f80522c741ef81010b62009c009803f0b5e066c39a849d1496105400f9222804f0404009803f004e0664211819b14f1009e080873500522c740188a790042040401c84a90f1e1eec0138029163a004c0a7803e807300a458e85af07ca004c01f81010b3a166c52581dd244500c60108101000a292c2db9221006100a60358021020223dc525816b0b6a004c01f837d0f061ecc0c286c9242a2c3a00fc15f00a22c3a009c02902024a1c01c8a4b08ca004c00f403982021cd4014894f004200c69728b0e8053040495b8a4b07224ad41e6923f0e6a432c9438b1d254a0c8c36184d100320f9c53c8acf0b5e00c497f4027a43a2c5200cc0390042003c013898700ea270c3648735000a25e4014896702c60f2c2cc842303320e1c00c8339030a1ec43da87b70fd63fe402e90ab138e1fcc4e683df137e386c1bf837b0d021a1425280c5017648a436e850100d2268a01cc027130e00ac0074029804e261c00783e9005212840104029804e261c002897907d2003c9528075079e270c4cb9219137d009e0078735009e003c01c89670e6a00a44bc8027138e01542cd86cd13850156921800e805316740178028807300e44e385ad004e003c02a89cd115e1b6412840558072271c5b080268073009c00785b1070e00e44bc922502be033c91089c28073066c1ee8027001e16640b1830d24461b642d788af1399009e0108027071e003c39a83cd0436066402d92a3256a432c1d483e7139a2d3c4d185af138601544e383b30dc213744df89bb1b4232f429f8419245a1d348a6886b0e4200e202ac00f0e6a016c95183a921960e3c1e6805503e60d8c02384dd19650156007873500b6487495183e70b6215a401d81b1256e25e42cc83cb256a27342d783d9075643d40cc838f02be05fc0f0823900aa08343bf9001044e039c94e80e105a216ea02ac00f0e6a48744df856b0ad216c41e692a307522d3c95b89790756) (ReplayFast.packedGroup 6 0x1c2c08a80010866010a030c001086602bc05384e9017245ec30981e100f9004e1c981f103e6004c06380d30e7a01ca009c1f10362018405780a709d2004c12940618ada01ec0584025804a362478b805b1e09016600b801880a3064485483cd1a4500a60148f18809f02dc21440299b16016c7838d8b0052000c78c4029809e00a469e8d0b0c5a09ba014c051009e317401484b11df201a4033844700c2016483a800d012e027c381406784da01ba02ccc5d00d209b425c84b100c2478c39e90751fc238247328f5f1c6a3fac748815103a608d402c8349083901960f886f90e0201da014c02900a2019c7d6402980a2013c62e806500da018483a8fdb00c600a2036c09b00d90196136806500df214c04d80fa80cb15ac028804f18ba0194036c08d1fb5019683a884700c901460278c5d1b82377c5b3862d085210b4053801110a2430c25880b0809f013c0288dc080d32e0405584b10a050036258884100c21cf400640519bb2009c6e98b670cca31741368051014e369407d405184da19942158429002217e43a380fa809f3be401d826d05223d6a025c0230141012601180c8808f011c0248dcd009e3752024c06300b63f22023cfd91bba01447e64045810602647f1806f1f7100e60498fb901223772019c001014100c60408031007601bc77a40319e2e000c77b4025811600ec02e8f02801719442fc8605004602ec00e8393001600bc1b680250156133c05f8c65015200c2012c393003a0db432885f90c0a008c1c981f323ce07c400e800b0156133c05f8c6500960092018cf39004b01e401892a2802708041734001815e01140198025014a00e4000806909021bd42984001808a00cc011809d008e008c01c80010726004c0964045804a02bc0368071011e3d642b480a30bd2010a019c0250726070c0598095008a01240198e591cae396c068806b1cb900ce28a80d51dbe00cc77240d59dce03447704049872602cc04a8047009240ec068813881a7007438440d18caa19b4067c01d008101260238e9f009246d413a8eb680930e4c04a804881670094011809d091201a2012c0af0046009405980ef233d00968f0802316ca3a7c012802316ca0e4c7704025804a008c5b2828f1e09033609085d1008318ac0ca870480030104000402f805e000203bc0770001005600a80008197229400040c793ba0002005c00b000101860308000805700ac000403980720002062d21d0001030e24e80008183176400040bf920e000205ed221000102ee865800081734a3c00040b7a42a000205ad0f5000102ce87380008163423400040af8b620002055c5b30001029e2cd8000814b178400040a38bba000204fc5d7000102360318fe080f700042bd856d0aea0eec2bf85dd23fe0232039c52f000901a60348000805b2144016404d914601348508d76809b074c0e68e3e805b14dc01680c900be01ec0268072800b1244002409b90a2004479b40138026006204cc03b00063eea041c0831bb901d6745851d1fa501a603a88130439004e0348012812f12d476940938126016c0018fa68127373401e8dc2812301347e6408d8bae10d2014c02900ce41d47f040418b6240ec020853880cf019c0318fb28117361c02a8d8281133f8c0148fd8804300847dc8fd900ce3772010c0211f5e018c6e140218042000c6ea40819b1202046c34087803e363a042c4dd0001020e6f0806b1b8502060358d8080ff37746f080551b990126021805308850056024842d056217e400a407b80be060a017c59d005e48740644079879a0e3433740778c2a4872021c0431e0a3c5c01e8ef68087010c02a806b1de1010e78180431de901d68ff84dd013d002e2b5800a80e705b47d2400388d6000a037c46d000501ae234800280d31354001406788ce000a031c4710005017e2a3800280bb1184001405b88be000a02ac45d0005014622d8002809f115c001404d88aa000a021c453000500f62288002807711d4001402988e6000a013c46f0005003e32a800e804b18b401e402188c6000a00fc083000500360f5800c8037013424a8002802b01c425880610895003e23e90728013124c0278002800b1914001c0050006000400d8a430e6a00240078c1915c5003e00280012496269a004c0090006006c1be8a42800b008c00280030036290c00488ad136a306457e400580021cd40358001251e00042cd83cd0daa0e3c38587050ca61bb419e86b921a20d92001c00900021cd4001877f2002001400d801f1756005400f838f000200ac28a8005033e003a00fc01f004a000439a8003000a006c00aca6b00ea00540104025800200ac53a401f80061dfc800821b003e0c7c7108b0a80474a1c000401f800a2b9c1c78a73001d000e3bf90010002000c39a80231756032400f86c9023e2c02011c005007e29d400080750e6a006c521816306820014010c1911ca1007e3c4886300364034521400380021cd400085b10036290c1e187830f661df4002803f02c60e1c0018245003e29d41f48423165e48742f0819900de076425c807f219e017c6b589b6803f1e0c3d9801b14860f0c001838702c60ce43be877f0f6e066c1ee837b04ee0762004c03f000b00741c9836d0012000400e80050c5619b430292410ace241a002c009003a49341c9801b003e0ff419891ed000a03846fc8df1051e))) (q (q (ReplayFast.packedGroup 4 0x1c0a001c003086600e40118009001e032400d8d6b1fd1003e31680af009d002600184330046000428d800f0191000e0118003001e03246b580088023001401f400f824214da001c0ad0006004400a906c8007000c0078fcc800f08dc01780c901ba381c08981a5000d003e32a91cf001e04ea00bcddd003e0162001cf37015a005c00180150002012428e8d6b1bcd005e0118001002e032428e8d6b1f81005e0008dc3039a0056032803e8003010474680851d1e000474980411d1a30ac616806b00aa00ec7438e8b002a35da000c0411d1a010c2448a211d0e3a3c01e8e8b002e00048c5404380823a340428d77185630b4747800300b63a1c74590750136029c0aa404189a2029200bc01701423a3c6bb800300763a1c7498847009a00fa00dc51f0a323a3a009d12309820142005c7c72261002603a8fcc800b02ec0428009000a0e4c009918b019e002c8d04009800a004c1c98009008643c406940098156001405e82b0800b02d40098041000a0214065801b00120fe422081f303e2054c02984c503810016020801d0726034c38581f303e2141c42080048083018400e83930082031c005866c80c3018423e80ba80c319540098ed30245004e00980c7003a0e4c02091d3002600740628569018e04848c24013818e004c0308393003a) (ReplayFast.packedGroup 3 0x3782004c03b004e3752003c0470042000c0448ddc8007026c06090748003000400180450012003c6ee8fe3000e3f8c02e8fcd1a7606e40348702800f377402e8fcd1a76008c0dc84b90cbe0034719803f04da214c22584b71eba3e047f3803505f2001a007c003001e005403f803b00b63f3a00ac015008a06e4006826d10a6045a00acb7500763522007c009000601140118001002a147406480af21ee47845ea91e300522e0400a851d008a1cf400740159bce00ec7f8400f801e00ec6f28d971ada046401b400f9fde3d847058e67057600da004c003008a008c0dc8001009a130400b805f039a032403f8b75001a)) (q (ReplayFast.packedGroup 2 0x4003802480030004002804b000600c2000c02300060004002804b0192214c01f826d00be364a003c3930095000600e8003015e001c00080b7170100060718000800f008c21980330061000e1c9800300961c04043803e8007008c00c40018046000400280a08003000402380210006001c0048fdd00c6) (q (ReplayFast.packedGroup 1 0x4400e80c3000a000c003800b03221f1c009802b209e03346b5802c800f004402b80050095000e011800501420074018800120ea2e0438540018006) (ReplayFast.packedGroup 0 0x3018e0002001c0ab003a02dc06380ab0046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30293 : (runProg 6 (evenMask 217) (s30293,get4 s30293 0) p30293).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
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
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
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
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [12] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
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
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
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
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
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
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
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
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h27 h56 h62 h64 h80 h84 h91 h96 h102 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s30293 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3719,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z5017 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u96 (R Z1656 u80 80) 96),Z6222,(R u96 (R Z1656 u80 80) 96),(R u96 (R Z1656 u80 80) 96)⟩,⟨(R u113 Z2510 113),(R Z6958 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u20 Z158 20),Z4055,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z997 20),Z5297,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1854,(R Z6374 u108 108),Z1854,Z1854⟩,⟨(R u62 Z2742 62),(R Z7346 u108 108),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z340,Z4452,Z340,Z340⟩,⟨Z1172,Z5768,Z1172,Z1172⟩,⟨Z2161,Z6540,Z2161,Z2161⟩,⟨(R u124 Z3096 124),(R (R Z7453 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z500,(R Z4775 u102 102),Z500,Z500⟩,⟨(R u27 Z1386 27),Z6046,(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u109 Z2326 109),(R (R Z6783 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3452,(R (R Z7617 u64 64) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z746 u16 16),Z5092,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1736,Z6278,Z1736,Z1736⟩,⟨(R u49 Z2528 49),(R (R Z7076 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z192 u84 84),Z4132,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1042,(R Z5475 u102 102),Z1042,Z1042⟩,⟨Z1937,Z6416,Z1937,Z1937⟩,⟨(R u103 Z2827 103),(R (R Z7403 u16 16) u80 80),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z366,(R Z4602 u102 102),Z366,Z366⟩,⟨Z1200,Z5842,Z1200,Z1200⟩,⟨Z2210,Z6584,Z2210,Z2210⟩,⟨(R Z3237 u61 61),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u27 Z524 27),Z4821,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u93 Z1485 93),Z6082,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2381 u102 102) u126 126),Z6812,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3514,Z7724,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3820,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5152,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 Z1798 103),(R (R Z6308 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2577 49),(R (R Z7188 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z262,(R Z4220 u102 102),Z262,Z262⟩,⟨Z1118,(R Z5542 u102 102),Z1118,Z1118⟩,⟨(R u103 Z2021 103),Z6454,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2946,(R (R Z7419 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z395,Z4675,Z395,Z395⟩,⟨Z1307,(R (R Z5970 u16 16) u80 80),Z1307,Z1307⟩,⟨Z2246,Z6660,Z2246,Z2246⟩,⟨Z3323,Z7501,Z3323,Z3323⟩⟩,⟨⟨(R Z564 u91 91),Z4884,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u29 Z1505 29),Z6126,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6843,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3591,(R Z7768 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3878,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u27 (R u20 Z945 20) 27),Z5221,(R u27 (R u20 Z945 20) 27),(R u27 (R u20 Z945 20) 27)⟩,⟨Z1828,(R (R Z6334 u16 16) u80 80),Z1828,Z1828⟩,⟨(R u113 Z2616 113),(R Z7265 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z297 u102 102),Z4345,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1144,(R (R Z5583 u56 56) u120 120),Z1144,Z1144⟩,⟨(R u103 Z2065 103),Z6494,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u27 Z3018 27),(R (R Z7435 u16 16) u80 80),(R u27 Z3018 27),(R u27 Z3018 27)⟩⟩,⟨⟨Z466,Z4741,Z466,Z466⟩,⟨Z1353,(R Z6004 u108 108),Z1353,Z1353⟩,⟨(R u45 Z2303 45),Z6736,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3375,(R Z7556 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z593,Z4932,Z593,Z593⟩,⟨(R u29 Z1567 29),Z6182,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6873 u64 64),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3651,(R Z7818 u108 108),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3729,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z694 u16 16),Z5036,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6234 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2514 113),Z7022,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z163,(R Z4087 u102 102),Z163,Z163⟩,⟨(R u20 Z1001 20),(R (R Z5303 u56 56) u120 120),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1863,Z6384,Z1863,Z1863⟩,⟨(R u62 Z2754 62),(R Z7363 u108 108),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u103 Z344 103),Z4467,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1179,(R (R Z5779 u56 56) u120 120),Z1179,Z1179⟩,⟨(R Z2183 u108 108),Z6548,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R (R Z7459 u16 16) u80 80),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z504,Z4783,Z504,Z504⟩,⟨(R u27 (R u20 Z1421 20) 27),Z6056,(R u27 (R u20 Z1421 20) 27),(R u27 (R u20 Z1421 20) 27)⟩,⟨(R u45 Z2331 45),(R (R Z6787 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3458,(R Z7626 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3769,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z767,(R (R Z5098 u56 56) u120 120),Z767,Z767⟩,⟨(R Z1759 u102 102),Z6288,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2549 113),(R Z7106 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4155 u102 102),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1076 93),Z5488,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1947,Z6426,Z1947,Z1947⟩,⟨(R u103 Z2833 103),(R (R Z7407 u16 16) u80 80),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z375 u16 16),(R (R (R Z4606 u56 56) u102 102) u120 120),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u20 Z1207 20),Z5856,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2229,(R Z6600 u64 64),Z2229,Z2229⟩,⟨Z3260,(R (R Z7481 u16 16) u80 80),Z3260,Z3260⟩⟩,⟨⟨Z539,(R Z4829 u102 102),Z539,Z539⟩,⟨(R u93 Z1489 93),Z6092,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2386 45),Z6821,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3536,(R Z7741 u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3843,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z908,(R Z5160 u102 102),Z908,Z908⟩,⟨(R u103 Z1809 103),(R (R Z6313 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2587 49),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z269,Z4232,Z269,Z269⟩,⟨Z1122,Z5550,Z1122,Z1122⟩,⟨(R u103 Z2026 103),Z6462,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u62 Z2965 62),(R (R Z7423 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R Z403 u80 80),Z4691,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1327,Z5978,Z1327,Z1327⟩,⟨Z2253,(R Z6670 u64 64),Z2253,Z2253⟩,⟨Z3327,Z7519,Z3327,Z3327⟩⟩,⟨⟨Z569,(R (R Z4894 u56 56) u120 120),Z569,Z569⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6136,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R Z2456 u64 64),Z6850,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3620,(R Z7775 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3882,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z983 u84 84) u91 91),(R (R Z5231 u56 56) u120 120),(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z1832,(R (R Z6342 u16 16) u80 80),Z1832,Z1832⟩,⟨(R u124 Z2662 124),Z7284,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z302,(R (R Z4354 u56 56) u120 120),Z302,Z302⟩,⟨Z1148,(R (R Z5613 u56 56) u120 120),Z1148,Z1148⟩,⟨(R u109 Z2110 109),(R Z6508 u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3031 124),(R (R Z7439 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z478,Z4750,Z478,Z478⟩,⟨Z1357,Z6014,Z1357,Z1357⟩,⟨(R u109 Z2314 109),Z6751,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3393,Z7570,Z3393,Z3393⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4962 u56 56) u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u96 (R u93 Z1582 93) 96),Z6190,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u49 Z2493 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3675,(R (R Z7832 u64 64) u108 108),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3739,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z718 u80 80),(R (R Z5043 u56 56) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6248,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2518 113),Z7057,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z178,Z4099,Z178,Z178⟩,⟨(R u20 Z1005 20),(R (R Z5427 u56 56) u120 120),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1868 u108 108),(R Z6398 u64 64),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2783 u102 102) u120 120),Z7383,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z353,Z4563,Z353,Z353⟩,⟨Z1190,(R Z5801 u102 102),Z1190,Z1190⟩,⟨Z2187,Z6560,Z2187,Z2187⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7463 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z508,(R Z4804 u102 102),Z508,Z508⟩,⟨(R u124 Z1455 124),Z6064,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6794,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3464,Z7691,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3794,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z774 u80 80),Z5110,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1763 u102 102),(R (R Z6294 u16 16) u80 80),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2553 113),(R Z7130 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4174 u56 56) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1091,Z5494,Z1091,Z1091⟩,⟨(R u103 Z2004 103),Z6436,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u49 Z2908 49),(R (R Z7411 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z380,(R Z4620 u102 102),Z380,Z380⟩,⟨(R u96 Z1235 96),Z5956,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2236 u108 108),(R Z6632 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 (R u96 Z3297 96) 124),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u124 (R u96 Z3297 96) 124),(R u124 (R u96 Z3297 96) 124)⟩⟩,⟨⟨Z547,Z4837,Z547,Z547⟩,⟨(R u93 Z1493 93),(R Z6100 u64 64),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2409 109),Z6830,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3563,(R Z7748 u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z930 u84 84),(R (R Z5174 u56 56) u120 120),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1820,(R (R Z6320 u16 16) u80 80),Z1820,Z1820⟩,⟨(R u113 Z2602 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z281,(R (R Z4240 u56 56) u120 120),Z281,Z281⟩,⟨Z1133,Z5566,Z1133,Z1133⟩,⟨Z2030,Z6472,Z2030,Z2030⟩,⟨(R u124 Z2986 124),(R (R (R Z7427 u16 16) u80 80) u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4708,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1335,Z5986,Z1335,Z1335⟩,⟨(R Z2265 u60 60),(R Z6688 u64 64),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3337,Z7526,Z3337,Z3337⟩⟩,⟨⟨Z579,Z4908,Z579,Z579⟩,⟨(R u96 (R u93 Z1529 93) 96),Z6152,(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6857,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3637,(R Z7790 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4016 u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z988 u91 91),Z5246,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1836,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1836,Z1836⟩,⟨(R u49 Z2682 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z323 u39 39),Z4403,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1155,(R (R Z5634 u56 56) u120 120),Z1155,Z1155⟩,⟨Z2145,Z6518,Z2145,Z2145⟩,⟨(R u124 Z3080 124),(R (R Z7444 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z488,Z4755,Z488,Z488⟩,⟨(R u27 Z1368 27),Z6022,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u109 Z2318 109),Z6768,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3412,(R Z7581 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4974,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1595 93),Z6198,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2498 49),(R (R Z6935 u16 16) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3690,(R Z7842 u64 64),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z722,Z5068,Z722,Z722⟩,⟨Z1723,(R Z6266 u108 108),Z1723,Z1723⟩,⟨(R u49 Z2524 49),(R (R Z7070 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4107 u56 56) u120 120),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u20 Z1009 20),(R (R Z5439 u56 56) u120 120),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6408,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2787,(R (R Z7399 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z359,(R Z4595 u102 102),Z359,Z359⟩,⟨Z1196,(R (R (R Z5807 u56 56) u102 102) u120 120),Z1196,Z1196⟩,⟨Z2197,Z6572,Z2197,Z2197⟩,⟨Z3211,(R (R (R Z7469 u16 16) u80 80) u108 108),Z3211,Z3211⟩⟩,⟨⟨Z512,Z4813,Z512,Z512⟩,⟨(R u29 Z1477 29),(R Z6074 u108 108),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6806,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3489,(R Z7698 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3811,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5121,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1788 u39 39),(R (R Z6302 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2557 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z255,Z4195,Z255,Z255⟩,⟨Z1111,Z5502,Z1111,Z1111⟩,⟨(R u103 Z2010 103),(R Z6446 u64 64),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u113 Z2933 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z386,Z4656,Z386,Z386⟩,⟨(R u29 (R u27 Z1255 27) 29),Z5964,(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨(R Z2240 u108 108),(R Z6644 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3318,(R Z7494 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z560,Z4863,Z560,Z560⟩,⟨(R u93 Z1497 93),Z6114,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6838 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3574,(R (R Z7753 u64 64) u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3874,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z934,(R (R Z5183 u56 56) u120 120),Z934,Z934⟩,⟨Z1824,(R (R Z6326 u16 16) u80 80),Z1824,Z1824⟩,⟨(R u113 Z2612 113),Z7239,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z290,Z4332,Z290,Z290⟩,⟨Z1138,(R (R Z5573 u56 56) u120 120),Z1138,Z1138⟩,⟨Z2048,Z6484,Z2048,Z2048⟩,⟨Z2999,(R (R Z7431 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z446 65),Z4733,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1347,Z5994,Z1347,Z1347⟩,⟨(R u45 Z2297 45),(R (R Z6716 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3353,(R Z7546 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R Z586 u16 16),Z4920,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1553,Z6170,Z1553,Z1553⟩,⟨(R Z2482 u108 108),(R Z6864 u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3644,(R (R Z7802 u64 64) u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4035 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z993 20),(R (R (R Z5281 u56 56) u102 102) u120 120),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1847,Z6362,Z1847,Z1847⟩,⟨(R u113 Z2719 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u103 Z333 103),Z4431,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1167,(R (R Z5643 u56 56) u120 120),Z1167,Z1167⟩,⟨Z2156,(R Z6532 u64 64),Z2156,Z2156⟩,⟨(R u124 Z3087 124),(R (R Z7448 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z496,(R (R Z4764 u56 56) u120 120),Z496,Z496⟩,⟨(R u27 Z1380 27),Z6032,(R u27 Z1380 27),(R u27 Z1380 27)⟩,⟨(R u109 Z2322 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3432,(R Z7590 u108 108),Z3432,Z3432⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4987 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u96 Z1650 96),Z6210,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2506 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3722,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z671,(R Z5024 u102 102),Z671,Z671⟩,⟨(R u96 (R Z1657 u80 80) 96),Z6224,(R u96 (R Z1657 u80 80) 96),(R u96 (R Z1657 u80 80) 96)⟩,⟨(R u113 Z2511 113),(R Z6970 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z159,Z4056,Z159,Z159⟩,⟨(R u20 Z998 20),Z5298,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1856,(R Z6376 u108 108),Z1856,Z1856⟩,⟨(R u62 Z2743 62),(R Z7352 u64 64),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4453 u56 56) u120 120),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1173,(R (R Z5770 u56 56) u120 120),Z1173,Z1173⟩,⟨Z2170,(R Z6542 u108 108),Z2170,Z2170⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R (R Z7454 u16 16) u80 80) u108 108),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z501,Z4777,Z501,Z501⟩,⟨Z1413,Z6050,Z1413,Z1413⟩,⟨(R u109 Z2328 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3454,Z7618,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3764,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z747 u16 16),(R Z5093 u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1737,Z6282,Z1737,Z1737⟩,⟨(R u49 Z2530 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z193 u84 84),Z4138,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u29 Z1044 29),(R Z5476 u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1940,Z6418,Z1940,Z1940⟩,⟨(R u103 Z2829 103),(R (R (R Z7404 u16 16) u80 80) u108 108),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z369,(R Z4603 u102 102),Z369,Z369⟩,⟨Z1201,(R (R Z5843 u56 56) u120 120),Z1201,Z1201⟩,⟨Z2211,Z6586,Z2211,Z2211⟩,⟨Z3242,(R (R Z7474 u16 16) u80 80),Z3242,Z3242⟩⟩,⟨⟨Z525,(R (R Z4822 u56 56) u120 120),Z525,Z525⟩,⟨(R u93 Z1486 93),Z6084,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2382,Z6813,Z2382,Z2382⟩,⟨Z3524,(R Z7726 u64 64),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3821,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5153 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1799,(R (R Z6309 u16 16) u80 80),Z1799,Z1799⟩,⟨(R u49 Z2578 49),(R (R Z7189 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z263,Z4227,Z263,Z263⟩,⟨Z1119,Z5544,Z1119,Z1119⟩,⟨(R u103 Z2022 103),Z6456,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u62 Z2952 62),(R (R Z7420 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z398,Z4676,Z398,Z398⟩,⟨Z1316,(R (R Z5972 u16 16) u80 80),Z1316,Z1316⟩,⟨Z2247,Z6664,Z2247,Z2247⟩,⟨Z3324,Z7506,Z3324,Z3324⟩⟩,⟨⟨Z565,(R (R Z4885 u56 56) u120 120),Z565,Z565⟩,⟨(R u29 Z1506 29),Z6130,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2424 109),(R Z6847 u64 64),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3594,(R Z7769 u108 108),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3879,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u27 Z953 27),Z5222,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨Z1829,(R (R Z6336 u16 16) u80 80),Z1829,Z1829⟩,⟨(R u113 Z2617 113),(R (R Z7277 u64 64) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z298 u102 102),Z4351,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1145,(R Z5608 u102 102),Z1145,Z1145⟩,⟨(R (R Z2082 u102 102) u120 120),Z6496,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u124 Z3026 124),(R (R Z7436 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z471,Z4744,Z471,Z471⟩,⟨Z1354,Z6006,Z1354,Z1354⟩,⟨(R u45 Z2308 45),(R Z6747 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3382,Z7558,Z3382,Z3382⟩⟩,⟨⟨Z594,(R (R Z4933 u56 56) u120 120),Z594,Z594⟩,⟨(R u29 Z1568 29),Z6184,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6877 u64 64),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3668,(R (R Z7822 u64 64) u108 108),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3733,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z695 u16 16),(R (R Z5038 u56 56) u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6238,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2515 113),(R Z7026 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z172,(R Z4088 u102 102),Z172,Z172⟩,⟨(R u20 Z1002 20),(R (R Z5309 u56 56) u120 120),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1865 u108 108),Z6386,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2757 u56 56),(R Z7369 u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4553 u102 102),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1180,(R (R Z5785 u56 56) u120 120),Z1180,Z1180⟩,⟨(R Z2184 u108 108),Z6552,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z505,Z4799,Z505,Z505⟩,⟨(R u20 Z1427 20),Z6058,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6788 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3460,Z7637,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3771,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z771 u80 80),Z5101,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1760 u102 102),(R Z6290 u64 64),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2550 113),Z7107,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4162,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1077 93),Z5489,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1948,Z6428,Z1948,Z1948⟩,⟨(R Z2835 u120 120),(R (R Z7408 u16 16) u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z377 u16 16),(R (R (R Z4607 u56 56) u102 102) u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u20 Z1213 20),(R (R Z5859 u56 56) u120 120),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2230,(R Z6604 u108 108),Z2230,Z2230⟩,⟨Z3261,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3261,Z3261⟩⟩,⟨⟨Z542,Z4831,Z542,Z542⟩,⟨(R u93 Z1490 93),Z6094,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2394 45),Z6823,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3538,Z7742,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3847,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z926,(R (R (R Z5161 u56 56) u102 102) u120 120),Z926,Z926⟩,⟨Z1815,(R (R Z6314 u16 16) u80 80),Z1815,Z1815⟩,⟨(R u49 Z2589 49),(R (R Z7197 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z270,Z4235,Z270,Z270⟩,⟨Z1124,(R Z5552 u102 102),Z1124,Z1124⟩,⟨(R u103 Z2027 103),(R Z6466 u108 108),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2970 u60 60),(R (R Z7424 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4694 u56 56) u120 120),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1328,Z5980,Z1328,Z1328⟩,⟨Z2255,(R Z6672 u64 64),Z2255,Z2255⟩,⟨Z3331,Z7522,Z3331,Z3331⟩⟩,⟨⟨Z573,Z4897,Z573,Z573⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z6142 u108 108),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R Z2457 u16 16),Z6853,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3632,(R Z7776 u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3883,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z984 u84 84) u91 91),Z5237,(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z1833,(R (R Z6344 u16 16) u80 80),Z1833,Z1833⟩,⟨(R u124 Z2668 124),(R (R Z7293 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z305,(R (R Z4355 u56 56) u120 120),Z305,Z305⟩,⟨Z1149,(R Z5618 u102 102),Z1149,Z1149⟩,⟨(R u109 Z2121 109),Z6510,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3033 124),(R (R Z7441 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z481,Z4751,Z481,Z481⟩,⟨Z1358,Z6016,Z1358,Z1358⟩,⟨(R u109 Z2315 109),Z6761,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3395,Z7572,Z3395,Z3395⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4969,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u96 (R u93 Z1583 93) 96),Z6192,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u49 Z2494 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3677,Z7834,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3741,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z719 u80 80),Z5046,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6252,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2521 113),Z7062,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z180,Z4100,Z180,Z180⟩,⟨(R u20 Z1006 20),Z5436,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1869 u108 108),Z6402,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R Z7387 u64 64),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z354,(R (R Z4575 u56 56) u120 120),Z354,Z354⟩,⟨Z1191,(R Z5802 u102 102),Z1191,Z1191⟩,⟨(R Z2188 u108 108),Z6562,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7466 u16 16) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z509,Z4806,Z509,Z509⟩,⟨(R u124 (R u96 Z1458 96) 124),Z6066,(R u124 (R u96 Z1458 96) 124),(R u124 (R u96 Z1458 96) 124)⟩,⟨(R u45 Z2336 45),(R Z6799 u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3465,Z7692,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3795,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z776,(R (R Z5111 u56 56) u120 120),Z776,Z776⟩,⟨Z1765,(R (R Z6296 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u113 Z2554 113),(R (R Z7157 u64 64) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z244,(R (R Z4175 u56 56) u120 120),Z244,Z244⟩,⟨Z1095,(R (R Z5495 u56 56) u120 120),Z1095,Z1095⟩,⟨(R u103 Z2006 103),Z6438,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u113 Z2921 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z382,Z4649,Z382,Z382⟩,⟨(R u96 Z1241 96),Z5958,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2237 u108 108),(R Z6636 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u96 Z3300 96),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩,⟨⟨Z551,(R Z4859 u102 102),Z551,Z551⟩,⟨(R u93 Z1494 93),Z6102,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6831,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3566,(R Z7749 u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z931 u84 84),Z5177,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1821,(R (R (R Z6321 u16 16) u80 80) u108 108),Z1821,Z1821⟩,⟨(R u113 Z2603 113),Z7210,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z284,Z4251,Z284,Z284⟩,⟨Z1134,Z5567,Z1134,Z1134⟩,⟨Z2041,Z6474,Z2041,Z2041⟩,⟨(R u124 Z2987 124),(R (R Z7428 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4718 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,Z5988,Z1341,Z1341⟩,⟨(R Z2266 u60 60),Z6692,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3339,Z7528,Z3339,Z3339⟩⟩,⟨⟨Z580,Z4911,Z580,Z580⟩,⟨(R u93 Z1531 93),Z6154,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6858,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3639,(R Z7796 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4031,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z990 20),Z5271,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1837,Z6350,Z1837,Z1837⟩,⟨(R u49 Z2688 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z328,Z4404,Z328,Z328⟩,⟨Z1158,Z5637,Z1158,Z1158⟩,⟨Z2150,Z6520,Z2150,Z2150⟩,⟨(R u124 Z3082 124),(R (R Z7445 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z489,Z4758,Z489,Z489⟩,⟨(R u27 Z1369 27),Z6024,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u109 Z2319 109),Z6770,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3413,Z7582,Z3413,Z3413⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4975 u56 56) u120 120),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u96 Z1637 96),Z6200,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u49 Z2499 49),(R (R Z6936 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3760,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z724,(R (R Z5069 u56 56) u120 120),Z724,Z724⟩,⟨Z1733,(R Z6268 u108 108),Z1733,Z1733⟩,⟨(R u49 Z2525 49),(R (R Z7071 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z189,(R (R Z4108 u56 56) u120 120),Z189,Z189⟩,⟨(R u20 Z1010 20),(R Z5464 u102 102),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6410,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2802,(R (R Z7400 u16 16) u80 80),Z2802,Z2802⟩⟩,⟨⟨Z360,(R Z4596 u102 102),Z360,Z360⟩,⟨Z1197,(R Z5810 u102 102),Z1197,Z1197⟩,⟨Z2198,(R Z6576 u108 108),Z2198,Z2198⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R (R Z7470 u16 16) u80 80) u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4817 u102 102),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u29 Z1478 29),(R Z6076 u108 108),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2356 109),Z6807,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3495,Z7699,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3813,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5123 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1789,(R (R Z6304 u16 16) u80 80),Z1789,Z1789⟩,⟨(R u113 Z2558 113),Z7177,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z256,Z4203,Z256,Z256⟩,⟨Z1114,(R (R Z5505 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u103 Z2013 103),(R Z6448 u64 64),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u113 Z2934 113),(R (R (R Z7416 u16 16) u80 80) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z389,(R (R Z4659 u56 56) u120 120),Z389,Z389⟩,⟨(R u93 Z1286 93),Z5966,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2241,(R (R Z6650 u64 64) u108 108),Z2241,Z2241⟩,⟨Z3319,Z7495,Z3319,Z3319⟩⟩,⟨⟨(R Z561 u91 91),(R (R Z4864 u56 56) u120 120),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u93 Z1498 93),Z6120,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2420 109),Z6840,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3575,(R Z7758 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3875,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z936,(R (R Z5189 u56 56) u120 120),Z936,Z936⟩,⟨Z1825,(R (R Z6328 u16 16) u80 80),Z1825,Z1825⟩,⟨(R u113 Z2613 113),(R Z7241 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z294,(R Z4333 u102 102),Z294,Z294⟩,⟨Z1140,Z5576,Z1140,Z1140⟩,⟨(R (R Z2053 u39 39) u56 56),Z6488,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z3011,(R (R Z7432 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨(R u65 Z447 65),Z4734,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1348,Z5996,Z1348,Z1348⟩,⟨(R u45 Z2298 45),(R Z6730 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3355,(R Z7547 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R Z588 u16 16),Z4923,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 (R u27 Z1564 27) 29),Z6172,(R u29 (R u27 Z1564 27) 29),(R u29 (R u27 Z1564 27) 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6867 u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3645,Z7803,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4036 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z994 20),(R Z5284 u102 102),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1848,Z6364,Z1848,Z1848⟩,⟨(R u113 Z2720 113),(R Z7331 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z334,Z4442,Z334,Z334⟩,⟨Z1169,(R (R Z5649 u56 56) u120 120),Z1169,Z1169⟩,⟨Z2157,Z6534,Z2157,Z2157⟩,⟨(R u124 Z3089 124),(R (R Z7450 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z497,Z4767,Z497,Z497⟩,⟨(R u27 Z1381 27),Z6034,(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u109 Z2323 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3433,Z7594,Z3433,Z3433⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5014,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u96 (R Z1653 u80 80) 96),Z6212,(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨(R u113 Z2507 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3725,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z692 u16 16),(R (R (R Z5025 u56 56) u102 102) u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u96 (R Z1658 u80 80) 96),Z6226,(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,⟨(R u113 Z2512 113),(R Z7017 u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u20 Z160 20),Z4070,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z999 20),(R (R Z5299 u56 56) u120 120),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1857,Z6378,Z1857,Z1857⟩,⟨(R u62 Z2751 62),(R Z7355 u108 108),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4455 u56 56) u120 120),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1175,Z5774,Z1175,Z1175⟩,⟨Z2179,(R Z6544 u108 108),Z2179,Z2179⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R Z7455 u16 16) u80 80),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z502,Z4779,Z502,Z502⟩,⟨(R u27 (R u20 Z1415 20) 27),Z6052,(R u27 (R u20 Z1415 20) 27),(R u27 (R u20 Z1415 20) 27)⟩,⟨Z2329,(R (R Z6785 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3455,(R Z7622 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3765,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z748 u16 16),Z5096,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1753,Z6284,Z1753,Z1753⟩,⟨(R u49 Z2531 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z194,Z4140,Z194,Z194⟩,⟨Z1065,(R (R (R Z5477 u56 56) u102 102) u120 120),Z1065,Z1065⟩,⟨Z1943,(R Z6422 u108 108),Z1943,Z1943⟩,⟨(R u103 Z2830 103),(R (R Z7405 u16 16) u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z372,(R Z4604 u102 102),Z372,Z372⟩,⟨(R u20 Z1202 20),(R (R Z5849 u56 56) u120 120),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2212,Z6588,Z2212,Z2212⟩,⟨Z3258,(R (R Z7477 u16 16) u80 80),Z3258,Z3258⟩⟩,⟨⟨(R u27 Z528 27),Z4825,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u93 Z1487 93),Z6086,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2383 45),(R Z6817 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3527,(R Z7734 u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z883,(R Z5158 u102 102),Z883,Z883⟩,⟨Z1800,(R (R Z6310 u16 16) u80 80),Z1800,Z1800⟩,⟨(R u49 Z2579 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z265,Z4229,Z265,Z265⟩,⟨Z1120,Z5545,Z1120,Z1120⟩,⟨(R u103 Z2024 103),Z6458,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u62 Z2953 62),(R (R Z7421 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4679 u56 56) u120 120),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1322,Z5974,Z1322,Z1322⟩,⟨Z2249,Z6666,Z2249,Z2249⟩,⟨Z3325,Z7516,Z3325,Z3325⟩⟩,⟨⟨Z567,Z4888,Z567,Z567⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6132,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2435,Z6848,Z2435,Z2435⟩,⟨Z3595,Z7770,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3880,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u27 Z954 27),Z5228,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1830,(R (R Z6338 u16 16) u80 80),Z1830,Z1830⟩,⟨Z2628,Z7278,Z2628,Z2628⟩⟩,⟨⟨(R Z299 u102 102),Z4352,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1146,Z5610,Z1146,Z1146⟩,⟨(R u45 Z2084 45),Z6500,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3028 124),(R (R (R Z7437 u16 16) u80 80) u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z472,Z4745,Z472,Z472⟩,⟨Z1355,Z6008,Z1355,Z1355⟩,⟨(R (R u45 Z2312 45) u61 61),Z6748,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3384,(R Z7560 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z599,Z4936,Z599,Z599⟩,⟨(R u29 Z1569 29),Z6186,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2490 49),(R Z6882 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3671,(R Z7824 u108 108),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3735,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z696,Z5041,Z696,Z696⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6244,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2516 113),(R Z7030 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z174,Z4094,Z174,Z174⟩,⟨(R u20 Z1003 20),Z5424,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1866 u108 108),Z6392,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R Z7376 u64 64),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4555 u102 102),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1181,(R Z5797 u102 102),Z1181,Z1181⟩,⟨(R Z2185 u108 108),Z6556,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7461 u16 16) u80 80) u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z506,Z4800,Z506,Z506⟩,⟨(R u96 Z1451 96),Z6060,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u45 Z2333 45),(R (R Z6791 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3462,(R (R Z7672 u64 64) u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3773,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z772 u80 80),(R Z5106 u102 102),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1761 u102 102),(R Z6292 u64 64),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2551 113),Z7112,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4165,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1082 93),(R (R Z5490 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1949,Z6429,Z1949,Z1949⟩,⟨Z2893,(R (R Z7409 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R Z378 u16 16),(R (R (R Z4608 u56 56) u102 102) u120 120),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u96 Z1229 96),(R (R Z5865 u56 56) u120 120),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2231,Z6606,Z2231,Z2231⟩,⟨Z3263,(R (R Z7484 u16 16) u80 80),Z3263,Z3263⟩⟩,⟨⟨Z543,Z4833,Z543,Z543⟩,⟨(R u93 Z1491 93),Z6096,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2395 45),(R Z6828 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3540,Z7743,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3848,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z927,(R Z5164 u102 102),Z927,Z927⟩,⟨Z1818,(R (R Z6316 u16 16) u80 80),Z1818,Z1818⟩,⟨(R u49 Z2590 49),(R (R Z7199 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z275,Z4236,Z275,Z275⟩,⟨Z1128,(R Z5553 u102 102),Z1128,Z1128⟩,⟨(R u103 Z2028 103),(R Z6468 u108 108),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u124 Z2975 124),(R (R Z7425 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z4695 u56 56) u120 120),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1330,Z5982,Z1330,Z1330⟩,⟨Z2257,Z6676,Z2257,Z2257⟩,⟨Z3333,(R Z7524 u108 108),Z3333,Z3333⟩⟩,⟨⟨Z574,(R (R Z4900 u56 56) u120 120),Z574,Z574⟩,⟨(R u96 (R u93 Z1527 93) 96),Z6146,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6855 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3633,(R (R Z7781 u64 64) u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3885,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z985 u84 84),Z5241,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1834,(R (R (R Z6345 u16 16) u64 64) u80 80),Z1834,Z1834⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z7294 u16 16) u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z308,(R (R Z4356 u56 56) u120 120),Z308,Z308⟩,⟨Z1151,(R (R (R Z5621 u56 56) u102 102) u120 120),Z1151,Z1151⟩,⟨(R u109 Z2122 109),Z6512,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3051 u91 91),(R (R Z7442 u16 16) u80 80),(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨Z483,Z4753,Z483,Z483⟩,⟨Z1359,Z6018,Z1359,Z1359⟩,⟨(R u109 Z2316 109),(R Z6763 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3397,(R Z7577 u64 64),Z3397,Z3397⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4970 u102 102),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1593 93),Z6194,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2495 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3679,(R Z7836 u64 64),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z720 u80 80),(R (R Z5047 u56 56) u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6254,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2522,(R (R Z7068 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z182,Z4103,Z182,Z182⟩,⟨(R u20 Z1007 20),Z5437,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1870 u108 108),Z6404,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z7391 u64 64),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z356,(R (R Z4576 u56 56) u120 120),Z356,Z356⟩,⟨Z1193,(R (R (R Z5803 u56 56) u102 102) u120 120),Z1193,Z1193⟩,⟨Z2189,Z6564,Z2189,Z2189⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R (R Z7467 u16 16) u64 64) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z510,Z4807,Z510,Z510⟩,⟨(R u29 Z1470 29),Z6068,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6801,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3467,Z7694,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3799,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5117,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1786 u39 39),(R (R Z6298 u16 16) u80 80),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2555 113),Z7158,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z247,(R (R Z4176 u56 56) u120 120),Z247,Z247⟩,⟨Z1107,Z5498,Z1107,Z1107⟩,⟨(R u103 Z2008 103),Z6440,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u113 Z2927 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z383,Z4652,Z383,Z383⟩,⟨(R (R Z1250 u84 84) u120 120),Z5960,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R Z2238 u108 108),(R Z6638 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 (R u96 Z3309 96) 124),Z7489,(R u124 (R u96 Z3309 96) 124),(R u124 (R u96 Z3309 96) 124)⟩⟩,⟨⟨Z556,Z4861,Z556,Z556⟩,⟨(R u93 Z1495 93),Z6108,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2411 109),Z6833,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3569,(R Z7750 u108 108),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z932 u84 84),(R (R Z5179 u56 56) u120 120),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1822,(R (R (R Z6322 u16 16) u80 80) u108 108),Z1822,Z1822⟩,⟨(R u113 Z2604 113),Z7216,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z285,Z4252,Z285,Z285⟩,⟨Z1135,(R (R Z5568 u56 56) u120 120),Z1135,Z1135⟩,⟨Z2043,Z6476,Z2043,Z2043⟩,⟨(R u124 Z2988 124),(R (R Z7429 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4719 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1342,Z5990,Z1342,Z1342⟩,⟨(R Z2267 u60 60),Z6694,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3351,(R Z7530 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z581,Z4916,Z581,Z581⟩,⟨(R u93 Z1532 93),Z6156,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2469,(R Z6862 u64 64),Z2469,Z2469⟩,⟨Z3641,(R Z7797 u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4032,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z991 20),(R (R Z5273 u56 56) u120 120),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1838,Z6354,Z1838,Z1838⟩,⟨(R u113 Z2708 113),(R (R (R Z7300 u16 16) u80 80) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4406 u56 56) u120 120),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1161,(R (R Z5639 u56 56) u120 120),Z1161,Z1161⟩,⟨Z2151,Z6524,Z2151,Z2151⟩,⟨(R u124 Z3083 124),(R (R (R Z7446 u16 16) u80 80) u108 108),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z491,(R Z4759 u102 102),Z491,Z491⟩,⟨(R u27 Z1370 27),(R Z6026 u64 64),(R u27 Z1370 27),(R u27 Z1370 27)⟩,⟨(R u109 Z2320 109),(R Z6772 u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3417,Z7583,Z3417,Z3417⟩⟩,⟨⟨Z618,Z4978,Z618,Z618⟩,⟨(R u96 Z1641 96),(R Z6206 u108 108),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u49 Z2502 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z741,Z5072,Z741,Z741⟩,⟨Z1734,Z6270,Z1734,Z1734⟩,⟨(R u49 Z2526 49),(R (R Z7074 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z190 u84 84),Z4119,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u20 Z1012 20),(R (R Z5469 u56 56) u120 120),(R u20 Z1012 20),(R u20 Z1012 20)⟩,⟨Z1930,Z6412,Z1930,Z1930⟩,⟨Z2805,(R (R Z7401 u16 16) u80 80),Z2805,Z2805⟩⟩,⟨⟨Z363,(R Z4599 u102 102),Z363,Z363⟩,⟨Z1198,(R (R (R Z5813 u56 56) u102 102) u120 120),Z1198,Z1198⟩,⟨Z2199,Z6578,Z2199,Z2199⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R (R Z7471 u16 16) u80 80) u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z519,Z4819,Z519,Z519⟩,⟨(R (R u29 Z1483 29) u61 61),Z6078,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2359 109),Z6810,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3508,(R Z7713 u108 108),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3816,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5148 u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 Z1796 103),(R (R Z6305 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2575,(R Z7181 u108 108),Z2575,Z2575⟩⟩,⟨⟨Z258,Z4215,Z258,Z258⟩,⟨Z1116,Z5516,Z1116,Z1116⟩,⟨(R u103 Z2015 103),Z6450,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u113 Z2939 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z391,(R (R Z4660 u56 56) u120 120),Z391,Z391⟩,⟨(R u93 Z1287 93),Z5968,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2243,Z6656,Z2243,Z2243⟩,⟨Z3320,Z7496,Z3320,Z3320⟩⟩,⟨⟨(R Z562 u91 91),(R Z4869 u102 102),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u93 Z1499 93),Z6122,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2421 109),(R Z6841 u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3577,Z7760,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3876,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u27 (R u20 Z941 20) 27),Z5216,(R u27 (R u20 Z941 20) 27),(R u27 (R u20 Z941 20) 27)⟩,⟨Z1826,(R (R Z6330 u16 16) u80 80),Z1826,Z1826⟩,⟨(R u113 Z2614 113),Z7242,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4334 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1142,(R (R Z5577 u56 56) u120 120),Z1142,Z1142⟩,⟨(R u103 Z2061 103),(R Z6490 u64 64),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u27 Z3012 27),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u27 Z3012 27),(R u27 Z3012 27)⟩⟩,⟨⟨Z455,Z4737,Z455,Z455⟩,⟨Z1349,Z5998,Z1349,Z1349⟩,⟨(R u45 Z2299 45),Z6732,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3359,(R (R Z7551 u64 64) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R Z590 u16 16),Z4927,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 (R u27 Z1565 27) 29),(R (R Z6174 u16 16) u80 80),(R u29 (R u27 Z1565 27) 29),(R u29 (R u27 Z1565 27) 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z6868 u64 64) u108 108),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3647,(R Z7807 u64 64),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z139,Z4047,Z139,Z139⟩,⟨(R u20 Z995 20),Z5292,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1850,Z6366,Z1850,Z1850⟩,⟨Z2731,Z7332,Z2731,Z2731⟩⟩,⟨⟨(R u103 Z335 103),Z4448,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1170,(R Z5754 u102 102),Z1170,Z1170⟩,⟨Z2158,Z6536,Z2158,Z2158⟩,⟨(R u124 Z3091 124),(R (R Z7451 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z498,Z4770,Z498,Z498⟩,⟨(R u27 Z1382 27),Z6036,(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u109 Z2324 109),(R (R Z6781 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3434,(R Z7611 u64 64),Z3434,Z3434⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5015,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u96 Z1654 96),Z6216,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2508 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3726,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z693 u16 16),(R Z5028 u102 102),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6232 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2513 113),(R (R Z7021 u64 64) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u20 Z161 20),Z4083,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u20 Z1000 20),Z5302,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1860,Z6382,Z1860,Z1860⟩,⟨(R u62 Z2752 62),(R Z7361 u64 64),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z343,(R (R Z4456 u56 56) u120 120),Z343,Z343⟩,⟨Z1177,(R (R Z5775 u56 56) u120 120),Z1177,Z1177⟩,⟨Z2182,Z6546,Z2182,Z2182⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R Z7456 u16 16) u80 80),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z503,(R (R Z4780 u56 56) u120 120),Z503,Z503⟩,⟨(R u27 Z1416 27),Z6054,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u45 Z2330 45),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3456,Z7624,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3767,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z750,Z5097,Z750,Z750⟩,⟨Z1754,Z6286,Z1754,Z1754⟩,⟨(R u49 Z2532 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4151,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1070 93),(R Z5480 u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1946,(R Z6424 u108 108),Z1946,Z1946⟩,⟨(R u103 Z2832 103),(R (R Z7406 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z374 u16 16),(R (R (R Z4605 u56 56) u102 102) u120 120),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1204,(R (R Z5853 u56 56) u120 120),Z1204,Z1204⟩,⟨Z2215,Z6592,Z2215,Z2215⟩,⟨Z3259,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3259,Z3259⟩⟩,⟨⟨(R u27 Z531 27),Z4828,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u93 Z1488 93),Z6090,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2385 45),Z6818,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3531,(R Z7740 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z894 20),(R Z5159 u102 102),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u103 Z1808 103),(R (R Z6312 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2586 49),(R (R Z7192 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z267,Z4231,Z267,Z267⟩,⟨Z1121,(R (R Z5547 u56 56) u120 120),Z1121,Z1121⟩,⟨(R u103 Z2025 103),Z6460,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u62 Z2964 62),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4680 u56 56) u120 120),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1323,Z5976,Z1323,Z1323⟩,⟨Z2251,Z6668,Z2251,Z2251⟩,⟨Z3326,Z7517,Z3326,Z3326⟩⟩,⟨⟨Z568,(R (R Z4890 u56 56) u120 120),Z568,Z568⟩,⟨(R u29 Z1508 29),Z6134,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2440,(R Z6849 u108 108),Z2440,Z2440⟩,⟨Z3613,Z7771,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3881,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z981,Z5230,Z981,Z981⟩,⟨Z1831,(R (R Z6340 u16 16) u80 80),Z1831,Z1831⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z7282 u64 64),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z300,(R (R Z4353 u56 56) u120 120),Z300,Z300⟩,⟨Z1147,Z5611,Z1147,Z1147⟩,⟨(R u45 Z2090 45),(R Z6506 u108 108),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u124 Z3030 124),(R (R Z7438 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z475,(R (R Z4747 u56 56) u120 120),Z475,Z475⟩,⟨Z1356,Z6012,Z1356,Z1356⟩,⟨(R u109 Z2313 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3385,Z7567,Z3385,Z3385⟩⟩,⟨⟨Z605,Z4961,Z605,Z605⟩,⟨(R u96 (R u93 Z1581 93) 96),Z6188,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u49 Z2491 49),(R Z6883 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3674,(R (R Z7829 u64 64) u108 108),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3737,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z715,Z5042,Z715,Z715⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6246,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2517 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z176,Z4096,Z176,Z176⟩,⟨(R u20 Z1004 20),Z5425,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1867,Z6394,Z1867,Z1867⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7382 u64 64) u108 108),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z347,(R Z4556 u102 102),Z347,Z347⟩,⟨Z1184,(R (R (R Z5798 u56 56) u102 102) u120 120),Z1184,Z1184⟩,⟨(R Z2186 u108 108),Z6558,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7462 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z507,Z4803,Z507,Z507⟩,⟨(R u124 (R u96 Z1452 96) 124),Z6062,(R u124 (R u96 Z1452 96) 124),(R u124 (R u96 Z1452 96) 124)⟩,⟨(R u45 Z2334 45),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3463,Z7688,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z35,Z3793,Z35,Z35⟩,⟨(R Z773 u80 80),Z5108,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1762,(R (R Z6293 u16 16) u80 80),Z1762,Z1762⟩,⟨(R u113 Z2552 113),(R Z7127 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4172,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1083 93),Z5493,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1950,Z6432,Z1950,Z1950⟩,⟨(R u49 Z2895 49),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4619 u102 102),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1230,Z5954,Z1230,Z1230⟩,⟨Z2235,(R Z6630 u108 108),Z2235,Z2235⟩,⟨(R u124 Z3296 124),(R (R Z7486 u16 16) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z545,(R (R Z4834 u56 56) u120 120),Z545,Z545⟩,⟨(R u93 Z1492 93),(R Z6098 u64 64),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2398 45),Z6829,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3542,(R Z7747 u64 64),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z928,Z5172,Z928,Z928⟩,⟨Z1819,(R (R Z6318 u16 16) u80 80),Z1819,Z1819⟩,⟨(R u49 Z2591 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z276,(R (R Z4239 u56 56) u120 120),Z276,Z276⟩,⟨Z1132,(R (R (R Z5555 u56 56) u102 102) u120 120),Z1132,Z1132⟩,⟨(R u103 Z2029 103),Z6470,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u124 Z2976 124),(R (R Z7426 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z406,(R (R Z4696 u56 56) u120 120),Z406,Z406⟩,⟨Z1333,Z5984,Z1333,Z1333⟩,⟨Z2260,Z6680,Z2260,Z2260⟩,⟨Z3335,Z7525,Z3335,Z3335⟩⟩,⟨⟨Z575,Z4907,Z575,Z575⟩,⟨(R u96 (R u93 Z1528 93) 96),Z6148,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6856 u108 108),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3635,(R Z7786 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3983,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z986 u84 84) u91 91),(R (R Z5243 u56 56) u120 120),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1835,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1835,Z1835⟩,⟨Z2681,(R (R Z7295 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨(R Z322 u39 39),Z4402,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1154,Z5632,Z1154,Z1154⟩,⟨Z2136,Z6516,Z2136,Z2136⟩,⟨(R u124 Z3079 124),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z486,Z4754,Z486,Z486⟩,⟨(R u27 Z1364 27),Z6020,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u109 Z2317 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3399,Z7578,Z3399,Z3399⟩⟩,⟨⟨(R Z615 u108 108),Z4972,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1594 93),Z6196,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2496 49),(R (R Z6934 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3689,(R Z7841 u64 64),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z721 u80 80),(R (R Z5053 u56 56) u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1712,Z6256,Z1712,Z1712⟩,⟨(R u49 Z2523 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z185,Z4104,Z185,Z185⟩,⟨(R u20 Z1008 20),Z5438,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R Z1894 u39 39),Z6406,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R Z7398 u16 16) u80 80),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z357,Z4587,Z357,Z357⟩,⟨Z1195,(R Z5806 u102 102),Z1195,Z1195⟩,⟨Z2193,(R Z6568 u64 64),Z2193,Z2193⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R (R Z7468 u16 16) u80 80) u108 108),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z511,(R (R Z4809 u56 56) u120 120),Z511,Z511⟩,⟨(R u29 Z1474 29),Z6070,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2338 45),(R Z6805 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3488,(R Z7696 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3810,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5120,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1787 u39 39),(R (R Z6300 u16 16) u80 80),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2556 113),(R Z7162 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z249,Z4187,Z249,Z249⟩,⟨Z1108,(R (R Z5499 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u103 Z2009 103),Z6444,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u113 Z2928 113),(R (R Z7414 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z385,Z4655,Z385,Z385⟩,⟨Z1254,Z5962,Z1254,Z1254⟩,⟨(R Z2239 u108 108),(R Z6642 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3317,Z7490,Z3317,Z3317⟩⟩,⟨⟨(R Z559 u91 91),Z4862,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u93 Z1496 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2412 109),Z6834,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3572,(R Z7752 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z88,Z3873,Z88,Z88⟩,⟨(R Z933 u84 84),Z5182,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1823,(R (R (R Z6324 u16 16) u80 80) u108 108),Z1823,Z1823⟩,⟨(R u113 Z2605 113),Z7238,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z287,Z4331,Z287,Z287⟩,⟨Z1137,Z5572,Z1137,Z1137⟩,⟨Z2045,Z6480,Z2045,Z2045⟩,⟨(R Z2997 u126 126),(R (R Z7430 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4720 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1344,Z5992,Z1344,Z1344⟩,⟨(R Z2268 u60 60),(R Z6708 u64 64),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3352,(R Z7532 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z585,(R (R Z4917 u56 56) u120 120),Z585,Z585⟩,⟨(R u93 Z1534 93),Z6158,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2475,(R Z6863 u108 108),Z2475,Z2475⟩,⟨Z3642,(R Z7798 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4034 u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z992 20),(R Z5279 u102 102),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1845,Z6358,Z1845,Z1845⟩,⟨(R u113 Z2713 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z331,(R (R Z4408 u56 56) u120 120),Z331,Z331⟩,⟨Z1164,Z5642,Z1164,Z1164⟩,⟨Z2152,Z6528,Z2152,Z2152⟩,⟨(R u124 Z3085 124),(R (R Z7447 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z492,Z4761,Z492,Z492⟩,⟨(R u27 Z1376 27),(R Z6028 u64 64),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u109 Z2321 109),(R Z6778 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3418,(R Z7587 u64 64),Z3418,Z3418⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4981,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u96 Z1647 96),(R Z6208 u108 108),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u49 Z2505 49),(R (R (R Z6939 u16 16) u80 80) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z745 u16 16),Z5089,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1735,Z6272,Z1735,Z1735⟩,⟨(R u49 Z2527 49),(R (R (R Z7075 u16 16) u80 80) u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z191 u84 84),Z4123,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u20 Z1015 20),(R Z5474 u102 102),(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1936,Z6414,Z1936,Z1936⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z7402 u16 16) u80 80),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z365,(R Z4600 u102 102),Z365,Z365⟩,⟨Z1199,(R (R Z5839 u56 56) u120 120),Z1199,Z1199⟩,⟨Z2209,Z6580,Z2209,Z2209⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R (R Z7472 u16 16) u80 80) u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u27 Z522 27),Z4820,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u93 Z1484 93),Z6080,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2362 109),(R Z6811 u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3512,(R (R Z7717 u64 64) u108 108),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3818,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5150,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 Z1797 103),(R (R Z6306 u16 16) u80 80),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2576 49),(R Z7187 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z261,(R Z4219 u102 102),Z261,Z261⟩,⟨Z1117,(R (R Z5517 u56 56) u120 120),Z1117,Z1117⟩,⟨(R u103 Z2016 103),Z6452,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2942,(R (R Z7418 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z392,Z4672,Z392,Z392⟩,⟨(R Z1304 u91 91),(R (R Z5969 u16 16) u80 80),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2244,Z6658,Z2244,Z2244⟩,⟨Z3321,(R Z7500 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R Z563 u91 91),(R (R (R Z4872 u56 56) u102 102) u120 120),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨Z1500,Z6124,Z1500,Z1500⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6842,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3589,(R Z7762 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3877,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u27 (R u20 Z944 20) 27),(R (R Z5218 u56 56) u120 120),(R u27 (R u20 Z944 20) 27),(R u27 (R u20 Z944 20) 27)⟩,⟨Z1827,(R (R Z6332 u16 16) u80 80),Z1827,Z1827⟩,⟨(R u113 Z2615 113),Z7243,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4336 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1143,Z5580,Z1143,Z1143⟩,⟨(R u103 Z2063 103),(R Z6492 u64 64),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z3016,(R (R Z7434 u16 16) u80 80),Z3016,Z3016⟩⟩,⟨⟨Z459,Z4738,Z459,Z459⟩,⟨Z1350,(R Z6002 u108 108),Z1350,Z1350⟩,⟨(R u45 Z2302 45),(R (R Z6733 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3373,Z7552,Z3373,Z3373⟩⟩,⟨⟨(R Z591 u16 16),Z4930,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 (R u27 Z1566 27) 29),Z6178,(R u29 (R u27 Z1566 27) 29),(R u29 (R u27 Z1566 27) 29)⟩,⟨(R Z2485 u80 80),Z6869,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3649,(R Z7811 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z141,Z4050,Z141,Z141⟩,⟨(R u20 Z996 20),(R (R Z5294 u56 56) u120 120),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1851,Z6368,Z1851,Z1851⟩,⟨Z2734,Z7344,Z2734,Z2734⟩⟩,⟨⟨(R u103 Z336 103),Z4451,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1171,(R (R (R Z5757 u56 56) u102 102) u120 120),Z1171,Z1171⟩,⟨Z2159,Z6538,Z2159,Z2159⟩,⟨(R u124 Z3093 124),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z499,Z4771,Z499,Z499⟩,⟨(R u27 Z1383 27),(R (R Z6042 u16 16) u80 80),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u109 Z2325 109),(R (R Z6782 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3451,(R Z7612 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5016,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u96 (R Z1655 u80 80) 96),Z6220,(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨(R u113 Z2509 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3718⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30293 ok30293)
