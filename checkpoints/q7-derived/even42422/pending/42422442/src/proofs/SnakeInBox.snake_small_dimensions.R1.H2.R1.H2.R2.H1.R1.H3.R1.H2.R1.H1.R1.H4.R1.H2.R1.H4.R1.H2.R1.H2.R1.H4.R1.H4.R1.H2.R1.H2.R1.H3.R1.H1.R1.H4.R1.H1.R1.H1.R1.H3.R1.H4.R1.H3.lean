import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s26490 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539325) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739076749) (lf 9150503889449974857772) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412365) (lf 1130494776001740822) (lf 53331750412365) (lf 53331750412365)) (node (lf 66528306044981) (lf 140751985573968) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 13490004101) (lf 1116991674574110772) (lf 13490004101) (lf 13490004101)) (node (lf 9002857885867424759956) (lf 1144009971320225838) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1827037) (lf 140754334580840) (lf 1827037) (lf 1827037)) (lf 136905775456473)) (node (node (lf 5704425477) (lf 6443089987) (lf 5704425477) (lf 5704425477)) (node (lf 16980091053) (lf 9371909859828724056118) (lf 16980091053) (lf 16980091053)) (node (lf 7047258181) (lf 7674584203072756809742) (lf 7047258181) (lf 7047258181)) (lf 3293443)) (node (node (lf 88858040197222780681601030) (lf 963862685005905960) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 119311039013063) (lf 139646433132622) (lf 119311039013063) (lf 119311039013063)) (node (lf 9224444023324234301610) (lf 1044936279760633894) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3162439))) (node (node (node (lf 872488965) (lf 918826688060915747) (lf 872488965) (lf 872488965)) (node (lf 131403384971431) (lf 810743594733699118) (lf 131403384971431) (lf 131403384971431)) (node (lf 5839151123) (lf 1130534359494672422) (lf 5839151123) (lf 5839151123)) (node (lf 1135041812513980596) (lf 140753998905462) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1206988890263601156) (lf 1135014320695902262) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 100617327796375) (lf 1135006070465888308) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389369941) (lf 972867688592605192) (lf 8389369941) (lf 8389369941)) (lf 9445854497302006923448)) (node (node (lf 100065692762246) (lf 139646433132611) (lf 100065692762246) (lf 100065692762246)) (node (lf 175926223028284) (lf 6443089984) (lf 175926223028284) (lf 175926223028284)) (node (lf 15369543845) (lf 9003074038853966594068) (lf 15369543845) (lf 15369543845)) (lf 3195149)) (node (node (lf 8486322024707362447522) (lf 1134999473396285480) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8560262142083443769540) (lf 1130481580922486792) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1135037413930598572) (lf 140750643200068) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3359063))) (node (node (node (lf 13221601413) (lf 963864884029186092) (lf 13221601413) (lf 13221601413)) (node (lf 4362444841) (lf 918829986595995694) (lf 4362444841) (lf 4362444841)) (node (lf 65426780905495) (lf 138003206406212) (lf 65426780905495) (lf 65426780905495)) (lf 113038991888536552793096246)) (node (node (lf 112711552835717) (lf 6442999872) (lf 112711552835717) (lf 112711552835717)) (node (lf 136351858475188) (lf 963869282746941492) (lf 136351858475188) (lf 136351858475188)) (node (lf 17114587351) (lf 972886380290555912) (lf 17114587351) (lf 17114587351)) (lf 141304224653533)) (node (node (lf 157234323701774) (lf 1135043456478969976) (lf 157234323701774) (lf 157234323701774)) (node (lf 125907571875973) (lf 1135043453861691456) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040911015) (lf 1153035863883120662) (lf 16040911015) (lf 16040911015)) (lf 3195173)) (node (node (lf 92919941079177) (lf 9371729710346070769708) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551710789) (lf 1130481581190922252) (lf 59928551710789) (lf 59928551710789)) (node (lf 140203773452463) (lf 140753461772398) (lf 140203773452463) (lf 140203773452463)) (lf 3162467))) (node (node (node (lf 10134560903) (lf 95663954616366) (lf 10134560903) (lf 10134560903)) (node (lf 11363716799950764785684) (lf 9371864819434403758126) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 9076770979996205891734) (lf 138003206504528) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 135805189939383)) (node (node (lf 1712271) (lf 112163272900684) (lf 1712271) (lf 1712271)) (node (lf 2056383) (lf 9298059833138968330294) (lf 2056383) (lf 2056383)) (node (lf 1876163) (lf 972859992279531532) (lf 1876163) (lf 1876163)) (lf 9445881521099734106334)) (node (node (lf 88255274414894044026257412) (lf 783718700582027304) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8486466154191170060422) (lf 963882476215369804) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108474212521) (lf 1153029267752779812) (lf 128108474212521) (lf 128108474212521)) (lf 3506487)) (node (node (lf 11745468587) (lf 9150404810258172526636) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898132676) (lf 1130511268139532302) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 860241) (lf 1153051260133146692) (lf 860241) (lf 860241)) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 3473791) (lf 1335429) (lf 1335429)) (node (lf 1062952877763674252) (lf 94564443078700) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 6510223439) (lf 1130531059885998102) (lf 6510223439) (lf 6510223439)) (node (lf 112434528969722038816768052) (lf 8781713142954398154832) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1006739467) (lf 100060054945846) (lf 1006739467) (lf 1006739467)) (node (lf 1499191) (lf 7527091336166825705524) (lf 1499191) (lf 1499191)) (node (lf 1827027) (lf 1130538762238869612) (lf 1827027) (lf 1827027)) (lf 141303956283609)) (node (node (lf 98966046916740) (lf 139651063988302) (lf 98966046916740) (lf 98966046916740)) (node (lf 4362592303) (lf 109957605818432) (lf 4362592303) (lf 4362592303)) (node (lf 7852564549) (lf 140749837549582) (lf 7852564549) (lf 7852564549)) (lf 3416479)) (node (node (lf 88859811120685952352403462) (lf 7527172394363048755240) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119310502125705) (lf 1144031961552699470) (lf 119310502125705) (lf 119310502125705)) (node (lf 8389501005) (lf 972891879862042662) (lf 8389501005) (lf 8389501005)) (lf 3342663))) (node (node (node (lf 1409392645) (lf 107213658783784) (lf 1409392645) (lf 1409392645)) (node (lf 131404458745999) (lf 7896017207143898185774) (lf 131404458745999) (lf 131404458745999)) (node (lf 46734814781461) (lf 138001864130628) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528440377431) (lf 9076870070726705397868) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 1155211) (lf 112163272884288) (lf 1155211) (lf 1155211)) (node (lf 135802505322663) (lf 918833285667848244) (lf 135802505322663) (lf 135802505322663)) (node (lf 2072797) (lf 882806691161735176) (lf 2072797) (lf 2072797)) (lf 1007723)) (node (node (lf 117659959222406) (lf 1135024762163740739) (lf 117659959222406) (lf 117659959222406)) (node (lf 614467) (lf 117653516222528) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 972867689532129302) (lf 7047274535) (lf 7047274535)) (lf 3244303)) (node (node (lf 1384489) (lf 1134999473396383784) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443769480) (lf 138001058430984) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1135037413527748780) (lf 1062958376059502662) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3359067))) (node (node (node (lf 1105927) (lf 1116987276527599660) (lf 1105927) (lf 1105927)) (node (lf 1466419) (lf 95663954591790) (lf 1466419) (lf 1466419)) (node (lf 119311441748119) (lf 1130537660042870852) (lf 119311441748119) (lf 119311441748119)) (lf 136905775538359)) (node (node (lf 43433863536651) (lf 138546787123235) (lf 43433863536651) (lf 43433863536651)) (node (lf 516157) (lf 1144013269855109172) (lf 516157) (lf 516157)) (node (lf 193520556818524) (lf 8560226073697495678984) (lf 193520556818524) (lf 193520556818524)) (lf 9445872513900345000124)) (node (node (lf 1288081174635397134) (lf 6420241649148895789096) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 1026930679425286276) (lf 109957605916744) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266164902) (lf 140751985098774) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162407)) (node (node (lf 128104447402121) (lf 810742496161595436) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551661581) (lf 1130511268005314572) (lf 59928551661581) (lf 59928551661581)) (node (lf 139654017663150) (lf 972886384317087812) (lf 139654017663150) (lf 139654017663150)) (lf 3178857))) (node (node (node (lf 11208351879) (lf 1144021519413788718) (lf 11208351879) (lf 11208351879)) (node (lf 99517816152213) (lf 1116988373153202222) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564376776) (lf 1130537660848177232) (lf 14564376776) (lf 14564376776)) (lf 9150697582724241866934)) (node (node (lf 1712265) (lf 963882483530252364) (lf 1712265) (lf 1712265)) (node (lf 1126004373065187498) (lf 7896125297933001785398) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1892547) (lf 140749837533196) (lf 1892547) (lf 1892547)) (lf 9408965512754617893054)) (node (node (lf 99517145063557) (lf 7527082322370501181480) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729259987013) (lf 1144026463994544204) (lf 57729259987013) (lf 57729259987013)) (node (lf 1049465172316979368) (lf 8560226089090658467876) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3375425)) (node (node (lf 15772016811) (lf 94563235004460) (lf 15772016811) (lf 15772016811)) (node (lf 8707854107422429315212) (lf 1130534357884059662) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577896691) (lf 1044953874094161990) (lf 16577896691) (lf 16577896691)) (lf 3424633)))) (node (node (node (node (lf 1597575) (lf 13086916643) (lf 1597575) (lf 1597575)) (node (lf 3154468903) (lf 9150548925446248644652) (lf 3154468903) (lf 3154468903)) (node (lf 6510223433) (lf 140754334023716) (lf 6510223433) (lf 6510223433)) (node (lf 139104933028069) (lf 1153055658985029712) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13624254603) (lf 100066497560630) (lf 13624254603) (lf 13624254603)) (node (lf 11437260579116744491030) (lf 819754094670823476) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2056403) (lf 140754334629998) (lf 2056403) (lf 2056403)) (lf 136905641107641)) (node (node (lf 450583) (lf 6443139139) (lf 450583) (lf 450583)) (node (lf 516151) (lf 112155823800384) (lf 516151) (lf 516151)) (node (lf 16443580645) (lf 9076861011850404134926) (lf 16443580645) (lf 16443580645)) (lf 3383707)) (node (node (lf 100616656707719) (lf 9298059825442386935848) (lf 100616656707719) (lf 100616656707719)) (node (lf 114912455598217) (lf 117654187327572) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127639757) (lf 140751985229862) (lf 139104127639757) (lf 139104127639757)) (lf 3359055))) (node (node (node (lf 4630683653) (lf 819749693805658147) (lf 4630683653) (lf 4630683653)) (node (lf 1071961176664260750) (lf 819750793988456494) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12544308438262509879364) (lf 138004280049768) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 66528440279127)) (node (node (lf 1155205) (lf 10939433024) (lf 1155205) (lf 1155205)) (node (lf 9076626847213796245654) (lf 9298077846437966217268) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8523620447) (lf 1062950676256882696) (lf 8523620447) (lf 8523620447)) (lf 2056427)) (node (node (lf 18790662164) (lf 136347495694403) (lf 18790662164) (lf 18790662164)) (node (lf 1663171) (lf 139646433132608) (lf 1663171) (lf 1663171)) (node (lf 7986798631) (lf 118759605059606) (lf 7986798631) (lf 7986798631)) (lf 3424537)) (node (node (lf 2751782921) (lf 6715398563727063498796) (lf 2751782921) (lf 2751782921)) (node (lf 5167996939) (lf 118756383612936) (lf 5167996939) (lf 5167996939)) (node (lf 7449927759) (lf 140751448506448) (lf 7449927759) (lf 7449927759)) (lf 3318163))) (node (node (node (lf 4764803079) (lf 1144021519279570988) (lf 4764803079) (lf 4764803079)) (node (lf 16308936883) (lf 900815588220796974) (lf 16308936883) (lf 16308936883)) (node (lf 119311441649815) (lf 1130517868967493702) (lf 119311441649815) (lf 119311441649815)) (lf 136905775440087)) (node (node (lf 11745222795) (lf 139648916504640) (lf 11745222795) (lf 11745222795)) (node (lf 1007679) (lf 100060793143350) (lf 1007679) (lf 1007679)) (node (lf 843877) (lf 1062968268442927112) (lf 843877) (lf 843877)) (lf 14093884496544902529086)) (node (node (lf 1368227) (lf 774711501327269928) (lf 1368227) (lf 1368227)) (node (lf 56630151028807) (lf 1144024264971386952) (lf 56630151028807) (lf 56630151028807)) (node (lf 8121032745) (lf 1153051257046138902) (lf 8121032745) (lf 8121032745)) (lf 3309863)) (node (node (lf 128105521160329) (lf 9297969755648862617644) (lf 128105521160329) (lf 128105521160329)) (node (lf 100344827939109294114897932) (lf 1130531059214909452) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449976913) (lf 8560226106682844512324) (lf 7449976913) (lf 7449976913)) (lf 3391851))) (node (node (node (lf 13356032135) (lf 107214463828020) (lf 13356032135) (lf 13356032135)) (node (lf 134702859493557) (lf 1135002771931168814) (lf 134702859493557) (lf 134702859493557)) (node (lf 16644776136) (lf 138004548747372) (lf 16644776136) (lf 16644776136)) (lf 66528440393833)) (node (node (lf 5570207763) (lf 1135019269370642508) (lf 5570207763) (lf 5570207763)) (node (lf 8389140541) (lf 9371864823832450269238) (lf 8389140541) (lf 8389140541)) (node (lf 1925283) (lf 140751985016844) (lf 1925283) (lf 1925283)) (lf 141304291885304)) (node (node (lf 125905692565637) (lf 819747496393097256) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259986953) (lf 1117004865827766348) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 9076734923155465437220) (lf 1925227) (lf 1925227)) (lf 3522881)) (node (node (lf 3020251149) (lf 1116987273641459756) (lf 3020251149) (lf 3020251149)) (node (lf 61028331806735) (lf 1130511268542185492) (lf 61028331806735) (lf 61028331806735)) (node (lf 9224480056519836713138) (lf 1108004268877463622) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 819747494782369827) (lf 1335443) (lf 1335443)) (node (lf 7449468943) (lf 1135001672419639340) (lf 7449468943) (lf 7449468943)) (node (lf 5839167571) (lf 1130517866820010022) (lf 5839167571) (lf 5839167571)) (node (lf 1135043461982863588) (lf 1108015265201700972) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 909820592747806859) (lf 100062001127478) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 105015777091735) (lf 98961684168756) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510321749) (lf 972859992011096072) (lf 6510321749) (lf 6510321749)) (lf 136904835801273)) (node (node (lf 47832446984211) (lf 138549404860500) (lf 47832446984211) (lf 47832446984211)) (node (lf 1040447) (lf 1135019264605519936) (lf 1040447) (lf 1040447)) (node (lf 15906676933) (lf 7674584206371291693076) (lf 15906676933) (lf 15906676933)) (lf 3293449)) (node (node (lf 127005875364007) (lf 9150503887250951602216) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107668971721) (lf 139646433230932) (lf 128107668971721) (lf 128107668971721)) (node (lf 139104127590573) (lf 936856486981271620) (lf 139104127590573) (lf 139104127590573)) (lf 3424597))) (node (node (node (lf 11074084997) (lf 107213927071788) (lf 11074084997) (lf 11074084997)) (node (lf 385069) (lf 819750796135940142) (lf 385069) (lf 385069)) (node (lf 12544308438262509764628) (lf 138005219573878) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 65428660084791)) (node (node (lf 1679501) (lf 117653516083264) (lf 1679501) (lf 1679501)) (node (lf 136901614297269) (lf 98962489638964) (lf 136901614297269) (lf 136901614297269)) (node (lf 778327) (lf 972885280778911752) (lf 778327) (lf 778327)) (lf 14020088513050675216444)) (node (node (lf 1810581) (lf 138551552344160) (lf 1810581) (lf 1810581)) (node (lf 97926090784102505085681668) (lf 1144031961552699456) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257863) (lf 140749837615126) (lf 15638257863) (lf 15638257863)) (lf 3473695)) (node (node (lf 7046766629) (lf 783720898799976492) (lf 7046766629) (lf 7046766629)) (node (lf 13758980235) (lf 1130534357481406472) (lf 13758980235) (lf 13758980235)) (node (lf 69826438324303) (lf 17181638840) (lf 69826438324303) (lf 69826438324303)) (lf 3473761))) (node (node (node (lf 2617434119) (lf 918841538044854318) (lf 2617434119) (lf 2617434119)) (node (lf 1482805) (lf 918829987132964910) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 1130534361642156102) (lf 135804116066455) (lf 135804116066455)) (lf 140204310421687)) (node (node (lf 1171597) (lf 109964249645128) (lf 1171597) (lf 1171597)) (node (lf 1548459) (lf 1116992771199598646) (lf 1548459) (lf 1548459)) (node (lf 106994141370981130044981282) (lf 140751984984072) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141304358953183)) (node (node (lf 29140078370853) (lf 783718698434543656) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023044231) (lf 963882476215320652) (lf 127008023044231) (lf 127008023044231)) (node (lf 136904835915945) (lf 936849888569327652) (lf 136904835915945) (lf 136904835915945)) (lf 3522869)) (node (node (lf 8560118005452542083208) (lf 819749695416352812) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 130306155323589) (lf 1130538755796418572) (lf 130306155323589) (lf 130306155323589)) (node (lf 909393) (lf 1062968272469459012) (lf 909393) (lf 909393)) (lf 3457393))) (node (node (node (lf 9740205152082650513412) (lf 98961684193332) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 103915996881045) (lf 9298122879135705120814) (lf 103915996881045) (lf 103915996881045)) (node (lf 1007709) (lf 1130533264412213352) (lf 1007709) (lf 1007709)) (lf 136905775554777)) (node (node (lf 12013723795) (lf 5637783619) (lf 12013723795) (lf 12013723795)) (node (lf 12685058221) (lf 1135007169977679926) (lf 12685058221) (lf 12685058221)) (node (lf 8929278100447367282850) (lf 6124994650483552600078) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162371)) (node (node (lf 8412490009117514285188) (lf 900812289283194920) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874249) (lf 9372062994310682837068) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 140751985213476) (lf 16040960235) (lf 16040960235)) (lf 3227973)) (node (node (lf 7315234829) (lf 918828887218683948) (lf 7315234829) (lf 7315234829)) (node (lf 100949364644900102929465414) (lf 1130531059751780372) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727329415253) (lf 1044953874765250640) (lf 68727329415253) (lf 68727329415253)) (lf 3416479))))) (node (node (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (node (lf 846771849111306380) (lf 9298077842039919706156) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436465229) (lf 1130511268676403222) (lf 5436465229) (lf 5436465229)) (node (lf 66528305913909) (lf 8707908152260916215888) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 110512261111941) (lf 1135006073083625524) (lf 110512261111941) (lf 110512261111941)) (node (lf 9002839869819446395028) (lf 9372062977818008420398) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810643) (lf 1130534364192292972) (lf 1810643) (lf 1810643)) (lf 136905775456441)) (node (node (lf 5704687637) (lf 13087014990) (lf 5704687637) (lf 5704687637)) (node (lf 2072765) (lf 1135007169977778230) (lf 2072765) (lf 2072765)) (node (lf 7047258149) (lf 1153011674090078222) (lf 7047258149) (lf 7047258149)) (lf 3318163)) (node (node (lf 88859811120685952419553314) (lf 92365419708456) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 128107132035271) (lf 117654187327566) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941613) (lf 140749837746214) (lf 1941613) (lf 1941613)) (lf 3211591))) (node (node (node (lf 1409359877) (lf 918841537642201128) (lf 1409359877) (lf 1409359877)) (node (lf 131403384971407) (lf 7527082325669036064814) (lf 131403384971407) (lf 131403384971407)) (node (lf 16309215443) (lf 1130537658029604902) (lf 16309215443) (lf 16309215443)) (node (lf 1135043461982748852) (lf 8781713156148537688168) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1207006482449645572) (lf 1144021519950659638) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 135801968418983) (lf 1144013269854847028) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369933) (lf 8707601867903835865096) (lf 8389369933) (lf 8389369933)) (lf 9445854496202495295672)) (node (node (lf 117657878806662) (lf 139651063988308) (lf 117657878806662) (lf 117657878806662)) (node (lf 1597507) (lf 136347495546944) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 9076861015148939018260) (lf 1892455) (lf 1892455)) (lf 3244301)) (node (node (lf 8486285992611741450374) (lf 963862685677174824) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7969930299079227113608) (lf 1130484879457419272) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1067481769849749676) (lf 936857586492899398) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3424599))) (node (node (node (lf 11074183301) (lf 94568939520044) (lf 11074183301) (lf 11074183301)) (node (lf 368681) (lf 95662746632238) (lf 368681) (lf 368681)) (node (lf 12617996332616565440534) (lf 1130531062973005892) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 113039213249465437307715638)) (node (node (lf 13758734477) (lf 13087014976) (lf 13758734477) (lf 13758734477)) (node (lf 1116994424628740264) (lf 9371909858729212428340) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 17047478486) (lf 8560181037701221892104) (lf 17047478486) (lf 17047478486)) (lf 141304224653501)) (node (node (lf 157236471185422) (lf 1144050657881211000) (lf 157236471185422) (lf 157236471185422)) (node (lf 1026932878649893058) (lf 1144050653250650176) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16577781959) (lf 1062968269382451222) (lf 16577781959) (lf 16577781959)) (lf 3227941)) (node (node (lf 128104447402149) (lf 6715425585324827770924) (lf 128104447402149) (lf 128104447402149)) (node (lf 42336231399437) (lf 1130484879725854732) (lf 42336231399437) (lf 42336231399437)) (node (lf 139654017663206) (lf 140753864425588) (lf 139654017663206) (lf 139654017663206)) (lf 3195235))) (node (node (node (lf 11208302727) (lf 107214061436974) (lf 11208302727) (lf 11208302727)) (node (lf 11363716799950764670996) (lf 95663149400110) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 9076798002144061472918) (lf 1130531063778312272) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9372063017957968363734)) (node (node (lf 1155209) (lf 112155823800387) (lf 1155209) (lf 1155209)) (node (lf 1466539) (lf 9371846809433940754486) (lf 1466539) (lf 1466539)) (node (lf 1876131) (lf 1153003977374351372) (lf 1876131) (lf 1876131)) (lf 9445881521099734106302)) (node (node (lf 99517413531813) (lf 9297942731852075089960) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035945575395639430) (lf 112156629172300) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136904835670185) (lf 7674737337554715590692) (lf 136904835670185) (lf 136904835670185)) (lf 3391803)) (node (node (lf 11611234443) (lf 9297978762848117375020) (lf 11611234443) (lf 11611234443)) (node (lf 8117504253868195217548) (lf 1130512367651176462) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1657385143260479568) (lf 972891882009526342) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 3277175)))) (node (node (node (node (lf 1597573) (lf 3506559) (lf 1597573) (lf 1597573)) (node (lf 8707709974640019669132) (lf 94564443127852) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750395977) (lf 1130534358420930582) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104933028083) (lf 9076861048134287851600) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5033287691) (lf 107214598045750) (lf 5033287691) (lf 5033287691)) (node (lf 30239992635415) (lf 819754093462863924) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827019) (lf 140754334613612) (lf 1827019) (lf 1827019)) (lf 141303956283577)) (node (node (lf 1237015) (lf 117653516222531) (lf 1237015) (lf 1237015)) (node (lf 532543) (lf 1135017065582231616) (lf 532543) (lf 532543)) (node (lf 7852564517) (lf 1153029266276384782) (lf 7852564517) (lf 7852564517)) (lf 3449251)) (node (node (lf 100617059377319) (lf 900812290088566824) (lf 100617059377319) (lf 100617059377319)) (node (lf 128106595147913) (lf 136347495694414) (lf 128106595147913) (lf 128106595147913)) (node (lf 8389500973) (lf 1153035864956862502) (lf 8389500973) (lf 8389500973)) (lf 3293515))) (node (node (node (lf 2483134469) (lf 1144021519011135528) (lf 2483134469) (lf 2483134469)) (node (lf 855780147877691534) (lf 810743596881182766) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327672045637) (lf 138001998348358) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528440377399) (lf 9076897092324469669996) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 11610988683) (lf 10939383872) (lf 11610988683) (lf 11610988683)) (node (lf 7010591510958326464662) (lf 7896125296833490157620) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 891813890416492552) (lf 1826911) (lf 1826911)) (lf 2072827)) (node (node (lf 963870385950048390) (lf 1135024766928781398) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 680003) (lf 6443139136) (lf 680003) (lf 680003)) (node (lf 7449927751) (lf 1153011674626949142) (lf 7449927751) (lf 7449927751)) (lf 3358995)) (node (node (lf 2751782949) (lf 1144006672785342504) (lf 2751782949) (lf 2751782949)) (node (lf 8560262142083443753096) (lf 1130511267736879112) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1957999) (lf 118761215950928) (lf 1957999) (lf 1957999)) (lf 3391835))) (node (node (node (lf 1006706695) (lf 1135001675037114412) (lf 1006706695) (lf 1006706695)) (node (lf 3691421747) (lf 1116988373153087534) (lf 3691421747) (lf 3691421747)) (node (lf 122610110881991) (lf 1130538759554515012) (lf 122610110881991) (lf 122610110881991)) (lf 140204444672231)) (node (node (lf 5301723143) (lf 138549404860480) (lf 5301723143) (lf 5301723143)) (node (lf 499763) (lf 9372080995515052818484) (lf 499763) (lf 499763)) (node (lf 1585320401457348688) (lf 8707800026287440527368) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 9445872513899808129212)) (node (node (lf 303139) (lf 6641602578033813061672) (lf 303139) (lf 303139)) (node (lf 1026932878448541828) (lf 963880277863219272) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908841) (lf 1153049058022850582) (lf 1908841) (lf 1908841)) (lf 3211559)) (node (node (lf 101716168319113) (lf 810742496564248620) (lf 101716168319113) (lf 101716168319113)) (node (lf 100344827939109294114947140) (lf 1130512367516958732) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139654017630382) (lf 8560181070686570725444) (lf 139654017630382) (lf 139654017630382)) (lf 3211625))) (node (node (node (lf 13355835527) (lf 819754091852234787) (lf 13355835527) (lf 13355835527)) (node (lf 134702322573477) (lf 1135002771931119662) (lf 134702322573477) (lf 134702322573477)) (node (lf 16644776150) (lf 1130538760359821392) (lf 16644776150) (lf 16644776150)) (lf 9372063017957162926262)) (node (node (lf 114358739894408) (lf 112161125564492) (lf 114358739894408) (lf 114358739894408)) (node (lf 1548349) (lf 918834385984782390) (lf 1548349) (lf 1548349)) (node (lf 1892515) (lf 1153029266142167052) (lf 1892515) (lf 1892515)) (lf 141304359002361)) (node (node (lf 125906229469349) (lf 810740297540993064) (lf 125906229469349) (lf 125906229469349)) (node (lf 40136939708425) (lf 963882476886474828) (lf 40136939708425) (lf 40136939708425)) (node (lf 9150634525732254580904) (lf 8707800041680603316260) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3408193)) (node (node (lf 8633859947400709554314) (lf 94563637657644) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854109071898083468) (lf 140754333843470) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443662515) (lf 1062968272603676742) (lf 16443662515) (lf 16443662515)) (lf 3449251)))) (node (node (node (node (lf 1204363) (lf 117660831105059) (lf 1204363) (lf 1204363)) (node (lf 3154468879) (lf 9298122878036193493036) (lf 3154468879) (lf 3154468879)) (node (lf 14027432137) (lf 138001058676774) (lf 14027432137) (lf 14027432137)) (node (lf 139104933028021) (lf 1062977069904658536) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 11476787339) (lf 100061195821110) (lf 11476787339) (lf 11476787339)) (node (lf 11437512784544503578646) (lf 9297978767246163886132) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2056395) (lf 140754334679156) (lf 2056395) (lf 2056395)) (lf 141303956185305)) (node (node (lf 712727) (lf 13087014996) (lf 712727) (lf 712727)) (node (lf 8523341879) (lf 963882476215304256) (lf 8523341879) (lf 8523341879)) (node (lf 15638241477) (lf 1153051256509267982) (lf 15638241477) (lf 15638241477)) (lf 3178761)) (node (node (lf 127005875314855) (lf 918826688598081576) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107668906181) (lf 1135024762163740756) (lf 128107668906181) (lf 128107668906181)) (node (lf 139104127639725) (lf 9076861025044543668262) (lf 139104127639725) (lf 139104127639725)) (lf 3457359))) (node (node (node (lf 4630814725) (lf 819749701120606252) (lf 4630814725) (lf 4630814725)) (node (lf 1071961176664227982) (lf 7527091332868290822190) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12544200348022960848916) (lf 138004548485228) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 66528440148023)) (node (node (lf 11610988677) (lf 5637693504) (lf 11610988677) (lf 11610988677)) (node (lf 9076653869361651826838) (lf 963869282075787316) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794719) (lf 140749837500424) (lf 794719) (lf 794719)) (lf 2072701)) (node (node (lf 18790662152) (lf 136352529055840) (lf 18790662152) (lf 18790662152)) (node (lf 1728707) (lf 117654187327552) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 1044936278686892054) (lf 6912794663) (lf 6912794663)) (lf 3359007)) (node (node (lf 7046766631) (lf 783720897457799212) (lf 7046766631) (lf 7046766631)) (node (lf 5302214667) (lf 138003205914632) (lf 5302214667) (lf 5302214667)) (node (lf 8523735119) (lf 127557845844072) (lf 8523735119) (lf 8523735119)) (lf 3375457))) (node (node (node (lf 1543626759) (lf 95661806960675) (lf 1543626759) (lf 1543626759)) (node (lf 12282388627) (lf 900815589428756526) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415255) (lf 138003206422598) (lf 135804250415255) (lf 135804250415255)) (lf 136905775440055)) (node (node (lf 11745222791) (lf 139646432993344) (lf 11745222791) (lf 11745222791)) (node (lf 11585104751533025017898) (lf 100061195796534) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 827459) (lf 1071975467697684488) (lf 827459) (lf 827459)) (lf 14093884496544902398014)) (node (node (lf 1400995) (lf 9371720700947792756776) (lf 1400995) (lf 1400995)) (node (lf 98531217785703672605851654) (lf 9372062992111659581512) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500509225) (lf 828753601907441700) (lf 66527500509225) (lf 66527500509225)) (lf 3326247)) (node (node (lf 828755251310133384) (lf 9371756731943835041836) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 130306155323595) (lf 1130533258238197772) (lf 130306155323595) (lf 130306155323595)) (node (lf 909421) (lf 8707800059272789360708) (lf 909421) (lf 909421)) (lf 3285391))) (node (node (node (lf 7305658333200028598407) (lf 900827139937992756) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716973625493) (lf 1144009971320127534) (lf 101716973625493) (lf 101716973625493)) (node (lf 778333) (lf 138004682965102) (lf 778333) (lf 778333)) (lf 206716307161204)) (node (node (lf 10109185075051545919507) (lf 1144026466477916236) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 4094074925) (lf 100061195911222) (lf 4094074925) (lf 4094074925)) (node (lf 1990851) (lf 1153049057351761932) (lf 1990851) (lf 1990851)) (lf 17249059068)) (node (node (lf 125906229436549) (lf 7896026211044618059816) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729796874309) (lf 1135019264605683788) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976939) (lf 1153035864822644772) (lf 7449976939) (lf 7449976939)) (lf 3547567)) (node (node (lf 4094009381) (lf 1135001672419377196) (lf 4094009381) (lf 4094009381)) (node (lf 43435743043599) (lf 1130512368053829652) (lf 43435743043599) (lf 43435743043599)) (node (lf 2007157) (lf 140751985492038) (lf 2007157) (lf 2007157)) (lf 3219847)))) (node (node (node (node (lf 1597587) (lf 92369916002344) (lf 1597587) (lf 1597587)) (node (lf 34637770711055) (lf 1144008871808598060) (lf 34637770711055) (lf 34637770711055)) (node (lf 7718215763) (lf 138003206160422) (lf 7718215763) (lf 7718215763)) (node (lf 9298276040563618513076) (lf 140753327816812) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1155085) (lf 107214598307894) (lf 1155085) (lf 1155085)) (node (lf 101717107859607) (lf 963869282075672628) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321741) (lf 8707538817509052563464) (lf 6510321741) (lf 6510321741)) (lf 9445854497302812360888)) (node (node (lf 5838921751) (lf 138546787287107) (lf 5838921751) (lf 5838921751)) (node (lf 12819292335) (lf 1144026463994478656) (lf 12819292335) (lf 12819292335)) (node (lf 15906676901) (lf 9002758786880050085908) (lf 15906676901) (lf 15906676901)) (lf 3326217)) (node (node (lf 127005338427527) (lf 9298077839840896450600) (lf 127005338427527) (lf 127005338427527)) (node (lf 119311039013001) (lf 1135024762163822678) (lf 119311039013001) (lf 119311039013001)) (node (lf 130307497500845) (lf 118760410644548) (lf 130307497500845) (lf 130307497500845)) (lf 3473749))) (node (node (node (lf 13221568645) (lf 94568939421740) (lf 13221568645) (lf 13221568645)) (node (lf 4362461225) (lf 9150404811357684154414) (lf 4362461225) (lf 4362461225)) (node (lf 1761367) (lf 17181925560) (lf 1761367) (lf 1761367)) (lf 69826975031351)) (node (node (lf 13758734477) (lf 117660831105088) (lf 13758734477) (lf 13758734477)) (node (lf 136901614297257) (lf 1116991671688134708) (lf 136901614297257) (lf 136901614297257)) (node (lf 8523604047) (lf 8560172030501967134728) (lf 8523604047) (lf 8523604047)) (lf 14020088513050138345532)) (node (node (lf 1810573) (lf 139648916504672) (lf 1810573) (lf 1810573)) (node (lf 97926681079912863791333380) (lf 136347495694400) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257831) (lf 972885281718435862) (lf 15638257831) (lf 15638257831)) (lf 3490079)) (node (node (lf 57727112224777) (lf 7895990184446622285868) (lf 57727112224777) (lf 57727112224777)) (node (lf 1053954476615417994) (lf 1130537656016338952) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 61030076637231) (lf 140753059119208) (lf 61030076637231) (lf 61030076637231)) (lf 3490145))) (node (node (node (lf 4764917767) (lf 107214061289518) (lf 4764917767) (lf 4764917767)) (node (lf 29140480991253) (lf 7896125293534955274286) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002144061571270) (lf 1130537660177088582) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140204310323415)) (node (node (lf 14026924173) (lf 109964249694280) (lf 14026924173) (lf 14026924173)) (node (lf 2056381) (lf 1135007169977516086) (lf 2056381) (lf 2056381)) (node (lf 1892581) (lf 9003074032256896827400) (lf 1892581) (lf 1892581)) (lf 141304358887647)) (node (node (lf 29140078338053) (lf 7379481348182792060968) (lf 29140078338053) (lf 29140078338053)) (node (lf 1035945575462789314) (lf 112156629123148) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 128108608430249) (lf 1044936279626416164) (lf 128108608430249) (lf 128108608430249)) (lf 3359031)) (node (node (lf 1044936279962468488) (lf 819749695819005996) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 114912724033677) (lf 140754333827084) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315726417) (lf 1098997069488488516) (lf 7315726417) (lf 7315726417)) (lf 3482023))) (node (node (node (lf 11342520455) (lf 98966986031156) (lf 11342520455) (lf 11342520455)) (node (lf 134702322458773) (lf 9371909855430677545006) (lf 134702322458773) (lf 134702322458773)) (node (lf 778323) (lf 1130534363923857512) (lf 778323) (lf 778323)) (lf 136905775554745)) (node (node (lf 14161207443) (lf 13086916686) (lf 14161207443) (lf 14161207443)) (node (lf 1548469) (lf 963870382258569270) (lf 1548469) (lf 1548469)) (node (lf 1876069) (lf 972859992413749262) (lf 1876069) (lf 1876069)) (lf 3187075)) (node (node (lf 8412526037914533249156) (lf 918826688061112360) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114912455614661) (lf 9372081008709192351820) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726059) (lf 1153049058962374692) (lf 15906726059) (lf 15906726059)) (lf 3260741)) (node (node (lf 59926403915789) (lf 918828887621337132) (lf 59926403915789) (lf 59926403915789)) (node (lf 100948774286038799349235726) (lf 1130533258775068692) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 64329148440629) (lf 1062968273274765392) (lf 64329148440629) (lf 64329148440629)) (lf 3441021))))) (node (node (node (node (node (lf 1138821) (lf 3383707) (lf 1138821) (lf 1138821)) (node (lf 1062952877763674276) (lf 9371864818334892130348) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750412361) (lf 1130512368188047382) (lf 53331750412361) (lf 53331750412361)) (node (lf 68727329300565) (lf 8781695128555888640080) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 13490266249) (lf 100059853537315) (lf 13490266249) (lf 13490266249)) (node (lf 9002857884217955877012) (lf 9372080992216517935150) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810635) (lf 1130537662727225452) (lf 1810635) (lf 1810635)) (lf 136905775325369)) (node (node (lf 12147925139) (lf 138546787237955) (lf 12147925139) (lf 12147925139)) (node (lf 1564735) (lf 1144014369366736950) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 1153012773601722382) (lf 7315693637) (lf 7315693637)) (lf 3326211)) (node (node (lf 88859811084653856798556166) (lf 1134999473396121640) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912455614601) (lf 1117010363385823310) (lf 114912455614601) (lf 114912455614601)) (node (lf 8389501035) (lf 972885282792177702) (lf 8389501035) (lf 8389501035)) (lf 3227975))) (node (node (node (lf 2483101701) (lf 107213658636328) (lf 2483101701) (lf 2483101701)) (node (lf 131404458746023) (lf 810743595673223214) (lf 131404458746023) (lf 131404458746023)) (node (lf 14430134419) (lf 1130538757541249062) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 9076861061328427384936) (lf 2023543) (lf 2023543))) (node (node (lf 9887797121270128132100) (lf 109964249595968) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 135801968418967) (lf 900818887963639860) (lf 135801968418967) (lf 135801968418967)) (node (lf 16980353229) (lf 828753600028393480) (lf 16980353229) (lf 16980353229)) (lf 1024123)) (node (node (lf 117659959222418) (lf 117654187327555) (lf 117659959222418) (lf 117659959222418)) (node (lf 565315) (lf 138546787237952) (lf 565315) (lf 565315)) (node (lf 7986815079) (lf 1153051256911921172) (lf 7986815079) (lf 7986815079)) (lf 3162383)) (node (node (lf 8486322021408760414342) (lf 9298122875837170237480) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8560226109437932765320) (lf 1130485978969063432) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1135037413930401964) (lf 118760544862278) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3490135))) (node (node (node (lf 13221666949) (lf 94564442988588) (lf 13221666949) (lf 13221666949)) (node (lf 532525) (lf 95663149285422) (lf 532525) (lf 532525)) (node (lf 12618104422856248672278) (lf 1130533261996294212) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 140204444672243)) (node (node (lf 1171471) (lf 136350381572160) (lf 1171471) (lf 1171471)) (node (lf 136351858475176) (lf 1116991671688233012) (lf 136351858475176) (lf 136351858475176)) (node (lf 1585320401457348688) (lf 1153030365385375752) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 9445872513900345131228)) (node (node (lf 157236471513110) (lf 1144052852273938499) (lf 157236471513110) (lf 157236471513110)) (node (lf 918844288368394372) (lf 1144052852273938496) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16577781927) (lf 1071975468637208598) (lf 16577781927) (lf 16577781927)) (lf 3309861)) (node (node (lf 101716168335497) (lf 810742495222071340) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928820162629) (lf 1130494775330652172) (lf 59928820162629) (lf 59928820162629)) (node (lf 1144045712696983726) (lf 140753998643318) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3309923))) (node (node (node (lf 13355786375) (lf 1116988376039227438) (lf 13355786375) (lf 13355786375)) (node (lf 101716973740197) (lf 963865983540903982) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798001593970114710) (lf 1130533262801600592) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9372063017957968363702)) (node (node (lf 14026907785) (lf 112163272949836) (lf 14026907785) (lf 14026907785)) (node (lf 2056371) (lf 918834384776822838) (lf 2056371) (lf 2056371)) (node (lf 1925351) (lf 7674584201973245181964) (lf 1925351) (lf 1925351)) (lf 9445881521099733975230)) (node (node (lf 95119098552453) (lf 9371729708147047514152) (lf 95119098552453) (lf 95119098552453)) (node (lf 1646665) (lf 1117004865827668044) (lf 1646665) (lf 1646665)) (node (lf 1117020816129425608) (lf 972886382169604132) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3473723)) (node (node (lf 15772000427) (lf 9371765739143089799212) (lf 15772000427) (lf 15772000427)) (node (lf 8707800064226900869260) (lf 1130517865209397262) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1990771) (lf 8560226107782356140102) (lf 1990771) (lf 1990771)) (lf 3309943)))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (node (lf 1062952877763625100) (lf 1135001672419541036) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436448841) (lf 140754333909014) (lf 5436448841) (lf 5436448841)) (node (lf 136905641320629) (lf 1153051260938453072) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 9814001136676590682123) (lf 900827140072210486) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 34638307581975) (lf 819754093865517108) (lf 34638307581975) (lf 34638307581975)) (node (lf 2056415) (lf 1130537662861443182) (lf 2056415) (lf 2056415)) (lf 136905641238745)) (node (node (lf 188435) (lf 117660831105108) (lf 188435) (lf 188435)) (node (lf 8523358271) (lf 1144024264971190336) (lf 8523358271) (lf 8523358271)) (node (lf 6778560549) (lf 972891878251429902) (lf 6778560549) (lf 6778560549)) (lf 3482023)) (node (node (lf 96218610196615) (lf 7896107275837910876200) (lf 96218610196615) (lf 96218610196615)) (node (lf 119311039013061) (lf 138546787385422) (lf 119311039013061) (lf 119311039013061)) (node (lf 7315497005) (lf 1044953871946678310) (lf 7315497005) (lf 7315497005)) (lf 3391821))) (node (node (node (lf 4630618117) (lf 783720904101576748) (lf 4630618117) (lf 4630618117)) (node (lf 1071961176664260774) (lf 9297969756748374245422) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51132995510293) (lf 138002669437008) (lf 51132995510293) (lf 51132995510293)) (node (lf 69827109511255) (lf 1153055660864077932) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 13758472331) (lf 5235040320) (lf 13758472331) (lf 13758472331)) (node (lf 9076653869361651925158) (lf 918833286473154612) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338135) (lf 118759604944904) (lf 6510338135) (lf 6510338135)) (lf 2089211)) (node (node (lf 1543675913) (lf 1144031966183538774) (lf 1543675913) (lf 1543675913)) (node (lf 1614019) (lf 136347495596096) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 8781397859094644441110) (lf 7449927719) (lf 7449927719)) (lf 3375385)) (node (node (lf 22542605918217) (lf 9372080988917983051816) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302231115) (lf 1130512367248523272) (lf 5302231115) (lf 5302231115)) (node (lf 8523735147) (lf 1044949475108126800) (lf 8523735147) (lf 8523735147)) (lf 3440987))) (node (node (node (lf 1543577607) (lf 1135014320024813612) (lf 1543577607) (lf 1543577607)) (node (lf 12282405043) (lf 1135002771931004974) (lf 12282405043) (lf 12282405043)) (node (lf 122610110881943) (lf 140750642700356) (lf 122610110881943) (lf 122610110881943)) (lf 140204444672215)) (node (node (lf 5301985295) (lf 138546787147840) (lf 5301985295) (lf 5301985295)) (node (lf 1007677) (lf 900819985864589366) (lf 1007677) (lf 1007677)) (node (lf 193520556818512) (lf 1153035862943596552) (lf 193520556818512) (lf 193520556818512)) (lf 9335178535360133824700)) (node (node (lf 319523) (lf 7379472340983537303592) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 1117002666804510792) (lf 1630279) (lf 1630279)) (node (lf 8121032807) (lf 9003074039953478221846) (lf 8121032807) (lf 8121032807)) (lf 3227943)) (node (node (lf 128105521160357) (lf 7896017206044386557996) (lf 128105521160357) (lf 128105521160357)) (node (lf 100344827885064449117683724) (lf 1130517865075179532) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1144045712696983726) (lf 1153030369411907652) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3309929))) (node (node (node (lf 11208417415) (lf 98960341893155) (lf 11208417415) (lf 11208417415)) (node (lf 103916265447589) (lf 963865983540953134) (lf 103916265447589) (lf 103916265447589)) (node (lf 136354006221000) (lf 140754334384208) (lf 136354006221000) (lf 136354006221000)) (lf 9372058511608756486326)) (node (node (lf 1543675923) (lf 112156629106755) (lf 1543675923) (lf 1543675923)) (node (lf 4362575925) (lf 9150503894947532996662) (lf 4362575925) (lf 4362575925)) (node (lf 1990891) (lf 1153035863212032012) (lf 1990891) (lf 1990891)) (lf 141304291885304)) (node (node (lf 99517413499013) (lf 810740298346299432) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874311) (lf 9298122895628379537484) (lf 57729796874311) (lf 57729796874311)) (node (lf 1117020816129196200) (lf 8781587017975575740452) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3440961)) (node (node (lf 1417261) (lf 963864884029161516) (lf 1417261) (lf 1417261)) (node (lf 61028331806791) (lf 1130494775867523092) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577880275) (lf 1071975471858434118) (lf 16577880275) (lf 16577880275)) (lf 3506553)))) (node (node (node (node (lf 1335435) (lf 139651063988259) (lf 1335435) (lf 1335435)) (node (lf 3154436111) (lf 9371909854331165917228) (lf 3154436111) (lf 3154436111)) (node (lf 14027423944) (lf 1130511269750145062) (lf 14027423944) (lf 14027423944)) (node (lf 136905641205941) (lf 140753059381352) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13624270987) (lf 963877534855512118) (lf 13624270987) (lf 13624270987)) (node (lf 101717107957927) (lf 918833285130879028) (lf 101717107957927) (lf 101717107957927)) (node (lf 1126021967398977738) (lf 140754334695542) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 141303956185273)) (node (node (lf 5838921751) (lf 136350381572180) (lf 5838921751) (lf 5838921751)) (node (lf 516143) (lf 112156629106752) (lf 516143) (lf 516143)) (node (lf 15638241445) (lf 1153052356020912142) (lf 15638241445) (lf 15638241445)) (lf 3211529)) (node (node (lf 127004935774343) (lf 7896125290236420390952) (lf 127004935774343) (lf 127004935774343)) (node (lf 119310502109321) (lf 136347495694420) (lf 119310502109321) (lf 119310502109321)) (node (lf 130307900154029) (lf 1153052357631524902) (lf 130307900154029) (lf 130307900154029)) (lf 3375445))) (node (node (node (lf 9463472261) (lf 94568939257900) (lf 9463472261) (lf 9463472261)) (node (lf 8781505959233624260750) (lf 819750794927980590) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544308438262509879316) (lf 138004682702958) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 69826975260759)) (node (node (lf 13758472325) (lf 13086916672) (lf 13758472325) (lf 13758472325)) (node (lf 9076653868811560468630) (lf 98962489589812) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376054863) (lf 7305793433487435923464) (lf 6376054863) (lf 6376054863)) (lf 14020088513050675347548)) (node (node (lf 18790645768) (lf 138549404860512) (lf 18790645768) (lf 18790645768)) (node (lf 1613893) (lf 1117010363385823296) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 1062950677196406806) (lf 16040927463) (lf 16040927463)) (lf 3408159)) (node (node (lf 57727112241161) (lf 7527055302971760164908) (lf 57727112241161) (lf 57727112241161)) (node (lf 99740291179273090748661770) (lf 1130531058946473992) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8523735087) (lf 130856380727406) (lf 8523735087) (lf 8523735087)) (lf 3408225))) (node (node (node (lf 2617368583) (lf 95668450885678) (lf 2617368583) (lf 2617368583)) (node (lf 16308953267) (lf 9371846805035894243374) (lf 16308953267) (lf 16308953267)) (node (lf 135804116164807) (lf 1130531063107223622) (lf 135804116164807) (lf 135804116164807)) (lf 136905775308983)) (node (node (lf 95667109314694) (lf 139651063988288) (lf 95667109314694) (lf 95667109314694)) (node (lf 1564861) (lf 963870381587300406) (lf 1564861) (lf 1564861)) (node (lf 827427) (lf 1098997065461956616) (lf 827427) (lf 827427)) (lf 14093884496544365527102)) (node (node (lf 1466531) (lf 6641611585233067819048) (lf 1466531) (lf 1466531)) (node (lf 98531217821732469624815622) (lf 9372081006510169096264) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751456828358694338600) (lf 7674593222366639472676) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3391797)) (node (node (lf 1044936279962468516) (lf 819749694476828716) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 114912724082829) (lf 1130534357749841932) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449944145) (lf 1153035866970128452) (lf 7449944145) (lf 7449944145)) (lf 3375473))) (node (node (node (lf 1122313) (lf 107214463942708) (lf 1122313) (lf 1122313)) (node (lf 134702591025317) (lf 963865984212058158) (lf 134702591025317) (lf 134702591025317)) (node (lf 761939) (lf 138005085618292) (lf 761939) (lf 761939)) (lf 206716307144808)) (node (node (lf 10134659219) (lf 1144026463994478659) (lf 10134659219) (lf 10134659219)) (node (lf 8389107765) (lf 100062001217590) (lf 8389107765) (lf 8389107765)) (node (lf 1990819) (lf 9003074034455920082956) (lf 1990819) (lf 1990819)) (lf 17249059064)) (node (node (lf 6641602578041397330052) (lf 819747497601056808) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535120437257) (lf 1144026463994642508) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742795) (lf 1044953871812460580) (lf 7315742795) (lf 7315742795)) (lf 3178821)) (node (node (lf 3020201997) (lf 1144008871808335916) (lf 3020201997) (lf 3020201997)) (node (lf 52232104501263) (lf 1130517865612050452) (lf 52232104501263) (lf 52232104501263)) (node (lf 68727597867123) (lf 9076861042636729712710) (lf 68727597867123) (lf 68727597867123)) (lf 3375485)))) (node (node (node (node (lf 7158066364012550996100) (lf 107213658521640) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049777679) (lf 9372080991117006307372) (lf 61026049777679) (lf 61026049777679)) (node (lf 5704933395) (lf 1130531060959739942) (lf 5704933395) (lf 5704933395)) (node (lf 1135043461982863540) (lf 140753462034542) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 42334217674763) (lf 1116992774085738550) (lf 42334217674763) (lf 42334217674763)) (node (lf 135802102669479) (lf 98962489475124) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389402717) (lf 828752500516749320) (lf 8389402717) (lf 8389402717)) (lf 9445854497302812229816)) (node (node (lf 118209782145171) (lf 138551552344148) (lf 118209782145171) (lf 118209782145171)) (node (lf 17114325175) (lf 5637783616) (lf 17114325175) (lf 17114325175)) (node (lf 16443547845) (lf 140749837598740) (lf 16443547845) (lf 16443547845)) (lf 3457291)) (node (node (lf 127005875298439) (lf 9371864816135868874792) (lf 127005875298439) (lf 127005875298439)) (node (lf 128107132035209) (lf 1135043453861691488) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104127393965) (lf 1044942878038360132) (lf 139104127393965) (lf 139104127393965)) (lf 3490133))) (node (node (node (lf 10000375941) (lf 107213927120940) (lf 10000375941) (lf 10000375941)) (node (lf 385065) (lf 9297978763947629002798) (lf 385065) (lf 385065)) (node (lf 65426781003847) (lf 1130512371275055172) (lf 65426781003847) (lf 65426781003847)) (lf 113039213253971786519593046)) (node (node (lf 11610988677) (lf 6442975267) (lf 11610988677) (lf 11610988677)) (node (lf 136901614280873) (lf 1135006070466052148) (lf 136901614280873) (lf 136901614280873)) (node (lf 778319) (lf 1153029265873731592) (lf 778319) (lf 778319)) (lf 114852565098911132447113276)) (node (node (lf 14832279693) (lf 139646433230915) (lf 14832279693) (lf 14832279693)) (node (lf 97926681115941660810297348) (lf 138546787385408) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577847527) (lf 972886381230080022) (lf 16577847527) (lf 16577847527)) (lf 3522847)) (node (node (lf 7046766601) (lf 783720899605282860) (lf 7046766601) (lf 7046766601)) (node (lf 1679437) (lf 1130538755527983112) (lf 1679437) (lf 1679437)) (node (lf 69826438094895) (lf 1108015263054217324) (lf 69826438094895) (lf 69826438094895)) (lf 3514795))) (node (node (node (lf 4765048839) (lf 963865983540641827) (lf 4765048839) (lf 4765048839)) (node (lf 64324987297813) (lf 918829987938271278) (lf 64324987297813) (lf 64324987297813)) (node (lf 8191327264458147414166) (lf 1130538759688732742) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 140204310323383)) (node (node (lf 1171593) (lf 963880284506996808) (lf 1171593) (lf 1171593)) (node (lf 1564851) (lf 1144014369366474806) (lf 1564851) (lf 1564851)) (node (lf 1925349) (lf 9076861008551869251592) (lf 1925349) (lf 1925349)) (lf 141304358887615)) (node (node (lf 88255274378863047984037892) (lf 783718699374067752) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 963880284776317062) (lf 1135019264605536332) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 136904835899593) (lf 140749837729828) (lf 136904835899593) (lf 136904835899593)) (lf 3408183)) (node (node (lf 1044936279962452104) (lf 7896026213243641315372) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 130306960629957) (lf 1130494775464869902) (lf 130306960629957) (lf 130306960629957)) (node (lf 893033) (lf 140751985475652) (lf 893033) (lf 893033)) (lf 3309941))) (node (node (node (lf 13490004103) (lf 98962489499700) (lf 13490004103) (lf 13490004103)) (node (lf 6936804533563976614036) (lf 1116988373153349678) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 680011) (lf 1130537662458789992) (lf 680011) (lf 680011)) (lf 141303956300009)) (node (node (lf 945853788350218387) (lf 117660831105102) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 16980091061) (lf 9150548930943806783542) (lf 16980091061) (lf 16980091061)) (node (lf 7315726437) (lf 8781325797102559870990) (lf 7315726437) (lf 7315726437)) (lf 3195139)) (node (node (lf 8412526040113556504708) (lf 92364211748904) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119310502125765) (lf 6443139150) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040943819) (lf 9003074047650059616292) (lf 16040943819) (lf 16040943819)) (lf 3293509)) (node (node (lf 130303739125925) (lf 7896125292435443646508) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929465358) (lf 1130537656821645332) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727597867093) (lf 1071975472529522768) (lf 68727597867093) (lf 68727597867093)) (lf 3473789))))) (node (node (node (node (node (lf 1204357) (lf 3408255) (lf 1204357) (lf 1204357)) (node (lf 1062944631225090188) (lf 963864884029276204) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436465225) (lf 1130517865746268182) (lf 5436465225) (lf 5436465225)) (node (lf 68727329169461) (lf 1153049061915164752) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 900812293645844612) (lf 100066497396790) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 9002857885867424645268) (lf 819754092523339828) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056413) (lf 1108015258960576620) (lf 2056413) (lf 2056413)) (lf 141303956283625)) (node (node (lf 12147925125) (lf 138551552344142) (lf 12147925125) (lf 12147925125)) (node (lf 4362592311) (lf 109956397858880) (lf 4362592311) (lf 4362592311)) (node (lf 7315693605) (lf 118759604994062) (lf 7315693605) (lf 7315693605)) (lf 3350935)) (node (node (lf 88859811120682653817520134) (lf 1144006672785080360) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107668906183) (lf 1135024762163740750) (lf 128107668906183) (lf 128107668906183)) (node (lf 68726792478765) (lf 972886382303821862) (lf 68726792478765) (lf 68726792478765)) (lf 3293511))) (node (node (node (lf 4630585349) (lf 963877533915988008) (lf 4630585349) (lf 4630585349)) (node (lf 131403384938639) (lf 810743596075876398) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135158341) (lf 140754334040102) (lf 64327135158341) (lf 64327135158341)) (node (lf 69827109511283) (lf 1153051262549065832) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1207006484530044932) (lf 112161125400640) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 105015642742935) (lf 918833285265195060) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810637) (lf 972868788104249352) (lf 1810637) (lf 1810637)) (lf 1040507)) (node (node (lf 963870385950048390) (lf 117660831187030) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 581699) (lf 139646433083456) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 7674584207470803320854) (lf 7047274567) (lf 7047274567)) (lf 3211535)) (node (node (lf 8486322024707295297670) (lf 9371909852132142661672) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8560262138234951729288) (lf 1130494775062216712) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9298226494919463764140) (lf 1044943977549987910) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3539287))) (node (node (node (lf 13221798021) (lf 107213927219244) (lf 13221798021) (lf 13221798021)) (node (lf 532521) (lf 963865983540789294) (lf 532521) (lf 532521)) (node (lf 119311441748167) (lf 1130534361507938372) (lf 119311441748167) (lf 119311441748167)) (lf 136905775538391)) (node (node (lf 5301723147) (lf 136352529055808) (lf 5301723147) (lf 5301723147)) (node (lf 136351858458792) (lf 1135006070466150452) (lf 136351858458792) (lf 136351858458792)) (node (lf 1585320401457348688) (lf 972891877848776712) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 9445872513900345131196)) (node (node (lf 157236471513102) (lf 1144052856904466556) (lf 157236471513102) (lf 157236471513102)) (node (lf 8412634141899923931268) (lf 109957605867592) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15503777959) (lf 1098997066401480726) (lf 15503777959) (lf 15503777959)) (lf 3326245)) (node (node (lf 128105521160359) (lf 7527082324569524437036) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535388872717) (lf 138001058463756) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407344877742) (lf 7674737355146901635140) (lf 131407344877742) (lf 131407344877742)) (lf 3342691))) (node (node (node (lf 10134610055) (lf 1135002771931029550) (lf 10134610055) (lf 10134610055)) (node (lf 101716973740181) (lf 95663954706478) (lf 101716973740181) (lf 101716973740181)) (node (lf 136903762043081) (lf 1130534362313244752) (lf 136903762043081) (lf 136903762043081)) (lf 9372063017957968232630)) (node (node (lf 1712269) (lf 963882476215304259) (lf 1712269) (lf 1712269)) (node (lf 2056363) (lf 918834385179476022) (lf 2056363) (lf 2056363)) (node (lf 1990887) (lf 118759604977676) (lf 1990887) (lf 1990887)) (lf 9445881521099197104318)) (node (node (lf 125905692598437) (lf 810740296198815784) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535120453701) (lf 1135019264605585484) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117020816129425576) (lf 972891879727824932) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3350935)) (node (node (lf 11745452171) (lf 918828887084367916) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898132620) (lf 1130531059349127182) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7986913395) (lf 1153035867104346182) (lf 7986913395) (lf 7986913395)) (lf 3342711)))) (node (node (node (node (lf 1335431) (lf 13086867491) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 963864884700430380) (lf 1433647) (lf 1433647)) (node (lf 6510223437) (lf 1130517866685792292) (lf 6510223437) (lf 6510223437)) (node (lf 139104664576181) (lf 1153052360450097232) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9597722763) (lf 107214598160438) (lf 9597722763) (lf 9597722763)) (node (lf 65424633159703) (lf 7896026217641687826484) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728715) (lf 1130538762373087342) (lf 1728715) (lf 1728715)) (lf 136905641238713)) (node (node (lf 188423) (lf 10939531348) (lf 188423) (lf 188423)) (node (lf 4228309039) (lf 112155421147200) (lf 4228309039) (lf 4228309039)) (node (lf 15906709733) (lf 140751985033230) (lf 15906709733) (lf 15906709733)) (lf 3547567)) (node (node (lf 127005338443943) (lf 9150485872852442087464) (lf 127005338443943) (lf 127005338443943)) (node (lf 128107132035269) (lf 139646433230926) (lf 128107132035269) (lf 128107132035269)) (node (lf 68726792233005) (lf 1062968270456193062) (lf 68726792233005) (lf 68726792233005)) (lf 3457357))) (node (node (node (lf 2483200005) (lf 810742501865848876) (lf 2483200005) (lf 2483200005)) (node (lf 1071952929991475342) (lf 9371756733043346669614) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327135043605) (lf 16846094520) (lf 64327135043605) (lf 64327135043605)) (node (lf 69827109511223) (lf 1153056760375722092) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 13758472331) (lf 13086867520) (lf 13758472331) (lf 13758472331)) (node (lf 9076653869361651925142) (lf 9150503893848021368884) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338127) (lf 1044936277747367944) (lf 6510338127) (lf 6510338127)) (lf 2056435)) (node (node (lf 153933104447496) (lf 136350381572192) (lf 153933104447496) (lf 153933104447496)) (node (lf 1630403) (lf 138546787287104) (lf 1630403) (lf 1630403)) (node (lf 7986798663) (lf 936849887629803542) (lf 7986798663) (lf 7986798663)) (lf 3408153)) (node (node (lf 57727112241189) (lf 6641611587432091074604) (lf 57727112241189) (lf 57727112241189)) (node (lf 7181279307) (lf 1130517864806744072) (lf 7181279307) (lf 7181279307)) (node (lf 7449960527) (lf 1062963873617641552) (lf 7449960527) (lf 7449960527)) (lf 3539291))) (node (node (node (lf 2617319431) (lf 1144008871808360492) (lf 2617319431) (lf 2617319431)) (node (lf 12148170899) (lf 1144009971319963694) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415303) (lf 140754334285892) (lf 135804250415303) (lf 135804250415303)) (lf 140204444672183)) (node (node (lf 9961593105863866925062) (lf 138551552344128) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 516147) (lf 918834384642506806) (lf 516147) (lf 516147)) (node (lf 193520556802128) (lf 1044953869933412360) (lf 193520556802128) (lf 193520556802128)) (lf 2089087)) (node (node (lf 1351843) (lf 7527046293573482151976) (lf 1351843) (lf 1351843)) (node (lf 47834058006599) (lf 1135017065582428232) (lf 47834058006599) (lf 47834058006599)) (node (lf 8121032777) (lf 9076861016248450646038) (lf 8121032777) (lf 8121032777)) (lf 3260711)) (node (node (lf 128104447385737) (lf 810742497369554988) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344827939109294114947084) (lf 138003205947404) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976937) (lf 972891881875308612) (lf 7449976937) (lf 7449976937)) (lf 3342697))) (node (node (node (lf 13355901063) (lf 98966985769012) (lf 13355901063) (lf 13355901063)) (node (lf 103916265447573) (lf 95663954755630) (lf 103916265447573) (lf 103916265447573)) (node (lf 136354006221000) (lf 138004280311912) (lf 136354006221000) (lf 136354006221000)) (lf 2039929)) (node (node (lf 3422724115) (lf 112163273048140) (lf 3422724115) (lf 3422724115)) (node (lf 4362575917) (lf 9298077847537477845046) (lf 4362575917) (lf 4362575917)) (node (lf 1925315) (lf 1062968268711362572) (lf 1925315) (lf 1925315)) (lf 141304291885304)) (node (node (lf 125906229502117) (lf 819747495453573160) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453641) (lf 9371909871923351961676) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117020815994978472) (lf 9002947946860493013028) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3506497)) (node (node (lf 3020251173) (lf 94564442964012) (lf 3020251173) (lf 3020251173)) (node (lf 44535523106831) (lf 138001058529300) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577880243) (lf 1098997069622706246) (lf 16577880243) (lf 16577880243)) (lf 3539321)))) (node (node (node (node (lf 1597579) (lf 774711505823563816) (lf 1597579) (lf 1597579)) (node (lf 7449468967) (lf 1116987273641721900) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 1130512369261789222) (lf 1728595) (lf 1728595)) (node (lf 139104664461493) (lf 1099008065946943596) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13624500363) (lf 100066497658934) (lf 13624500363) (lf 13624500363)) (node (lf 105015777091751) (lf 98961281515572) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810525) (lf 972855593964519432) (lf 1810525) (lf 1810525)) (lf 141303956054201)) (node (node (lf 3691175955) (lf 136352529055828) (lf 3691175955) (lf 3691175955)) (node (lf 8523341871) (lf 1117004865827602496) (lf 8523341871) (lf 8523341871)) (node (lf 16443613413) (lf 1153056754067488782) (lf 16443613413) (lf 16443613413)) (lf 3227913)) (node (node (lf 100617059360903) (lf 918826689403387944) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595131529) (lf 138546787385428) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127590605) (lf 891820490707484740) (lf 139104127590605) (lf 139104127590605)) (lf 3391829))) (node (node (node (lf 10000343173) (lf 918841537910636588) (lf 10000343173) (lf 10000343173)) (node (lf 4362461229) (lf 7896026214343152943150) (lf 4362461229) (lf 4362461229)) (node (lf 12544308434414017740820) (lf 138005085356148) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 69826975260727)) (node (node (lf 1417357) (lf 117653516058659) (lf 1417357) (lf 1417357)) (node (lf 101717107974313) (lf 1144013269854961716) (lf 101717107974313) (lf 101717107974313)) (node (lf 8523604055) (lf 7674728314962298044424) (lf 8523604055) (lf 8523604055)) (lf 14020088513050675347516)) (node (node (lf 1220749) (lf 138546787385411) (lf 1220749) (lf 1220749)) (node (lf 46734412161093) (lf 1135024762163740736) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577798375) (lf 1071957876451164182) (lf 16577798375) (lf 16577798375)) (lf 3440927)) (node (node (lf 2751766537) (lf 783720898397323308) (lf 2751766537) (lf 2751766537)) (node (lf 15772262603) (lf 1130533257969762312) (lf 15772262603) (lf 15772262603)) (node (lf 7449731119) (lf 135254427238518) (lf 7449731119) (lf 7449731119)) (lf 3440993))) (node (node (node (lf 4764852231) (lf 918829992434565166) (lf 4764852231) (lf 4764852231)) (node (lf 8929043885775664726162) (lf 918829986730311726) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804653068487) (lf 1130533262130511942) (lf 135804653068487) (lf 135804653068487)) (lf 140204310421719)) (node (node (lf 9597722761) (lf 918844288233209928) (lf 9597722761) (lf 9597722761)) (node (lf 1548467) (lf 100062001102902) (lf 1548467) (lf 1548467)) (node (lf 843843) (lf 1108004264716713992) (lf 843843) (lf 843843)) (lf 141304358953199)) (node (node (lf 1351717) (lf 6715398561528040243240) (lf 1351717) (lf 1351717)) (node (lf 127008023060679) (lf 112155823816780) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835915977) (lf 972868789983297572) (lf 136904835915977) (lf 136904835915977)) (lf 3424565)) (node (node (lf 1044928033423917192) (lf 7527091331768779194412) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130305886871749) (lf 1130537656284774412) (lf 130305886871749) (lf 130305886871749)) (node (lf 909417) (lf 1044953873959944260) (lf 909417) (lf 909417)) (lf 3441009))) (node (node (node (lf 4899282953) (lf 98966985932852) (lf 4899282953) (lf 4899282953)) (node (lf 134702591025301) (lf 9150548926545760272430) (lf 134702591025301) (lf 134702591025301)) (node (lf 761931) (lf 17181925592) (lf 761931) (lf 761931)) (lf 141303956300021)) (node (node (lf 12013707411) (lf 1144026468625399884) (lf 12013707411) (lf 12013707411)) (node (lf 8389107757) (lf 963870381587464246) (lf 8389107757) (lf 8389107757)) (node (lf 1597603) (lf 9076861010750892507148) (lf 1597603) (lf 1597603)) (lf 17249042680)) (node (node (lf 8412526040113757855906) (lf 9297978760649094119464) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729259970569) (lf 9298276018015710412876) (lf 57729259970569) (lf 57729259970569)) (node (lf 109412288176133265261412394) (lf 1062968270321975332) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3195205)) (node (node (lf 7315234853) (lf 7527172396562072010796) (lf 7315234853) (lf 7315234853)) (node (lf 61028197523471) (lf 138003206012948) (lf 61028197523471) (lf 61028197523471)) (node (lf 66528306159701) (lf 1153051260267364422) (lf 66528306159701) (lf 66528306159701)) (lf 3391869)))) (node (node (node (node (lf 1089541) (lf 900827139132686376) (lf 1089541) (lf 1089541)) (node (lf 96218744414351) (lf 6715425586424339398702) (lf 96218744414351) (lf 96218744414351)) (node (lf 7718232147) (lf 1130533259983028262) (lf 7718232147) (lf 7718232147)) (node (lf 1117027414004498612) (lf 140753864687732) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 42334217674757) (lf 1135007172595253302) (lf 42334217674757) (lf 42334217674757)) (node (lf 135802102669463) (lf 1116991671687970868) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241820749) (lf 7674584199774221926408) (lf 6241820749) (lf 6241820749)) (lf 9187586568371679461560)) (node (node (lf 118209782145159) (lf 139648916504660) (lf 118209782145159) (lf 118209782145159)) (node (lf 17114325167) (lf 117653516173376) (lf 17114325167) (lf 17114325167)) (node (lf 16443547813) (lf 1062968269248233492) (lf 16443547813) (lf 16443547813)) (lf 3178765)) (node (node (lf 6715398561535624495238) (lf 92365419872296) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 128107668906121) (lf 1144052852273938528) (lf 128107668906121) (lf 128107668906121)) (node (lf 1135037413930598604) (lf 1062957276547874884) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3539285))) (node (node (node (lf 11074117765) (lf 963864884028997667) (lf 11074117765) (lf 11074117765)) (node (lf 532527) (lf 9371765740242601426990) (lf 532527) (lf 532527)) (node (lf 65427317907527) (lf 1130517868833275972) (lf 65427317907527) (lf 65427317907527)) (lf 113039213253971786519593014)) (node (node (lf 13758472325) (lf 10939531328) (lf 13758472325) (lf 13758472325)) (node (lf 101717040857256) (lf 1144013269855010868) (lf 101717040857256) (lf 101717040857256)) (node (lf 1040479) (lf 7674737322161552801800) (lf 1040479) (lf 1040479)) (lf 141304224719085)) (node (node (lf 120958896734348) (lf 139651063988320) (lf 120958896734348) (lf 120958896734348)) (node (lf 97926681115943859833552900) (lf 139646433230912) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911047) (lf 972891878788300822) (lf 16040911047) (lf 16040911047)) (lf 3178789)) (node (node (lf 101716168335525) (lf 9297942734051098345516) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535388921869) (lf 140754333794312) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203773485231) (lf 140753327554668) (lf 140203773485231) (lf 140203773485231)) (lf 3539297))) (node (node (node (lf 9597689991) (lf 95668451147822) (lf 9597689991) (lf 9597689991)) (node (lf 11363464594523139899412) (lf 9298077843139431333934) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 9076798002144061571222) (lf 140754334302278) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 140204310192311)) (node (node (lf 14026924169) (lf 1135017070347386952) (lf 14026924169) (lf 14026924169)) (node (lf 1564843) (lf 900819987475267638) (lf 1564843) (lf 1564843)) (node (lf 1990885) (lf 1153051256106614792) (lf 1990885) (lf 1990885)) (lf 140204310388959)) (node (node (lf 88255274414891845003001860) (lf 7895990182247599030312) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1035937878814244998) (lf 1144026463994495052) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136904835899561) (lf 7674728330355460833316) (lf 136904835899561) (lf 136904835899561)) (lf 3424567)) (node (node (lf 3154485291) (lf 819749696624312364) (lf 3154485291) (lf 3154485291)) (node (lf 130305886822541) (lf 138001058480142) (lf 130305886822541) (lf 130305886822541)) (node (lf 893009) (lf 9076861041537218084932) (lf 893009) (lf 893009)) (lf 3211639))) (node (node (node (lf 11342520453) (lf 107214464090164) (lf 11342520453) (lf 11342520453)) (node (lf 9002857885867424759972) (lf 1135002771931267118) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12765696389844770111562) (lf 1130538761970434152) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 141303956299993)) (node (node (lf 1220629) (lf 10939531342) (lf 1220629) (lf 1220629)) (node (lf 1548461) (lf 9298122883533751631926) (lf 1548461) (lf 1548461)) (node (lf 7852597349) (lf 1153003977508569102) (lf 7852597349) (lf 7852597349)) (lf 3219847)) (node (node (lf 1368103) (lf 92364614402088) (lf 1368103) (lf 1368103)) (node (lf 128106595147973) (lf 138546787287118) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943787) (lf 9076861023945032040484) (lf 16040943787) (lf 16040943787)) (lf 3342661)) (node (node (lf 130304812884133) (lf 918828888426643500) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712209) (lf 140754333892628) (lf 1712209) (lf 1712209)) (node (lf 68727597867061) (lf 1108004269548552272) (lf 68727597867061) (lf 68727597867061)) (lf 3506557))))))
set_option maxRecDepth 524288 in
private def p26490 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x144c1a44f6f8d2a35ca7b6c1e905d13dae1bf835e9dfb3bf43bb4f69829a14c414781869ecf14e4197838706bd3d4e6b58d691ac63d4c6b34f5b808a3d6a7b2c14d0a66061a7abc53b1d8512262448d6c9ea701447ae80790e361d9c3c483271ea635547ab8d711e6e349c29d8f639d8635627abc0511eba01e438d87671ea635543c486811eae0a746ac4f578a7635cc7ab8f630a5635b436b8e669ec70c9c1aa843b0cce1b5c2e98d6c9ea701447ae80790e321ec43a8871b0ece1e24193814d0a663d4c6b88f37030e349c1448533064e1c6c3b3878906aa3d8621d81249ea714cc0a680510d023d7c38c8f530f620a243a881869ebf01e47aec01f004e357c19685131eb70e4c1a44f538a6e3d4a7acc21503093d5e19386691e2210ec6b6852b06a93d56193814d0a66061c1aa8289087619a27a9c533029a0c9c38a871b0e321fcc3b387b10f861e243a88355030a10ec107866909da17942e384d90ae635b27a8c66f08a611ba7a7c11506a93d3619e8e7b0f053d2e001800d1e9309dc0844f478f621d427a2c6971ae5113629e86d7089a3c427a1c027067513f627e8554889b13b42e64449889a112424a4f41842e0612244c6d71ae5118e33285bf09f11186230848908c53a460388e909e7f14747794e45865a391279ec28f1e493cee1b2837d0aaa14046af4f39804a00846724f378a5e11041aa4f358f621c621b0c061010d0ace2a1806506c10ac615882dd05653cce288868d0ad53cc6288868f0ad53cbe029808900013c960a68f249e5b083c2e447e18e9a1ca63f087289e5711441b04f29800e000c0904f278006048a792c52900b2061a33dc5e90cf619a21adc32f06b50a1e035835e85070a1c16b82829e471a9c25883190da63c8671c81449cf301c473c47df889e0d6a31ec4d90c7a1f0c3f987de93a30e3c28985648c47188c55082f71389188e17882ed05de2742094c48709020c74372412582520034092461d8c9e3afa2d4c62309be18722d2c5a909ba169278fc5270aa93c76290817c9e37147430d4f1986360aaa78bc0f502453c5607a81089e2703d4047801c8cd71ab435586f08ccf199c273866a8ebf1fac3af4f118a7a1b5c3324f0f82a6078c00e4efb80a23bea786c20f0b8d3c2e2998f09864e0d4a783c32700ba0d52782c24d05d13c0e0a8854109f13c062e587129df30dbc77c4eff838a150403181a28e8301e43a08efd8fe61c5277ccef11df201e277dc32706a601e43c08ef98fe21c4a77bc37906da2eb277ac4310ff61e663f587989de70cb41ca803b069117b627c86af0bda1252778c327029a1d243c081870c660d523fbc3930ac91fa629a85668e131fdc38487b509911c2e38587e89ddf127435a4eed864a0cea775c73f1dd31fc43c0415d8296057235bc6a50d6d3b9e35282f50d6d3b9629a85649dc70c94280837306753b8639187429dbf1ab4260865f0dc93b76188811102893b6e18a80cd028d3b6617b858f0d750f463dd87bd0edd0f361e6847707a13b5e24c84c49dab1114769c7a50e6d1b2e25286ca9da31aac36486cb0bd2145c27c4ecf829e00e428f8275039605ea37fc04506891bf600086ff0df93b362be83ba9d97132c36a8ec990061eca398c7eb0e613b1e18f86e89d8b14540e185689d87054414d81c703493b06281815c9d430cbc7504ebf863a1b8a75ec25505d13aee12682ac9d730114084436388a20d8a75bc01302453ad63f887c89d6703d409346e98d5a1ba2753c32f1d4d3ac61bf8ea28fbb078410147038e061f72757cbe909293ab62908047068d3aae3d8877c9d531fcc3a04ea788a20e041ae4ea587063a8e29c8e9a9d4311441c083609d3f03dc1744747808609ec08447078e0e1d1a74ec32f06b93a6e197835e9d331afc37b4e978a7e151c1164e91865e3a42135c26b0a3e17ac3104e8d896612f450447339d1a1cca74ac5ab04610fee1fd88098e1a1ce235ac6a50d691e4e40487929d2715e42e14e918a8e0d7a0d3c151034d3a3e07a81209d1b20143d94e8b89da186a744c1e104613a1e19783629d0b39dc2654e83865e151c1b14e8182a2151c0d34e7f8dd62cf23c8c7790e471f843914759900a1e42387c70f0eb139f635586ca9cf71fcc3bb4e798a8e06923d0c8050f411c3638687929cef39043da47a58e161e8a3b0c7a50f7a1d8273ac77d0f621d12739c4a507d11b8e35686e29ce31ddc3f987ca9cdf17fc17a86b89cdb15e42d04e6b8eae1fac3fd4e6983c208b22b7c5370ac915b62b684db0add399e27384ed0b85399626d84dd0b85398e2c18e589cc314f433247d98e1a1f6272fc8030fe9397615a82e30469396e0a9815505d138d635384bb061a16cc71a83209cb307841044e359c6a1b5272bc6ab060216743664e559c8e0c82729c16305f2080a728c76b0eab1fe43aa4e4f86620ccc24a4e4d88321112725c24d1c93078417c82e89c8f39043b54e458a3a0d223e0c73f0b971fc43a445c98b9213942e547718e1e1dc237dc6fb0f821362404c7db1011390e07a801c9c831fe43fb4e3b8d4e38ea71fc7691c7b20143994e3b897a16cc18c86d5028e38e6405873b8f7a1cea401c80510051c4640188090e221c343fa87930d7611dc1fe4e3785f2081271ac803100a1da2719c409095e132a718c4b306160512267c3b707c1133626784730999) (q (ReplayFast.packedGroup 6 0x1c644c78f911e751c6615486711eed11b66b38d591d32327c15481bd0e32349c03780f5024e0a2414d829f1aaa35c40a68529009e061c3a587530fe61d9c3bb87cf08da3d0e15481bd06fa3de46af83bd064a14047a14719855201347418d550e3214fc2eb8d6c8e330aa40de8f890e3201e27c8cf9106fa357a38cc2a90a521c643d887511e723e627cbc37d1d353e2e027804d1aaa349c73cc29b1cf13ce60358e869d33359c64f82a9037a358c1b88f8b1ab21a143488d711ade3e5c3e687b10e323a6402883270d0a35c41548371037a1a446b78f970f921fc43c08f371a4e149c1aa843b0f9a1ec438c874901ea3e446af804502120ae479c81271aaa019c7cccf591a013e2e64f8d6300a20aa41b88527064e0d8c0de8f8b1aaa3564235843b06aa1e1c3d887511e963d927cbc4ff0ce23c7a7c5c3631ab23e2c6938f9585360b127a9c5451ea53e4e15485dd0bae35ac6b98d6d0af21b5c2e143638552152c0ee8f4506c53ce61548525064e0dc402883551e6e10ec693806d024e03d474ccf931a310d8e154854b03ae3a64693806d1e720cbc2a383629e730aa42a581dd1d32349c0eb806d02a2327c0de8c0f1ac60c9c293837100a211c41d2832d1f2a10ec1aa87810fe21c4c7c98d1901ea011400e80791e7204f404884489f2b0a6c0924f9380a20aa41b881bd004601e27a8cf511ae13a66154854b03ae327c0de804d1f1601c42a38e9b06ca0df46af8e83089e35c42928f911e7619c42ee8d731ade3a646b54f91804e0aa40de8f8f8f9a3e363d8871900f13a0e0388e829f17327c0968d19009a0aa40de8d63064e149c1b8846b08760d543c087f10e2601e47c4c1371e7139c67388f1e9ef30aa42928f3b0ce217742eb8d731ade35ac6b68f718a2e15e435f859e9e571d4c26c87670f8d3b2e0378f2a86bf0cbc1b2835e9ad312c476542a99ad23de415446098a1210bc30442a98552359a392c7f10e490aa61548f6f86ca11c27afc14d1eca0614144820f02423d7600980d48b7704b46934387806e021a154cd69055216ec0358d0100ca327c0388d55009200446b383870a7206c47af87190f621d447ac85310fbe35c22ddc2a91ad2358c6ac85bb1ede359c0318d5500be340410a80490a6605340e8839f1ee206247a5c28905893bce7798d5e8b7735a41548d631e9635542998c9f1eba019c680804903623d643a487f10e2616ec03c4f59829a06c47ac4f5d993e349c6b38f5d1e96358c6aa8049036201e429983270e361c643b387b10f121d441aa81151ec93d2e64f8d6700da349c6ac81c71ac6012434c812d1a323d2c1628d6f0d320a2414e8d710bce3e1436786f51ae53e1e2878f808ae314ac1fb8f08871713b42e342a98552327c6b48571065e14e41c5835e9f07054473c4f7f8fc2033a3f3c6410fce1d4a7a6c655056115c66b48f791ac60aa464f8d691ab23dfc7a68d271ace3d5c6aa81d1010e14cc02e814d1e5203741448d01042a15c40c44f4d9e9a3dfe1cf8d669eef35bc13b82c69e9b016c0e88327010e002400f803b006e00d46af8d1919ca03b406e8d011eee355429d81a50ad63cc414e84fb1ade35c42178f4d1e6d3dde299805d029a0c9c10a8f2f0e0a1c043b387b10f121d441aa811b03113dce19683489ee314cc02e85708f0b3c24394c0cf0e521e127b5c4dd0b8d3d9e247848b08b53d8e171822a9eab03746804f4785b208aa137c29f0589099e137826705d13cae29c832f070e3caa3fbc327051e3cdc7b286459e8e1e1a2b8c3271ece1d4a154cd690ae23de41548f73055206a427d84d58a76159a154cf790551134e32284f8855313542688f6b09a60aa47b584d30a723dda154cd55009e3dc2151c2a305520ba2269c4d509a2358c02884d30a7614d46aa8d6d1ace3d7403c87190f621d447a044d39ac61fdc6b380511ed63d7403c84d31eaa3552269cd7100a2134c7ae80790e361d9c3c48f371ec6349a3fbcd630fee359a7aac4d509a21c643d88751030a083c7c147f780a213ec7ae80790e361c643b387b10f121d447bf8d551eaa17a46b785090fee357a7b5cd6b0a0a357c1968f870a723daa7c3cd631ad614146af84d309a2359c0288f5d072601e438d8f678ece1e241aa8ec3887611b22b8cd690ae23de476147e78ece1f9a761cec31ece14ec7b947c38fe61f0c26c4f858a5e0c9c79b84410f0e190c3d887e49ecf143c0d485668efb05440d247038e061df2761cd671ece358c6b581a91ab23b0c7b9c1b11aa93b0e028832702a214ec76181a51a4e0a746b88f370f061fcc3bb8d67064e3d740968d191ee6357c7adc5131eb53dce19d83c9026e33922b8cd691ee615c27b8cf710e321ec43a88185041e14e47c1c2170bca35b27c0c5790b453dfe0a88d59038e3d4e14e81a48c730c94013833c8ae335a47a98d551ef215c22f2c5790b8d15c66b185710b773d746b345718a660534028832700f23bec38a871b0e321fcc3b387b10f861e243a883551eca061410785e51ae218e426c85710b7635b47bec5350b8d1796299814d030a083c19385e49ef710ec14481269ea735a47a98f799ede35627a9cd690a763d4c7bbc50f1eee35627adc32d1eb5179629b8f5509da179426c85bb0b8e35b27bbc1c70acd3dd62298eb29ea735a47a98f739ece359a7b8c32f00f2007c0138d5f06fe) (ReplayFast.packedGroup 6 0x14840bc4c0f856638a2242c033181e057a1f5c529036a06120efc7150e263aa42e5815f02ba06142dd82f304b6077c18786f90eba0a4a1f2c3e5090a0faa778c53300ba085c1f687d29ce3140473887f69dcb089c771c541034d1f4611387d09dbf182c27c477b8f161dea76dc7b309913b6639080a29d9b19bc235472989921c743da457180ae15c410c87289d8b07a427c4ec189ca167a75ac10d0df91e462828089005a07e405287911dd91c9e10a8055011200b41e380cf0e4e39ec3908eed014a13441218d709d5b143c2b34ea7863a0ba2750c5190b3d3a4e0308f169d0314fc74347eb80aa1faa3fbc02d0fed39be28487ce9cbb044c4c64e57842a06123e3c533042a1f1a6b9c66f08dd35c610a87da9adf14dc341856a9adb299408d8a349ad7019474e4d67877202626b1c31b1cb9357e17182b49aab0f1c7764d018ed20c82402c055042a14a40c246458c8a349a3fcc3ef042a022429987da8fef0f1c77147d38fa634023f9c519068d1fc6054801c8fd7355429982150fa51f8e7328ee48fc314d474947db819e1f840c247d38f121d4c0c247d18a82068a3e3cf7f03111f1614481248f7b14c477c47118d4a1c42231c53d08c51eee02d8f8484df0cb413747b1809e3d623d7c05d0fed1eb61938f368f57052c76047a98d4a3b6235ec6a50d7905860a5816082bf052c0af4339864a0ce219fc325067d06260a68188830305340c04355864e0d520c2c14d0309060e0a681828da31a9c36846d38d4e1b4a3b9c6a51cdd1ae635286b88d771a9435d46d58d4e1b5239ec7730e791e763de87ba8ecf1ef43ce47058ece1c1238dc7670e350ed63d883b48e031ec438047878f621e1a046c7db01191e3e3ed878e8eaf1fac3ab45778ff215da38ec7f90e391be63fc86f88f1b1fe43c6472b900a1caa079c80501e51d6e402875a8f171f4c3f147218fe61c82000c7f1000115de3e8857689b31f1c26c47658f8a136223fc7af08fd1d8e3d6847e8e571ea423f471d8f5611fa1dac78b07690b4e3b282d28df31d8c16940f38e5603ca046c71d0119000637c80008e031c0400047058e0a00026acc4ed0b413556299805d07de3c222b8c0570ae1349e02e8f64850f0cbc1434d19829e3c72680c05d1e1533961988ecc8d971aac36547a3897a3b6a37fc32d0dfd1e060378ea68eef01bc75047498a763b122f8c6af0be107ae0a981ea8dc31ab437046e58d5a1b92373c6ad0dcd068e0a881a2834305440d043bb86620eea0bec14f02f905ee0a7817a82ef053c0bb4179829e05e20cfc151033d0d16196834486970cb41a545818d621602364c6ab0d911b1e35586c68d8b1aac362425782aa095a0bac14f02e91b3635586cc868f0cb41a34343865a0d0a38cc06d1ead154e18e8ede86bb01c47404349865a3ab2154c4a51cad09be1ed8346841b0b8c16f82ac805309bc6b1802900ae0832137c26f05520e246b342a9865e09bc154806106ba11446b3420d8eee3402103c20705b20832154c26f0552018c6b38553069200a22a9c26f1ace0aa40318d2700b6358c1a4c54707123a6a154cd271aaa359c02c802904de0aa42eb83491ad911360328e9a86930e2419dc065056714fc74d41a587120cbc22782b2805309bc1548d63069200a40d2836506d2359c6af8f3f1ade19c47a841a59ace00a41a48d591e8634643d182a91ac6149c193826f034a35c43388d731ade3cfc6af8031089a35540d985d71de235b43f88775067617741de8f711ad512262bc859e889b00a41a48d5904de19bc0e28f94834b356401483490cde0aa4229829f0cce175c2444029869219bc1548d630a4e0c9c1378d270e3234640768d591ace06941b485531abe3cfc6b786711ae235cc74c8d55029a03740718d0119ca00a479787010f621d4422641a59a4e359c6ac874903491c661a4866f0e320d942388d668e33349c38c8d550e93358c15481b30fee3d146b8471986923564337826f038a3a6438c8d708d87149c7a08eb51e3d0d266b382a904de358c36183691abe00ec1968365069214642ee8d6a8d8709bc3d186c3029a0aa46b1852703663c7c3e487f10e92061410a8f54830f053429383271e3e1f243f887490f023d3c0c34e4b8636392a607c25902111b0e6ac8d67034b35546b9869704de071403181510552303c2ee85d71ad635b477f8541044208940d2829505d21b0c37b444d85523c94144844c9d33018c0e28e989e8b175c6b6853d1f251d4e3b387529e8709bc01b82a900c203d47a48d6f0ce235c414f8f749e83053419387490f02061c7bd83549de70a5417447a384de0aa427d85011de511360a68185041e085c2268d6c8eef0374137442d80760e541b0442985123d821a9c4c11d8d0cf601883270e961d4c3f987670eee1e2419d833d06aa0d4c2168429096a0eb423f87a308893cee1d58e9a9d3305447a947df8a861f7a73cc0711d35327e3da87978ff21e5a3e7c325067916ee0a6818688db054473c426f9ace09bc7a28d5886c705347a0426f9ace3dbc74c8d67193e11b468c826f08a216ea137cc9f1ace0d8c74c846d1a32356479d8023055206f40968d2708de09bc6b887cf00f13cee0278f8b02a235523e7c7150e361fcc3b387770f9e3d0a3d1c7a30fd61eb2236ce991ace0d8c64f82a9037a3564236844f08a235c46938525009a))) (q (ReplayFast.packedGroup 6 0x386429986991cae1d4479a807906de0dac70589d11bbd1c660e68515019e14d41cd8cdd004608946c98d11009606c47a28df51c3214cc34c87b10ad61d441b28f8c844b0e6c66e82251c4a36f438c8d4f085a08947128dbd073633747a58d7f036e1c927a5c0431f351c961128e251b7a071c7ce839b19ba344402587250e8a3cd403c83650ada1a6470c4725819e08947128dbd0e4a38ac2858eff9ec23eaa242cddf0a1a1212392c511038e1a3c3f442258e4a033c2a08eff073633747a58725019e15041128eff80da1df414d8dbc9cf3010c13c82ff02e9089673c872507363374688804b1a9e08947d08fa9003e00940138d7f1dfe377a7d4c39b19ba34440258e79037a01e438a8ea91f5235fc7d38fab826e33da7d4ce7907363374688804b0e4a353c1128fa1019e1504021817502120bfc00681a3026e39627d0ce2b09fe0e6c66e81bd04b23eac38a8ea91f52057c7d04fa987363ea466e4fab8736337403c8fa9804a3e863fc8d7e9cf3033c2a0839b1cf23372112c22504ee36f2112cd110e4a35cc6bf8fa1044a04227d0c39b19ba06f401e804519ee377c7d383770e8a3cd479b4d738086147c13d817a844b1c940678541001a03dc0d1877d044a0abc13b82c70d1638ba392c0cf0a8235cc6fa80710e4a3a6c1c08e188e4b0e6c66e87251bbe009c06785411ae637d4038835f0a02344402581bd00f21c5473d8eed077a152c6448e0b078e33dc7438e9b19ca0eac22384511a9e04b409e8d228e4b033c2a08d730e4a37d2607cc0f0bc20dec7054ecd86fa3dca6b9c39b19ba38647668ddf1f42149c1cd8cdd06e206f46888efb07de382c1c68d7309f6140c7148d7e9ae70e6c66e83710a4e344402581bd00f21c4c774835508763bec1f78e0b071a3cd43e68d731e3d3b3670c8527073633741b881bd1a22012c013850100f21c4c79a8ee90f9a0d5478f843b1d991c9603887249f4300947d04fa78a063d827d2c521008e0d2a7d0c7c71afd33960488ce49f2f19bc1634f958afe07aa7b7c39b19ba0d941b58f6f0ad139e61b283711cf237d27b2c4ed09ba187a79bc0211d4b012c03c4ea381ea09cc084446d837e11b2714c0471ee5112e03c87151d523d82223c44b088e12524a6c727073601e466e40cf9c52033c2eb8e248f8f06fc6de47259f2e38621c7c34b017605f2067c0cf073633743928df5071e0fb61b78ea2871f38a43928df50a560e6c66e80510e4e0fb46ef85130f8e364c10b8ef1030a382c3a8838f1e6a09bc03c802119ed1f1e1f68ddf1c521c946fa852b073633740678727191201a47528d7f129a00943e38e0a9d4b011c752494d8a260e3c1378cf71afe081c0fa894d1e3b071c6de4eb1808a3912137c04104dd0fb671487251bea14ac1cd8cdd019e1c9c0138efb07da3a8e0708e0a8e4b0e6c66e87251aab01340278f371a9d1c967b280cf0706382c035839b19ba355439280271d62377a6aac39b19ba0dd47d047259c52033c1c18e0b00d61c9c1cd8cdd00f21c543898e7b0b960d8c6c98d550e4a33da6aacea3008601146bf8d551bbd3a8e6448ea306fe377c6aa8d7f1d4b070c78e43638a5a0d8a392c0d9019f38a41cd8cdd1a22012c10c8fa50b961c947ca8d931d4a033c0448cf7026e34446de839b19ba38a47d285cb1f2a364c38c8f4a9d4b0fc41fb8e0b1bea01c47524fa59b7a3e741cd8cdd00961c9c389807906ca38647d1c69908e13e866ef8f9f9eb638627cec39b19ba007c01280231afe348c7cdc1cd0a2a3e66139817a9f2b14b43d84f938a221a1c2b24f9180de3a8a1c1c539070535562868d549f171a3c7154f898a5600843e34581876e16027c2c24d055d3dfe7158f798a1210bc7bbc7cf1eeb1dfc38d80789ee3144c7b94f6f8a26377a7b2cf451a453c0678081848f8f0fb477d47278e4e1f1c712839b19ba06c40db8d931b7a35fc38c80431e9710b46a7438387060a1a7a2c39b19ba04b46a78ecb1c313d061cd812d19b9253e0968d4e8ff30e6c66e812d1b7a09cc69147c7873606f466e47278736337439381b71afd1c9e1cd8cdd1b7a1c9c0d88d928e4f06a41cd8cdd037a389428a871902f6353c139842d825a348a1cdc0e3085a06a46de81c51b260e6c6a7805903a2389429481cb1afe33dc01581f50f561cfc2e58e571ec910b67a28cf71c321c9c3e387f9085a021a3fcc72719ee00ec01c8ddf1afe081c0fa894e8f8f0124032806300be37d46c987f91a211c9e67b8e191b7a1c9c01d8395010e0124032806300be37d46c98d1107de06cc0448e250f8e1a647a5472799ee0e6c6a78ddf064a00b41e38f4101ba344404480531ede01940318df51b260d9c1f787269edf0e6c6a78cf7070e021c691803901da35fc0a581f500021c7c0524f419c3210b61cf8f4087373864216839b073e382c7a0c5e11c4910b667b8e191ede10b46ef8361007235fc1038f4103ea3d144a7c3ff078e0f944a74f6f9b7a06a40e581d1038a35fc7128d930a063d8439f85cb100a3d9668880df1e5d3d8601581f502b93d6628f817a9eaf093418d82ae9eab120422f4f5389b63a6a7a8c039010d3d3e17c8e589e9314540bc4f4581d2382a7a1c05d0a660d8a7a0c1b90356389479bcd930e3236f2607c5d7181d3cbe2f08e0a9e3b14ec28a8f0b8efa068c0bd8e4b02f13bfe290817a9df3) (q (ReplayFast.packedGroup 6 0x3dc2132c38f06be09920efc21b06be033c0258187045237d406c801f01f61c9c1cd8cdd190e0e3c6de81c71b2614cc7a083ed03be01e21f6cdbd0436061c067801f0a6a13ec2858f8b0ac90e3e067804b030e08a46fa839b07da337210dc01f043603ea1bec0671c850d7e00f8f9d1b79061e00f81870726386219ec5330309099606c894c830f0e6c66e872701b20d946ef8027030e35fc286844b04ca33da0c3c01f030e03ea14cc20f051204ae21d812a843735fc0c3c1cd1b79036600f839b1aaa337200fc39b19ba03646bf801f009a013c0288d4f1b2637d42368dbc803f007c6fa821b1a46033c29f804b00d6061a10dc01f1bea033c29f804b00d60d7c1cd8cdd071e0a6467b802104363cd44a6421b9c4a0cf46ef8501003e37d41c780cf0a7e012c035835f01b235fc07d87270f9a086a19ec01f1bea3894025806b181d0a66067804b04520df406c8d7f0086053c197804b00d6023c00e80f51a9e033c712853f06be0e6c66e80270a020a6479a87cd06790e3e3378dbd1c4a007c6fa80cf0a7e012c035835f0e4e0e6c66e838f1e6a303c6ef83f5804e01e21becddf06fa38621c7ce2501f603646bf81bf1b2614a413987270ea216ec14482c086ff03dc12b433d81b235fc71280cf0a7e012c035835f01f61c9c10dc5550a521f1c6c9401f8736337410d801f004e377c0118d23004233dc06c8d7f0a4236f4139838e84370e6c66e8e2506e2149c4a687130b963ba410d835485873e54174412b80ce3d74095421b887603646bf80fb0436353c3e387271b261f14693421b81f61c9c08a8dbd1a4e06fc6c940d99c4a03646fa821b19ee0e6c66e872700a20dc401287411f4d086e712804b01b63cba06cc04b0436036467b42998e4e0e6c66e826d809a01e210dce25019e14fc025806b06be0e6c66e802502ae03ec3938fa703ba075c3a28ee51e6a0a6c03c804d1a9d03ee10d839b19ba033c02580c91b26013c39380fb1afe009403c87151d5209b4114826519ee3d847d3850d1c4a0dfc6ef426d9bea09b4067804b0192364c299821b0736337407d8d7f004a013c39380790e2a1c4c75485cb02ba08e40c2426d81f635fc2818e25019e13ec2858e2b1c5e14d4343856684cb0364025421b8096033c1cd8cdd06ca08a46fa837104363892114c06b0565086e06785351edd03ee067839b19ba086c07d8365056637d41b88e250a6a14542b440fb8436033c02580c91b261c9c07d8df50a7e0acc74382291a4635cc715833d1c4a13fc70c837d070211442338ddf1c16353c13287750b963c941448dbd0ff20b0a132c39b19ba009c0678c890fee3bb467b83bd19ca04f42234229843603ec6fa80cf0a7e061e743839b19ba3864228894e81f7086c067804b0192364c1cd8cdd1912061c712851507ea348c0118dbd01f608a46a7842d04ca09d41368e2b0e4a05e43b084d11bbe0cb478782e9053204823b0c39b19ba14cc02787270eea172c7748d271ef60d52392c39b19ba008c0278727008e3de46ef442d9b7a0e6c66e83f51a46008c0c38e250a2a033c02580c91b26013c393817b008e377c7bf868f058d08a61cd8cdd07ea10b207dcdbd073633741fa8d23030e389428a80cf0a6a012c10d814f1912001c0bd826504ea09b44a7801b002603ec2f884f90afe0ba411480d489a310bc73743f5830e389419ec0431f3636f20c3cdbd019e012c0648d930a66086c1cd8cdd009e1c9c0c387f904e6353c6918f5f0736337401180cf009603246c9804f0e4e09be7c68750830f033c02580c91b2614cc1cd8cdd009e1c9c64381871a9e09bc6918e1907ea38ac28f869102f60b0c02382891bbe16ec280833c87eb353c067804b0192364c299839b19ba013c3938c8709fe0fd40bd80471e52377c144833d0b750fd627f839b19ba14cc0278727019e321c26d84dd0a42377c19e83459e1a0612137c21b029e012c02180f51cf205ec0ba84e1003a3c3c0478208830f0e6c66e80cf009603246c9804f0e4e04b46918043030d086e1cd8cdd019e012c0648d93009e1c9c001806b00ce37d46a7821b1c4a0dc46de87f9030f05ec27d8f97030d0896290838d04dd086e02580671a9e000c28a87f902f5032603487d080970e6c66e82251b26032402581ad068a010c6bf404b87ea0e6c66e8d110096086c6ef802700f21c4c2e582251b26395c6de83f507363374688804b0436377c01380790e2a3aa406482251b2613442948e251e963bfc6bf471989da187a1fac21b1bbe0e6c66e8e1906ee38941b28fa31b790d1606482251b260e6c66e81ad036a35fc6de8f9b1c49086e10d8cf7026e032210dc21b1c4a032402283f5044a364c294839b19ba34440448345077a1c643a587b08e330e6c66e80211db10fd61b283f48717139c1c543f5844a364c1cd8cdd1a22086c7128529036a3cdc38985cb0f61086e7cf80c9819236f2078c03f02f103266918e190736337409680c881df148471440c99a221c64712839b19ba008c02582251b2606d439280790e26172c1f5814d0a5216ec10d80c91bea033c29f8d4f00de03b62288e868193008c02580790e263ba438a83271df60d541fa80c90dfa03b407880ef05261d84222472587363374067837906e2382c6fa853f0eee253a38cc39b19ba008c1128d931a22012c06785350e3235fc0d68f451bea) (ReplayFast.packedGroup 6 0xba281ec309207940fe034877ca07b0c1c51c503b84a20ba281cc2e91cb6079427c503782de081a81acfd91db916f62de8e48a067170427c50318cb213e2817c1e50b0140b63b88320a0570c2c0a3502985fe121223fc73d08fd409e08d84b9028939ae2c48e6aa04b05ac0ee502383c238da810c4f90ca60664156501f849a1b4a2fcc5f90f85194e324865309f13fd60b181dc9fe70784102444b836e112a6b4c6a71ad1135e02a84d69f570bc47d54fbd893210d2738c36d1ce10d0e28e834299ef0c5c67b4e4d895a39327d6c4ff1fe93e762858ff29d9b10047ce4e5789723eb2393c5131f791b4e17c87268d53015472b45778d5215da1dac32907690c4e25f86d285170c4c145433d80ba0cf26a7c4a11a9d134601884d08b1f0bdc2c74805808a3b323efc1b310091eb619787de80b7016c3d643dd8a360f727fec51d1ff93be60238ef89ee312a47b8408d839e023268cc0471a31407635583030d9a165c2c88495084613e280dcd231d9238ca80cc31f0b82063c73450178936103c2654f7f843239e2369c3190da53c660c58f18851712dc14543438686129c7bf501589621322809c2f9016e392c243813ea0230444718500f881213325e7cbcf09293b5676a8144a01b0b7c16a8204a01712e40898144a013132476486d281f70c6c07d447f875a127c23f45bd85c60b5c0b18204811f08b4118808f0b790b4e17c82d304fd401e17c82bd02c60b4c393500585e20a32801c045129d40062ce86ca89a7192c26943dd807e08040be43d787ae0f7424a4fff8a2e3f121f5c04f07d53ff6022834a8ad714dc340856a9ff7113c3334ff98af23fde29f85c29feb149433885549fe709740af496b885e09744b54ff187b2167a7f7c06701a91f4e02e87d2868b14cc02e85cb06893fb6019850d02b91f4e29987d29fd7146402083df06953fa62808eec9fcf14cc3d8437b86f63f827f2c5790a7e171a7f1ce850d753f861ec83489fbf00fc7ef47038d2a159a304c7030c113f7e28d820102f11f6e2178a6284df09bc3d8471781461c8c38b47c18f8205723a0c50d00661d040ae452d80ea03aa26bc21d0a5a0fc43ed4117829a172c0c2818109ae045c0004fdd897e051a7edc7a31fb338fc1904265897e099471c8edc9f130dbc7c44fd786923f561ec82089fa7143c2b44fd18c9a116a6b8c0330a1a3f440674d6b88be35aa1c8c0551ae10d1e28c803b07220d1a7e8ce751dd93df62bc8f7c9f9f1bac36443399dfa0ce27e6c60b0be13b860e185669d173a2c2d040a59dc202927e5c1b7019d3f2629a85c29f0314647c0457181120fdc2b8478580ae1e127c0c3d91f013f1e02883549f8b15e47814fc382da080a7dfc519071a0d1e1ec83469f6f3edc7df4fc18a1e0e642b24fbf8d261b227dec3930d3215aa7ddc38105653ee604480a49f6f144434685649eeb3dd4776479187921e427dac4b31ef13ece29d81a29f630c2c1904faf810a075a7d6c11302853eae24e8e550d753ea6358857d09293e9e0a9815104553e860c981d69f3f079c1184f9d893637d27cdc60f0c2e13e27cbc4ad09622ce27c6c4e709b6187a7c5c73309993dfe28e8eb11ee602fe05f813e9ef7123c245845e9ef3051c6e8c733099133266e88cc906d637927b8c3030d913dbe20c843499cb339424a4f618a96075a712c4a91c493d7e03584649ebb147c0be4f45863e08ce32684c10dc908be11982df045d1ea624d8e850f513d0620c872a9e5f062c1584f1d8636062c786c20d04593bfe18f86e69df7026c1e74ee58a8a068276cc49d0ee53a5621280fc9b27364c3fd4e79863212fc36a470f8e1e19d2737c2f302b2098a388c5b30e221f1a38cc5170e32168a735c4a30d75390e0628e9482ef146c0bb4e2f8c9e1b923aec6f90eba0a42368c5b50da138ae0c5822c9c530b6416a82d7031608b436b82ac8d7b147c28d86cc8b1f163c25186bc9c4b0c0c73e4e1989461ea2705c0ff086537d61d683ce9bbf184c3644dbd8a2e3e023f7c47b08691c3e38787ee9b271e6421a4d7f832e3c623c9c4b70f25355618686d28f8f12ec3e34d4f85ea181c35c47ed8f3a1fb266ec0b319b9348e25e83190f8d3446126816304f933de2da86d499bb02ac00e4c8982c6074a643c70d07f9303e24583e693a30f8c4a7c5191ee52536312810b0561099625f82648ff30eb41e5439b85ea0e6c35c47f78ebe1cda3e8c8030da91f1e2d986d48f2718b43694777897a03340a447618a3605ea393c16304fd1c961d683fc8b7b01a400e448581760822216c54306b50fb63c983f8876716f436a439b9cd609821c7ce410ee50d7e36a879307f90b4e1718204851b12842fe86b8851718ec3694115822a0a4a132c3130c5e1b4a10dc7fb0e1619d20f9c3bb0929077e101818783ca167a09ec04302e904660858625055d03ee0c5822a81b301bc74e40cf8a1a3d82046c515009700e40bc403d827a125200fc0cf009603ec00f8187045237d401e85331e3a364a01ec3ed071e086c1af80cf0096061c1148df501b2007c07d8727018a0e6c66e8c87007a353c2258dbd038e364c03c814b064e1c543898ea90b963ba40ae8d271e120d540f981ef051a0a2c08c82d30dfa0ecc046403d830e099438a8ea903be348c07a83ed071e086c1af80d9003e1c9c1cd8cdd089633dc01e8485007a)))) (q (q (ReplayFast.packedGroup 6 0x418a6abcd57194e06ac6504d57836e06c46ab5143894e0f82753c14f1d4d450605a801c9ba3093418e82aa8097146c0254143896637440a1503985f240e289fc76b1c821ae2753c15103a5363618a8a409b030c7432c90fe93ef0f244fb4d5b85e20c826a9c733028932962598dd102893276356824d1d4d06ee6ad8c9d035e06ec6524c9d993a06d46a94d5b9ab636040d68cae9aeb35d46c681af0376329a6c6cca1036a355a6bacd75199e06b46c6513d85de0bc4425513b893a126c58c51399c7a3b72825c2fb1cb6412c1744e55a00a0bc472a513789660c2c89ac4cb0e66051a899c1b3067944c67ec8146a25f0c547da512d893a126c24c8b66a25704fc00e848301f93de6259830b1ef1419614085e921664192894c79d0999449e4d982f71499390e4018e3d03c20c6c721512589e6138430f4dbd9ee236f471251238a2e168a890c113216e402a72fce5f0d750a561748295045541560889054a0f70c4483d511f8a1e39b25cbc51f0c352ae655c8b97158d2ae62ff8ab8a23b0aec0c5820d01f5446e28f86208587004c12982c2a0ff0af483f46e789821b9a363c5990c221b1a88cc4c11dfd046e188811aa08b0bfc822475b82221d6a88bc13f1ae6080a86ec31b21b92ae62fe8ab88d6f162c35b51158086080a889cd4f16f9444617886baa163084414845ed8a8617b2845c1031edd41ee39b875f20f51ade2ff86b6a0f7092c8454793863242c43c94d63818a358a78cc31b03160c6425f8f1920f60ab2826d04d16e6163450c504d8b124132800c3012001443e180860b0d91443618082e8a2170aec1565109840615e4883c51b0b3d025604a83ba972f180c5cb510582ae160c10351038a9601d40eb45eb8bd6186a880c1670b36081a867c319219d43fe12a82aca1fb062c18d8e68901b0c3440644f19ee60fa2275c4eb09e2170a87dce3d1006390a87cc6070942040c1cd50f785ea39aa84bd0f5212e2a02060c1650182081a87ac5b50b66299a879c253055d43c61868320a1df044c098447988f21be2843c4a5210d438e0ea90e303b5358e08586250b56358a843c5970c221b1276fc31d210d1b2e25286cb0d9216442cb8edea1db14e427c50eb8316358a874c18b01f608bc85ec2e32179439e2b181daa1cb439407d505f8286042c7978f190dae417a3adc3110eb638f4148814102fe031411550e585c63c62111c5310309024e1118092a1c700e47ae4e8b8a2e3a2a870c25305d1437e28a817aa1bb38f4401907905c6390a86dc515040d409e3b590889c870c6472147f78622409a08dc11b09720a4c3fb81449eb300fc7ac50d9861a1f1a819c5bf2065435e2a085c2a1ab0bf482886cc81e304dc07850d3897e0c640a24fdd86323f72868c93f0b66240a867c3211c7e3b92866c357075102be0578d66a19703fc09f42838b5603141174173820e05cc14146698a8a19a2406c80d0da942f636b90bca193054c0a8822ca18f065c6bf8067045d43164ef8a1b04ca285a861ce6502f1430628d85a0a17f093430a860d20413db63588f6ca17b088415650bb89ca168281dc5b314113f3e357903a8efb08c411585410ef93e5617e86131f9d024e0498f94a173184c3758f708beb17d437d40bf894e0bec05f41158c66045283ec2fb020e41f285bc7370e6204c2475c8eb11de007285ace4f094e23ba078d0b301e209f283cc4bf063238f440190789c5f0c7471750b384fa147c140505184fe146c82850b190161cec80550af8a3639b2856c64f055d42ae398812ea153042c098509b8a6a426a853c2bd0da5429631984191dab12e476a435f89760d7a851c2f904f6080409f46d1861e1b42848c4e909de170a0b6c2f902da424283dc625021641ea850c4230c8e18342f84f21863212fc7908e78997f0da465f508d8632423284fc24d055542760308120a13714dc374509985c6080a145c4b906320a2c08d8f20a12f16dc5c7509584d20ba2849c24d0c9e0ab2848c035040542360f0822b1cd203142d5908d1fb90b4e0b782d2a11f018c3be45c58a6a1712771c1dd03aa018c771508d9c7239e2823c31f208d12de25b8cf6a11704441494ee5897e3b720cfcee506ba067c0368460a10b09348388e4b0d5e4212844c3070641093e12780f504f91ae617886b8a10f197c37446d18c5e1b42842c24d1c960c6c3589020a107058c10350818b823b1a823c5c10b7e411a094c6eb0c9e04a4364507f8c2a05ac141507d82d209f21d9c4bb07652036816880ca0f73c841895079862604640a250778906123c1f4507582aa412a721ce791c863f72607c481181d41ce35881e505d141c617c816f0c2a09fa837c54b03b541160619044a0db04a409f506b849e3922834c55d0c2a1a7a05fc107017d18262f386710c11339609d80c319c9419e03681a2a0cb18641405063820a041c00e5061890204fa82fc2e3045941761858fd92015416e2bc8204a0b30be4171826904053dae26d8f6a9d8b0b8c16c8ec4a0af0b8c16c827ea0ab044c57d505389421aea2f8c2510be1182630484d0a0a309fc140804302f1413e421884709f141362c589fe86a719341a9504b849e0072824c6150d35411e17c8e491cb6094427c5045894e04fa818c65d206140fe116903f0461410617d824d2081410e1db83b903d5410618f86ad0cba1964762ce5b1d8a) (q (ReplayFast.packedGroup 6 0x9d488d42998a421abc35582750c4109be027818503520d8c13782990bc2319a214c42907ba17845e644298bc231921efc5210d621aac13a8163190a2f5c1ef85a685330a640c2437b84ea2e5a14cc3eb041e1ab42e4426f8352013c1b191a5008e06143e981cd0bba09bc29e8c831f7e31ca137c5dd009e0d8c8d282990a7e09ba14cd1a50a920dec641426fa34a0fac10786ad0b9215220c2c7d3039a03640d4814f176a30748d891b505321fac137832d008e4694291853f0a7a315463f87af181210a43a887b117ce2d4c0c24429809e1ef2137c7eb236a1f4c0e680d9176a307402781a90d620b9c17086ad1886009c214822b17ce1734291826e8853038414c4185809e1ac435691b918fe14c40c285bb041e173429f8c55085246ee3c4871b22fd10a62148e74a3731ac435786ad0a7a39842e68289041e06023f5c299236a1f4c0e680d9176a307402781a918f60d8c3a88f350fd6310c789c02722fd1fae60e804f18f60d8c3a887bd9e6a3c1c5e8822518dd0a663e981cd18c60a642ec8c7a85331f4c0e68c63236a46c460e81a90d621ab43f58ff7039a03640d48c55053246948d487bd18fd0a660e68c550a6603645da804f0352053c274853d18fe1ebc60487bd008e2d4c8bf82990e252d4e033802100462f447898bf88f7b31542998bb518c6013c3568c43074a009c8bf87bd0e262d4c2e58ee90b7618ec73a47eb983a1ac417382e10d5a08ac5f385cd0fd614fc62a51b58fa6073406c8bb5183a0b9c1708365236a310c8ce837518c631bc8db822d18f6085c60e82e10d5a0b943c087ad18120ad463f828f147e16cc51a51b78d620b9c17086ad0a7e08a411585cca36b0d9407751b3844a3efc10451b18fa60734640869718dd46ae8d2853f18f646ac5e882010ba631e28d5d1a50a7e31ec17382db013608241bd85d918c546a635786ad0cc6199421d82890c8b191473a50ed8d621abc19790eca0df03845d74d6b8042008c5e142998b963ba4693818505320d525efc53903b51f4e3e98c29234a2f7c618855914ab19ac61d47d381b2076c06c8ba91ad630ac1b58c1303520b9c17086ad029e1454837855b0a6a08b461a82170fa616cc52a506f982606a435882e70d5e0b8435684f920de08b461a82170fa616cc434506f8d5a42426b5c6b10d5e053c1978bdf186214548764bdf81b241ba5e4c3c91dd9201635886ad1fed19b66298c4118e614fc8d244d7889e19b20e5cc6f06e22eca0d2cc5f189e0dac5df40fd9766314c1b58c4081b3072c5ef91ab01b230bc1b281a501f903668d58bdf06ca072c06c80fd81de30ac1b48c2881b303645ef8365091a12446b580d923562f7c0e581c1035203a4032832f00721ac4173849305c21ab41728491029e038c06e822b0132007407e8805179246a426b4bc986e630b226bcc15179230fc5f08c470112135a402c521100903665ef8365236246cc22880d8a367072c61746ef8d561ab437791aca36346ac5ef836501de03a48d7d1af06da0dcc61e51af98a20da461f51ad8bae32428d5c1cb039e30c261cc6b10d5a46a21f8c3f114692f7e0e581cf186203740e081cb1872172c60987df17bd46a629f85cc98731f240e581cf035230e461851a78a7a17328d2c6b10d5e053c196852109f130e661c91a38d621ab42eb8ff7186946862eb8c829873467c61c86ab0d5a30ac61491970cde1bb461d4c398d621abc0a7832d0a4213e429e8c2f18723cfc7d68c36a33f175c61a47d3842e1f4a8cecc5518860dac5da4c498a0213fc624519b83ee05728ccc40f0b123f8a8cbc50106d23c7a8cac5350a82075a8c9c30d093a45da8c8c5b51ad1463e17b858b1fc5411e3569046a31b12cc24e9134a31712cc7f15189822242dc76e4f5984ea3d628c2c2f91c9241cc2e34457a30a37ca216c4570859461e3548fb90e9b1c8c3a65183a30637ca8c2ccd906d637728c1cddd06ce38028c0c0b907c93c1e0108f06a2ff013c783c1b100f139d62998f068d0700cc73a416180660582340c67d0d021a0c6dc4ec98966132c7648312a2fb02ec1034e759cea0cfa8bdc5891c5945e60888311194945de17890150d6b40b43df43c18bfa128c3528419095a3b5c3d987b50f2e390421886b507821caa8bac61322c145ce1909129a2521dba8b8c31f0dc545be29c835aa2db13341e8c3d121e116062c88580a2d70bb41905169895a13226c9cd4f0c0e364a864c3190291424e15c90928d8f0c0436343b3862e0eca7cec02f1f39407601280288d870174361411789524072047d0c9011d014e02981168f7b01743de4fe3893a3f8a83ac2fb20c641d414242d38a220b4a3e8c4b10fa2132289cd1390f65459e13f8eb104f945967648e78a2c70c2c8054d539aa6132a6d3c54709f132ae24d8499132532a66548369195536766ce836b1b4d45568a98cb922aa333a8b0c2fd0d991f463e887b2a2bf0b7416a827ea2bb12a4366515b861a35a28accba9037a30c28a9d1531bae0dac6f45157a2a632e48aac3691981454e1b883771b91454624d84991621296624d849914b1453e24e8499123944ae17d906320ea44aa6d9c3191f6932b665681bd1b65453609c8e4f20c5452e288851504fd452624e8499165d1d9e3b3876e91cb126c24c88e4a28f0bf47cd86cca01312c4804514585f641d4140827f029e) (ReplayFast.packedGroup 6 0x5ec28d820881db03b410081831886061610080d923563be20c1c0ed06ca03bc0c18c1500e20acc137418382fe0eba076c32f0d620b9c24986af091a0b8424386ad05ca053c19281830a020ddc07682250bda13e4291853f030a0124037806b00ca0d645d282b5046a2e845d38bbd17720a3c10e814d146e28d451f81890b7218d4795418583060ddc0a780ed044a0d941b982ab174e1abc358832f09f214fc2468487092617b45de8baf1766036417082e50f022e9415a828f17722e9c17382e1045a06cc0c242ab81b23d42076c18306ee0d9428f851b09b6140419282e105ca0a1c7a9804900de01c40328ba5174e2ecc5db8bbb174214a48db8bb90ae608741bd8bbd04220aac076437b829a179c14784d90ea6062214fc0d9010d060e06c820103062ed41b280651ea108060a7851521d9060e1ba836501b20b9c1708c6318de30c41088c7f0f0230240c18f83183a0a3c8db8c7b045a06c40c2c21712ad060e10882e105ca04ae74882b481db1abc356854309ad036609580d906ca3a441bd40d9830604ac0df8c2b025603640df8c2d01da04ac0e1818481db01c42eb8c351f7630ba06cc2010256070c06c81a9029e0a7c1bd8547044a469427d80ed0bb6310c6048027078a01347ba40ed80e2151c07683ff0a8e01c479d437b830604ac0df8c2a853f04ac0df829f0a3630ca14fc183025606fc0a78c2b044b1ac4357832f1b4d080609581bf01b22ea20c1c12b037e03645d4812b0386060c0c2c1bf1861060e09581830d621abc290832d1e0606fc8cf418386e2014409581bf035230a43de91970cde2952095c0d903521f4c0c2812b174e060c60a8201182e306c1128c250d0a1aac35686ed184d089660d827518460ddc7d687cb0f9239ec77484d100b62fb460080431d4508061bb8c1b04ea308c1088c251f5a1f2c3e68e7b1e6a0802108c6af0d5a1a141084201804e13445f6804304e6042407a826d1801060e09581851836178460c838d1fc2177460f412b830a1f4c06c8201053e0af41ef837b175604ac77b8baf0cda2eca095c20101b206140d482250f92172c1ef8bad00ba0d8c5dc833d041e13f429e8bbd1e7a2e9429487df1742060c1448ee9025639d21bdc20101b21f4c0c282250f92172c3ef8ba103520f7c5d6805d06c62ee41bd833d041e13f429e8bbd1e7a2e9403387cb1cf614041b486c3176603d413a8ba308522eea27ec6b10d5a17321efc20101b22ecc10080d90fa6061411287c90b960a7c0d4852903060a243428bbd1e7a2e942288124853f03641008bb3030a036410087d3035214a411287c90b961f7c5d0818306f63ba414f8bbd1e7a2e941ef8bad00ba1f1421d83551dee41ba214c36909a10f7e03384511d020b9c17086ad045a2ee410b8a830c7629da0c1c1831a4e083c10b8bad18722ee21bdc2250f92172c06c87d3040206140d4866f06f62eec3388bbd17660a7e1ef8289053e3c945d243df8d5e1ab47fd8e61175a3d0c5dc422581b2080435586ad044a19bc3788bbe86f71abc355837a85331ac435585e10bba2ebc7f88bb6844b080406c8225175614840c2852903521ac4355829909fa2edc2f0859f07b22eba14cc20101b208945d5818506ca17842ee8baf1fc22eda112c0d90402061429481a90a0208948cb8555175a0d942eb91b717710896337866b177d08462a1844f0cc508063e987b1030a08442e587c9044a0dc40d482990bba1d4479a804f1e0e1ac43558c4907be3eb45eb820119090f7e0c282110b961f240d4822506e23c7c337804f0fa6175c2ee87511e6a3c1c3c38e7508761ab41ef84290cce14f415b91a107ba2f52214c6b10d56007c5ec8201840243021efc6b10d5a170c8d48c8e85331f4c0c282110ea23cd42e587c9044a0dc414c87871cea10ec0278f070bba0614249848d090e124427f83df085231c41ee8bce87bf19bc8d2834d030a1f4c0e686ad056e058c1ef86670ce215242f0801f1f0231aa214c66d085113fe0c287d303523c7c27f85e118ea0f7c3368c68844b061411286ad0bae17746398c531ff231c21f5c50106ee18e2112c1850fa60b6c24383eb234a1b44336822504e604fa368c5e118a214fc1fac5d718cd0fae10887511e6a06140d483eb07ea0de41bb8c3e87eb0fd42d3c5e1187d0fd602783f487d71f4c13a82110b961f243a88f350e9639ec02781850a521ac435583eb06ca0e0461e8f070bba009c7f48bcb18ae0ef428d82010b4d0fae62481a907d60ddc2aa866f08e10fae61e83afa36e09be2eb8c468423013c0c287d3035208441b2837906ee0dc413783af057a0fac10786ad0b921bba1d7c7df06c60ebc3368c3d236e311a336c0471a310ebe6338c5104522f92023c04705ce0b6c8d942758d5e1aac13a8691172d09be1b1866c84231f4c3d8818504de08443e68f351e26013c0d4818504de1f3479a87c91dd20d8c3ef85290b760a241f5820f188e2f841d78f3d1806019c61c8c3d1cea10ec759807900462fc21d7cc470d621ab48d38c4a842331240d4804f06c614a42dd828907d6083c2ee85550cde1b447d687eb004e0c941f5823f042206a402783630a5216ec0a6917f0e2a3cd473d8fe9075e18e23f5c6af0d5a312c7308c468da31ab42e48c8c875f1aac35685fd0bee1d941d78577100e1b445a247bd804e3e3a3d8c6af0d56))) (q (q (ReplayFast.packedGroup 6 0x6240e5851501da145406480a9006206240e580470d620b9c35782e1029e31941cf8c670a5615cc13784f90a6e14ec6358c19027a2f34116821703622ebc61680d71d9e3d2c5f28c6917ea0fdc3ed413d829a141419386ad079204f43ba8ee90df639d42f386290c6a3184634868d16f109be06c800b1e9203240c48c65073e319c2b9852b01521414193804705ce0b6c355820918da30b47a586951eb22fd4634842f09a22474408826f122d0e7e35885350d5a170a064c6b10d5a0e7c7e481890396135c06485df18f103260c481cb09ae0e7c01880d905ce0b6c35683f10192026c10483f50072430a1fac5db075d0fc635882e705c21ab42e185c90a8208aa064c03101b203241f883f5037a035c5d343f5836600c21f8c1b317890e7e2ec81890396135c2ef8c8284eb096430440fd86f62f1a054c18903961ac435580fd1886145405480fd1886062461f86b10d5a17447e48c4681fb06242d340a98b3e3112018c1890062072c35886ab0152441c62240a9831200c42ef8c3e806306240e58327008e036435886af0d561ab40a780a900620e7c28283f10a2a03f41e289891336208c410899d1dda13e43ba85230aae14d429b89990ba2161464786270df503f61f88515073e02a40c481cb008e03640a780fd0d5e1aac30c868f185903f635886af0d5631a407e842f04ea16244d043f1873e02a40c481cb01b21aac1f8851f07ea176c634842f134216244c943f598c631f41e2842f13250fc61cf8505015200c40c481cb064e011c06c86b10d5e1aac356814f07e2318c1e2899b104620844ce8eed0b0a13e43ba85d10a46172c63d86fb1e0614f460e8c7f0c6e349a1f8c5dd073f06240e586b10d560e7c1f0d10718c90e7e0c481cb07c20e7c28f86b10d56167c638439f81520f840c481cb069a011c06c842907e210bc4c583a30742135c1cf43e1815206240e583f50bc210a41f88509085e135c63c839f07c1135e35886ab220d10a607f82db090e026c09f43f58d5e1aac28f86190cde1a243468c811ce2322c06c8fdf17b50fc606c8c851fbe2f5a1f0c04701b20f847ef8bb700a2009c7bb42759336208c4c984f90bfa155c4cc40fd8d56262c4c885fd18c2263c3498c6c815302a413a804301b203f40c48c2c827b00b45e440a984ea04f4054439f8a2a011c06c86b10d5e053c1cf84f90a7614d460f8ef119050e7e40f839f18e10f8628a86b10d56167c5e9413d878e0f1409e8bc701b23f7c619413d81b20dec139851b027a02dc5e940a984ea010c0c481cb01b2264c05480fd84e604f405b8174815309d40c481cb01b2208c355899b008e26246b98043069a1ac4357814f07c217f4303899912d202a41d2851501f902a641182e7092601f48a280a901ba02621f0c27501b235cc61b42758312072c06c8bf507c22fbc4c98bf701b21aac4cd827517fa17f44cc869717fd0f8606c83c5078e2fec7ef8bc287bf03a41d343af837a2eda1c6c6af0d5a151414e866483130d240c442358d2e19aa0c4c235031232046488c4f071a0e662ee8c8a871b140402380d90d621aac3568fdf0a36167c8608bdb077a07b40168eed0eea1de42e587231f722fac06485c9184e083c89942358bae08d21bdc0431f310d2635586ad0de508d60c48c6f190208d433542ab990219c464942358d2e30c20d2c0b71cb1062628a818900a206941cc841301da0aac2ab823518ea1a1c63b42358d5a1ac42e18c73029e1abc27c852b064e011c35582350b6616b4784890711f6203c3c186050bf10aae0d283990d5a1aac3768c7684df17d43ba42358d561ab447b89470b1231c20d2c0e101ce036428a805f05c20b9c1188047034a2f545e0821907ee29420d2c0d90a2a017c17082e704620624023849305b612342438491046a08247a480031f6606947578c470f22320a11ac02101b2145402f82e105ce08c402386b10926123424386ab092203b42b490c10e920ef429181ed034a308475781b1230d06962b88bdd0362085c4ad418981d206220c1c2e705b6060a0c4c0d9031215b41cc8bb283132efc3498bb281fb155c27c40ed8d621aac2cf405f8a6a15a2023c04700be03b41b280ef01fa069435586ad0311072e06c8493090e0f8c7ef83e083131a4c37640478312017c076919d176a31541b781cb008e318a0c4c0ed00be08d41b280d905ce0b6c0c480fd1df20d2405d8fd6846b3bdc5d7837118a10626076805f1dee06241b883691756011c5d7418981da017c77b8bad18a20ddc0238c3c83070394104405f8312017c07680e900c2018c008836501b21ac417386af05c20b940a7822b0556060c8d7823518a22f8c60b8c0518aa085428a856b09f20ad462e8535051e0fc462c4235831203b407482ab235e0184031805f0022036435886af029e08d428a826f09f10aae074818901da036429091a505c20b9c02f80630456018435685c904de31442ec8c5884df0b84173822b0d5a17241b2826f0556301c2ec8c0a85570b84173822b0d5a17241558c190bb23082155c6ad0b920aac5f285d917d10aae35685c9091a0b841728491042a0aac63d8c670a6e0fbc15a84651ad90aae10a848d09220fdc08985d9185a29946318d6f08c909be1b683f4808f03640238ef8846b310c1b38c6283130d9415541839882314c1b38c6082eb036417382db02ea) (ReplayFast.packedGroup 6 0x6f414b826f011608d40e88d9b06ce36aa14cc1f71fd906f6197832d1b9209bc04582971bc60dcc0de429781d2022a13ac31d21d109be04583650022002c0434235846a373c1b48df8846b0db41b38dd68117022c11a4225993e10ca045c4e1065a0cbc045915309d20d94112423581160cbc1968da506d6366a112c5650d2a115a100c4c10929022e1b284e9065e0cb4045915704de333a046c8ef0b1224e2045c32f1982022c046834f11f50236196832f08ae335411a842f06ca1384274832d065e455c6678565011633041a7820107fe19f466b8441087e240c76b90ab0f6d022e11a832d065e0d9427484e122ae330466a8ccf0a1215940458927121a109c04688fd095e0d4436789270932204c337820107fe0cb41979157199e2ec419184570d023b5c3758cd70f661ed445d892b0bce18f43958e4105e215d435d408d925a13bc27488fd0b860892045c4e109d20d94196832f22ae333c2b2866f04020ffc66a8cc1176208d4277833304ea0ef40468cd708b6118425584c10216170c66990d1011623ec2d989228117179c2978509084e10ac191808b102a18f42d7890881170c8c2d985ad1dae203c3b287b31c7a1cac864808b07690236196832f22ae333c1b284e109d2023213ac365082909be7c98456846b0cb465c414d89820532112c5b319a50806197832d040232e46608367198d0806197832d04020dbc1ba8dc884030cbc1968dcf06d6378a0e5c4b30622354a0decde903a236920c4c28d122506161bb8cbe83071ed426641759c7a1e8a0a6c32f06663f4209ec78f079503f6042856681db102420788e081bf3b7444640d9852e3bca064c5790af608c2054c4db09ca168a046c6810ac901c6031838680973fac7fe813e808f0bdc2c5849d0d7500c61e38d708047008c0238c2d01b200c42908ef906f641147d2404781b200c477c8fa507b60b9c16d8fd480471784011803100e20e5c1ca8c6e804700c429080d90192012c1bd80df0bc2061401891a50a46011c62a8bf30a6a14ec0118c590152305a025cba9019200c48d2804b0a8e30aa025c0c9009603646198fdf185600c48d28523008e14fc0468c350152304a064c34d07fe00c48d280c90a7603b41d480ee81db037c01891a501921ac419686af0a423c0c29d80ed22b2178402580d918f231ec7ef8f8917a103b63588031065a1abc29080c91e06469429d82351902175464840df806203248d2853b0bc22ed2064c031234a148406482990bb22ed429a8bb88193012c01885e10bb2032463d8c73072603ba064c031234a148c02380d90d5a14d463c8c1d1fbe2f440108f2d02790236018852101b2008407e8d6a80e303bc018404b8062160c06c8ef905ce0b6c10480d900623be405d8fa4806300c406480d91f0601c42a38201011a01d402583ff05c20b940768e911d0e0eac228844f18120abc0968bf9008609cc09b8174819303240188201011a012c02385db188630740138505078a062477640c98062080402580c90bc231e2054c217027900c6046807500960ffc0e58031008e036461e80a918aa0e940a68c571fbe2f2c1e380de829b00c461e80a918aa012c1ff808d00ea0e940e5804701b20f1406fc1bd131102a60468031187a01d402583ff0396011c06c86b10d5e053c28a80c918ae0f142e88c590a6a13e446b87e918be1a4c1d1408d80620234100826e811b0234018804b18aa03242ed8c56811b012c1ff81cb011a02a426b8bb6815302a463880c980960ffc0e584d68153019401c80d901510236023808d0192310c06e8be701c61e445e840c98bb6012a054c389010d023602585db1769012e01880a90096160c07680c9011a315406f8bb4811b08045d681830119032607680a9009600c402380d9019230f462a83250a0a14541128f4b0f622fcc62d84d10eea05343818c5e829b148c29a85370a76316462e8c170ae6179c0a686fa819308040768c31015203b413a8201100a31ec02380d905ce0b840648c1d045a085c4ad838118dd09d6100807522b206c40648c1c81db00c4076826f844a314c11a8c5e844b00c461540ed8bae20141a48c9081bf00e40328385053d032606c848d0922151c7c1807108da0a7474d8e870702117a025c031019230f462b80d9044a2eb402581ed1fbe2f2c01680ed18aa011c26b83bd1fd21de43918fb901be2f8a112c0d91fbe2f2c01680ed18aa011c35886ad0bae316426b90d7077a305c7f481899dfa45fa076c51b008e03b40c48bad044a305c2098748844b1ac435681b1009e45fc38985cb06c63f2462c418981b20e742b68c5f0d2a30aa064c04701b21ac4357814f065e08040648c4318f23f7c28d8bd1044a13e40168c1d0a4614fc63d8217027a03a45da413d8362013c780917e81931ac43568ff70191035e74891b68193053c06480d7044a146c7488385075d035e0d981bd01d22e9a064c32f008e1ac4249848d090e053c06491a10bae146c2f691a3191e1ec47d68c8c81931f242e5832f0d62124c2468487029e175c641851b044a17b46108c8f1e7a302c3c08c7281531ac435581cb07c200c4628820104dd00c60c480310152032406b8c63027a31a41cf804701b23f7c28d81bd03662ebc6168c1900723a641bd817518d609d45fa439f8192062463280d704df1774631413d837a2ebc7678c2c81af)) (q (ReplayFast.packedGroup 6 0x101446b414d89520e6a09ccdad1b320da46d140db9cbe39e202dc331065a053202bc0572122016c13780db06620cb409c84a701720fa212bcdc31b7619c46e241399c4a023400b86ad04ae0e7c712801709c213cc19686191c5a04e445a8333848a20f202dc05b212109be848826f002e0232137d09101b613bc27085a30d5a015c19984f684af09bc426858d11e1036e12b9091011a005c356805709de13a42e3831f01b60e7e1998e4e81b70bfc27784e1094e12a42cf80da84af4244046801700ae095c199c4c108d50c8e05b813e84af13bc27490910b8e0e7c17f86ad09c20ccc1d5859f19ca396209dc4b3098d036e0f082e909d2138400d8011001613cc104820501b608ac785818b02c6095a07ec3190fa1022e17e8dde80af13bc27485c300ae016e04680170db60eac37b405781fa038407480e70d5a022c27784e1065e0cb46878df31bba3364678805701121e4470d805b09ee0eac2cf405b865a3774013832f1be6022c191801b0022130436f81231c42352402d84410f06204c75a40fd811a13a4270832f065a424400b80fd2122022c04688d908120e8400b84e10d5a13bc1968e4f09ee0eac09d88d70b3e1bdc1d48e0c87431b6c700439f86620cb425380c307c507ae27484e1065e0cb407ec3a301fa0e820a6c4a703d5005e008801b029a04842e88017073e12cc28288af0b72163c20485d48a0b12cc2c785051c7a21d4447876905da4222282c4091f16163a0a6c01709de13a400d8011063a193c0a682330dc6048c2e3852f0a0a209440e85af104d14162d385048bab1cdc71e87310f6604c426380ff09360c0c21588a88b5f16b48b145a78036004409182471176044c69c8d490d223dc2297c2bb1e5d053600b86eb029a1416297850505e20bd4438450589660e548cc854511510e56198832d0172129c1f483e30b060ffc7f1414d8dd6193c18e80170d5a13040a684670dd21a4c27b850509de13a4008800b0966171c076841509921ed472083950ad6021c06e911c872b21cc46f8d4f11b5005e17d801b0022169c37585af0d5a13bc27484e1003600440058017063a193c15c83c91d760934091814d0d1209fc7858395193916be09085d1073d169e2d782b90022006c2d345af803600442d7831d0b4f04842d385d1865e0ccc260864d08c9173624e91788b73044408988948b5f006c008823302460f242d3d0b9073f12cc2d3839f1c7e163a1cfc409115e223c1cf89068b4f12cc2d3852f919e241c29785ad8e66403a2d3c49d09961ecc71e858f9dba163c185888a8b1f3b7480588948b0b1274259870909de1384359859f093a0bc435d8e6b047e09bc42c81a585fe06922b5c32f065a15ac66483690aeb0dc465b45738dd640022b5c32f065a371c0c28de489fb237446d849909f9151e3c787b889fb13f48b145458616141447485438226329229bc09b1d9914be8b1892a88a30d94228452b8992148e17886b48a430c2c35a45098802132a1c7c38f0f69141624e849b11e113fe081918889fb1ccc26344f7894e393a268c7ed0ce912de6a28d3d19f615c4670447f85de3ec203bc07702691146238808a887f04d4398876d06410f161e28d9d195d0ebe8b18113216d0e6e084813e850317fc178877307362004167902c83d702e41f1408d811a07ac49c82f1118507ae46183ab0d56023416684ef09d2138400d8011001613cc00b82ed05de21fc82783b511d6244c0f5893f0502249c27e880b12061cec3d18ee5075d0a0604682c90516402c44d873b1c96202c25b886283d7130426889028313100c6fa408d9186062404684a9060607ac43f8613087e02dc09f824720b2429c41441eb811a230c12c83030952006c005810908fd02361408259127207ac27784e10036002c27989130c42181c228859f011a0424690445189de138400d800b06620cb425380b907d216840849044850324e40c48331065a0a0473588ef094e02e41f4858320a6244a140c91310fe20043b888c312720e7c44d824d05721fec3cc87f510060a0422882b900220f2478b86ad09ee004400b84c122990a0649c84a105f607ac27784e108560a042cf808d0be634947b786f30d1205344934189918624cc27f893909ae062227fc3ab1f621da440184fd20ba249a27ec4c108a324fc86c890283d711442548939122607ac49988c305e2401426bce471f6107ae46184511226040c43f82fb095224e4243848103d642d2268c457124d07ae17880ff1cd61fd440088030ee20e7c44d82b9049a09f412684e109d213bc008800b002e240c86c893f0c9e0e4c64e831d1e16062c0f591850dd111fe09f80b7087d11b67d88e470b1d115e25e841908fe458a228c0ff1226040c43f82fb027e02dc461843f848a211a215c4a7017204fa214c2ed20b9109e25480e707ef0c0c09f43f58952039c09f43f1863e39a21f0c2f120b90f6e2528f9487a30bf414043c9849a0c7485643c599520dc41bb8d968237092c319811a876b0cc4196859d017639ca1d7c8631c96226a1d5c6ab0952393a09ccde1085e04e469243a99baa0f24676439f85e242221cec3d120290e5e1869008872b058c0c581ea87270c74849438588c20d460858e30853f13842798e7d0d8a0bf430f429d839e05ea14bc2ef20b909be2c4858b106d08d616f8202837b141c8cd408b865a) (ReplayFast.packedGroup 6 0x2c818429b80164102047c00b011d084600584d28417002c7e241fb8016408208bc00b022d071600586528373002c7cd41b7801633720a5c00b08c504ae0058f0e81cb002c78140d780163b42067c00b09f10076005801c810f130432686e080e30ae475d405180720a72018c4a11b2500be1a48c77005e0cbc640402f98ee01c462f8031177e04ac61d802f0d0a0e3461380d700e2317c8d4853d235900c661d802f0d0a0e3461380d700e2317c2938023182200941b891a909b614f464880311d863f1a018c02318221ac435587831d521eac0f685cf0b42322a017c07118be00bc5df8371004630440128c9501ae149c281854b064e052c35586ad00a2309c0188f1f0cde0aac0678289010e349c3228c8b0e961d4c31686291d5213645aa85870f55033e0388c5f06e2008c60880250a4e140c35680cf036e18cc0728fc71dd605720dbc6450c5a2b8a072c1ed0a960aac33783710046304401285270a060c9c0a586ab0c6618ac7e387831d521f0c0af858704b23a2c64540cf8d561ab45aa862f15c1021e35786ab0a2e1862028c07118be002c1b880231822140c2a586af00623c7c15585d70bba32447ff8c8a80630dc40118c1100a200947c7402f992a035c61d8087005e071414d8f2906c100be0388c5f184e30ec06b802318221ac417382db036e175c648802f189e00c463680e517b6080c0fd8d71019e0ef439f80a9068900be03080231822140c2a58f3f19260aac7d686c30f9603d4754802f17fd06de0388c5f02570da41b68c4f18da0d1c1cc4087992a01c462f802318220b9c16d848d05c20b942488c0d08ca11040438c27056a1ebc147836906da313c6368347040a322c0fb89dc810f01c462f8c3b038a018c4c6808706d200ec62740d7804606e460840718046304406b8071190206bc105407181ae01c45ff81a90422325461d802318220b6c17086ad05ca14e47988c93050a09740db8c4f085e2afc63b8ecb0d322aec317812b151906de3938c7681af30ec63b81b701ae320429c8ecb1eb61c9c6068bff03a204b45df40d7865a06dc06b8c9106621ac435585cf1d42322a198c3d90b9e322a017c023182200bc35786ab02be3e7412c8c930d223c6a0dbcc770422325461d8c4f066206dc5df83330672320419d878118190cee19d8023182200cc136433b8a4a008c608850d00661aac38a8f351d521f340af8fad0aaa0964649866f0b510ce60118c110a723b2c34c8c0d1f82013464581f70e810cce0db8bbf0662008c6088c4f18ee0cb46408ecb181a01343a081f7191631dc61d86990a72143c2b2432d8bc231b20dbc32d06663202018c023182200c40db4331989e0cc46408377177e0cce19d91ac866331dc197cfa318750cb629c8c4f18ee30ec0118c1105b60b9403281d1070e3ccc5ff828512d6324a108cc3b042231da105ce91184d06de0718bda80e306a40118c11036e06ac5df8071184d07ee6278c8b00463044173849305b6121c5ed820b07d207ec4fb429f85c60b6413e40ad801602b48a040b1801602c43f8426f8016146c7e241eb804e0ce403c40ed800e3c9a06fc00b1b0240ca046c3b31c721e8a02dc2ed22d9015e80086890551006e24e852a802f1ad42644011861a356a005c26f01be13bc27084f3011a005c228800b0dee186400888c7114a233c02d85fd0b3e45ec45440118d5a004402d84f711be12ac17883948023126418591790b0a329445081130aa624aa005c08d01be005c228826f0932015c197801b00220eac25584c10992048c23587b31c7a002c45288bb1cae07ac08980c501ce12da005c0df011a005c1d580ed098212ac228800b09f903b61ff80ec8017023406f801707561304235801b0022048c181845100ae13a4270832f00160cb40f580e101d2039c1fa83a7096e04242b385b9056e36946738db50ae2341a137c0df116a023400b830b08a2236c2ed805b194a1614089891d121a13041d540df811a037c45a88d5093212c426487b31006175473c40df88161aac046801b00160c0c254826f01be3de48bc88a3048a242442880cd016e21a409f8e4b021109be24c88e5076a0cca06fc30d08160eac04684b3202a1ecc3df8e3d10061dc46aa86d50c4a33dc26183a1070a0a7c06f83b504de0bbc190426fa1b220e206fc4a908e21aac1988449011a09bc20a830309520ea427784e10036004400585230d2e1a2436685a3016e078409f82030212058c7ab80870ad6037a291c5d71c0d0a7e254830309de138402d84670dea0a7c7b885a3224a428c05b87dc881702342fc840b229e12cc26487b51c82148c4a18923200a251a291c5f9061a12cc8a784c90fa216cc29189068bf3453c46a901b115d102e205808c8bdb0bc42a2c5210991102e2f6914f081615141858ca522f217d4123810b114620ac32a852e8beb0c2c8bb4545a29e251c80d8906881712cc8a784c90f6638f420582f123320e542a245eda29e08fc1d0c4b307423b6a1c2c32f1aaa18941c245db91ca016e209805a81db016c07645d591aa16cc45743a1900621a41d08e788ba312c467b45af862e46422d3c0b70405163e08881ca8a0b17cc33a440b928e24ac202c31920150ea627484e11f6e15921d1c0c51b650de61b6837919690e862da85b310b50e7e25084190206364a137c26f11c2102c46c426f8802))))) (q (q (q (ReplayFast.packedGroup 6 0x2420540d78012035a1a3c009070d0cee00483aa8463002411841fb801207ea058c009016102b600480ac81bf002406f400b8012002a19cc009068d0cc6004833a865f002419c432d80120cc2172c009065d0aae004832c853b0024172421180120aaa0e2c009053906e60048210822f002408b41b7801207120d0c0090371054e00481b6829700240a540cf8012033a00ec0090039016602c8f68829f0c7c18e81a08013002412181528013141c0a780088a0f206c1228152814b022428380a48b9f022405241af9b76360c0d78d5c8b73200c71e84bf0b7205122ddc49d1d0a353a2dcc94d0625169e0b38ff28b0f260c0e5896e8b0b1294366458183b600e40ea42a7854e0a84174457184a63a52299c64904aa0aba292c69d0d021a8a28ec30322b9039618d8fa703c208ac0cb823106361abc3568e890d6207841158e6501c90ed618d81e10456065c3558301076a43840db43b586021aac18d81e11d7a0ed2281c4c10c9a1bac18f86e489fb030c82284f78b3a0aa46b9820689eb0c7485e432d85720cb20fec02303f913ce18884f2830b0dcc0c241b1809e06c21e4c2b907910586286816085b70b7c16d40518a2a0142275c595205d0a5618d829489cf12ec388444b85fe445a078c2fb01e10cb618d832c85cf0bcc35b42ab85720aaa015c02b08950b4e28782d285b70b9c16d44e389823b1c243840a89c3130420586e482eb05d43d944858602167424244d789ee345410a8d9485031aac88641538502053e0a9814f08d912de18f82e888db0bfc2d34281906a00241238816829b05347d842719efe3f720aec4bd0921029601580a502b9087613b82c082ab12742a14151856e12da0a6c7691c7a200c141401985e23ec200ac2f109ae1dca007c4e7059e43e2004c151029e13ac0aa85f300120af415d868f0d22075c0718015029a003c185851d06421dac72085550a4a227a007c019001e04840a78835110e044467081f51a51053628188be802b0c0c0a6400982aa13ac27184f50012186c16084e1063a0c6c27e821d0012055427184f50c3613ac16084e1063a0c6c27e80150502212200ac00902aa138c27a861b09d60c0c16084e1060a0c7418d84fd0a3a0c843b484b30ede1e7440185f3202e005421580ff06421db43858151029e10fc8818674802b23cc67b88568013055427582b704ee09c42158009110e22fc45381110622126c1a4840111550026275815504e209dc21582b70be600240078019002a14cc89e8571108624d423688ea8ae30c2c19087690ed638f47208555113e15ae2598edc8aab127435c453389d605541388277056e17cc0a8814f095204fc07181d70a9614cc1778833108614e441d453386160c843b4876d1c7a1c2c33a892f20222272279c11121490a0e7ee82831cf10876421823710bd055610e853309d6055442482ef061624bc2598555128212747d884910ed60444720889d0d720adc279455585de0c2c27084910222227418d8281846e21920aac21d061605541404521896613e624e84c8850313ac29982c1043a13e427982810a42395443b890f093a44fc8b545219106040c48c44f99ee2138418e86f485030a0472a824510950a0643b890f123212741404155843a0c2c2758155029e0adc17d828501fe13e429081110aaa243c2e689188aab0c2c72a893509660ea2290c8911caa227a27cc4e109f220cc44b889105de12cc290836c89f3155418f84f88aab099449d891f0a7312648bc421d8a6613ac45f84b3118a0874465849d22f2132444387b5056e39043b9886e843b23140a880090032138418288b1093245e47da8887056e0c7418d886f0212234442a860302061f4410e8d1a8a6713ac15d8533110e22fc2598edd1c7a1ecc259836d116114ce27582bd0a3a0aec281852509663ec43b7879d06da2242292c4eb057a147415d85030a4742243b48e3d2021147617682ef105d140e43d889706160bb40888491097a23fa27ec8d110aa023445543f789520fda275cea702a2054c27c80dd045608bc18f84ea829b002400c814c89f313e4416824510a913e611c823f106913de10c82171a0913ce27989411106180c48c44f389e621dc2fe888089e717fc303891489df092c87c44e9861a139e6a788010ee245aa270c6ab0606396a26cc6f51cf9134e25984bf097a2e3a137c29d1d7d08c618d81e104620bfc174825304aa06dc13744c388061c9225bc18b1d75124e118820b045512467ec814483830704847448d8d4a128438e448783d21602231ce3f0f451146256836c886b180c21a440b8cb6195c06743f59ede07fc805426f83c209ba1dac1e11d1209be1158e5904de080a1d9c4c10dc10eae2548e251ee20e1c89143a986160e8685b814487330bb47d841ff8f321cda0d6c025035a013c3e085ba83fb07f40ff82e8872b14cc8dd8fc6836306c41b1438d81121c5c79b41fb89ca0ae412684e709b607ea1c3c301221e1b1c73e8593019d035e29e8e7d0af2035a035c06b1d390e162bc853f019d0df61f28d1900510db624c84c886c310642568442869312cc6a9404180823fac1a5851d0d99002e005837c868f002c83a4345801640e219dc00b228d0ce6005912a8667002c82543318016418a197c00b0d950cb600590be85cb002c81942e18016411a16dc00b1d890aae0059084853b) (q (ReplayFast.packedGroup 6 0x12cc89a450d8a6214340d646d58b263d9428e408f85c2023a04ac57d0129194608f811d0039191e5bb8aaf00622d922edc2ed0bb50d1e25486510c8e0d1a368c4831ea91b3612682b48b37166c2ca80ce876f0edc1f446cb8c260aa21f3c3e320060f9a363c023212915d666481850aea371a361caa316863b645a2439b890610941cd45578aae157406746478c8e19dc3614031820600c2362c03707ed1b0e31c851c8d730aec0e946b7802610940f94165817a059410346a389321a8a35acb191622353c54a46a78dea3dc2351c49b16d1061e10182070a1e061a348c1631ca6081c35f9056801b003400181088d1f175c33a412d825a3472342c535045d0a060f0847b01ee0a02338c32d20b2078c14043dd9eba0f7428e466d8c0619d2334c18b0569199e36381b88a8f126c19b84c70a8e0f32332c49909362d82331c18b03ad191618186eb1ee2421c172860b0c89194e37586c7068e443c322c29d0c9645c2321c77b0c8518f685c81088c77180c0818fbc8c7316642c980ce83fb07f413f46378576184c80f46358b6e130a317c31b1c5517be15185ef0cd118ae26f8d588c531abc75e404b80961c12000c04b0001188602587c28c37012c380460980961bf22fcca770f462e122f8c3fb1565141e17a919889f3404457f44a1897a2e0a239c18b04ea031482f438f893a0e3c29044398aa21c3c73744378e6a1cdc37c875f216110d625e84338b6e03343d18809098510c683d8edc8543040c21a4127854203e4093428d851a39dc1b6412780da049a1fdc4090b66456a1f6c409231d0f5e18a8409019a46321a5c24d056e3c621a1c2df20f10cee19380ce8657194432380ce86530c7432c86e8864f108c2f843258dee1b92112c2ff064504ee37580871c4a14fc18186eb010e0b942bc833a808b0c0c022834302760fda0c1c6d701ad0576288850f0a39012e025815d044a1a9c24e8182844b012c0ae822509621a9c48d84990c410896025815d09620c9407f8327044a0fb447c4045808a3ac44a7851c864f0c94025815d096203fc11288b2864b012c0ae85f909621a9c19583290c121ca2112c32506561264112836c82bb012c460891102ba24dc3558319097e0c9c7d8916b05de21f442280b707ee03fc1d481111132392c11f8860864f23043b4880321b224020aec4bf06560ca400c848d0ed504ee7f5851c80970d2c025815d064e24dc492893d11820c2c4988325027611cc1eb80ff122218ac1fd887d07520444085811711310fee1768603086e0c821ebc3f7017218aa09dc8c102762444192832b086603fc1fb80b7048a211209dc32b06521e543cf87711f620b3409d4327864e012c0ae83d708e612641fd8303124222cc30484c1085603fc18583a9021604444498edf0b56045c43c916b0ed21d6431788f8822f130476f831d0cbe0c0c64e824d1f0a0ad413b854104420aa4821811687f7126448d43d7864e0f5c46984b309921ecc3ac84b3098245e44448edf0b5618bc45643d7896610e2193c34b117212cc21c84991215057627c8507122104ee1eb872a80970d2c025813b02ba233427c88c082bb0574494830b120a24dc20484cd07f61ecc433875906a616ac193415d89f205721ebc4bd120105760ae810b0222226448883c90941057618582f102ba2402193c327065212bc1fc413b8696012c09d894483070cac19484b30e5104ee27c893c8097012c09d86eb11ea0c0c490893d09660c94195849906da1ed43cb8433027b03fc215413b809604ec47a9001109e0914469413b809604ec09e88e720020914420413d9ee2389418184a901161aac31a84c100823fac1eb83f7084a3ae209dc8b30c3622cc7b885f3064a0cac21887950eb204ec04388ad0b562304257862e82773dc42f9832b064a22cc21887970f6a249409d84091159012e02586eb127a103c490849b064a0cac194813d0796160c28e85f30862327c266413d8f1a060a025c3bd060612a47128f710b0617cc025862b027a18d449284b30c5104f61de862b064a0cac194893d124210c4207813d0f3518d63058517064a0c9c04383851b92189c6cb462f864e0ca420483f889f312cc27c462d8f6e1332250c4a110f918ae3048911093e23b2304c4990936238a27cc32906561a9424e871d0f6a13e2250c4a10c1110e61958329099210e43d982cd0e550fb620483ec8c530c941958329189a1ca221cc32b0652005c1688728869710e41a545f9860610aa1a5c5f91165010618184a900820fdc0228ffd0696146428e46278d221a5c36443d185720f42310c32b06521ca2283c8c10a0e24c230cc1030c3110e619583290bf212e408984390f4e1e9439e814505a21d8c30dc499118110de3b384368c33180c21b44bba13615921f6c4bb064e0ca41f64609864a0cac6a786071de918162f9851c8bf312e421c8ed322c50fee06683fa8bb716cc40643fb864e0ca425e83fb028d0fb686c85b307d917563b480188a0f0c9419585fd09423bd4802443986560c9c0898442886f10dc23a8438823304c408c8672835b0a3c0d6447b826e445408442719c7a200c13843d1849a0f42018cd4f00621ffc23d879d06d9138e55c8ac5172a181c5ce44e183ce02621dac04321bd015610a80550301002600483b48817002427043ab8012138a137c00904dd0e160048384870f) (ReplayFast.packedGroup 6 0xc6c0f085530ee61bdc2e083010012034c25b862904a6054a3e1c7c313c913fe25984fe8f8b45e454947c3a03627623e0c4b3202d1ef65ab853915c9116e3ac8e3d075a0fe41a6845b08c2105c085872b05a205123d8d17913b11ebe036812082e31504833415382a618e4104820703ca04ac0b880ce8e7b2dec392c4b300351b1e17782f11405030e17f80c2813304ac04c4509893614221c6c0210719177e200872487bb177c39e427984f21b1a01fc03f07b9199e375866687db12bc1f647ab8a1e15ba0a8c31b02a107ee18d81fa89230c2c24847a7816e0fda3d2c01b16b91e6624e87988bab17543d1468f9c7a1ecc1b6912d0a562d9a0f8c30b00350046347801103e208fc52b4011881200423cfc0cd1f69151625985448f3312cc2f647838936005a38fc2ef002d1a3e20780108cff0bb400b46719c7a1ecc1b68b108bef2a540188b1089970c6424d83698fa208647da423585fa068436441f180220466204840f161d00460f883690bee046433f82350966132c3df87710ce2004452f46718966132c3da8e4107f629ac2bbc589222108d633f84b309961efc3b88019150904662fb836903e2046452c830b0966132c3df877122d608d4517830b0966132c3df877122d60fec5124235861612cc26587b31c7a3b7440183030c2608d43e38577048a26da2bbca350c6e15da11aca3f05720934122827f1382058c123896482330da452c85f7061612cc26587b30f6e1c2c401811922b60da40f886f51ee217cc3e3868f14d1046618185f706160da40f88a8314c245cc24d84cd22f20bbc17687b7147e270451787310e16093405b86a707ee17cc07f827704f608d408c45f786d207c45208a4f093611de80d8a4286d308fc0f8836909362c6c0468b0e86d307c425984cb0f6638f43d18271164d07c60f884b3061611dc1b4867f09961ecc3df8e3d0ee20514085901122d617dc00c8621947a0f2451645f7803228f42dbc6f70aa511de23b836903e20c2c8b984cd05d60bbc17687b3136a288c71e80b720220fdc3cd8a3288ef07c418584b30936132c3d987bf1c7a1dc4808916b06d211dc37e90b9143d11de1b484b30936132c3d98e3d03e24044185814502161efc3b884770a02197c18e830b22d609144d78f85048e0adc4a44501848a26c223bc36903e20c2c259849b09961efc3b8916b0f6638f480887b70e16130423b8edf0cbe0c74180830b0966126c26587bf0ee245ac2808a250b6e15de123895c8a0316ac18584b30936132c3d98e3d028a042c3ac83ad07f20d3423284170e560b348b9447789821ab451d8a1f048e255c0b180b708ee11b41fb82e305be1ba4338918500f646521b4c23f03e307c489d8369148212cc26587b31c7a3b7451885530966293437b91990a0e0b24510814502160f2220ec4b32276132c3d98e3d07fa1ed47208edd15b638644ea43fd9dba2b3a1cdc71f01410da60f8913b0966132c3d98e3d06d2154c18a87a3028a2c3c0858b250dee141c1e48a9686d307c489d84b30f3107c61cd8a410966126c26587b31c7a3b7451886fd1496130476f85ab0f721f643da87970f1a1d64429843b14860eb41fe83f90196031c3cf89b30b1a3b343fc85e30136027c0f8850106d215341fb857706aa03fc3c18e7b0c1218843e7841d0bee3ef23cfca430966126c26587b30eb2130471e8edd14623b7c2d583ad07f20d3437e8a4b0cbe1edc39887b50f2e0c0405b83f701fe1e6c51081310216119420b863b14891816375808688ef189432d86570ce618e4302439b873611dc259849b09961ecc71e87a3047227a223bc23913cd0e6e1cd8b0f1f161e8a1cdc477060212cc24d84cb0f661edc71e8731095202dc09f80ff062a1e8c0a2810b026a01d418080b7095204fc3cd80b7063a197c2608edf047a1be44be909b0a7e3e84232804307351e6e18e865f09823b7c356824d193a041c08291850256150408f86cc8b6f0adc0b18ebb03260dea23bc4b30f362c3c56781110f4603342db81cb0e7211dc643479b8966126c3ccc4cb0f6638f476e87a315a118b6398862c8f2b0bbc87845bb964a2c742dd8a968f23428430a80ce8d8b1a5c34981d482fb0cb41fb416d82fa010c01f83f6806b00d43624039a136057201bc039006e0a7c0b641ab9b2206ac6bc47878e5e1cc43cb87b70fde131a1bdc7870b8d05760ae8564835b14c40d640c3a08a030c1bd412d825a34e2392c4af0e4917162bc85c4850b145c142478783ca416a3c0c46108b63ca41cd46c189821b5c23241f38d82164c0f942018d5a08023bdc49b09322d923bcc50f21b51be62f286f88ee7130476f476582c60a7c72946f98df2171a3b1ce910ec515c608e85708ec72f7c37dc1db0df6074a3a9c16703ad06d66dd8cb3036a360a3a8c4db1d811d2683b845a8e831cf470185d71c111cf62e985dd1c09077e0ef82068e67058c82b8e5286f7080c1bd87278412146c1014717832e047c7a64711895e141a04cc01d02a6026233fc49d0936297a22ec4650cfe11720bac1751c651c3e5698acf066e2b322a4c3570a911c2626085930b320b841c38ec687670e1c1d947058b3640da381c5f3200d1c06252833087570a741d546fd89821bac71746fb8a2a15922eace3d0ba91be60f28208896f1ab40f084b68ddf03347bc46e18412081c021812a8dbf))) (q (q (ReplayFast.packedGroup 6 0x145c2d181e90a4e0a0c4fc89c70812016a141c2ef0505095e00480950dee154c2ef84b1061a095c36382a307fb10243d242a3812a002437b855322da177a12bc6f700220c6c04a81e105fe02dc24184f50a0a082401190730af2392c2f58e6921fa0a8c06c84d504ae191a141d0f105061da21d1c5b3161d00260088095001212cc1d1867107f90e8e1d1850316362c3c8a8901a87471b0c58c82110bed002604a800909660e8c1a0811909990e8e04a8b170012279c2908b19096600441448b0f023213343d987b50f6e1d6414187970e621c2c58d8773023e16ac54a8b11020618ec3018619026204d423e841b0cea19cc1bb87bb07f1002605b82ff012a12cc0048acf02220c448bc849721960e82004c09500220a5400480e522760e8c58d4711a27645e456744af93f2280c4eb84af060e006a361cb1913ce0fb4587469786160bbc81a43418f6638f41fe82450681177e58d830b0e7914862908e77008d0d0676e89d681070d040418561074d177656d8ad10e222a1a0b4c16903b916ee04280ea823f12a4181831f09821ab432f8773193a16fc0f382210d6e1b3408f80b102f9167e37b91190ae316fc282442388463f32293c31b1e09141617f80b71cb2167c27ac2ff03c202dc393448383c211b2224ce0b07ed04860a890d4813f0344069801c812b12cc80b80950966126c00887b30f6a1efc71e8e410ee23b74207809f02420c2c7188577048a44dc8b582470892278c28187c28893043408784b30f6638f476e840f0f6a1e3417f81e1016e39642c184491ca620641cd8970889321ac1cd8a8a8243027c04a84b30f6638f476e840f10060044224841d0a060482224c09f012a12cc3d98e3d1dba004417f81e1016e3964393844909661ecc71e8edd1006167c2bc835302432b746918ad0813f025425987b31c7a3b7420787b70e161ed4720878d0936027c7188577048a44dc087810d024227844f1883102a61ec41cdc49b018e3b343fc802d00020e6a0a9c5830bba141428e41218f6a390425987b31c7a3b7424d85770f7e1dc43db87310f1a004417f81e1016e11b472c8023024212a41fb80ff0086120c0a990a30d4d120e2c1830b22d6126c2079137096638f476e8761048e21ac24d8a8b1d9a1fe4063802d09e90486185916b0f8a091c7298976813f004404a84b30f6638f476e848313aa1ee43ec840f0b1a090c4b7841d095222143db87310f6a1e3424d8ad120363b343fc8add0136027404f831f07ee03fc27a8107020a1c3c042826706620484069818d045d0cc619880d101a60cba198c22f1f3e06341974267863e1aac2d585bf0b82178c198854b0b4605ac81281d70442099a27ac2c1026204d4087810d00ea0004389807906ca0dac20a87631b45120e25987b31c7a3b7404a801105fe02dc72c85830462112600881e108da02dc1fb82ff0046126c568901b15ba0e2618f8153050108c625987b31c7a3b7456c87b51c822b6c77785fd15a502562599017012a0c2c25980110f661efc71e87711c62051c8b5810b018a039411886550a5e1c241228247129508c600884b3012a0c2c3d98e3d028e03140728e3102160c6c11886ab06060e241268f6d05d208d437a865f0ee60884366438980221ecc04a828309660c2c71e8147018a0394718810b0f7e1dc48b5849b0ae2197c38f831b048e252c19bc18b1abe03ea118c4b306161ecc71e8147018a039424d86f70aa60a0c24140958966405c3da878d002208c414a80950dfa195424d811907122c9c4fa8b310b1a1fe419b8b0d0892116e15d818b010a439a224c9f50486261a1c4c7b31c7a126c869810b0a5e0d5680d89e9048625f204ac4b3202e00443d982830f6a1e5c18184a90d560c6c259849b02320a5404a8355049a3db417481e7077608d437a84c10cbe1dcc2d5822108b61124366423589523894054823486ab004435584a906061ed43cb87b90fb21ecc1418295012a0eb408c87b70e161cc43c68759051212cc24d843b0402130432f87730b56116c2ef83f908e2032c1b283890b1a3b342f1809b0a4e090c1fb835501fe1e2438d8f3702690e264f889eb138a040c301863b026219cc20d87ba812b2c8c59389e9012a2c7432f8417048618ec4be8151152d0a5618186ab063602dc725828107ed080637a8b4313ea38947b885f30a2e19d4121816d0a96153c4c38b0d012f062c7d74095964e27a42a98773040216fc04a83bb0486025c4be829504e908c6259801107121f1c80b87b30f6a39043c687590caa12cc24d81190b7613d45a28b2f0d5a3d1426083530b56116c2ef84670d2e03145858717066e1fe42c6823113e513d6259849b0f521b0c3e489f505f60ae464e8f4509ea0d4a361c31b05fe078405b86291cb21c9c2c184930d76031416486de8b771b0c10885ba8f8f12cc00890170f661ed47218e410f8d1f263d4850713890e2600886f70aa61f043d987b51c820e240088e430f8f126c80d86c3964a011c4f44571861645ac259871f13a5120e00b801b05de28721c4c31b168a1b0c70c89f507030784809827908d90a0e40183130c4a39e42d58e3d21a6042c7ee80c505060c6c86e8197031643ec7cf82c705b20cb42b880b1027e120c24086d108ca11c41c4838101d51c2615c8f5682a70c7c835831f03c21c247a78e370166023e0b7808e8013) (ReplayFast.packedGroup 6 0x13243da879713e202544f5409d893600448778a43136603fc2c6853707ed000603c816f0b4a126c25684c90f6e1cc43da8e410f1a1ecc3ac8e3d00b61b3c004826b02320eb43e485430226395c8bc841d13e6232416880cb018e163439487f91d9a107c210802d0c3600043f28713013a19bc327801f0c7e10f42d883f8813b163437b8e1b048611bc09983651d4901e600481cb001205bc4f6858d00b608c459b84b3202e1ed412189810f6e1cc43c6840f051212a4181849b163e08e43fc8ecd148e00b404d809d03160fdc07f80790dd6187415d81291cfa3e1c8714079801222dc0988135021a043c30487150e9601e40c0836508de10546c44231896609b20b7c16f04e6002405b805b039608c485c826903c20c7c27a85051ca60b84272903e84d3126c13e4231893612b426480b70d5a09f418f84831c923d3c134858307ee08c213ed17904e109ce0b780090396126c25684c90f6e1cc405b9179095e1772138c0111461072e24d81ca82df016c35684c51c96131424d800904e212b426487b50f6e1cc405b84af093602dc284829f00b60c7435682f9049a0ba40f184cb02de09cc15c83c9072609f4833819d065909ce20c84ad001211ac37b8cf1091a0eb41df83c1164505be14f80b7063a1ab417c824d05d2078c839816f038a09cc7c28ebb20ce06742a0832d20c21ba2139c2b904e61bdc8364193849a0c7415b81928a13004452244cb802229320c9c6d3034219740c98eba898b126c26284cb095a13243d98e3d0a0f03940628e568997002454d8295166e00c459444c5801209c405b849b095a13243db8731099612bc26244cb80222882262c49b095a00442838a4c895f0fdc07f90ee84e3291c12bc49b225e033458f40958c06422a02dc257012a0024138849b0616150c02d42718012025412b849b072e09c450a83fd861612cc177878284e3126c1388397895a13243d98e3d22c509c6259830b04e22b0c14f8247134d0a7e05b82b702c6394c14f81e3065a01ec0c88c8884e345ac3b7879d0a122e2212bc49b03f609c404a84b10012095c25787950962277489c901684af095c04a8009049a0bec265834106363db424d839707fa1894254823502a21bd430982b921a90ff624d90150f6a39041cb862507fa05442628e1904822692262c30d096214ac50943fd87fa26ea1a0c245137509c612b80950936002413881fb068111f60b187dc868312c424d80b708fa1ecc71e8803048e17441a081e11ca645e44b944af8ede11163ce901684e3111412b8095093600240fd80b7052a11f43d9824704e111f624d901484e30934138895f056e0d0c72944498d56392a222c095093600240fd849b0bea126c1fd8b8687870fec4e4439d81360f0c2244257812a002412b839d093617c21cec49b05da0e721e8cf1521e60422164c61307a108063128150812b00242578f971672126c20784c50f6e1cc43da878d0f661e8471e80950a86044c8bc8e5705922b74062919901ca2d144fa84a90606163410090ef01fe04fc04d83cf048611f44c384450c4a4472100c4af00123e5c59c849b0a860b248cc8b4506061aac04a917915ba103c26287b31c7a395c06280e50f6e1c2c37a8201046a07a429344af801212bc24d840f03f6163c56a44af8012126c0fd840f0962126c18c8ec9202e16bc36f8d690c4a1ecc52380c50b5638f472190d313da042c875824313010ff670c8a7886833b7451b426d84da1ea20e5cad50222072c136c401163d09ae5928e1913d101f603e80ea84af126c0fdc3190a85025652780111671016e8bc8b0080230c542a1400980b6002404a801104d607ec2598503061644b4363801683f709ac008805b0012025412b826d140a0bbc0fd426d80220254004805b04d6095c258826d05de0d041b689fa84db0254004801104d6016c12b830b06421da4401826c84af0c2c08e8257048a281212bc4b104ae005c24c824513f50e2624c801683f70c2c5788173896640d208ec65506360bec15c81fb049a428438487171eda033c08e82ab216605cc00e827f03ce09e2135c01100b609ac281857106a509ae00880b700b6002404a826b052a0e241768095001200440f084af07fa2d7c08884090d46072a1fec095001200440f0859f1ca61ef41fe83fa8b3f2a9c08885238b663c82257caf115ca2a241fd8e5307fb091c655438986160c843b48e3d10060e24136d0cf1a462b92135c1e1016e0bfc10485830de609ac1858fab04da0bb455882471ca6266a135c1e1016e0bfc10485050af2139424180230636195487e82e91cd209ac06c869b0d3a119c7e9426d95de433c5bd425785de0bb44e3405b80120254008805b04ae09b41fe82ef13ae45e424c89fa87fb0c2c19091730ed238f42598edd08122b921c4d01115e109b618186ab03c202dc24183f7071202dc1fb81ed09521bd4353821d08963ff46748da11b7206a4016874708e2029c07a8365010a1c8469c8cb30e2a09b2151ca0105de148a12bc0950012016c185801104ae177c2cf84af054612cc1fe45238a462bb2141c30b2069095e258830d00362ddc1328aee80b7002404a801104ae0a5402d828305de0a8c259830b002e12642048b5685470bbc1859172850728144fc830b023e10244e382ed22e5016e0088257052a0c0c3558009012a1b3c37a8f711c4a)) (q (ReplayFast.packedGroup 6 0x3944131417385ba108a0aac2c70a4e0b12035c06b0a7e3a4411741439b4233a41e38db0827f077c1718284821f0bfc25b403f821a025404e803f0002002408784ad2172044c09f814302aa02dc08c82a282ab0fdc07f83a88287046458b413f959e41741d782ef01fe1e9c4eb410f95d219948bc409d812a00fc000800905f6027425687110616043c8bc9035075e125c36380ff0645043e0aa8aee813b2db45748b1306160bc40b94095812a00fc08680010012049418184a9021e1bac04e81131a92189c69c410f800200fc004809d0226043c5448aaf023304fc23a9178821f10a4567811b162d02765748aab1626044425982ed0921025601f80090002025404e84290e21027654485cd156102565b68ae915560bd408884b309222c4a041c49d222100fe01f810d0002002404a86ad01060274725810f0932454414b89fa821f044c25984c90a86050c3d982d106161e84588841906c21ca41f98b0e813b027471e87b322d2454411f8a588107020c5894095896600040048095021e1b0c185868f22c5043e01f810d0d5a0004725809d1c7a1ecc8969168812b2db40f88b12807f00fc24c8009000202545888429155102768b18d8d201500fe0048001021a043c04a91690f6638f42548193007e194c04e403f8012000408780950f6638f48b18a9502261edc3858731030243bc09980ff00ea0fdc05b80e7007e279c08c802904ba056433a897b0a96198a04acb1315560c2c259809522d5043e0008009021e08c40048001021e45a43d98e3d039645a43da8e410f6638f400091630326141c0fd410f96da2c4c555849d061645ac3b7879d021d08c624e913b08522ac2041c31d048e09144ca808313f907ee02389e68397458c58c4193a2c600445204181a2c62c5a087ce3316b10436086800100122dbc58d830b0d46150a086c10d000200240c08b1315d20c342589035047e0bac17782ed048e296c4fe8aab132a02dc23e410d821a064c0878001039607ec164820181fe0eba0fdc0010852044c79085b3154d072e08983a31e41043e0c9810f03f502563b7879d0129064e00480011626043411f8a5b052a09144fe4181800207ec24c828b15cd04360008009021a12745b681131e4216cc5ae413f862218cc76a410f8f261dea086c10d001200040fd830d096214ac5b6410d80022c6c000800903f62c4a04ac36d16c1016e196813e8003043c004805b00020254086849b072e126c3e087b30f6a38f47208577039606043758f710c16184414e861d048a064a0e5c2451425064e80889dc83030c2c8b5816f2172273411b8a2882df284c11b8a78821b0254000805b0936002408684a92172194c1cb810f0f820c2c3d9916b1c7a28a43d18ab2821f1dbc3ce87c0821b126c1cb80b705fe126c25990170f661ed471e8e41047e04342828e590b7e160c88884f90d5a0c7432780e501a6043a086c57714f1025604a800100b6126c0048397021904be15b909e821b126c259812f02de13243df877108fe126c25984c90f6e1c2c3da878d140e20fc200830b1ef23294065810c82df0914508412f89660c0c0f680b7202e0fdc3d987b70f7e03fc71e87310ee204bc09a8131009a05bc14a84b7061641648b59011151d05be2599017081e08fc3db870b0f6a1e3424d885d14ca44dc086c10d02a60e6a097d0110bf20a5457e409580020ff404a80010012126c1cb87991425025604a800109360e5a087cec7090202f60f082ff016e120c068813f00863a7c00e40958002016c004849b09660bfc35686f7012a02f40f08505096e16fc1f885ef22e102f60f88a78812b0c24259801b0dde2e1a041c301049a41cc0c94003800a000c05e817c80f31dfc3e7400180f2000404a816f021e016c85c849b001212b426487b31c7a04bc2c6840f024a1ee43ec87a10952150c0898e570fee0c1406282710486161c020846b15a6350c69d8d3f06c20324387842701d2039c1a685a30106099c198412f8fee2752087c05b000201e404a816f093612b426487b3021e0bf464e824d063a12a485c854302260b440978f6d03ce08d424d84ad09921ecc3d086ad077606041d68729082e106424a86d9048605444bf4181963a090c726820112f904be24d854305a212b426487b31c7a395c00881130f6a1e5c3d08a4b0a1210647268361081e16343958631075a0ec41ce85470f09043e256849b0a860b444f584190e560eb44f440958012016c03c800105fa05bc24d89ed0966072c264831d049a1ecc71e824313020adc12b8a471eda11cc11a407982de002403c849b095a13243da8e4104d60eb42a182d10e5210644f58e19165d01e64f68b370966386422287fe8003126c02d816f00f2000404e80090232025204ec0090dd63dc471286110b4615e430e81250a86044c1828d490cf21b8a04ac49b095a13243da878d0f6e1cc404e8113012a04941608d2f21de03fc2134095893612b426487b31c7a395c062854305a2044c3db87310f721f643da878d012a2a5c43689c5075a032c063858d0e520f2c1e7824308321084016809b12ce012c1fb818b0efe03fc117812f0b560fac2f14095893612b426487b31c7a395c06287b70e621ee43ec87b50f1a02542c68243021e3b3404d84ae821f044c4be818b21de04cc11780ff00ea16ac1fb85e3007e3d8204ac49b095a) (ReplayFast.packedGroup 6 0x7842368157052a0c2c05b83f701fe046c0a486a70be6047c0794149809602dc1fb8301063e0a0208dc30115220bb4190811f0ed617cc3aa86a704be092425b410984da0424556811b145504a6575843515e904260258109016e0fdc07f82ed207a45ac3b6873105460444098411f85da060419041098212047c58a8a490632072c590411f897e43d411f880d05da28aa084c10900960c0408f8b3f14922a7458a86fd02520c545958b3306462c842f9849f0226033484581ff0291047e0ad804b016e047c1fb415b95022e3c21a8b74823f03fc37e83af02290426136810904ba2dc2084c04b016e0fdc08f810916b62ab41648a5c823f08fc54041098daa03fc1d7811509520c2c35584c10aa61dcc35b85c702123e34002851d03e6105c11f8a2b14de45ac24f87670541046e21a8ab4822b2e0c1918a7508662daa056ce3d04ce16e47ee8191018a02b4080cd67003902a60548b3e81e72b141328ac88197049469c40a9811a2c82025c04b020227ba03cc079167d025e59f82651675012e080804b167e025c56b807980f23b9204bc10100962cfc0548101167e032c32a80971641035e0c582bb223a03740e94097847229242d98f21021614bc04b40cb860612a40808b3f0dea2c8411c85b31c76292479080c50216090c4c1818b066e035c11740a99666101403cc73b101609c2025c10113de01e4025810115ae08e452480cb162a19141348b3b01522cca065c58d02022b5c08883111656127c59083ad080612f476e83a10e6a03fc3c68efb07ed02a62798b2a80f3012c08080790151031e2528151056e095c193916080f308e4524826900f102a6080804b0472292408f807980f2025e121898280f312a412682fd02a20adc0c5829b03063744863816b049e048a025c10113de012c080807915ae0c0c21580ff164212f48c4407982022a7408082f300960c0c05c816d08562c8411c84bd1492191459d80790152025c2a940a981fe042c1d08131059e1cbc3aa835a812f197c3b9831d0d560ad412a82530756165c0068eb907ca41dc20982b30d8101e63228303085603fc05c84a51666044c098872d1c7a395c12180c5130609cc0c58e9301d608bc0eb84130b820572025c10113de04040258ad702222c540b68a9d0d6601e404b8b3b1cfe140c6de8e251ee204948b880a90cf634e204bc31f15ae092c08883110b1a19bc08d82c11666130412189831642100c25e8edd08621ce439b86250fb21d7c37482910b5605fc2f1854b03a901e6080826c8097040454e810104da0404359816d00962cec73f811480972c542c6804b16661dcc59085ab080612f403c81f10bc6090c584854b012e260a03cc4a90ee616ac58a83030faa1f5c3ac8731050a090c4c18079215209ca025cb15117a044c59081ef059e01e4098804b0e5d01e60818b2a80971e343aa84030972044c2c682f30262098412f872d0c0618040fa815b1c7a1e840c483cd1cae11d406580c701e6110c025834f00f107be20184b902261634179900b07421cd407f878d07ee109c04d8029031207bc12d847886b709843018b2a84db09b458a4357897a0a0a1a6c4130b75048615c812086870bf48ba84d8864f0bf418f8617064d0ca61c583288243184c12681b702410c9e3078293053a3aec243819903410c8e25c84a0852712940c18487038909ce0c58337030608ba12bc5910b2e0712080c2450202286c12b84bf13be0c8c50485b3101a0bb41394101848a0c0c08089ff085603fc746829313be0c2608883a885270914181810113fe10ac07f83af141e197c11f89bd04d20d344e74269863e130413482930dd10b3607f90a9022d0b2e20982b308c90ad6174822105690a4e2e085bf0e0206842cb8327075509a618184a90cae196c0c183ab090e04ce2cb8700820309140998a1b0202277c12bc11120763c82080c2450266286c08084a9097e08fc4de8257139e0bb481d880c84af093430982b906964352099c101077a1bac85c8f711b7a273c50585f3010e040c185849f07ea283a08acdbd0c3904061348101048a4312080c2690616095c18f8245142e282474689df06120eb42018111206a1ce439b82cb0e1a1f64398875f0e160a4414981150c4a283c26086e9141616ac1fc83a90266054c08081f107290a8e51c82a315e909a6166826904ae091450d8273939e0d2c1394323847e26f2166c269077a095c1668245023e273a166c2451412283c82e82cd08ae282a12bc24504ad09a613482ed06160c843b48e3d048a0c267468edd13bd09a61de825904d20c2417683230cbe0d0a19bc31b066d0d36176834386160c843b48e3d063609cc122818b1d1a12440a3810b018a3d8c15a416d860612a435e816c864710a41228a0e861308fc12289bc85c30d5c2e342c985da0a8e2318fb0852f0b74145c2e304a2124a142c0c509862c8213ec6bf20a109ce123824512a109a637a826884e3348c590426d949210d4590426785c60d0a102c6eb04cd023e18081e1040a396418f86ad20d6023a135c0cd0c6905c618e8ebb1f0a05c437442699c4a1c647b84267863e194c2408eff0dca16fc333425d971610d453e4257941210d44de4235870e0c9a118c247047e25820fdc4b51e8107c6206854f0bc5072e2da83ad080603341af41938636062c15d81b721fd01ae035835a8303)))) (q (q (ReplayFast.packedGroup 6 0x3c41974141817e0cca095c4a5049a0c9c86a412985c6094414e822c823f078417c8fc2822f343c6f983ef1c0100ee01d83e2822b165c1ec84bb22a904261628db881eb0bec21540098012006c07a8109022a00fc1009044822b452400840f58012006c0848315201638f43d9801108a2127407a91488213002417e801b007e10ac07f8315095a044c1d04001877a000207cc49d09322e4a07ac237141902b60668b24812b2c740468b308117452c34f40418b5a1e8a004c01b012a002401f8041047e2cdc1eb8b1e8013022c11f8008814f127424c8b7e80130bec004842b062a45247da80cd01f245e417d8b270f362b42045c2fb001210ac05b808a812b025411f823913d9025611f8095062a45247da80cd164a14844f4409585f60024215823f096602543d9809d86da0424266409580120c542598e3d10061e8c0a285d1164e042c088811715a1022e2ce908309ed00e620c8113093212cc20484c706921ecc3da82d11c7a1e8438e81151cad006e0458a210616006c51480950a85006e04580391442006c517808b144a0fec04ac499144d006e045830b0966025400d8a2c812b022c37e8a270a72287a01cc08b144212cc185801b145a0c0c04a84a7017210ac07f83a90222287c123824512aa26bc80082a90b3a081c37a851f02ca00e2045c03f013a047c04584b3014e45e426487bf0ee202b407a8019023312cc26487b31006293c6918a4281eb293451e8247053e258a056c4b309921efc3b887b51c8202b400c8140815b293412289be81170bec2158105094e02fc365808b22ea03d424c80ac81eb03d452240ad89661b2c8bc84c90f66046412682b904fa02b45278245138102b618c80ac823f00fc05f82fb013a0f6c2158105014e12cc8bc84c90f661ed471e8e41023e04a41e48c9d0726042c0368e310256050602389b2825312cc26487b51c8245e451885010106091c2aa85830e06255a08fca4d06a2188208cc501146104060898118814f127424c8a70813b040404e81010dee029c08f82f9085603fc259830b003604a45388a850932406c5354129861612cc1d7801b075229e408885531479047e5258101149a12748bc8a31014e29142fe829f0251029e08086f7023e12cc1858141014e006c177838914e1050618584b30282006c5384141861612648bc85430a02154c0b785211375047e259811e820300fc02081008253292c522895909660db42a884d0808302ec2ce80408203129409483430b220bf437a86c9034210ac13b8141061612cc08280bf017204041b680f4820312cc3d98e3d100638c48b1856b028e042c28080c502021894330831314f504067c282b105be06740804141948a293c24c847682530bf42158129028203d424c830b09660db42a183410f6638f42b58e310a02042c08b41418812290a094c2fd085613343d98e3d02520c2c718810b201615ac2808117068104a63db87310f6638f407f84b31dba28c409490ef148d04a63db87310599047e5258a45149a449c146411b8572193c0b8411587e60d82084c409163903e618b836881eb09144dc40f3894a16741a140c18e0a033a053c9bf2326270204bc245139101e6088843702820854109875c80af062c18d82bb0c9e360488e8f2f1e3a442c14e80d101a603e42af85810039012e18a877680930b6c1164043805205dc1be402d8bca136c736401380ce3adc7f7400789c6370a001c04b0602000c05d859d1cb2129480082a9005a1bd41a185c9212e015c345867700860034370902909fa004c00380f505be03541e8834d1c8a39cc7bd90551a6d010e0258003094a0892016c04b00064004375804b000602ec2ce802d0083420c27e402d8096000c27e804b00060c042ce84a501760aa40608485040e0b7c0b380bb1cb23e3430f86f90bd200b437440398c3e0ca4016c48b181e0fa42098f728007000c016804b008602dc1fb9059021e07842418279060a00e403c8ad680730fdc82c810f01fe078472980390222010425f83a08083091c4d54039848e25d2015c2df03ca102a001c0a10086012c0018613057a02dc39940038096010c016802b02c602dc1fb80031c4a3dc4082846d0b2608740d0812b00f60654644402b8086012c05b908302c611b40f28691005a0fdc10e86a7014e0414001812b00f6166416f80ff008204c43968e3d0056012401c84ab1dba025a024c04b0d4e010c05b90830b320fdc0b1846d03ca03fc2ad80cf046a03ca015c04903ae0d740368195019e08d42358d29193233848aa8d470a1600aa053c02d0222025a016c04b0086112401640a184620282016c02d0096010c31b823104d900b6084811500590286524823d130500b60218259009607b405b83f7053e1a9c02082771ae636846748d5d005a05843a18723014e02840a1808901c2342208ac6f50213010c0258301016e0fdc07f879b01e704541d79121062a292204bc1291471010e0848043153a012c14a8ad7012e081403c409780960a5456b824b0222078405b83f701fe025c18f875b0e5a04c2021c10901e6012c10280b707ee0784236804309ea05ec14a83011cb2046c08f8ac902223c842d98ab4823f012c05b81e108da055c1fb80ff05da092c12f8755204d046e102830b03c22a4458282ed029a0c84214818f0ed22bec31c90fb068e05ca079c04b0212) (q (ReplayFast.packedGroup 6 0x3fc8c480ed013a03fc3da87b70f2e1cc485480c281db04f409940c38982005c01f84a50cbe1dcc06184170c76291411c89ea8187117c2328fa905c211c205fc0b9060610ac07f859d0552396436a8f8d0b8e1dcc56880410265000600086cf163e2ca4204860306da03b43da87b7026a1e5c38586190c7619b43398027083615342a786431fd102b612c8017060600fc215800d01fe02e421d90ef022611ac78b872d0e6234c471e87b7058e395c26680c5069a02fa052c31f0d5a197c15a8772802f029400b80310f322cb2052c38f002f005c05282ed0b6e0c2c8b5876f0f3a12cc1b6828315f1019603280ea802f029425982ed08520c2c07c8016814b029426084b3015a293418f85b7028a189419240ad862a452405640a5966e00fc05280c3164a102426687b30f6e38f43988e5721de031407f80e5085627cc12182d901f62612061c113095a00fc5268315074203fc82280c313e5048e29d82b080c30184091414588622b6a06ac4a5017205b4215878101fe003474784670c4e1194247803b03b206ec0a4895881032b6c27f8b2e806b275427f89ea800b0c0c21580ff20020024256843b000a05240994005860610ac0068f171c4a16447b885170372182c800816d01720ef425486ab063a18741618f7d070a082c31e8eb90562001401a80810576189c06a8d75028905268c4813d84722752099d189146104ae05d859d06023962094d05d075e0bac09e412188122c9a08fca4d02ea2c9208ed1190b7e102a08bc175163902b60568fb4822b12cc1859130811f1ab418f80b320d6023c04f8599052e3922038c51500e1024e233809282130c6c786410189be064a059c0b3023d03ce00d8a2a8013096400440f185fe41147d2820281db12643c340d19bb2347c2178e1681472cbc05189ea818f042c24840c384722932060ca4b00822c8a05fc41108122c1a05aca9720362a8a057c1f71b5d029659b8b4102022b6a051c3ed1639024e850864d06a641a414e40718386051a031c31b0701011e356831f20d6018a005c00b008e1ab412c8009063e41ac01f8063821e0be40f080bb00de047c104872700c60072023c00b007e096400482f903c202ec10485950e4e394c03780710d961bcc25390450186112c023832d0a4a11a406990a10656030434d819b0d0901c612c8009001600fc07986ed05f2078405d82030046394c0aa8047012501ae3e890091f6a358c652404780de03d405c832d01a601f2005c03f01ea02bc051849d22f2041405f82fb00d6002c12c8009008e0c6c12682b91eda0aac0a4827f03ce00740cb8d7f072601c40858e930de618940db8681036a3c8c0b58953048a261a023c49d0966011c8b4836d15ed011e3d987b51c7a390402389dd22c62752051c0af01ea041405f82fb00d6002c051825900120c6c12682b91eda0aac0a4827f03ce00740cb8d7f072601c40858e930de618940db8681036a3c8c0b589ac814702948bc8adb01462be2057c2590012002c035811d015e127425985cd016a17b44ea40b587da091456840af814a45e456d824513c5029625984992292283434b8af880d700fc252800b016a096400482fd0c2616142c8812107b603d407f806a81470c2c24c8543048a2772035c06b0146029412289da814b126412287c2814712cc184406b80d601ce5698add0932406c568406b896604442b58e3d0f660db4598802182863c82005c03f00160964004806f00e60bec05f80b908560cb40cb80d3049a0ef403e822f08e200bc6788d0f1b22022405280af0ada385429487df036601ac1c8874b022e1c8407480a300423362057c19701a608bc0a882b700f614f437d40a586363db403785530ca2170c33082b480e7002c052812504b2002403782fb08560cb406980b900fa02bc0698072814b0964004806f05f610ac19680b90016031c18f86e7098216fc372840b04b20024069800b077a01f423880d100f606340b581d70f560292068c4710211031e12c800900de0bec215832d01a602e400583bd018e06a403d818d069a08bc2388e671cca052c6788d0f19b236447108089004214c4354874d0145031e12c800900de0bec215832d01a602e400580af858a01f4049c4711b7101f6209807c80df079c06880ae80c7034c145400b8266096400486f5063e018c03780c7031604bc15b80ed1c52002a037c6f700c6096400486f5063e04cc235866b05fa02d40958293017e02e4215852702f203fc13b81e70b0a0ce406981970d9a3a4c037831f1aae08bc07586db082604544bc83af1319018e12c80090dea04cc09280630dee0c7c17e80b5017e02e4198829d1f9e079c049817d069a01ce035807280c7096400486f502661bdc18f846b0cd6129405a82c5017e02e409484d500c60344069821f0665018e7c180b9017e04941de80f100c632b40758413008a05168aa8e5d028904a617e831f02524354174860f03ce0a740be80d3045d04ce12c80090dea09a437b40b589b613740994081882602d404083e5070a0e92005c31f049a09d464e818b02a204bc0f3800b20c905261268527004609fa039c07b031a01ca052c1ab1af2343c70d8cf103f2029203fc07f02d1051e117822b0a6a0b6a096c12d196500ee07480e313a202d4074803a828b326467d838d19c1050e58e85b3166103c63be82e303ce) (ReplayFast.packedGroup 6 0x65e11c82450139051e0e48146832b05bc2d284151c1a0596203840d02c9064e00180fc831f145c13f418989b642ea07bc0fd0bfa03da0c1c0030ded060618f81e1007602dc17f8039207d0356066824501a905fe0b5833a82fb11ac6a4417b8dee001a0bcc3dd0e8217642f08e2282ef0b5c84c41758b1603e2050c09d0f46029a01dc0470075000600080a08007000400141738002138a0b8c00120a905be000904c82db00044de4169800229fa0b3c00116e505960008b5a82c300045b8415d80022e420adc001147105660008a9082af0004575415580022b7a0a9c00115ad05460008b0282970004582414980022d220a2c00116c5050e0008b2a827b0004537413b80022e6209ac001141d04ce0008b4a82630004599412b80022e6a094c001162904860008b08823f000459d411b8002273a08cc0011559045e0008ac0822b000454e411380022b1a086c0011591042600089de81fb000450c40fb800227fa07cc00113dd03de0008a1681db00044d140d7800225b206ac00112a103360008982818700044d440c1800226aa05fc001133d02f60008996816b00045c640ad80022df2054c00115e9029e0008b20814b000452e40a38002299a04ec0011491025e0008a7c812b000455a408380022d3a040c001167d01de0008b9e80eb000454040738002286a035c00116a101360008b46808b00045a6404380022a92020c00114a500fe15e8ff4807307848848e58806b196c840403180022cf2011c6af0d62033a010c5151dc1006e29a8108802f00045c6911315690036269902a800f00042d48006801700040548a48801343dc35a4005971e0006006800b004200d4000800b001a188c2a2801a8003002c0068021006a000408680b9094e00140048017060a0c6c2c18031004500d624c849d157900c600d800d001640543da8e4101061f12011c01b001a002c000872515950086000810d000a04ac00d800d001600841228001021a0014095801b001a002c4e5849907850086000824513a5006e006800b0036126454c401b8016003400080b4801b12cc00682ed1f621dbc3ce836d0ed2200c141801b0042006c002831b001a12cc1768001021a0c2c89880c501723ec43b4876f0f3a1db4398800521f60b6421580ff099a00d409a4021a1b22bca00dc001001a12cc1768fb10ede1e741b684cd08122e0200bc2ff1cb1003600b800d0002006c27f81110041006e0008072802f00140058001021a129c18d8009001a12c400b814322ca027200bc00d0632001424c806b03160d54006c001001a00c4598400d801a0004090400d8002003456e84ff16610036006800b0002043400280b9168a2ce41fb812b01fe27d40b680171686195400d80d7130d006e12189f4802f0bcc0008005063619bc26686f50f6a1edc7b887550e621c2c2f981310ce6098421c810b0c4a09243348986801b000408680b9168a0fdc07f80168013120c011800c800b0024002801b096600e424c8a630bb6291201cc3190966006c000867f023100260028001003612cc52783990ede1e741b68a72800b001411f8001012a16d424c80fc800b0c5400480010072001455f84991f6a033455b4039862a000459884990f3e2c9a002c3150966000417683990ede44c43ce80cd06da2e02000c00b00020104002803f0076188c01c830b012e10248b9404180720c2c259803f060610ac07f8005025600041228129074227340858111014a270a01cc001000a00e4550803f152e0fb44e2803b863e1ab4253800c80730014000803f152e10243228a9f099a1ecc71e856b150e1edc38587310f721f6409589c501720fdc0b680ff00722a6c3b985ab0486259c0c5813502a601d47b085e2807300fc05c83f701fe000454b8409002d00160028001047e006a008c2f91a22046a002c001003600240208a96800300141768011000215140538fb1081244a2006c2ff044a078474f847a8003001401f84a7077a02e4176800104b21bac181864505ca421c73e857302da0fdc272864b01fe003401c84990086130437e86050276102c7478f7d0a821e04182846508ce189c247843f008a00ec0d78da1078a34e402681ea808708fc5364039800a0bb42a240118852001601f80b9000a00e40518031014612cc8a4803f0002096459289f30102047c081809d0812015c3db89850e6201dc0ac8010807300148a4803f01720bfc02182f500622c7408b840900722912021c6ad007e129c1128259001a00148a48081023e0c7405e80e4800b0004002864d098200fc25382590dd60c0c37e86050a0604ec1728e7d0ae612cc2a0853501a900e6731918a8023010c2098b0a800b00040029149096613243d987b51c7a390401c8d4f1652004472b87f7148a031456980e5014500e65978b3700722c92002c03f0dd6191400280be802f18b48774001815a000400b8259007e0c0c21584b301fe2cb4591809d09fe030401c87b715b22cd439890a9014902fe58f8041148d000600080ad85da00fc00b80b9060610ac07f830b022a45cc21f80c5006b0ffc2964001802e0c0c01f842b01fe0964259809d0f6e1cc409a80750262042c3859189015a000405f816d0186029456980350582180c33684390a9607744b740a58ee6197c26083030856003405c80a501ee095475c83ab0b2e460483b82ca8187))) (q (q (ReplayFast.packedGroup 6 0x15435482890a6237fc78880f281ff373c66380871bc5027e19e820f1ed502562af856108e1024e04f85a6805f157c2b08093005e143c00183bd002a145437b8415077a38342c4816f032e40342de4093802a14442af8093000605cc00186f71c21024e2b083bd0829022e07f8cd0802b0ffc289850f230215840aa855f0252091400a405b80b61fcc0494083812a020c0458cbc812b331404a8dcc8127384c6f5809319a1040666f8df7010e378207fc0871bd503ee014901d006632da079cddd1c02025466c40d787c204d2067c11102a102fe12787ae817b13b41bf9072816733340438de6813f0b547a34015825200540b04091812202ca04bc09f012d02ce1ea83ba814b016414787e6802b02cc00a8157060e39540a24015816603ec00a8063053e029411d80bc802b0c2c08c85ff016e0bc4337916b002a1dac24b87551c8208940dc80ff220a098a059c00302cd02c60b880b10432085469640b199f2085c67e40ad9a6236942208db6814306cc2c580f920ba04d204cc011026901062038040812b0dd4020409386e20102045c36f0081021e1b5804081070d9c02040798a9e0102036ce970241019e18e815a80cb00442db405f80061412010c53b0041012e276810080330c3c03c401780460d12008c019002e0d4c2df80110096000c0d5805f0076141202fc2f100be05641ab809480bf017c122810880bf0bc427783570159012e00c80170022015c0258115019a050c3038d4f020643e43fd82490eae043c73780f88097005c02b80190022091c05f800f01ad006600b80030032000c05a84bd0062004408982ed0506054200cc05700c9005e001801700620044089830b02d202d4001803105da3f6a00bc04b002200b402582f10616000c00880191fb61dac72080168097004408a81430142353a016c0b301e5004600882b9057a00b4185800300ca0bc419082450096011c000404b8ed238f47468edd021100b600882bd005a0524119402d80220af418f819a8023017c025802d000613040b6823f0022028a02fc02d2142017a032c1af0185012e01690a10096017e7a28353053a41fc0a4404b805a066c0b680b70ec900b60168467012619348348003098201b402f86e905be028c11f8153014e044404e8467214212f402587390e1a08e413580f9025202dc2758e53019e155c0cf854880bf00b4233864d000601b4049810505f6028c02f8153014e044425e804b0e721c3411c826b01f204a405b84130df214fc29a90cd213a118202fc003006b08fc051402d805a0d4c850829d00be01940168353006a089c02f80031d221304326806d029201fc0c68e8f08ca123c212801d0162138201ac02d098200d41a985bf0f22428414e864d00be019434f814902d61b12032c55f029100b602f80830082000c260864d0d5a01b417d8105094e02e4043802d05ba0b7c36e806501d2019c09e83c50d0e05b4369800080cf129c17d90a106b2019c223808b019e13ac0b6408b8c2a022a033c3d3205205b2032c3e7091e019c032848f1ece11743498689213a457c077806a805b020c05c84a7020e0bec02f80032142130432686e91ed63dcc04c83e507ce00b41c28f6720b21a240fe40999ed602e42538041214203a404c83c50d263df43a440998a7e3f941db80ce810f02e42538107020a0cb41dc83e701c202640b64083882a010404186ff02721054020816500063a440438179191200020bcc5a502de374c7018377199504e60b28138810f11343a8853f02f1020e02f8415008205943498daa80bf428432680871e8a08cc16e82d5030a020c0ca85351efa033c2be841500be039c253907d09e10656043864d1e8a154c34d827b1dc600020c2d14b2091020e041823305aa0b747a280870082428432681950d363ac40c241958082000c34685351eb6452c7be80cf0afa15a436991430329020e11982d505ba021c02080030c9a1a8434e853522963ac43c891830ad215e47c880830da2133c0ca406780ce3d7a0cecd3f0bb235120c2cdb11b420dcc6dd4155881a01020a4c0030de60004099c04701a904867418f390455020e0b182dd05be403483881a280d70e940c2804080b74554020404d85f6016a022c12508de3522020c0410241010e1868e431a010106001808305e204cc0a4804d008201ac0018083001e010c02282b900d901161858e55008901360aa800301060bc414184bd00990106001808305e20104099d05d026501060ce800301060134046804105e2433c0aa8655097e1b3c248810b0e1206820cec00301060c340228e55029104f607791668167003c09e409f813a0c2c72a813c811f058c0ce404781661ab418f906b013e023c02385711d1106ce17882f701f1068e24480bb1ca505fe18f829d009101b617d824d063a32742a9865f0ee6083437b82af0a8206cc2bf806d03461e440bf827e83730bd477386bb0bfe128c0b041b59e4201ca0d9c221041906be123803083570454018814309de054a0d0c0430242052403584e90105001e3788006827f0be4103813f0405067617c82510c1a09fa0adc1c50559028e04e80a302d2056c17883568337033411e809c830b066c2ba818506f102863fa8e3d0141066e2ba819b06ea0d9c661419b99760dbc6e540d581aa091c12180f8832f00c411f816882db065c0b6823f01f1) (ReplayFast.packedGroup 6 0x440b880ca8093004c06a81d10cfa012400186f3002204940b880a08093000c15886f3063a0044019c2ad005f094c030401380260354009802d8002021c18d8099034a1f8473440138092021c00a82bb005e0bfc05b80330412004c04c808c802700bc05b82ff010e012400a82bb0066082464485590ac6000c00986f30b8a00b4044809c805b00b401e404b807a002c016c23f0059004e00180650c9e3604158859b00261054075402f82da021c02486b90ab2158c001831b0096015c03886f301c20a1c077802e80930174024816c8123000c048404980ba021c006c0030092019406a800d012303f406b80f8801b000c04380490306152c00a809101be0adc122800d0061024618d822d03d209ba024c087063601742a5800301220054039809f0312447c3158048813f00f40c1809f048a00f4006c58b022a003408f4073807a06cc039814d01f1027e15b812f1b7e042c2e9858b0369024606a805d810e02dc3bc805d063602640d28e69011a1fa202ec003010e0244032805d004d024604380030122009c11f802481230a7c0004087812a060c0438171024a05f2043c09503060244027816d05fe02dc3bc802b08da082404385951efa0eca043c003010e12240e68089004d0256027801102e2049405086950d323522048c04f01320254049850f0121024e0278011024a05c4001809f02de02e4050869519c603540fc8092814334e43498d30813f354434a8d348133000c0d2803b07e213d424440958306013c04c8095002a035204cc183009e05c40928d3901aa00540e680911a56354405081f70325025e0b88095863e0472049c2bb057a046c02780f908520262048c003031218ac0bf408d8fc243f2045c0030312000c85790c10c5615ec0bf862f009d02266e082171b05021e00187511d59020e019846c80eb192487f402580060094098400d8bfe086c7734005800a020c03a803d05e20c2c02783210ed238f400680c501ca021c060824100e5021e0278005010601d418d84d3007a0bc40c58087056e031c84f4087821a003c09d40838baa00f2029d11d21ca0a9478c404f80a6020402785b300a601dc7908080803b01bc25380b901ea013415e810500f6007203fc2830211014e01e82f1009e38d4029404f809e029a029c03d0102014c0a540778222054a027c03d05e2013a01ec00300ee02d401e80cf0a4500f6001803100ee02d403f808d02d2018c1a5803d032501fe0018113003e02d403b8e35006100760ed807f0039014e1788052803b063400e405d847e002a02cc0550246159202ac56d002a15ba017c083005d0066125801880a7134c141404f800a029c86780a8807b0904061403383ca06dc10640298162028a013c09702d100960a18115073e00c200fc2ed05ea00c200ac0150abe060a00ac515002a0094014801f0a26143c2b084db035200cc0e9844d1c1a37546c58de7004e1cfc2e985cb013e383a019c015004a144c2b081c91d2200be0598dd4804f02bc7f6402581d2007c289850f0ac200bc7488025196236a40438d9e804b007c289855f004a000c37b8da0804b143c28a8561082a45f41de8003005e3a4428985110abe13ec0d48095004a00cc0138ca0806707dc07b8683053100be00f85610abe136c37d4027810e3592012cddb1bde021c66a401f80ba009410a801e804b143c04581c7012a363a00fc1a90ac21444287851503a20154012804f011645bc7c8802f087613ec01980271c2e35346be87ad003e14340fa80e719e9009e02781a909f61584288850f0a2a0744012808b1f2200bc8b7843b00ba00cc013803d067e1dd43bf85cb0e0e1aa4298801f0f5a35dc7ce8fcb0122347a01ec55f0ac2143c012808b1f2200f42388d42807b013c0d484fb0ac21444287851503a200940458f91005e45bc21d855f00aa017401980270a26014c01e84711aed014e39f85cb00a60164044801f0f5a0344048c13719dd00f6013843b09ba13ec7e5815f0bf6180c049801f085a1eb422a8c7101a233bc048803c812714c405240339946326c66d8cd100661eb400f85310bce0164147874b0e9e39ec754878b067e057c3018640811702542af81830116074466c408b8a2a35e402781c70a22387c0138055004a0e0c287855f09f606a414c81f70e8a3aac2e98e1d1ed600bc049800301ee0cfa02ec055004a0e0c2af805d0306343a02ec55f0ac20154012808b00ba071c76583830a2a13ec0c1846f1a06341467f844f03ee06b468b408b8706143c0c18d1280bb0154012838303a215842af8471192d013e2af8055004a060c0d483830a2a144c28784fb1bc2358468581f70006039c3bc8ceb02de0ef42e74025800600942af86f6804b157c2b0850f0a26145402a804f00ba07440d481011b9a32f46b08025037a1cfc07085cb1fce342a02ec1c708e23612027c0950ac2017404381c703a21454287855f0352022c6c38d650532013c39f85cb036237b46f987e31ed61b5c10782231be101760e8805d012a330202ec1c703a215842af80f300ba11c465340f38e7e074428a850f0ac2157c0d480f3053211c466840f383a211c4650405d835201742e5833d06c6083c0e885610abe3dac2388cd280ab025428a801503a2144c07d8029038e143c2b0855f09be06a466380ff1b1237ec0de873f0b9606c46fe82291a1a)) (q (ReplayFast.packedGroup 5 0x18c027400d8026000c018801502da004c0038003014e06cc00d85a5001a04a418f8e6b0946100c1d687fd0f1e1fe41e78335013600740328011098201dc0c1811f002e1b946a88e0d00f2114c22c83de803b004c00d81290946029c1d681b31cd61a943fa813103f6050a00dc0d50036004c0b68007000600740d581b30026029c00a816d00ae0aec22d808100820c6427380c500a5006e05c84a702da01bc00980a7097a03e4001811f0486033400b8079069a03140698e3b009a020408a82e70fea38f476e8e5702a6019409840178026060c07c80070486033400a816d1c4e36ec67981f51af606fc28d808a802b004c00181750061003600185a50026001c01881290de602040d984a3001a389a009c003048a03f40d980131d1a01fa009c2450026000c03280908027013c06a816d048a062c039400d8bae036a003c015001a004c0e3800302f6001c04a4015800e003429d8013002a008c001804f002e006c0b6818d063e024c2d285a100de07a40a0401b801a004c0e18007038e0bec05f8017009e00540c18d39012e05b200bc00d0a76001c0278047034e01a417c80130386071c00a8003016e11b40bb818700fa0b7c00b808f0ac9001e0038013001a062c14f816c800f004c006818b02da004c0068191031614ec0e181c700060bfc05b846d02ee061c10382df0856166c00d8f170a660abc32c80068037000c032804a8027003429d80010026159c27a80d480270004006853b00061a0401080d505fe02dc009803b0072053c37140138036000400980d509060ed402882ff03c230ec006804f054e04b2010c6810002004c00680030d261bcc0088e8301aa00840568127021d0086098824701d9006e010801b00010086009800d0a76159c16980d4803703541088047009d004e009800100360ae4099804e80370004009800d0a760084756902301a9004e06a80010026003429d8fd30349004e15f800d03c20b1c29d855d00460bfc06c400d802600b400640138026074400d802700660044092800d0ab2000c06e80e301320bfc37c8028804f006c00981cf03a200540068083009d006e0098085002a000c2b28535005e1bb4027801b004e037426b402f802a004c04285650a6a13940e8805908de012402a802f00cd01260b8812501d20672006c0130006012400680d5002a02142b284e50a6a0624027805902e204942378d430ba6351202cc1830765015600a81d1010a0162006c049001a05b200dc013002a0744042856500aa006a024c04900ba0c6c0b6405d802603540e88049002a01d40b680dd028d00ce327831d002200cc15840498092004c06a81d1009e) (ReplayFast.packedGroup 4 0x3804f007a00040068003000a020408a82ff0016078418d908d1c86069431481990fea166c004400b800e002c002c0070002012c003803d05e2001402780430019001e0078007002200040018031022610a4095400f8026001c00880150852003c0ae4015800e004400080248027001c0088001022a0f8408b4007800e0004001818300ca16a40b9846b1c3d001e0008003000e0b040bd4007802204940b88001001a001c0018013002a0afc69985d71a6e17040c04015801a004c0f08011063e01b480c831f001a0784000800700060bfc05b848309ea069401d805f0912032405e8e6901e20704070806a8027000c01a8003032e1a94000809d02a6045400f80188003004c0008015001a001c0b18ff501c6007200ac01b002e004c00682f9000e000c05b8021002a058c15b82bd1ca6420c09f81df009e0b7c2c18751020e0cb428c807b0ea60d7401183a706f61b9c2354023800e11c402d40218026060c15e8000803b006c00682f90006081c0bb818f03bd006e00a800d00360a7c027401b801a02ec00a8e532202005c003801b003a00fc15e8011006e01ec092832e803b00340038183005605c409280451a96104c2f08d4080370a7c0064017801a078c0558e53002b0004009c00d008e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26490 : (runProg 6 (evenMask 217) (s26490,get4 s26490 0) p26490).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h15 h24 h28 h44 h56 h64 h72 h76 h78 h80 h88 h103 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u96 := (R u80 (R u78 (R u72 Z817 72) 78) 80)
  have u112 := (R u80 (R u78 (R u72 Z818 72) 78) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s26490 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3879,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1140,Z5478,Z1140,Z1140⟩,⟨Z2032,Z6244,Z2032,Z2032⟩,⟨Z2961,(R (R Z7802 u44 44) u64 64),Z2961,Z2961⟩⟩,⟨⟨(R u72 Z180 72),Z4458,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1356,(R Z5580 u112 112),Z1356,Z1356⟩,⟨(R u109 Z2313 109),(R Z6672 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3086⟩,⟨⟨(R u12 Z474 12),(R (R Z4631 u103 103) u112 112),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u93 Z1535 93),Z5697,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2525 49),Z7087,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3325⟩,⟨⟨Z957,(R Z5367 u96 96),Z957,Z957⟩,⟨Z1849,(R (R Z5822 u103 103) u106 106),Z1849,Z1849⟩,⟨Z2731,(R Z7582 u28 28),Z2731,Z2731⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4277,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1187,(R Z5510 u96 96),Z1187,Z1187⟩,⟨(R u45 Z2096 45),Z6436,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R Z2997 u106 106),(R (R Z7832 u44 44) u64 64),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z4508,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1400,(R Z5606 u96 96),Z1400,Z1400⟩,⟨(R u45 Z2335 45),(R Z6799 u44 44),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3103⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4671 u106 106),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z5727 u96 96) u103 103) u112 112),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2558 113),Z7284,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3373⟩,⟨⟨Z984,(R Z5401 u106 106),Z984,Z984⟩,⟨Z1865,Z5960,Z1865,Z1865⟩,⟨(R Z2782 u120 120),(R (R Z7696 u28 28) u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4347,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1212 24),(R Z5533 u96 96),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2209,(R Z6544 u44 44),Z2209,Z2209⟩,Z3023⟩,⟨⟨Z292,(R (R Z4535 u96 96) u112 112),Z292,Z292⟩,⟨(R (R Z1462 u76 76) u96 96),(R Z5638 u112 112),(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨(R u109 Z2420 109),(R Z6849 u44 44),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3198⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4722,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨Z1754,(R Z5750 u96 96),Z1754,Z1754⟩,⟨(R u113 Z2614 113),(R Z7376 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3489⟩,⟨⟨Z1018,Z5430,Z1018,Z1018⟩,⟨Z1930,Z6032,Z1930,Z1930⟩,⟨Z2831,(R (R Z7729 u28 28) u64 64),Z2831,Z2831⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4403 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1330 u28 28),Z5558,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2239,(R Z6604 u44 44),Z2239,Z2239⟩,Z3045⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z4592 u103 103),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u93 Z1492 93),Z5670,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2509 113),(R Z6925 u44 44),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3258⟩,⟨⟨Z908,(R Z5335 u112 112),Z908,Z908⟩,⟨Z1815,(R Z5796 u106 106),Z1815,Z1815⟩,⟨Z2670,(R Z7530 u64 64),Z2670,Z2670⟩,Z3578⟩,⟨⟨(R u93 Z1070 93),Z5451,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1971,Z6132,Z1971,Z1971⟩,⟨(R u56 (R u24 Z2859 24) 56),(R Z7762 u64 64),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3884,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1145 u88 88),(R (R Z5483 u103 103) u112 112),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u56 Z2038 56),Z6272,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2970,Z7808,Z2970,Z2970⟩⟩,⟨⟨(R u1 Z195 1),(R Z4471 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1360,Z5589,Z1360,Z1360⟩,⟨(R u109 Z2318 109),Z6684,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3090⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4648 u103 103),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1555 29),(R (R Z5712 u96 96) u112 112),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2530 49),(R (R Z7127 u28 28) u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3331⟩,⟨⟨Z962,Z5373,Z962,Z962⟩,⟨Z1853,(R Z5827 u103 103),Z1853,Z1853⟩,⟨(R u56 Z2748 56),(R Z7605 u44 44),(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4296 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1194,Z5515,Z1194,Z1194⟩,⟨Z2145,(R Z6496 u28 28),Z2145,Z2145⟩,⟨Z3002,Z7844,Z3002,Z3002⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),(R Z4520 u96 96),(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,⟨Z1404,(R Z5618 u106 106),Z1404,Z1404⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6829 u28 28),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4687,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5732 u96 96) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2579 49),(R Z7313 u44 44),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3385⟩,⟨⟨Z989,(R Z5410 u112 112),Z989,Z989⟩,⟨Z1869,(R Z5988 u28 28),Z1869,Z1869⟩,⟨(R Z2786 u120 120),(R Z7700 u28 28),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3733⟩⟩,⟨⟨⟨Z88,Z4358,Z88,Z88⟩,⟨Z1254,(R (R Z5537 u96 96) u112 112),Z1254,Z1254⟩,⟨Z2219,Z6560,Z2219,Z2219⟩,Z3029⟩,⟨⟨Z316,(R Z4545 u96 96),Z316,Z316⟩,⟨(R u29 Z1468 29),(R Z5646 u112 112),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6857,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3207⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z5313,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R Z1762 u106 106),(R (R Z5769 u106 106) u112 112),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2626,(R (R Z7382 u44 44) u64 64),Z2626,Z2626⟩,Z3498⟩,⟨⟨Z1025,(R Z5435 u103 103),Z1025,Z1025⟩,⟨Z1943,Z6064,Z1943,Z1943⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7734 u44 44),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4420,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1341,(R Z5563 u103 103),Z1341,Z1341⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6620,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,Z3049⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4600,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5674,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2513 113),(R (R Z6991 u28 28) u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3263⟩,⟨⟨Z923,Z5343,Z923,Z923⟩,⟨Z1821,(R Z5801 u106 106),Z1821,Z1821⟩,⟨(R Z2677 u120 120),Z7540,(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3614⟩,⟨⟨(R u93 Z1083 93),(R (R Z5456 u96 96) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1975,Z6156,Z1975,Z1975⟩,⟨(R u113 Z2921 113),(R Z7776 u44 44),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3946 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1149 24),Z5496,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u56 Z2047 56),(R Z6400 u64 64),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2983,(R Z7816 u64 64),Z2983,Z2983⟩⟩,⟨⟨(R u65 Z227 65),(R Z4486 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1381 u28 28),(R Z5593 u112 112),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2323 109),(R Z6700 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3094⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z4655 u106 106) u112 112),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R (R Z5718 u96 96) u106 106),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2550 113),Z7165,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3341⟩,⟨⟨Z970,Z5380,Z970,Z970⟩,⟨Z1857,(R (R Z5838 u106 106) u112 112),Z1857,Z1857⟩,⟨Z2768,(R (R Z7617 u44 44) u64 64),Z2768,Z2768⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4321,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1198 u88 88),(R Z5521 u96 96),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2157 u44 44),(R Z6512 u28 28),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3007⟩,⟨⟨(R u78 (R u72 Z284 72) 78),(R (R Z4526 u96 96) u106 106),(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨Z1410,Z5623,Z1410,Z1410⟩,⟨(R u45 Z2385 45),(R Z6834 u28 28),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R Z4699 u112 112),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5737 u96 96) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2590 49),(R (R Z7346 u28 28) u44 44),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3434⟩,⟨⟨(R u24 Z995 24),Z5419,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u45 Z1880 45),(R Z6003 u44 44),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u56 Z2793 56),(R (R Z7711 u28 28) u64 64),(R u56 Z2793 56),(R u56 Z2793 56)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4368,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1287 93),(R Z5543 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2224,Z6572,Z2224,Z2224⟩,Z3033⟩,⟨⟨(R u72 Z329 72),(R Z4550 u96 96),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1476 29),(R (R Z5655 u96 96) u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2490 49),(R Z6864 u44 44),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5322 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1771,(R Z5782 u112 112),Z1771,Z1771⟩,⟨(R u56 Z2646 56),(R Z7391 u64 64),(R u56 Z2646 56),(R u56 Z2646 56)⟩,Z3505⟩,⟨⟨Z1035,Z5441,Z1035,Z1035⟩,⟨Z1950,Z6080,Z1950,Z1950⟩,⟨(R u56 Z2843 56),Z7742,(R u56 Z2843 56),(R u56 Z2843 56)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4428 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1346,(R Z5570 u106 106),Z1346,Z1346⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z6636 u44 44),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,Z3054⟩,⟨⟨(R u1 Z415 1),Z4616,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u29 Z1504 29),Z5679,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2517 113),(R (R Z7021 u44 44) u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z928,(R Z5355 u103 103),Z928,Z928⟩,⟨Z1828,(R Z5808 u112 112),Z1828,Z1828⟩,⟨Z2681,Z7544,Z2681,Z2681⟩,Z3619⟩,⟨⟨(R u24 Z1098 24),(R Z5461 u96 96),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1987,Z6196,Z1987,Z1987⟩,⟨Z2942,(R Z7780 u44 44),Z2942,Z2942⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4265,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1158 24),(R Z5501 u112 112),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u45 Z2084 45),Z6420,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2993 u106 106),(R Z7825 u44 44),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R Z244 u77 77),(R Z4495 u112 112),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1392,(R (R Z5601 u96 96) u106 106),Z1392,Z1392⟩,⟨(R u45 Z2330 45),(R Z6772 u44 44),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3098⟩,⟨⟨Z528,(R Z4666 u106 106),Z528,Z528⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z5723 u96 96),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2554 113),Z7207,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3357⟩,⟨⟨Z980,Z5387,Z980,Z980⟩,⟨Z1861,(R (R Z5846 u106 106) u112 112),Z1861,Z1861⟩,⟨Z2778,(R Z7689 u28 28),Z2778,Z2778⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4340 u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z5527 u112 112),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R Z2162 u44 44),(R Z6528 u28 28),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3015⟩,⟨⟨(R u78 (R u72 Z288 72) 78),(R Z4531 u96 96),(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,⟨Z1443,(R (R Z5633 u106 106) u112 112),Z1443,Z1443⟩,⟨(R u45 (R u15 Z2395 15) 45),(R Z6841 u44 44),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4704 u112 112),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1734,(R Z5742 u96 96),Z1734,Z1734⟩,⟨(R u113 Z2604 113),(R (R Z7352 u28 28) u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3464⟩,⟨⟨(R u24 Z1002 24),(R Z5424 u106 106),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u109 Z1906 109),Z6016,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2801,(R (R (R Z7717 u28 28) u44 44) u64 64),Z2801,Z2801⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4388,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1307,(R Z5552 u106 106),Z1307,Z1307⟩,⟨Z2235,Z6588,Z2235,Z2235⟩,Z3038⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4560 u103 103),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1486 93),(R Z5660 u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2505 49),(R (R Z6868 u44 44) u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3243⟩,⟨⟨Z894,(R Z5329 u96 96),Z894,Z894⟩,⟨Z1811,(R Z5790 u103 103),Z1811,Z1811⟩,⟨Z2663,(R Z7514 u28 28),Z2663,Z2663⟩,Z3570⟩,⟨⟨Z1039,(R Z5446 u103 103),Z1039,Z1039⟩,⟨Z1962,Z6096,Z1962,Z1962⟩,⟨(R u56 (R u24 Z2850 24) 56),(R Z7749 u44 44),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩,Z3829⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4443 u106 106),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1350,Z5575,Z1350,Z1350⟩,⟨(R u45 Z2300 45),Z6656,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3081⟩,⟨⟨(R u65 Z446 65),(R (R Z4623 u103 103) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1531 93),(R Z5691 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2521 113),Z7055,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3317⟩,⟨⟨Z932,(R Z5363 u96 96),Z932,Z932⟩,⟨Z1837,Z5815,Z1837,Z1837⟩,⟨(R u113 Z2708 113),(R (R Z7551 u44 44) u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3635⟩,⟨⟨(R u24 Z1111 24),(R Z5473 u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1998,Z6212,Z1998,Z1998⟩,⟨Z2952,(R Z7797 u44 44),Z2952,Z2952⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1142 u88 88),Z5479,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u56 Z2033 56),Z6256,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z2962,Z7803,Z2962,Z2962⟩⟩,⟨⟨Z183,Z4462,Z183,Z183⟩,⟨Z1357,Z5585,Z1357,Z1357⟩,⟨(R u109 Z2314 109),Z6676,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3087⟩,⟨⟨(R u12 Z475 12),(R (R Z4632 u103 103) u112 112),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z5700 u112 112),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u49 Z2526 49),(R Z7094 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3326⟩,⟨⟨Z958,(R (R Z5368 u96 96) u112 112),Z958,Z958⟩,⟨Z1850,(R (R Z5823 u103 103) u112 112),Z1850,Z1850⟩,⟨Z2734,(R (R Z7587 u28 28) u64 64),Z2734,Z2734⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4280,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1190,Z5512,Z1190,Z1190⟩,⟨(R u109 Z2121 109),Z6440,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2998 u106 106),Z7833,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z4512,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1401,(R Z5607 u96 96),Z1401,Z1401⟩,⟨(R u45 Z2337 45),Z6801,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3104⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z4672 u106 106),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨Z1659,(R (R Z5729 u96 96) u103 103),Z1659,Z1659⟩,⟨Z2575,Z7285,Z2575,Z2575⟩,Z3375⟩,⟨⟨Z985,(R Z5403 u112 112),Z985,Z985⟩,⟨Z1866,Z5964,Z1866,Z1866⟩,⟨(R Z2783 u120 120),(R Z7697 u28 28),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4350 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R (R Z5534 u96 96) u103 103),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R Z2211 u44 44),Z6548,(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3025⟩,⟨⟨(R u78 Z293 78),(R (R Z4536 u96 96) u112 112),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1463 u76 76),Z5642,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),Z6850,(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,Z3199⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z4728,(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R Z1759 u106 106),(R Z5751 u96 96),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2615 113),(R Z7378 u44 44),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3491⟩,⟨⟨Z1019,Z5431,Z1019,Z1019⟩,⟨Z1931,Z6036,Z1931,Z1931⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z7731 u28 28) u64 64),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4404 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1333 u28 28),(R (R Z5559 u103 103) u106 106),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2240,Z6608,Z2240,Z2240⟩,Z3046⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4595 u106 106),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1493 93),Z5671,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2510 113),(R Z6931 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3259⟩,⟨⟨Z920,Z5338,Z920,Z920⟩,⟨(R Z1817 u103 103),(R (R Z5797 u106 106) u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2674,Z7531,Z2674,Z2674⟩,Z3591⟩,⟨⟨(R u93 Z1076 93),Z5452,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1972,Z6136,Z1972,Z1972⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7769 u44 44),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3885,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1146,(R (R Z5489 u106 106) u112 112),Z1146,Z1146⟩,⟨Z2041,Z6280,Z2041,Z2041⟩,⟨Z2973,Z7810,Z2973,Z2973⟩⟩,⟨⟨(R u1 Z207 1),(R Z4472 u96 96),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1374,(R Z5590 u103 103),Z1374,Z1374⟩,⟨(R u109 Z2319 109),(R Z6688 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3091⟩,⟨⟨Z512,(R Z4651 u106 106),Z512,Z512⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z5715 u96 96),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u49 Z2531 49),(R Z7136 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3333⟩,⟨⟨Z967,(R Z5375 u106 106),Z967,Z967⟩,⟨Z1854,(R (R Z5829 u103 103) u112 112),Z1854,Z1854⟩,⟨(R u56 Z2749 56),(R Z7611 u64 64),(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4312,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1195 u88 88),(R Z5516 u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2153,(R Z6500 u28 28),Z2153,Z2153⟩,⟨Z3003,Z7846,Z3003,Z3003⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4522 u96 96) u103 103),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1407,Z5619,Z1407,Z1407⟩,⟨Z2382,(R Z6830 u28 28),Z2382,Z2382⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z564 u79 79),Z4688,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5733 u96 96) u106 106) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2587 49),(R Z7319 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3401⟩,⟨⟨(R u24 Z990 24),(R Z5411 u112 112),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1870,Z5992,Z1870,Z1870⟩,⟨Z2787,(R (R Z7705 u28 28) u44 44),Z2787,Z2787⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4362,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1255 29),(R Z5539 u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2220,Z6564,Z2220,Z2220⟩,Z3030⟩,⟨⟨(R u15 Z318 15),(R Z4546 u96 96),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u29 Z1469 29),Z5652,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6858,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3208⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5314,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1763 u106 106),(R Z5774 u112 112),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2628,(R Z7387 u64 64),Z2628,Z2628⟩,Z3500⟩,⟨⟨Z1029,(R Z5436 u106 106),Z1029,Z1029⟩,⟨Z1945,Z6068,Z1945,Z1945⟩,⟨(R (R Z2838 u103 103) u120 120),Z7735,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4421,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1342,(R Z5564 u103 103),Z1342,Z1342⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6624,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,Z3050⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z4602 u112 112),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1500,(R Z5675 u112 112),Z1500,Z1500⟩,⟨(R u113 Z2514 113),(R Z7000 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3291⟩,⟨⟨Z924,(R Z5345 u106 106),Z924,Z924⟩,⟨Z1822,(R Z5802 u112 112),Z1822,Z1822⟩,⟨Z2678,Z7541,Z2678,Z2678⟩,Z3615⟩,⟨⟨Z1091,(R (R Z5457 u96 96) u106 106),Z1091,Z1091⟩,⟨Z1976,(R Z6168 u64 64),Z1976,Z1976⟩,⟨(R u113 Z2928 113),(R Z7777 u44 44),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3950,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1151 24),Z5497,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u72 Z2069 72),(R Z6408 u28 28),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2985,(R Z7818 u44 44),Z2985,Z2985⟩⟩,⟨⟨(R u65 Z232 65),(R Z4487 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1383 u28 28),Z5596,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2325 109),(R Z6708 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3095⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z4656 u106 106) u112 112),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u29 Z1566 29),(R Z5719 u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2551 113),(R Z7166 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3351⟩,⟨⟨Z971,(R Z5383 u106 106),Z971,Z971⟩,⟨Z1858,(R Z5841 u106 106),Z1858,Z1858⟩,⟨Z2769,Z7625,Z2769,Z2769⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4322,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1199 u88 88),Z5523,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2158 u44 44),(R Z6516 u28 28),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3009⟩,⟨⟨(R u72 Z285 72),(R (R Z4527 u96 96) u106 106),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1411,(R Z5626 u103 103),Z1411,Z1411⟩,⟨(R u45 (R u15 Z2386 15) 45),(R (R Z6838 u28 28) u64 64),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,Z3158⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R Z4700 u112 112),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5738 u96 96) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2591 49),(R Z7347 u28 28),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3460⟩,⟨⟨(R u24 Z996 24),(R Z5420 u96 96),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u45 Z1886 45),(R Z6004 u44 44),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u56 Z2795 56),(R (R Z7712 u28 28) u44 44),(R u56 Z2795 56),(R u56 Z2795 56)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4377 u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1292 93),(R Z5546 u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2225,(R Z6576 u44 44),Z2225,Z2225⟩,Z3034⟩,⟨⟨(R u72 Z332 72),(R Z4551 u96 96),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5656 u96 96) u106 106),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u49 Z2493 49),(R Z6865 u44 44),(R u49 Z2493 49),(R u49 Z2493 49)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5326,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1788,Z5787,Z1788,Z1788⟩,⟨Z2648,(R Z7490 u28 28),Z2648,Z2648⟩,Z3506⟩,⟨⟨(R Z1036 u88 88),Z5442,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1953,Z6084,Z1953,Z1953⟩,⟨(R u56 (R u24 Z2844 24) 56),Z7743,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩,Z3823⟩⟩,⟨⟨⟨Z139,Z4432,Z139,Z139⟩,⟨Z1347,(R Z5571 u106 106),Z1347,Z1347⟩,⟨(R u45 Z2297 45),(R Z6640 u44 44),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R (R (R Z3075 u28 28) u44 44) u64 64)⟩,⟨⟨(R Z429 u13 13),Z4618,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u29 Z1505 29),(R (R Z5680 u103 103) u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2518 113),(R Z7026 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨Z929,Z5357,Z929,Z929⟩,⟨Z1830,(R Z5809 u112 112),Z1830,Z1830⟩,⟨(R u49 Z2682 49),(R Z7545 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3620⟩,⟨⟨(R u24 Z1106 24),(R Z5462 u96 96),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1990,Z6200,Z1990,Z1990⟩,⟨Z2946,(R (R Z7781 u44 44) u64 64),Z2946,Z2946⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4270 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1165,(R Z5502 u112 112),Z1165,Z1165⟩,⟨(R u45 Z2089 45),(R Z6424 u44 44),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2994,(R (R Z7826 u44 44) u64 64),Z2994,Z2994⟩⟩,⟨⟨Z247,(R Z4496 u112 112),Z247,Z247⟩,⟨Z1394,(R Z5602 u96 96),Z1394,Z1394⟩,⟨(R u45 Z2331 45),Z6774,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3100⟩,⟨⟨(R u15 Z531 15),(R Z4667 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u93 Z1590 93),(R Z5724 u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2555 113),Z7224,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3359⟩,⟨⟨Z981,Z5388,Z981,Z981⟩,⟨Z1862,(R Z5855 u112 112),Z1862,Z1862⟩,⟨Z2779,(R (R Z7690 u28 28) u44 44),Z2779,Z2779⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4342 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1206 24),Z5529,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2189,(R (R Z6532 u28 28) u64 64),Z2189,Z2189⟩,Z3018⟩,⟨⟨(R u72 Z289 72),(R Z4532 u96 96),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1448,(R Z5635 u106 106),Z1448,Z1448⟩,⟨(R u45 Z2396 45),Z6842,(R u45 Z2396 45),(R u45 Z2396 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z4706 u112 112),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1735,(R (R Z5744 u96 96) u112 112),Z1735,Z1735⟩,⟨(R u113 Z2605 113),(R Z7355 u44 44),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3465⟩,⟨⟨Z1005,Z5425,Z1005,Z1005⟩,⟨(R Z1920 u103 103),Z6020,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2803,(R (R Z7722 u28 28) u64 64),Z2803,Z2803⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4392 u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1315,Z5553,Z1315,Z1315⟩,⟨Z2236,Z6592,Z2236,Z2236⟩,Z3042⟩,⟨⟨(R u72 Z383 72),(R Z4564 u106 106),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u93 Z1488 93),(R Z5661 u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2506 113),Z6875,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3245⟩,⟨⟨Z900,Z5330,Z900,Z900⟩,⟨(R Z1812 u103 103),(R (R Z5791 u103 103) u112 112),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2664,(R Z7516 u28 28),Z2664,Z2664⟩,Z3572⟩,⟨⟨(R Z1040 u88 88),(R Z5447 u106 106),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1963,(R Z6100 u64 64),Z1963,Z1963⟩,⟨(R u56 Z2852 56),(R Z7751 u44 44),(R u56 Z2852 56),(R u56 Z2852 56)⟩,Z3830⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4450 u112 112),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1353,Z5576,Z1353,Z1353⟩,⟨(R u45 Z2302 45),Z6660,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3082⟩,⟨⟨(R u65 Z447 65),(R (R Z4624 u103 103) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5693 u112 112),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨Z2522,(R Z7061 u44 44),Z2522,Z2522⟩,Z3318⟩,⟨⟨Z933,(R Z5364 u96 96),Z933,Z933⟩,⟨Z1845,Z5816,Z1845,Z1845⟩,⟨(R u113 Z2714 113),(R Z7556 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3637⟩,⟨⟨Z1114,(R Z5474 u106 106),Z1114,Z1114⟩,⟨Z1999,Z6216,Z1999,Z1999⟩,⟨Z2956,(R Z7798 u44 44),Z2956,Z2956⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1143 u88 88),Z5480,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2035,Z6260,Z2035,Z2035⟩,⟨Z2963,Z7804,Z2963,Z2963⟩⟩,⟨⟨(R u72 Z186 72),(R Z4469 u96 96),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1358,Z5586,Z1358,Z1358⟩,⟨(R u109 Z2315 109),Z6680,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3088⟩,⟨⟨(R u78 Z491 78),(R Z4643 u103 103),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1553,(R Z5701 u112 112),Z1553,Z1553⟩,⟨(R u49 Z2528 49),(R Z7106 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3327⟩,⟨⟨Z959,(R Z5371 u96 96),Z959,Z959⟩,⟨Z1851,(R Z5825 u103 103),Z1851,Z1851⟩,⟨(R u56 Z2736 56),(R Z7590 u44 44),(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4284 u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1192,(R Z5513 u103 103),Z1192,Z1192⟩,⟨(R u109 Z2122 109),Z6444,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2999,Z7835,Z2999,Z2999⟩⟩,⟨⟨(R Z270 u8 8),(R Z4516 u96 96),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1402,(R Z5612 u112 112),Z1402,Z1402⟩,⟨(R u109 Z2363 109),(R Z6807 u28 28),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z4675 u112 112),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5730 u96 96) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2577 49),(R Z7286 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3382⟩,⟨⟨Z986,Z5406,Z986,Z986⟩,⟨Z1867,Z5968,Z1867,Z1867⟩,⟨(R Z2784 u120 120),(R (R Z7698 u28 28) u44 44),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4351 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R (R Z5535 u96 96) u106 106),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R Z2212 u44 44),Z6552,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3026⟩,⟨⟨Z300,(R Z4542 u96 96),Z300,Z300⟩,⟨(R (R Z1464 u76 76) u96 96),(R Z5644 u112 112),(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z6855 u64 64),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3205⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z4731,(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R Z1760 u106 106),(R Z5752 u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2616 113),(R Z7379 u44 44),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3495⟩,⟨⟨Z1023,(R Z5432 u96 96),Z1023,Z1023⟩,⟨Z1936,Z6052,Z1936,Z1936⟩,⟨(R Z2835 u120 120),(R (R Z7732 u28 28) u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4410,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1335,(R Z5560 u103 103),Z1335,Z1335⟩,⟨Z2241,Z6612,Z2241,Z2241⟩,Z3047⟩,⟨⟨(R u72 Z392 72),(R Z4596 u106 106),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u93 Z1495 93),(R Z5672 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2511 113),Z6951,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3260⟩,⟨⟨Z921,Z5339,Z921,Z921⟩,⟨Z1818,(R Z5799 u106 106),Z1818,Z1818⟩,⟨(R Z2675 u120 120),(R Z7532 u44 44),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3594⟩,⟨⟨(R u93 Z1077 93),Z5453,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1973,Z6140,Z1973,Z1973⟩,⟨Z2893,Z7770,Z2893,Z2893⟩,Z3856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1147 u88 88),(R Z5492 u106 106),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u56 Z2042 56),(R Z6292 u64 64),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2976,(R Z7811 u64 64),Z2976,Z2976⟩⟩,⟨⟨(R Z218 u13 13),Z4476,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1377,(R Z5591 u106 106),Z1377,Z1377⟩,⟨(R u109 Z2320 109),Z6692,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3092⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R Z4652 u106 106),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u29 Z1557 29),(R Z5716 u96 96),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2532 49),(R Z7145 u44 44),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3335⟩,⟨⟨Z968,Z5376,Z968,Z968⟩,⟨Z1855,(R (R Z5830 u103 103) u112 112),Z1855,Z1855⟩,⟨(R u56 Z2750 56),(R Z7612 u44 44),(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4314,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1196 u88 88),Z5519,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2154,(R Z6504 u28 28),Z2154,Z2154⟩,⟨Z3005,(R Z7847 u64 64),Z3005,Z3005⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4523 u96 96) u103 103),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1408,(R Z5620 u112 112),Z1408,Z1408⟩,⟨(R u45 Z2383 45),(R (R Z6832 u28 28) u44 44),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u12 Z567 12),Z4692,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5735 u96 96) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2588 49),Z7328,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3432⟩,⟨⟨Z992,Z5417,Z992,Z992⟩,⟨(R u45 Z1873 45),Z5996,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u56 Z2789 56),(R Z7706 u28 28),(R u56 Z2789 56),(R u56 Z2789 56)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4364,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1281 93),(R Z5540 u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2222,(R Z6567 u64 64),Z2222,Z2222⟩,Z3031⟩,⟨⟨(R u15 Z320 15),(R Z4547 u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u29 Z1472 29),(R Z5653 u96 96),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z6862 u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3209⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5317,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1765,(R Z5780 u112 112),Z1765,Z1765⟩,⟨(R u56 Z2633 56),Z7389,(R u56 Z2633 56),(R u56 Z2633 56)⟩,Z3501⟩,⟨⟨Z1030,Z5437,Z1030,Z1030⟩,⟨Z1947,Z6072,Z1947,Z1947⟩,⟨(R Z2839 u103 103),(R Z7740 u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4425 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1344,(R Z5566 u106 106),Z1344,Z1344⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6628 u64 64),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3051⟩,⟨⟨(R u1 Z408 1),(R Z4603 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1501 29),Z5677,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2515 113),(R Z7015 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R (R Z3311 u112 112) u120 120)⟩,⟨⟨Z926,(R Z5347 u112 112),Z926,Z926⟩,⟨Z1824,Z5805,Z1824,Z1824⟩,⟨(R Z2679 u120 120),Z7542,(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3616⟩,⟨⟨Z1095,(R Z5458 u96 96),Z1095,Z1095⟩,⟨Z1983,Z6184,Z1983,Z1983⟩,⟨(R u113 Z2933 113),(R Z7778 u44 44),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3970,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1154 24),Z5498,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),Z6412,(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨Z2987,(R (R Z7822 u44 44) u64 64),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z233 65),Z4492,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1388,(R Z5599 u96 96),Z1388,Z1388⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6712 u64 64),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3096⟩,⟨⟨(R u12 Z522 12),(R Z4662 u106 106),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R Z5720 u96 96) u112 112),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2552 113),(R Z7169 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3352⟩,⟨⟨Z972,Z5384,Z972,Z972⟩,⟨Z1859,(R (R Z5844 u106 106) u112 112),Z1859,Z1859⟩,⟨Z2770,(R Z7629 u64 64),Z2770,Z2770⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4326 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1200,(R Z5524 u103 103),Z1200,Z1200⟩,⟨(R Z2159 u44 44),(R Z6520 u28 28),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3011⟩,⟨⟨(R u72 Z286 72),(R (R Z4528 u96 96) u106 106),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1412,(R (R Z5627 u103 103) u112 112),Z1412,Z1412⟩,⟨(R u45 Z2393 45),Z6839,(R u45 Z2393 45),(R u45 Z2393 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R Z4702 u112 112),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨Z1712,(R Z5740 u96 96),Z1712,Z1712⟩,⟨(R u113 Z2602 113),(R Z7348 u28 28),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3462⟩,⟨⟨Z999,Z5422,Z999,Z999⟩,⟨Z1894,Z6008,Z1894,Z1894⟩,⟨(R u56 Z2796 56),(R (R Z7714 u28 28) u44 44),(R u56 Z2796 56),(R u56 Z2796 56)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4378 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1293 93),Z5550,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2229,Z6580,Z2229,Z2229⟩,Z3035⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4552 u96 96),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1484 93),(R Z5657 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2494 49),(R Z6866 u44 44),(R u49 Z2494 49),(R u49 Z2494 49)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5327,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1789,Z5788,Z1789,Z1789⟩,⟨Z2652,Z7493,Z2652,Z2652⟩,Z3564⟩,⟨⟨(R Z1037 u88 88),(R Z5443 u96 96),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1954,Z6088,Z1954,Z1954⟩,⟨(R u56 Z2846 56),(R Z7747 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩,Z3826⟩⟩,⟨⟨⟨Z141,(R Z4440 u103 103),Z141,Z141⟩,⟨Z1348,(R Z5572 u112 112),Z1348,Z1348⟩,⟨(R u45 Z2298 45),(R Z6644 u44 44),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R (R (R Z3078 u28 28) u44 44) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4619,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1507 29),(R (R Z5682 u103 103) u112 112),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2519 113),Z7028,(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨⟨Z930,(R Z5358 u112 112),Z930,Z930⟩,⟨Z1831,(R Z5810 u112 112),Z1831,Z1831⟩,⟨(R u49 Z2687 49),(R Z7546 u44 44),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3632⟩,⟨⟨(R u24 Z1107 24),(R Z5463 u96 96),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1995,Z6204,Z1995,Z1995⟩,⟨Z2947,Z7789,Z2947,Z2947⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4272 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1167,Z5508,Z1167,Z1167⟩,⟨(R u45 Z2090 45),Z6428,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2995 u106 106),(R (R Z7829 u44 44) u64 64),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨Z257,Z4502,Z257,Z257⟩,⟨Z1395,(R (R Z5603 u96 96) u112 112),Z1395,Z1395⟩,⟨(R u45 Z2332 45),(R Z6795 u28 28),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3101⟩,⟨⟨Z554,(R Z4668 u106 106),Z554,Z554⟩,⟨(R u93 Z1592 93),(R (R (R Z5725 u96 96) u103 103) u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2556 113),(R (R Z7247 u28 28) u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3366⟩,⟨⟨Z982,Z5389,Z982,Z982⟩,⟨Z1863,(R Z5866 u112 112),Z1863,Z1863⟩,⟨Z2780,(R Z7691 u28 28),Z2780,Z2780⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4344 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5530,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2203,Z6536,Z2203,Z2203⟩,Z3020⟩,⟨⟨(R u78 Z290 78),(R (R Z4533 u96 96) u112 112),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1454,(R Z5636 u106 106),Z1454,Z1454⟩,⟨(R u45 (R u15 Z2397 15) 45),(R Z6847 u64 64),(R u45 (R u15 Z2397 15) 45),(R u45 (R u15 Z2397 15) 45)⟩,Z3183⟩,⟨⟨(R u78 Z715 78),(R Z4707 u112 112),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1736,(R (R Z5745 u96 96) u112 112),Z1736,Z1736⟩,⟨(R u113 Z2612 113),(R Z7363 u44 44),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3467⟩,⟨⟨(R u24 Z1008 24),(R Z5426 u112 112),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1924,Z6024,Z1924,Z1924⟩,⟨Z2807,(R Z7725 u28 28),Z2807,Z2807⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4397,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1327,(R Z5554 u112 112),Z1327,Z1327⟩,⟨Z2237,Z6596,Z2237,Z2237⟩,Z3043⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4568,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1489 93),(R Z5662 u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2507 113),Z6876,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3246⟩,⟨⟨Z906,(R Z5332 u103 103),Z906,Z906⟩,⟨(R Z1813 u103 103),(R Z5794 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2668,(R (R Z7521 u28 28) u64 64),Z2668,Z2668⟩,Z3574⟩,⟨⟨(R Z1041 u88 88),Z5448,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1967,Z6120,Z1967,Z1967⟩,⟨(R u56 (R u24 Z2853 24) 56),(R (R Z7753 u44 44) u64 64),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩,Z3848⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z4451 u112 112),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1354,(R Z5578 u112 112),Z1354,Z1354⟩,⟨(R u45 Z2306 45),Z6664,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3083⟩,⟨⟨(R Z455 u77 77),(R Z4628 u103 103),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1533 93),Z5695,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2523 49),Z7064,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3319⟩,⟨⟨Z934,(R (R Z5365 u96 96) u103 103),Z934,Z934⟩,⟨Z1846,(R (R (R Z5818 u103 103) u106 106) u112 112),Z1846,Z1846⟩,⟨(R u113 Z2719 113),Z7558,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3639⟩,⟨⟨Z1128,Z5475,Z1128,Z1128⟩,⟨Z2001,Z6224,Z2001,Z2001⟩,⟨Z2958,(R Z7799 u44 44),Z2958,Z2958⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1144 u88 88),(R Z5482 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u56 Z2036 56),Z6264,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z2965,(R Z7807 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R Z191 u76 76),(R Z4470 u96 96),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1359,(R Z5587 u96 96),Z1359,Z1359⟩,⟨(R u109 Z2316 109),Z6683,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3089⟩,⟨⟨(R u78 Z502 78),(R Z4644 u103 103),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u29 Z1554 29),(R (R Z5709 u96 96) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2529 49),(R (R Z7121 u28 28) u44 44),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3328⟩,⟨⟨Z960,(R Z5372 u96 96),Z960,Z960⟩,⟨Z1852,(R Z5826 u103 103),Z1852,Z1852⟩,⟨Z2743,(R Z7598 u44 44),Z2743,Z2743⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4292,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1193,(R Z5514 u106 106),Z1193,Z1193⟩,⟨Z2144,(R Z6448 u64 64),Z2144,Z2144⟩,⟨Z3000,(R Z7836 u64 64),Z3000,Z3000⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R Z4518 u96 96),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1403,(R Z5617 u103 103),Z1403,Z1403⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6811 u44 44),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z562 u76 76),(R Z4676 u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5731 u96 96) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2578 49),Z7312,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3384⟩,⟨⟨Z988,Z5407,Z988,Z988⟩,⟨Z1868,Z5980,Z1868,Z1868⟩,⟨Z2785,(R Z7699 u28 28),Z2785,Z2785⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4352 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u56 (R u24 Z1219 24) 56),(R Z5536 u96 96),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2217,Z6556,Z2217,Z2217⟩,Z3028⟩,⟨⟨(R u15 Z315 15),(R Z4544 u96 96),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1465 u76 76) u96 96),(R Z5645 u112 112),(R (R Z1465 u76 76) u96 96),(R (R Z1465 u76 76) u96 96)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z6856 u44 44),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3206⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z4732,(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨Z1761,(R (R Z5763 u103 103) u112 112),Z1761,Z1761⟩,⟨(R u113 Z2617 113),(R Z7380 u44 44),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3496⟩,⟨⟨Z1024,Z5434,Z1024,Z1024⟩,⟨Z1937,(R Z6060 u28 28),Z1937,Z1937⟩,⟨(R (R Z2836 u103 103) u120 120),Z7733,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4415,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1336,(R (R Z5561 u103 103) u112 112),Z1336,Z1336⟩,⟨Z2276,Z6616,Z2276,Z2276⟩,Z3048⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4599,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1497 93),(R Z5673 u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2512 113),(R (R Z6985 u28 28) u44 44),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3261⟩,⟨⟨Z922,(R Z5341 u96 96),Z922,Z922⟩,⟨Z1819,(R Z5800 u106 106),Z1819,Z1819⟩,⟨(R Z2676 u120 120),(R Z7539 u44 44),(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3613⟩,⟨⟨(R u93 Z1082 93),(R Z5455 u96 96),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1974,Z6148,Z1974,Z1974⟩,⟨(R u49 Z2895 49),(R Z7775 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3942 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1148,(R Z5494 u112 112),Z1148,Z1148⟩,⟨(R u56 Z2044 56),Z6372,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2979,(R Z7814 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z221 65),(R Z4484 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1380,Z5592,Z1380,Z1380⟩,⟨(R u109 Z2322 109),Z6696,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3093⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R (R Z4654 u106 106) u112 112),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u29 Z1564 29),(R (R Z5717 u96 96) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2549 113),(R (R Z7157 u44 44) u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3339⟩,⟨⟨Z969,Z5379,Z969,Z969⟩,⟨Z1856,(R (R Z5831 u103 103) u112 112),Z1856,Z1856⟩,⟨Z2754,(R Z7613 u44 44),Z2754,Z2754⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4318,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1197 u88 88),Z5520,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2156,(R (R Z6508 u28 28) u44 44),Z2156,Z2156⟩,⟨Z3006,(R Z7848 u64 64),Z3006,Z3006⟩⟩,⟨⟨(R u78 Z282 78),(R (R Z4524 u96 96) u103 103),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1409,Z5622,Z1409,Z1409⟩,⟨(R u45 Z2384 45),(R Z6833 u28 28),(R u45 Z2384 45),(R u45 Z2384 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z4698 u112 112),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5736 u96 96) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2589 49),(R Z7345 u28 28),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3433⟩,⟨⟨Z993,Z5418,Z993,Z993⟩,⟨(R u45 Z1879 45),Z6000,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u56 Z2790 56),(R Z7707 u28 28),(R u56 Z2790 56),(R u56 Z2790 56)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4367,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1286 93),(R Z5541 u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2223,(R Z6568 u64 64),Z2223,Z2223⟩,Z3032⟩,⟨⟨(R Z323 u8 8),(R Z4548 u96 96),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u29 Z1473 29),(R Z5654 u96 96),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z6863 u44 44),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3211⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5318,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1770,(R Z5781 u112 112),Z1770,Z1770⟩,⟨(R u56 Z2645 56),Z7390,(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z3503⟩,⟨⟨Z1031,(R Z5438 u112 112),Z1031,Z1031⟩,⟨Z1948,(R Z6076 u44 44),Z1948,Z1948⟩,⟨(R u56 Z2841 56),(R Z7741 u44 44),(R u56 Z2841 56),(R u56 Z2841 56)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4426 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1345,(R (R Z5567 u106 106) u112 112),Z1345,Z1345⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6632 u44 44),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3052⟩,⟨⟨(R u1 Z414 1),(R Z4604 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1502 29),Z5678,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2516 113),(R Z7017 u44 44),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R (R Z3312 u96 96) u120 120)⟩,⟨⟨Z927,(R Z5352 u96 96),Z927,Z927⟩,⟨Z1825,Z5806,Z1825,Z1825⟩,⟨(R Z2680 u120 120),Z7543,(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3618⟩,⟨⟨(R u24 Z1096 24),(R (R Z5459 u96 96) u112 112),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1984,(R Z6192 u28 28),Z1984,Z1984⟩,⟨(R u113 Z2934 113),(R Z7779 u44 44),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4254,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1155 24),(R Z5500 u112 112),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2083,Z6416,Z2083,Z2083⟩,⟨Z2990,(R Z7824 u44 44),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z239 65),(R Z4494 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1391,(R (R Z5600 u96 96) u103 103),Z1391,Z1391⟩,⟨Z2329,(R Z6741 u44 44),Z2329,Z2329⟩,Z3097⟩,⟨⟨(R u15 Z524 15),(R Z4664 u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u29 Z1568 29),(R Z5722 u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2553 113),(R Z7172 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3353⟩,⟨⟨Z979,(R Z5385 u112 112),Z979,Z979⟩,⟨Z1860,(R (R Z5845 u106 106) u112 112),Z1860,Z1860⟩,⟨Z2777,(R Z7688 u28 28),Z2777,Z2777⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4336,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1203 24),Z5526,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2160 u44 44),(R Z6524 u28 28),(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z3012⟩,⟨⟨(R u78 (R u72 Z287 72) 78),(R Z4529 u96 96),(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨Z1441,(R Z5631 u103 103),Z1441,Z1441⟩,⟨(R u45 Z2394 45),Z6840,(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z4703 u112 112),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1723,(R Z5741 u96 96),Z1723,Z1723⟩,⟨(R u113 Z2603 113),(R Z7349 u28 28),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3463⟩,⟨⟨(R u24 Z1001 24),(R Z5423 u103 103),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u109 Z1905 109),Z6012,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2797 56),(R (R Z7716 u28 28) u44 44),(R u56 Z2797 56),(R u56 Z2797 56)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4386,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1304,(R Z5551 u103 103),Z1304,Z1304⟩,⟨Z2232,Z6584,Z2232,Z2232⟩,Z3037⟩,⟨⟨(R u72 Z380 72),Z4556,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1485 93),(R (R Z5658 u96 96) u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2497 49),(R Z6867 u44 44),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3242⟩,⟨⟨Z883,Z5328,Z883,Z883⟩,⟨Z1799,(R (R Z5789 u103 103) u106 106),Z1799,Z1799⟩,⟨Z2662,(R Z7494 u44 44),Z2662,Z2662⟩,Z3566⟩,⟨⟨(R Z1038 u88 88),Z5445,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1956,Z6092,Z1956,Z1956⟩,⟨(R u56 (R u24 Z2847 24) 56),(R Z7748 u44 44),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩,Z3828⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4442 u106 106),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1349,Z5574,Z1349,Z1349⟩,⟨(R u45 Z2299 45),(R (R Z6652 u44 44) u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3079⟩,⟨⟨(R u65 Z440 65),Z4620,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1509 29),(R Z5687 u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2520 113),Z7029,(R u113 Z2520 113),(R u113 Z2520 113)⟩,(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨⟨Z931,Z5361,Z931,Z931⟩,⟨Z1834,Z5814,Z1834,Z1834⟩,⟨Z2705,(R Z7547 u44 44),Z2705,Z2705⟩,Z3633⟩,⟨⟨(R u24 Z1108 24),Z5464,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1996,(R Z6208 u44 44),Z1996,Z1996⟩,⟨Z2949,(R Z7790 u64 64),Z2949,Z2949⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨Z35,Z4276,Z35,Z35⟩,⟨Z1186,Z5509,Z1186,Z1186⟩,⟨(R u45 Z2095 45),Z6432,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z2996 u106 106),(R (R Z7831 u44 44) u64 64),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨Z266,Z4506,Z266,Z266⟩,⟨Z1396,(R Z5605 u96 96),Z1396,Z1396⟩,⟨(R u45 Z2334 45),Z6798,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3102⟩,⟨⟨Z558,(R Z4670 u106 106),Z558,Z558⟩,⟨(R u93 Z1594 93),(R (R Z5726 u96 96) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2557 113),(R Z7273 u44 44),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3372⟩,⟨⟨Z983,(R (R Z5398 u106 106) u112 112),Z983,Z983⟩,⟨Z1864,(R Z5868 u112 112),Z1864,Z1864⟩,⟨(R Z2781 u120 120),(R Z7692 u28 28),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4345,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5531,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2206,Z6540,Z2206,Z2206⟩,Z3021⟩,⟨⟨(R u78 Z291 78),(R (R Z4534 u96 96) u112 112),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R (R Z1460 u76 76) u96 96),(R Z5637 u106 106),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6848,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,Z3195⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z4708 u112 112),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1737,(R (R Z5746 u96 96) u112 112),Z1737,Z1737⟩,⟨(R u113 Z2613 113),(R Z7370 u44 44),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3488⟩,⟨⟨Z1017,Z5429,Z1017,Z1017⟩,⟨Z1928,(R Z6028 u64 64),Z1928,Z1928⟩,⟨Z2828,(R (R Z7726 u28 28) u64 64),Z2828,Z2828⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4402 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1328 u28 28),Z5557,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2238,(R Z6600 u64 64),Z2238,Z2238⟩,Z3044⟩,⟨⟨(R u72 Z386 72),Z4584,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u93 Z1490 93),(R Z5667 u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2508 113),(R Z6877 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3254⟩,⟨⟨Z907,Z5334,Z907,Z907⟩,⟨(R Z1814 u103 103),(R Z5795 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2669,Z7523,Z2669,Z2669⟩,Z3575⟩,⟨⟨(R u29 Z1044 29),(R Z5449 u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1969,(R Z6128 u28 28),Z1969,Z1969⟩,⟨(R u56 (R u24 Z2856 24) 56),Z7761,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩,Z3852⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z4452 u112 112),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1355,(R Z5579 u112 112),Z1355,Z1355⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6668,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3084⟩,⟨⟨Z459,(R (R Z4630 u103 103) u112 112),Z459,Z459⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5696,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u49 Z2524 49),(R Z7067 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3320⟩,⟨⟨Z936,(R (R Z5366 u96 96) u106 106),Z936,Z936⟩,⟨Z1847,(R (R Z5821 u103 103) u106 106),Z1847,Z1847⟩,⟨(R u113 Z2720 113),Z7559,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3641⟩,⟨⟨Z1139,(R Z5476 u112 112),Z1139,Z1139⟩,⟨Z2030,(R Z6232 u64 64),Z2030,Z2030⟩,⟨Z2959,(R Z7801 u44 44),Z2959,Z2959⟩,Z3878⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26490 ok26490)
