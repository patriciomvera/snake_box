import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s28364 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391869) (lf 57349) (lf 57349)) (node (lf 11611234443) (lf 1144024264971190288) (lf 11611234443) (lf 11611234443)) (node (lf 127556839325892) (lf 9371846809433940754486) (lf 127556839325892) (lf 127556839325892)) (node (lf 16175194287) (lf 7305793433487435923464) (lf 16175194287) (lf 16175194287))) (node (node (lf 2751602697) (lf 89620801552414) (lf 2751602697) (lf 2751602697)) (node (lf 16308953267) (lf 86865713889310) (lf 16308953267) (lf 16308953267)) (node (lf 999917328870719638) (lf 9372081019704308629600) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17114783975) (lf 96766553358350) (lf 17114783975) (lf 17114783975))) (node (node (lf 7748434236364146507923) (lf 1008906378532118582) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558569) (lf 109955995140136) (lf 35737953558569) (lf 35737953558569)) (node (lf 1843297) (lf 1130504672546062372) (lf 1843297) (lf 1843297)) (node (lf 3195149) (lf 1107967979624726550) (lf 3195149) (lf 3195149))) (node (node (lf 12819095695) (lf 963856087935844368) (lf 12819095695) (lf 12819095695)) (node (lf 17114325167) (lf 8264952088618760306734) (lf 17114325167) (lf 17114325167)) (node (lf 16577781959) (lf 1130534363923857512) (lf 16577781959) (lf 16577781959)) (node (lf 3162439) (lf 8707908129171172032550) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597579) (lf 10939072528) (lf 1597579) (lf 1597579)) (node (lf 103915728511141) (lf 810733698323644444) (lf 103915728511141) (lf 103915728511141)) (node (lf 7315431437) (lf 1080973869248479296) (lf 7315431437) (lf 7315431437)) (node (lf 1657386792527921232) (lf 9076870015751124008968) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 11476787339) (lf 109964249595944) (lf 11476787339) (lf 11476787339)) (node (lf 103916265447589) (lf 8264961087021922041886) (lf 103916265447589) (lf 103916265447589)) (node (lf 778333) (lf 138000521560072) (lf 778333) (lf 778333)) (node (lf 1908921) (lf 9002749779680795328532) (lf 1908921) (lf 1908921))) (node (node (lf 5838921751) (lf 131952334995520) (lf 5838921751) (lf 5838921751)) (node (lf 352283) (lf 139646433132584) (lf 352283) (lf 352283)) (node (lf 1876131) (lf 1130511269750145062) (lf 1876131) (lf 1876131)) (node (lf 3473693) (lf 1062946280089419812) (lf 3473693) (lf 3473693))) (node (node (lf 1466531) (lf 5637472272) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 9371846805035894243374) (lf 1613893) (lf 1613893)) (node (lf 16175145161) (lf 5534689829625983565832) (lf 16175145161) (lf 16175145161)) (node (lf 3391835) (lf 130853695766608) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221568645) (lf 117660831105040) (lf 13221568645) (lf 13221568645)) (node (lf 61026049810447) (lf 7379508363183486566428) (lf 61026049810447) (lf 61026049810447)) (node (lf 130856783495310) (lf 1144046255204073536) (lf 130856783495310) (lf 130856783495310)) (node (lf 16443662515) (lf 8707601870102859120652) (lf 16443662515) (lf 16443662515))) (node (node (lf 1171471) (lf 1008900880973791267) (lf 1171471) (lf 1171471)) (node (lf 65424767508503) (lf 1080950779504394270) (lf 65424767508503) (lf 65424767508503)) (node (lf 2056395) (lf 1130511268005314572) (lf 2056395) (lf 2056395)) (node (lf 2089087) (lf 9076897043945958047764) (lf 2089087) (lf 2089087))) (node (node (lf 3825393673) (lf 123151745450051) (lf 3825393673) (lf 3825393673)) (node (lf 4362575925) (lf 8264952087519248678956) (lf 4362575925) (lf 4362575925)) (node (lf 7852564549) (lf 138005085290612) (lf 7852564549) (lf 7852564549)) (node (lf 3424553) (lf 891802891542118436) (lf 3424553) (lf 3424553))) (node (node (lf 88858040197222780681601030) (lf 95663149137936) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15503794375) (lf 900818886352961588) (lf 15503794375) (lf 15503794375)) (node (lf 68727060930605) (lf 6789140484234552836104) (lf 68727060930605) (lf 68727060930605)) (node (lf 3211625) (lf 9076689898154307928120) (lf 3211625) (lf 3211625)))) (node (node (node (lf 2617434119) (lf 89620667334684) (lf 2617434119) (lf 2617434119)) (node (lf 8781442908838841073806) (lf 8265042150715703230492) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7852433477) (lf 1008923970718318676) (lf 7852433477) (lf 7852433477)) (node (lf 139104664461493) (lf 6051198666989325418510) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 783713206178758790) (lf 98966985769012) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802102669463) (lf 1135001672419213352) (lf 135802102669463) (lf 135802102669463)) (node (lf 1826911) (lf 1130511268542185492) (lf 1826911) (lf 1826911)) (node (lf 1974497) (lf 9076545764274534137878) (lf 1974497) (lf 1974497))) (node (node (lf 10478164998020038606868) (lf 1080987066810892384) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1135011022027194524) (lf 9298059827641410191404) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 7986815079) (lf 1130533261996294212) (lf 7986815079) (lf 7986815079)) (node (lf 3359035) (lf 1107982276497424422) (lf 3359035) (lf 3359035))) (node (node (lf 31338833174537) (lf 963870381587218448) (lf 31338833174537) (lf 31338833174537)) (node (lf 4899528713) (lf 8855446060660679245876) (lf 4899528713) (lf 4899528713)) (node (lf 1135037413930598572) (lf 9076545756577952743432) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3539313) (lf 1107994367903793222) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506557) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8633859947400709554314) (lf 138546787287056) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 127556839325832) (lf 8265105215404137693238) (lf 127556839325832) (lf 127556839325832)) (node (lf 17114718439) (lf 9076680864566774104072) (lf 17114718439) (lf 17114718439))) (node (node (lf 79791760605864921497911300) (lf 1080950779504255006) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339638464533) (lf 1134993975837786142) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798001593970114710) (lf 138004682096667) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 9076626824669780443150) (lf 16577781943) (lf 16577781943))) (node (node (lf 5704687637) (lf 1144014371850010678) (lf 5704687637) (lf 5704687637)) (node (lf 4362543157) (lf 138546787123240) (lf 4362543157) (lf 4362543157)) (node (lf 1843423) (lf 1130512369127571492) (lf 1843423) (lf 1843423)) (node (lf 3326223) (lf 792724804888477732) (lf 3326223) (lf 3326223))) (node (node (lf 1294492) (lf 810734797835190288) (lf 1294492) (lf 1294492)) (node (lf 1441187619047702584) (lf 8855256906177794457646) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 62129454243881) (lf 1108015261108060268) (lf 62129454243881) (lf 62129454243881)) (node (lf 3293511) (lf 101166881570872) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1089541) (lf 98966985670672) (lf 1089541) (lf 1089541)) (node (lf 130304007577741) (lf 1134992876326158364) (lf 130304007577741) (lf 130304007577741)) (node (lf 12249124504285802479628) (lf 123151745450048) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16175194345) (lf 6051198665889813790732) (lf 16175194345) (lf 16175194345))) (node (node (lf 24740957921293) (lf 123158389325864) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702591025301) (lf 900806791725056030) (lf 134702591025301) (lf 134702591025301)) (node (lf 614427) (lf 137997836746760) (lf 614427) (lf 614427)) (node (lf 1040507) (lf 9002758786880050085908) (lf 1040507) (lf 1040507))) (node (node (lf 118209782145171) (lf 139648916504640) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548459) (lf 1080987063388209192) (lf 1548459) (lf 1548459)) (node (lf 1892515) (lf 1130533259983028262) (lf 1892515) (lf 1892515)) (node (lf 3408159) (lf 828752496758816804) (lf 3408159) (lf 3408159))) (node (node (lf 88255274414891845003001860) (lf 139646432772112) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907571875973) (lf 9298122879135705120814) (lf 125907571875973) (lf 125907571875973)) (node (lf 109412288176133265261412394) (lf 7231790284410349322248) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3375457) (lf 1108015262517346412) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11074183301) (lf 138549404860432) (lf 11074183301) (lf 11074183301)) (node (lf 97318524510375) (lf 819740899725983772) (lf 97318524510375) (lf 97318524510375)) (node (lf 5436416017) (lf 1080973869248577608) (lf 5436416017) (lf 5436416017)) (node (lf 2007157) (lf 792724803277864972) (lf 2007157) (lf 2007157))) (node (node (lf 9961376916589078724614) (lf 1135001675037114412) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 65424633159703) (lf 8855401012569777553438) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321749) (lf 1130537656284774412) (lf 6510321749) (lf 6510321749)) (node (lf 14093884496544902398014) (lf 7231862349700968775702) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 466965) (lf 138549404860500) (lf 466965) (lf 466965)) (node (lf 4094074925) (lf 7896026213243641315372) (lf 4094074925) (lf 4094074925)) (node (lf 16443580645) (lf 138001057972280) (lf 16443580645) (lf 16443580645)) (node (lf 3391789) (lf 1071946878650286116) (lf 3391789) (lf 3391789))) (node (node (lf 88859811120685952352403462) (lf 1135002771930857488) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503909063) (lf 1080962874132135988) (lf 15503909063) (lf 15503909063)) (node (lf 8389500973) (lf 8707601867903835865096) (lf 8389500973) (lf 8389500973)) (node (lf 3342697) (lf 9003074058645175894072) (lf 3342697) (lf 3342697)))) (node (node (node (lf 10134560903) (lf 1008913529384468508) (lf 10134560903) (lf 10134560903)) (node (lf 132503030849709) (lf 1080949679992766492) (lf 132503030849709) (lf 132503030849709)) (node (lf 102762974726246480931749908) (lf 1080987063388209236) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 69826975260727) (lf 792723703900438542) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 44531361882121) (lf 1008905283517022260) (lf 44531361882121) (lf 44531361882121)) (node (lf 105015642742935) (lf 1008901980485435432) (lf 105015642742935) (lf 105015642742935)) (node (lf 8523604055) (lf 1130533258775068692) (lf 8523604055) (lf 8523604055)) (node (lf 3219847) (lf 1107982275423682582) (lf 3219847) (lf 3219847))) (node (node (lf 14832345237) (lf 1135030262339436640) (lf 14832345237) (lf 14832345237)) (node (lf 4362592287) (lf 1144008871808499756) (lf 4362592287) (lf 4362592287)) (node (lf 7449927751) (lf 108862053679174) (lf 7449927751) (lf 7449927751)) (node (lf 3375425) (lf 8560118003799113007142) (lf 3375425) (lf 3375425))) (node (node (lf 57728185999397) (lf 1144014369366392848) (lf 57728185999397) (lf 57728185999397)) (node (lf 7047028805) (lf 9372026952319524274228) (lf 7047028805) (lf 7047028805)) (node (lf 62129856929839) (lf 96766150705160) (lf 62129856929839) (lf 62129856929839)) (node (lf 3309941) (lf 1062977062656868432) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 1335429) (lf 1335429)) (node (lf 11068532865973856059428) (lf 1135024762163740688) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1925323) (lf 9298167919530025418806) (lf 1925323) (lf 1925323)) (node (lf 9372026984762366017710) (lf 8781541966586139164680) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 109960357789828) (lf 1144001175226966046) (lf 109960357789828) (lf 109960357789828)) (node (lf 93089501971846011145191444) (lf 9297933719155262193694) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510272585) (lf 1130481580922486792) (lf 6510272585) (lf 6510272585)) (node (lf 2023669) (lf 675621313334919188) (lf 2023669) (lf 2023669))) (node (node (lf 810733704834072708) (lf 10939433024) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12416630964) (lf 1008916274136809512) (lf 12416630964) (lf 12416630964)) (node (lf 942181) (lf 1130531060825522212) (lf 942181) (lf 942181)) (node (lf 3490065) (lf 747687703466000420) (lf 3490065) (lf 3490065))) (node (node (lf 1835164) (lf 86867055984656) (lf 1835164) (lf 1835164)) (node (lf 565315) (lf 963865983540789294) (lf 565315) (lf 565315)) (node (lf 13282128667113555558440) (lf 1130538762775740532) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3457357) (lf 1098979475960266808) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1409392645) (lf 109962102112272) (lf 1409392645) (lf 1409392645)) (node (lf 6936768500368374268044) (lf 8855211860285916020764) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13624729743) (lf 1008923970718318656) (lf 13624729743) (lf 13624729743)) (node (lf 132507057856689) (lf 792716007184711692) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 80999653353768227677749252) (lf 139648916504616) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9002857885867424759972) (lf 1080950779504230430) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810635) (lf 1130534357481406472) (lf 1810635) (lf 1810635)) (node (lf 2056435) (lf 1107982275289464852) (lf 2056435) (lf 2056435))) (node (node (lf 118209782145159) (lf 1008916274136809539) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564827) (lf 1144046255204073512) (lf 1564827) (lf 1564827)) (node (lf 8929278100447367282850) (lf 101166881374235) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309861) (lf 9076626836764408348708) (lf 3309861) (lf 3309861))) (node (node (lf 125906229436549) (lf 1008900880973791248) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026930679425286276) (lf 9371954891426951331886) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040943819) (lf 9076464691784659927048) (lf 16040943819) (lf 16040943819)) (node (lf 3514795) (lf 8560172056890246201400) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 89620666974236) (lf 1105927) (lf 1105927)) (node (lf 131403519221927) (lf 900805692213428252) (lf 131403519221927) (lf 131403519221927)) (node (lf 62127843385361) (lf 9298122893429356281928) (lf 62127843385361) (lf 62127843385361)) (node (lf 13724936101522781798452) (lf 96766419140620) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 9961448981879698046982) (lf 95668450885678) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 93696104703966975552176150) (lf 9298167906335885885470) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 761941) (lf 1130511268139532302) (lf 761941) (lf 761941)) (node (lf 17114718399) (lf 8707601875600417259542) (lf 17114718399) (lf 17114718399))) (node (node (lf 253979) (lf 1008923975214694486) (lf 253979) (lf 253979)) (node (lf 8389107757) (lf 900814488306450476) (lf 8389107757) (lf 8389107757)) (node (lf 15906676933) (lf 1130537659237564472) (lf 15906676933) (lf 15906676933)) (node (lf 3359023) (lf 9076861023945032040484) (lf 3359023) (lf 3359023))) (node (node (lf 819750800901554310) (lf 98961684070416) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1646665) (lf 9298059832039456702516) (lf 1646665) (lf 1646665)) (node (lf 139104396091621) (lf 6789149491433807593480) (lf 139104396091621) (lf 139104396091621)) (node (lf 3244399) (lf 9076897063737167347768) (lf 3244399) (lf 3244399)))) (node (node (node (lf 11208351879) (lf 89620801191966) (lf 11208351879) (lf 11208351879)) (node (lf 16107577516) (lf 9371909845535072895004) (lf 16107577516) (lf 16107577516)) (node (lf 7986667543) (lf 1144052852273938516) (lf 7986667543) (lf 7986667543)) (node (lf 69826975031351) (lf 738668409583337486) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1225023080250834952) (lf 1135006073083625524) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 9076653869361651925158) (lf 963869282075574312) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843423) (lf 1130511268676403222) (lf 1843423) (lf 1843423)) (node (lf 3482023) (lf 9076626829067826954262) (lf 3482023) (lf 3482023))) (node (node (lf 1302559) (lf 1144037459110920259) (lf 1302559) (lf 1302559)) (node (lf 8523341879) (lf 9371909854331165917228) (lf 8523341879) (lf 8523341879)) (node (lf 6912794663) (lf 1130537660177088582) (lf 6912794663) (lf 6912794663)) (node (lf 3506497) (lf 9076626837863919976486) (lf 3506497) (lf 3506497))) (node (node (lf 10920940896786378440712) (lf 123151745286160) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 5436416009) (lf 1008906378532094006) (lf 5436416009) (lf 5436416009)) (node (lf 69826438291503) (lf 1107982274484158472) (lf 69826438291503) (lf 69826438291503)) (node (lf 3252619) (lf 9076870070726705397868) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335431) (lf 89620666875920) (lf 1335431) (lf 1335431)) (node (lf 97318390292645) (lf 1144037459110920208) (lf 97318390292645) (lf 97318390292645)) (node (lf 7315529797) (lf 9372080996614564446262) (lf 7315529797) (lf 7315529797)) (node (lf 62129856913489) (lf 1107960283043332104) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5033287691) (lf 10939269160) (lf 5033287691) (lf 5033287691)) (node (lf 134702591025331) (lf 810734798640676894) (lf 134702591025331) (lf 134702591025331)) (node (lf 794709) (lf 1130493675550572552) (lf 794709) (lf 794709)) (node (lf 16577798329) (lf 7305649324896429572116) (lf 16577798329) (lf 16577798329))) (node (node (lf 98966516703364) (lf 123151745286179) (lf 98966516703364) (lf 98966516703364)) (node (lf 499739) (lf 117653516222504) (lf 499739) (lf 499739)) (node (lf 1892581) (lf 138000521805862) (lf 1892581) (lf 1892581)) (node (lf 3490073) (lf 882802294994272292) (lf 3490073) (lf 3490073))) (node (node (lf 417827) (lf 1144001175226662928) (lf 417827) (lf 417827)) (node (lf 1614019) (lf 900815588623450158) (lf 1614019) (lf 1614019)) (node (lf 132506789404873) (lf 630578719991365640) (lf 132506789404873) (lf 132506789404873)) (node (lf 3244369) (lf 1062958375522631750) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630814725) (lf 5637693456) (lf 4630814725) (lf 4630814725)) (node (lf 8707709974640019669132) (lf 9297942725255005323292) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130856783528134) (lf 1080987063388209216) (lf 130856783528134) (lf 130856783528134)) (node (lf 7986913395) (lf 7231862344203410636812) (lf 7986913395) (lf 7986913395))) (node (node (lf 85771370446980) (lf 94568939257900) (lf 85771370446980) (lf 85771370446980)) (node (lf 9002857885867424645268) (lf 8855337962174994251806) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056415) (lf 1130493675819008012) (lf 2056415) (lf 2056415)) (node (lf 14020088513050675216444) (lf 9076626827968315326484) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 963870385950048390) (lf 1135017065582231619) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1400987) (lf 9297942734051098345516) (lf 1400987) (lf 1400987)) (node (lf 7047258181) (lf 138001998282822) (lf 7047258181) (lf 7047258181)) (node (lf 3227943) (lf 8707745998485074772004) (lf 3227943) (lf 3227943))) (node (node (lf 8412526040113556504708) (lf 810743593928343568) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027664485213765386246) (lf 819754092523339828) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7584194667) (lf 8707538817509052563464) (lf 7584194667) (lf 7584194667)) (node (lf 3228003) (lf 891813886658396216) (lf 3228003) (lf 3228003)))) (node (node (node (lf 4764803079) (lf 89620667170844) (lf 4764803079) (lf 4764803079)) (node (lf 131403384971407) (lf 1080949679992602652) (lf 131403384971407) (lf 131403384971407)) (node (lf 7718232147) (lf 9371954905720602493000) (lf 7718232147) (lf 7718232147)) (node (lf 139104664576181) (lf 9076626823570268815372) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 96217938911367) (lf 1080959579020197934) (lf 96217938911367) (lf 96217938911367)) (node (lf 105015777091751) (lf 94563637493800) (lf 105015777091751) (lf 105015777091751)) (node (lf 761885) (lf 1130493676355878932) (lf 761885) (lf 761885)) (node (lf 2089185) (lf 792724803948953622) (lf 2089185) (lf 2089185))) (node (node (lf 1269899) (lf 1135024764781297750) (lf 1269899) (lf 1269899)) (node (lf 16980091061) (lf 1080958476085624876) (lf 16980091061) (lf 16980091061)) (node (lf 15369543845) (lf 1130512371275055172) (lf 15369543845) (lf 15369543845)) (node (lf 3359031) (lf 96768163971110) (lf 3359031) (lf 3359031))) (node (node (lf 8486322024707295297670) (lf 1144013269854748688) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 1135006070466052148) (lf 40136939708425) (lf 40136939708425)) (node (lf 1135039063399416036) (lf 8560036922513145774088) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3441009) (lf 1062957271447371844) (lf 3441009) (lf 3441009)))) (node (node (node (lf 13356032135) (lf 89620801388574) (lf 13356032135) (lf 13356032135)) (node (lf 12282405043) (lf 9372026939125384740892) (lf 12282405043) (lf 12282405043)) (node (lf 135804116164759) (lf 9298239994716249522262) (lf 135804116164759) (lf 135804116164759)) (node (lf 13798732086115580952630) (lf 9076536752677232869390) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 12013707411) (lf 100066497560630) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 100059853537320) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967038111) (lf 1130534358420930582) (lf 14967038111) (lf 14967038111)) (node (lf 3178761) (lf 9002902903167637831702) (lf 3178761) (lf 3178761))) (node (node (lf 10551960982613777399822) (lf 1144052854756982908) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292335) (lf 9298239971626505338924) (lf 12819292335) (lf 12819292335)) (node (lf 15638257831) (lf 138004682096720) (lf 15638257831) (lf 15638257831)) (node (lf 3195205) (lf 8781541983078813581350) (lf 3195205) (lf 3195205))) (node (node (lf 3020251147) (lf 109956800512016) (lf 3020251147) (lf 3020251147)) (node (lf 128106595147973) (lf 7896107283534492270646) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175194347) (lf 8560117987306438590472) (lf 16175194347) (lf 16175194347)) (lf 3449251))))) (node (node (node (node (node (lf 90117) (lf 3416479) (lf 90117) (lf 90117)) (node (lf 15772000427) (lf 117653516222480) (lf 15772000427) (lf 15772000427)) (node (lf 110514207752328) (lf 1008906378532257846) (lf 110514207752328) (lf 110514207752328)) (node (lf 17114718443) (lf 882780299124572168) (lf 17114718443) (lf 17114718443))) (node (node (lf 4899086345) (lf 86867056287774) (lf 4899086345) (lf 4899086345)) (node (lf 16308920467) (lf 900806791724859422) (lf 16308920467) (lf 16308920467)) (node (lf 1108007568553951382) (lf 9372081028500401651824) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17114783959) (lf 1044931880103510030) (lf 17114783959) (lf 17114783959))) (node (node (lf 1220629) (lf 1008913531129298998) (lf 1220629) (lf 1220629)) (node (lf 4362543159) (lf 117653516058664) (lf 4362543159) (lf 4362543159)) (node (lf 6510338129) (lf 882795697320525860) (lf 6510338129) (lf 6510338129)) (node (lf 3162383) (lf 9076843001849941131286) (lf 3162383) (lf 3162383))) (node (node (lf 14966579343) (lf 1008892084880637968) (lf 14966579343) (lf 14966579343)) (node (lf 17114325151) (lf 7379517380278345973806) (lf 17114325151) (lf 17114325151)) (node (lf 16577781927) (lf 1130538761970434152) (lf 16577781927) (lf 16577781927)) (node (lf 3211591) (lf 9076861025044543668262) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335443) (lf 4496621584) (lf 1335443) (lf 1335443)) (node (lf 97318390243469) (lf 85766202261532) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124504285802479684) (lf 1135017065582231616) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 132507192107241) (lf 6051171644292049518604) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7453250302387237781643) (lf 10939433000) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103916265447573) (lf 8855256897381701435422) (lf 103916265447573) (lf 103916265447573)) (node (lf 761931) (lf 1130504670667014152) (lf 761931) (lf 761931)) (node (lf 135256306679992) (lf 792724803814735892) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 47832447049751) (lf 131948912074816) (lf 47832447049751) (lf 47832447049751)) (node (lf 94905178124558540946620442) (lf 1008923970718318632) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1925351) (lf 137999850012710) (lf 1925351) (lf 1925351)) (node (lf 3490077) (lf 1107982276363206692) (lf 3490077) (lf 3490077))) (node (node (lf 1351717) (lf 117653515862032) (lf 1351717) (lf 1351717)) (node (lf 5704851525) (lf 1008901980485746734) (lf 5704851525) (lf 5704851525)) (node (lf 1080992019110461640) (lf 6124985639985762959368) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3440987) (lf 134152230699088) (lf 3440987) (lf 3440987)))) (node (node (node (lf 10000375941) (lf 123156241842192) (lf 10000375941) (lf 10000375941)) (node (lf 61026049777679) (lf 8855247889082935050268) (lf 61026049777679) (lf 61026049777679)) (node (lf 1071978770662473870) (lf 1144052852273938496) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16577880243) (lf 8781388846397831544844) (lf 16577880243) (lf 16577880243))) (node (node (lf 17043571204107) (lf 1008900885470511148) (lf 17043571204107) (lf 17043571204107)) (node (lf 65424633258023) (lf 1134993975838146590) (lf 65424633258023) (lf 65424633258023)) (node (lf 1663131) (lf 137998105182220) (lf 1663131) (lf 1663131)) (node (lf 69826975227967) (lf 6125057705276382412822) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 188425) (lf 123158389325908) (lf 188425) (lf 188425)) (node (lf 4362575917) (lf 8855247897879028072492) (lf 4362575917) (lf 4362575917)) (node (lf 7852564517) (lf 138005219508342) (lf 7852564517) (lf 7852564517)) (node (lf 3457321) (lf 8560181053094384680996) (lf 3457321) (lf 3457321))) (node (node (lf 88859811120685952419553314) (lf 963865983540641808) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 13490512007) (lf 98961684168756) (lf 13490512007) (lf 13490512007)) (node (lf 7584194605) (lf 7305649318299359805448) (lf 7584194605) (lf 7584194605)) (node (lf 3228009) (lf 1044936275599687736) (lf 3228009) (lf 3228009)))) (node (node (node (lf 4764917767) (lf 85767544659996) (lf 4764917767) (lf 4764917767)) (node (lf 8781505959783715651726) (lf 8855337961075482624028) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5704818709) (lf 1080981565829988436) (lf 5704818709) (lf 5704818709)) (node (lf 1135041812513980596) (lf 792714907807285262) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 9346855575561) (lf 98966985932852) (lf 9346855575561) (lf 9346855575561)) (node (lf 100617327796375) (lf 95661806960680) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510338135) (lf 1130512368053829652) (lf 6510338135) (lf 6510338135)) (node (lf 139654890127584) (lf 828759098526203926) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 10478164998020038606860) (lf 1080987063388209219) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564735) (lf 9371846803936382615596) (lf 1564735) (lf 1564735)) (node (lf 7047274567) (lf 1130534361507938372) (lf 7047274567) (lf 7047274567)) (node (lf 3391803) (lf 7231952430489609371686) (lf 3391803) (lf 3391803))) (node (node (lf 57728185999399) (lf 1008906378532012048) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259986953) (lf 9298167918430513791028) (lf 57729259986953) (lf 57729259986953)) (node (lf 1135039063399366828) (lf 828759097586679816) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3178869) (lf 9076843028238220197958) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1106053) (lf 3539325) (lf 1106053) (lf 1106053)) (node (lf 1417261) (lf 139646433132560) (lf 1417261) (lf 1417261)) (node (lf 127556839309448) (lf 8855401025763917086774) (lf 127556839309448) (lf 127556839309448)) (node (lf 140203773452463) (lf 891787498379329544) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9195012228) (lf 1134996726899245086) (lf 9195012228) (lf 9195012228)) (node (lf 64325255864357) (lf 1144001175226744862) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510272597) (lf 138005084799003) (lf 6510272597) (lf 6510272597)) (node (lf 16577650871) (lf 9076861011850404134926) (lf 16577650871) (lf 16577650871))) (node (node (lf 46732801187861) (lf 1144014369366499382) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825639465) (lf 139646432968744) (lf 3825639465) (lf 3825639465)) (node (lf 1843421) (lf 90170356006948) (lf 1843421) (lf 1843421)) (node (lf 3375377) (lf 6789149506826970382372) (lf 3375377) (lf 3375377))) (node (node (lf 15033680028) (lf 819741997224149008) (lf 15033680028) (lf 15033680028)) (node (lf 175926223028284) (lf 9371765740242601426990) (lf 175926223028284) (lf 175926223028284)) (node (lf 62129453998121) (lf 1130538762238869612) (lf 62129453998121) (lf 62129453998121)) (node (lf 3342663) (lf 1044936280431722552) (lf 3342663) (lf 3342663)))) (node (node (node (lf 872488965) (lf 100066497314832) (lf 872488965) (lf 872488965)) (node (lf 103915460010125) (lf 6715389547731715719196) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249124504285399777292) (lf 131948912214080) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 132507192074417) (lf 792714907673067532) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1946296333) (lf 131948911853603) (lf 1946296333) (lf 1946296333)) (node (lf 103915996881045) (lf 86867056263198) (lf 103915996881045) (lf 103915996881045)) (node (lf 104576584825608356753915930) (lf 1044920334828765192) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1007723) (lf 9076545763175022510100) (lf 1007723) (lf 1007723))) (node (node (lf 100615985488007) (lf 139646432993344) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056381) (lf 1135030259721961512) (lf 2056381) (lf 2056381)) (node (lf 1990891) (lf 1130534359494672422) (lf 1990891) (lf 1990891)) (node (lf 3473695) (lf 8560118002699601379364) (lf 3473695) (lf 3473695))) (node (node (lf 88255274414894044026257412) (lf 783720896249823248) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125357748953282) (lf 9371909855430677545006) (lf 125357748953282) (lf 125357748953282)) (node (lf 16040960235) (lf 7305577260705321746440) (lf 16040960235) (lf 16040960235)) (node (lf 3408225) (lf 1099009162774216814) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221666949) (lf 138546787147792) (lf 13221666949) (lf 13221666949)) (node (lf 131403519221931) (lf 8855256896282189807644) (lf 131403519221931) (lf 131403519221931)) (node (lf 7584096337) (lf 1135017065582329928) (lf 7584096337) (lf 7584096337)) (node (lf 68727329415221) (lf 6789149493632830849036) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9961448974183116652550) (lf 1144008874291871788) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93694038668630720082395158) (lf 9298122870339612098590) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 794717) (lf 738675560569667598) (lf 794717) (lf 794717)) (node (lf 14093884496544365527102) (lf 7305649325995941199894) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 466953) (lf 138546787287107) (lf 466953) (lf 466953)) (node (lf 4094074909) (lf 8264961094718503436332) (lf 4094074909) (lf 4094074909)) (node (lf 15638241477) (lf 1130531062167699512) (lf 15638241477) (lf 15638241477)) (node (lf 3457325) (lf 1098968476817162276) (lf 3457325) (lf 3457325))) (node (node (lf 100617059360903) (lf 1144009971319816208) (lf 100617059360903) (lf 100617059360903)) (node (lf 14430036103) (lf 1144013269854847028) (lf 14430036103) (lf 14430036103)) (node (lf 139104396091627) (lf 9002749773083725561864) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359083) (lf 9076861034940148318264) (lf 3359083) (lf 3359083)))) (node (node (node (lf 11208302727) (lf 1080949679992627228) (lf 11208302727) (lf 11208302727)) (node (lf 11879694508) (lf 1134992876326518812) (lf 11879694508) (lf 11879694508)) (node (lf 1761367) (lf 1135030259721961556) (lf 1761367) (lf 1761367)) (node (lf 65428660084791) (lf 6789140487533087719438) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1224988445433233416) (lf 1008905279020490804) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 135802505322663) (lf 819754091852234792) (lf 135802505322663) (lf 135802505322663)) (node (lf 6376054815) (lf 1130537656821645332) (lf 6376054815) (lf 6376054815)) (node (lf 3293443) (lf 7305739397988488773654) (lf 3293443) (lf 3293443))) (node (node (lf 12684861581) (lf 1135030259721961539) (lf 12684861581) (lf 12684861581)) (node (lf 8523358271) (lf 8265105209906579554348) (lf 8523358271) (lf 8523358271)) (node (lf 7449927719) (lf 138001997496390) (lf 7449927719) (lf 7449927719)) (node (lf 3408193) (lf 8707691956389057855526) (lf 3408193) (lf 3408193))) (node (node (lf 57727112224777) (lf 109955995140112) (lf 57727112224777) (lf 57727112224777)) (node (lf 4899512329) (lf 9372080995515052818484) (lf 4899512329) (lf 4899512329)) (node (lf 69826572574823) (lf 1044931879700856840) (lf 69826572574823) (lf 69826572574823)) (node (lf 3342709) (lf 1108013059601662032) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 1597573) (lf 1597573)) (node (lf 11068532857727317475340) (lf 1144031961552699408) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1663115) (lf 9371954895824997842998) (lf 1663115) (lf 1663115)) (node (lf 1974385) (lf 1044909887320621064) (lf 1974385) (lf 1974385))) (node (node (lf 13422895238) (lf 94568939094056) (lf 13422895238) (lf 13422895238)) (node (lf 93091568025198314593337364) (lf 783713200876404766) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 794711) (lf 1130484879457419272) (lf 794711) (lf 794711)) (node (lf 16577896633) (lf 792723704303091732) (lf 16577896633) (lf 16577896633))) (node (node (lf 85771907383428) (lf 5637693504) (lf 85771907383428) (lf 85771907383428)) (node (lf 516157) (lf 1080973869248479272) (lf 516157) (lf 516157)) (node (lf 827459) (lf 1130534359360454692) (lf 827459) (lf 827459)) (node (lf 3522833) (lf 8560036937906308562980) (lf 3522833) (lf 3522833))) (node (node (lf 303139) (lf 963857187447488528) (lf 303139) (lf 303139)) (node (lf 581699) (lf 1008901980485582894) (lf 581699) (lf 581699)) (node (lf 13282160193960348811304) (lf 792710509358055432) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3490125) (lf 1107986675215024184) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2483134469) (lf 109955995164688) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488486564) (lf 9297933718055750565916) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966907023) (lf 1080981565829988416) (lf 14966907023) (lf 14966907023)) (node (lf 16175177905) (lf 6125057699778824273932) (lf 16175177905) (lf 16175177905))) (node (node (lf 95118293049483) (lf 139651063988264) (lf 95118293049483) (lf 95118293049483)) (node (lf 9002857885867424759956) (lf 1134993975837982750) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2056413) (lf 1130537656016338952) (lf 2056413) (lf 2056413)) (node (lf 2056427) (lf 7231952420594004721684) (lf 2056427) (lf 2056427))) (node (node (lf 819742003734659206) (lf 1008916280780783688) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 2056383) (lf 1144052852273938472) (lf 2056383) (lf 2056383)) (node (lf 1876069) (lf 101166881923128) (lf 1876069) (lf 1876069)) (node (lf 3326245) (lf 7305793448880598712356) (lf 3326245) (lf 3326245))) (node (node (lf 810742502000967812) (lf 1080958476085461008) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125357547602052) (lf 9298239972726016966702) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040943787) (lf 792716006916276232) (lf 16040943787) (lf 16040943787)) (node (lf 3539297) (lf 8707746009480191049784) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1006706695) (lf 774708756574732316) (lf 1006706695) (lf 1006706695)) (node (lf 105015240155279) (lf 85767544635420) (lf 105015240155279) (lf 105015240155279)) (node (lf 62128917192721) (lf 9371909869724328706120) (lf 62128917192721) (lf 62128917192721)) (node (lf 13724904574675183108148) (lf 1062946278478807052) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 96217938911371) (lf 900827139535339566) (lf 96217938911371) (lf 96217938911371)) (node (lf 93696104730989123407757334) (lf 9298239963929923944478) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369941) (lf 1130531059349127182) (lf 8389369941) (lf 8389369941)) (node (lf 9408965512754617893054) (lf 8781388851895389683734) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1286299) (lf 1008923970718318659) (lf 1286299) (lf 1286299)) (node (lf 8389107741) (lf 94563637657644) (lf 8389107741) (lf 8389107741)) (node (lf 15906676901) (lf 1107986673805738040) (lf 15906676901) (lf 15906676901)) (node (lf 3457327) (lf 828759099599945766) (lf 3457327) (lf 3457327))) (node (node (lf 1035927981531652258) (lf 963869282075574288) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535120453701) (lf 9371846808334429126708) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507057823917) (lf 7231871349203642138632) (lf 132507057823917) (lf 132507057823917)) (node (lf 3285391) (lf 891820483728162884) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355835527) (lf 774708756708950046) (lf 13355835527) (lf 13355835527)) (node (lf 1466419) (lf 8855446047466539712540) (lf 1466419) (lf 1466419)) (node (lf 65426780905495) (lf 8855446079352376918102) (lf 65426780905495) (lf 65426780905495)) (node (lf 13798732086116386390102) (lf 8560027918612425900046) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1204243) (lf 1144013272338382900) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 1008905279020367912) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17114603743) (lf 1130512368188047382) (lf 17114603743) (lf 17114603743)) (node (lf 3514795) (lf 882787995705966614) (lf 3514795) (lf 3514795))) (node (node (lf 10551816850382935736334) (lf 1144037463741677664) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228243487) (lf 8855446056262632734764) (lf 4228243487) (lf 4228243487)) (node (lf 16040927463) (lf 1130538759688732742) (lf 16040927463) (lf 16040927463)) (node (lf 3522881) (lf 7305793449980110340134) (lf 3522881) (lf 3522881))) (node (node (lf 10920940896786378424328) (lf 131948912050192) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 57729796874249) (lf 1080963973643763766) (lf 57729796874249) (lf 57729796874249)) (node (lf 110621361578709332567834670) (lf 7231952413996934955016) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3277175) (lf 9076897092324469669996) (lf 3277175) (lf 3277175))))) (node (node (node (node (lf 1597575) (lf 85766403489808) (lf 1597575) (lf 1597575)) (node (lf 97318390292621) (lf 1135039055815114768) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436383245) (lf 109956800512064) (lf 5436383245) (lf 5436383245)) (node (lf 62129722695761) (lf 8707908112678497615880) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9597722763) (lf 13086752808) (lf 9597722763) (lf 9597722763)) (node (lf 99517816152213) (lf 8855247890182446678046) (lf 99517816152213) (lf 99517816152213)) (node (lf 696393) (lf 747682759421771784) (lf 696393) (lf 696393)) (node (lf 2007273) (lf 738671708118220820) (lf 2007273) (lf 2007273))) (node (node (lf 1237015) (lf 123156241842240) (lf 1237015) (lf 1237015)) (node (lf 516147) (lf 123151745450024) (lf 516147) (lf 516147)) (node (lf 1925349) (lf 828753594659684379) (lf 1925349) (lf 1925349)) (node (lf 3375389) (lf 891809494249029668) (lf 3375389) (lf 3375389))) (node (node (lf 1351843) (lf 95660598951952) (lf 1351843) (lf 1351843)) (node (lf 1630403) (lf 7896107279136445759534) (lf 1630403) (lf 1630403)) (node (lf 15638257865) (lf 8707493781512778776584) (lf 15638257865) (lf 15638257865)) (node (lf 3391829) (lf 1107994371796418630) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9463472261) (lf 13086916624) (lf 9463472261) (lf 9463472261)) (node (lf 8707709976289488437388) (lf 9371729701549977747484) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122059348295822) (lf 1135030259721961536) (lf 122059348295822) (lf 122059348295822)) (node (lf 7986896979) (lf 7305649320498383061004) (lf 7986896979) (lf 7986896979))) (node (node (lf 94567463469188) (lf 900814488306286627) (lf 94567463469188) (lf 94567463469188)) (node (lf 1499191) (lf 9298059819944828796958) (lf 1499191) (lf 1499191)) (node (lf 1826971) (lf 1130494775330652172) (lf 1826971) (lf 1826971)) (node (lf 14020088513050138345532) (lf 882786896194338836) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 963870386419851398) (lf 1144024269602144328) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 2056363) (lf 9371729710346070769708) (lf 2056363) (lf 2056363)) (node (lf 7047258149) (lf 16845766736) (lf 7047258149) (lf 7047258149)) (node (lf 3309863) (lf 8781532974780047196196) (lf 3309863) (lf 3309863))) (node (node (lf 1368103) (lf 819750793317302288) (lf 1368103) (lf 1368103)) (node (lf 12027736542807803314182) (lf 8264961099116549947444) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8389501035) (lf 9076473698983914684424) (lf 8389501035) (lf 8389501035)) (node (lf 3260771) (lf 8560181064089500958776) (lf 3260771) (lf 3260771)))) (node (node (node (lf 1543626759) (lf 85766403784732) (lf 1543626759) (lf 1543626759)) (node (lf 131403384938639) (lf 1134992876326354972) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309215443) (lf 9298239987019668127816) (lf 16309215443) (lf 16309215443)) (node (lf 16980549861) (lf 1062926485121794060) (lf 16980549861) (lf 16980549861))) (node (node (lf 10671480967) (lf 1135002774548742190) (lf 10671480967) (lf 10671480967)) (node (lf 135802505339063) (lf 963864884028997672) (lf 135802505339063) (lf 135802505339063)) (node (lf 8389369885) (lf 1130494775867523092) (lf 8389369885) (lf 8389369885)) (node (lf 2072817) (lf 6789149499130388987926) (lf 2072817) (lf 2072817))) (node (node (lf 1286173) (lf 1135024762163740739) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 1135001672419377196) (lf 12684992669) (lf 12684992669)) (node (lf 9003074085041038983332) (lf 107762542051396) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408183) (lf 1044931881714122790) (lf 3408183) (lf 3408183))) (node (node (lf 31338833174565) (lf 100059853537296) (lf 31338833174565) (lf 31338833174565)) (node (lf 5436416071) (lf 8265105214304626065460) (lf 5436416071) (lf 5436416071)) (node (lf 9298240007368016167084) (lf 8707610875103090622472) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3457393) (lf 1107993268392165444) (lf 3457393) (lf 3457393)))) (node (node (node (lf 7305658333200028598407) (lf 86865915412510) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12148170899) (lf 9372080982320913285148) (lf 12148170899) (lf 12148170899)) (node (lf 122609976533143) (lf 9372026971011221946454) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114783987) (lf 792724803412082702) (lf 17114783987) (lf 17114783987))) (node (node (lf 14161191059) (lf 963870386754863158) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 900819985864507432) (lf 1515577) (lf 1515577)) (node (lf 2089183) (lf 747687708499165220) (lf 2089183) (lf 2089183)) (node (lf 3211529) (lf 1044917583902015510) (lf 3211529) (lf 3211529))) (node (node (lf 10671546511) (lf 1144052852273938499) (lf 10671546511) (lf 10671546511)) (node (lf 12819292319) (lf 9372026947921477763116) (lf 12819292319) (lf 12819292319)) (node (lf 16577847527) (lf 138005084799056) (lf 16577847527) (lf 16577847527)) (node (lf 3260741) (lf 9002902911963730853926) (lf 3260741) (lf 3260741))) (node (node (lf 7181033515) (lf 1008916274136809488) (lf 7181033515) (lf 7181033515)) (node (lf 110514274869385) (lf 8265042165009354391606) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507192090799) (lf 8781478916191355863048) (lf 132507192090799) (lf 132507192090799)) (lf 3187075))))) (node (node (node (node (node (lf 90119) (lf 3441021) (lf 90119) (lf 90119)) (node (lf 11745452171) (lf 123151745450000) (lf 11745452171) (lf 11745452171)) (node (lf 1044945627757707400) (lf 1080963973643927606) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 140203773485231) (lf 8560172030501967134728) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 40134926016521) (lf 1008893184392585246) (lf 40134926016521) (lf 40134926016521)) (node (lf 8929043885775664726162) (lf 1008893184392364062) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108003719927611542) (lf 137997836312584) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17114783927) (lf 828740402130911246) (lf 17114783927) (lf 17114783927))) (node (node (lf 3557007381) (lf 1080963977066709046) (lf 3557007381) (lf 3557007381)) (node (lf 3825655849) (lf 123151745286184) (lf 3825655849) (lf 3825655849)) (node (lf 6510321745) (lf 1130511269615927332) (lf 6510321745) (lf 6510321745)) (node (lf 3211535) (lf 9076861016248450646038) (lf 3211535) (lf 3211535))) (node (node (lf 8191210140077751713934) (lf 1080949679992307728) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187619047702584) (lf 7896026214343152943150) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15503777959) (lf 1130534364192292972) (lf 15503777959) (lf 15503777959)) (node (lf 3227975) (lf 882806693846089784) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597587) (lf 94568939094032) (lf 1597587) (lf 1597587)) (node (lf 130304007577765) (lf 900805692213231644) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249052440094292082700) (lf 1144024264971190336) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 16175194349) (lf 792711609138135052) (lf 16175194349) (lf 16175194349))) (node (node (lf 1155085) (lf 13086916648) (lf 1155085) (lf 1155085)) (node (lf 101716973625493) (lf 9297978755151535980574) (lf 101716973625493) (lf 101716973625493)) (node (lf 778315) (lf 1130511267736879112) (lf 778315) (lf 778315)) (node (lf 2056315) (lf 6789149498030877360148) (lf 2056315) (lf 2056315))) (node (node (lf 100615985488019) (lf 138549404860480) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564861) (lf 1135024762163740712) (lf 1564861) (lf 1564861)) (node (lf 1990887) (lf 1044926383417786406) (lf 1990887) (lf 1990887)) (node (lf 3522845) (lf 7231952429390097743908) (lf 3522845) (lf 3522845))) (node (node (lf 29140078370853) (lf 123151745089552) (lf 29140078370853) (lf 29140078370853)) (node (lf 6778593349) (lf 8265105211006091182126) (lf 6778593349) (lf 6778593349)) (node (lf 7449976939) (lf 792714907404632072) (lf 7449976939) (lf 7449976939)) (node (lf 3490139) (lf 135251742343248) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11074117765) (lf 123151745310736) (lf 11074117765) (lf 11074117765)) (node (lf 11142328850567594852390) (lf 9371756723147742019612) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 6510223433) (lf 963880277192114248) (lf 6510223433) (lf 6510223433)) (node (lf 16309182643) (lf 9002749775282748817420) (lf 16309182643) (lf 16309182643))) (node (node (lf 17043571204103) (lf 1008913530458210348) (lf 17043571204103) (lf 17043571204103)) (node (lf 65424633258007) (lf 1144001175227105310) (lf 65424633258007) (lf 65424633258007)) (node (lf 9224371956932425629850) (lf 1130531059214909452) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14093884496544902529118) (lf 792723704437309462) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 466967) (lf 131952334995540) (lf 466967) (lf 466967)) (node (lf 4362575901) (lf 9297969755648862617644) (lf 4362575901) (lf 4362575901)) (node (lf 6778560549) (lf 1130511270958104632) (lf 6778560549) (lf 6778560549)) (node (lf 3195179) (lf 8707755005684329529380) (lf 3195179) (lf 3195179))) (node (node (lf 88859811084653856798556166) (lf 1008901980485435408) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023060679) (lf 963869282075672628) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389501029) (lf 738665111048454152) (lf 8389501029) (lf 8389501029)) (node (lf 3260777) (lf 1062950674377605176) (lf 3260777) (lf 3260777)))) (node (node (node (lf 4765048839) (lf 1008895937198424092) (lf 4765048839) (lf 4765048839)) (node (lf 8781505959783715618958) (lf 9298059818845317169180) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7852433429) (lf 1135024762163740756) (lf 7852433429) (lf 7852433429)) (node (lf 2023543) (lf 6051207674188580175886) (lf 2023543) (lf 2023543))) (node (node (lf 44531361898509) (lf 963869287243235380) (lf 44531361898509) (lf 44531361898509)) (node (lf 135801968418983) (lf 900815587817930792) (lf 135801968418983) (lf 135801968418983)) (node (lf 8523620447) (lf 137998642053140) (lf 8523620447) (lf 8523620447)) (node (lf 3187075) (lf 891809493309505558) (lf 3187075) (lf 3187075))) (node (node (lf 10537312397) (lf 1080987068958376032) (lf 10537312397) (lf 10537312397)) (node (lf 4362592311) (lf 1008900880974118956) (lf 4362592311) (lf 4362592311)) (node (lf 7047274535) (lf 1130537660042870852) (lf 7047274535) (lf 7047274535)) (node (lf 3473723) (lf 7305739406784581795878) (lf 3473723) (lf 3473723))) (node (node (lf 57727112241161) (lf 1080963973643681808) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436416069) (lf 9371954894725486215220) (lf 5436416069) (lf 5436416069)) (node (lf 1957999) (lf 882802293115224072) (lf 1957999) (lf 1957999)) (node (lf 3195253) (lf 9076861042636729712710) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 1138821) (lf 1138821)) (node (lf 59926403915789) (lf 1008923970718318608) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 9298122883533751631926) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 8560181037701221892104) (lf 16040911023) (lf 16040911023))) (node (node (lf 109960357789828) (lf 1134993975838007326) (lf 109960357789828) (lf 109960357789828)) (node (lf 64325255864341) (lf 774706001621647390) (lf 64325255864341) (lf 64325255864341)) (node (lf 5839167561) (lf 138005219033115) (lf 5839167561) (lf 5839167561)) (node (lf 140204310192311) (lf 792716007721582612) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 99516339626131) (lf 109955995164736) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362543145) (lf 109956800512040) (lf 4362543145) (lf 4362543145)) (node (lf 843877) (lf 137999715794980) (lf 843877) (lf 843877)) (node (lf 3408145) (lf 7231871364596804927524) (lf 3408145) (lf 3408145))) (node (node (lf 15033680028) (lf 86865713807376) (lf 15033680028) (lf 15033680028)) (node (lf 175926223028280) (lf 900815587818078254) (lf 175926223028280) (lf 175926223028280)) (node (lf 13282160193960349040712) (lf 1130537662861443182) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3457353) (lf 1062950678941237304) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2483101701) (lf 10939269136) (lf 2483101701) (lf 2483101701)) (node (lf 130304812884133) (lf 774704902110019612) (lf 130304812884133) (lf 130304812884133)) (node (lf 12249124504285802430476) (lf 138546787287104) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 16175194289) (lf 666609716033650700) (lf 16175194289) (lf 16175194289))) (node (node (lf 3020038157) (lf 131954482479144) (lf 3020038157) (lf 3020038157)) (node (lf 134702322458773) (lf 963857187447767070) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827037) (lf 1130531058946473992) (lf 1827037) (lf 1827037)) (node (lf 2072827) (lf 828759098391986196) (lf 2072827) (lf 2072827))) (node (node (lf 118208171532423) (lf 109964249694280) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564851) (lf 1144037459110920232) (lf 1564851) (lf 1564851)) (node (lf 1925283) (lf 1130537658029604902) (lf 1925283) (lf 1925283)) (node (lf 3490079) (lf 8707691955289546227748) (lf 3490079) (lf 3490079))) (node (node (lf 99517413499013) (lf 819749693805658128) (lf 99517413499013) (lf 99517413499013)) (node (lf 109964384813188) (lf 8855446057362144362542) (lf 109964384813188) (lf 109964384813188)) (node (lf 15906726091) (lf 666607517010395144) (lf 15906726091) (lf 15906726091)) (node (lf 3473761) (lf 7305793459875714990136) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13221798021) (lf 139648916504592) (lf 13221798021) (lf 13221798021)) (node (lf 105015240155303) (lf 9297978754052024352796) (lf 105015240155303) (lf 105015240155303)) (node (lf 6510223377) (lf 1144024264971288648) (lf 6510223377) (lf 6510223377)) (node (lf 68727329300533) (lf 8707610877302113878028) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 9961448981879765196810) (lf 810743601377476654) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 93696104730989123407855654) (lf 9371909846634584522782) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389402717) (lf 1130493675953225742) (lf 8389402717) (lf 8389402717)) (node (lf 115457101795695841518534718) (lf 738672807629848598) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1261038683465875464) (lf 139648916504660) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 8389107765) (lf 8855256905078282829868) (lf 8389107765) (lf 8389107765)) (node (lf 15638241445) (lf 1130533261190987832) (lf 15638241445) (lf 15638241445)) (node (lf 3506477) (lf 1107975676206120996) (lf 3506477) (lf 3506477))) (node (node (lf 127005875364007) (lf 819754091852234768) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023044231) (lf 900818887158333492) (lf 127008023044231) (lf 127008023044231)) (node (lf 132507057873069) (lf 9076536749378697986056) (lf 132507057873069) (lf 132507057873069)) (node (lf 3162479) (lf 9003083065844430651448) (lf 3162479) (lf 3162479)))) (node (node (node (lf 13355786375) (lf 1134996726765027356) (lf 13355786375) (lf 13355786375)) (node (lf 131953275027628) (lf 8855401011470265925660) (lf 131953275027628) (lf 131953275027628)) (node (lf 7986667591) (lf 1144037459110920276) (lf 7986667591) (lf 7986667591)) (node (lf 69826975162455) (lf 7231862345302922264590) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1225023080250851340) (lf 1008913530995081268) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 135801968320663) (lf 98960341893160) (lf 135801968320663) (lf 135801968320663)) (node (lf 8523603999) (lf 138000521674774) (lf 8523603999) (lf 8523603999)) (node (lf 3318163) (lf 828744800177422358) (lf 3318163) (lf 3318163))) (node (node (lf 14832345229) (lf 1135030264486920288) (lf 14832345229) (lf 14832345229)) (node (lf 4228309039) (lf 8855401020266358947884) (lf 4228309039) (lf 4228309039)) (node (lf 7986798663) (lf 1130531063107223622) (lf 7986798663) (lf 7986798663)) (node (lf 3440961) (lf 8781478932684030279718) (lf 3440961) (lf 3440961))) (node (node (lf 57728185999369) (lf 5637668880) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259970569) (lf 900819985864589366) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826572574767) (lf 1062946278210371592) (lf 69826572574767) (lf 69826572574767)) (node (lf 3211639) (lf 1108015258624950352) (lf 3211639) (lf 3211639))))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 1138823) (lf 1138823)) (node (lf 11068532865973856059404) (lf 1080987063388209168) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15772246155) (lf 9298239977124063477814) (lf 15772246155) (lf 15772246155)) (node (lf 62129856946281) (lf 1062924286098538504) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13422895236) (lf 98966985670696) (lf 13422895236) (lf 13422895236)) (node (lf 101716973740197) (lf 8264925058224903012382) (lf 101716973740197) (lf 101716973740197)) (node (lf 712777) (lf 1130485978969063432) (lf 712777) (lf 712777)) (node (lf 2023657) (lf 6789140490831622602772) (lf 2023657) (lf 2023657))) (node (node (lf 98966516703378) (lf 117658683621440) (lf 98966516703378) (lf 98966516703378)) (node (lf 499763) (lf 1135017065582231592) (lf 499763) (lf 499763)) (node (lf 942183) (lf 1130537657895387172) (lf 942183) (lf 942183)) (node (lf 3408153) (lf 8707610890496253411364) (lf 3408153) (lf 3408153))) (node (node (lf 319523) (lf 1080950779503951888) (lf 319523) (lf 319523)) (node (lf 614467) (lf 1135002771931004974) (lf 614467) (lf 614467)) (node (lf 13282160193960214593576) (lf 6789032397843495747592) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3539277) (lf 107763951337540) (lf 3539277) (lf 3539277)))) (node (node (node (lf 2483200005) (lf 109964249595920) (lf 2483200005) (lf 2483200005)) (node (lf 8707655931444491223180) (lf 9371720694350722990108) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040648847) (lf 1135024762163740736) (lf 16040648847) (lf 16040648847)) (node (lf 16175145137) (lf 792723703766220812) (lf 16175145137) (lf 16175145137))) (node (node (lf 95118293049477) (lf 810742501865848876) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002839869819446395028) (lf 1144001175226941470) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827027) (lf 1130538755527983112) (lf 1827027) (lf 1827027)) (node (lf 14020088513050675347548) (lf 7305739396888977145876) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 963857191810515078) (lf 1080973869248479299) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1466539) (lf 783720897457799212) (lf 1466539) (lf 1466539)) (node (lf 7315726437) (lf 138001058758712) (lf 7315726437) (lf 7315726437)) (node (lf 3162407) (lf 882795692287361060) (lf 3162407) (lf 3162407))) (node (node (lf 1026915284114751620) (lf 1135001672419213328) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630279) (lf 9372026949020989390894) (lf 1630279) (lf 1630279)) (node (lf 9224444023324234301610) (lf 6789077433839769534472) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162467) (lf 8781532985775163473976) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1543577607) (lf 810737553593761820) (lf 1543577607) (lf 1543577607)) (node (lf 131404458762415) (lf 963856087936139292) (lf 131404458762415) (lf 131404458762415)) (node (lf 12396716473473078722576) (lf 8855446071655795523656) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16980549875) (lf 828739302619283468) (lf 16980549875) (lf 16980549875))) (node (node (lf 10671480971) (lf 95668451049518) (lf 10671480971) (lf 10671480971)) (node (lf 101717107957927) (lf 9372026940224896368670) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241820701) (lf 1130533258372415502) (lf 6241820701) (lf 6241820701)) (node (lf 2089213) (lf 9002749780780306956310) (lf 2089213) (lf 2089213))) (node (node (lf 1302683) (lf 1008923977362178134) (lf 1302683) (lf 1302683)) (node (lf 12685058221) (lf 963864884029161516) (lf 12685058221) (lf 12685058221)) (node (lf 16443547845) (lf 1130538758749208632) (lf 16443547845) (lf 16443547845)) (node (lf 3391797) (lf 882802295128490022) (lf 3391797) (lf 3391797))) (node (node (lf 1035923583015338118) (lf 1008905279020367888) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4899528773) (lf 1008905279020630068) (lf 4899528773) (lf 4899528773)) (node (lf 139104396091565) (lf 7305658325498614562824) (lf 139104396091565) (lf 139104396091565)) (node (lf 3375473) (lf 8560181070686570725444) (lf 3375473) (lf 3375473)))) (node (node (node (lf 11208417415) (lf 810737553727979550) (lf 11208417415) (lf 11208417415)) (node (lf 3691421747) (lf 9371954881531346681884) (lf 3691421747) (lf 3691421747)) (node (lf 135804116164807) (lf 9298167937122211463254) (lf 135804116164807) (lf 135804116164807)) (node (lf 13798732086116386258998) (lf 8707601871202370748430) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1543675923) (lf 1144013269854871604) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 1080962874132037672) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827031) (lf 1130531059885998102) (lf 1827031) (lf 1827031)) (node (lf 3547567) (lf 891795194960723990) (lf 3547567) (lf 3547567))) (node (node (lf 10551960965571011592206) (lf 1144046257687216240) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8523341871) (lf 9298167914032467279916) (lf 8523341871) (lf 8523341871)) (node (lf 16577798375) (lf 138004279394384) (lf 16577798375) (lf 16577798375)) (node (lf 3547567) (lf 891803991053746214) (lf 3547567) (lf 3547567))) (node (node (lf 1400875) (lf 138546787123216) (lf 1400875) (lf 1400875)) (node (lf 7047028745) (lf 1135007169977516086) (lf 7047028745) (lf 7047028745)) (node (lf 13503521126143666995246) (lf 7305739390291907379208) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3309943)))) (node (node (node (node (lf 1204363) (lf 89620801110032) (lf 1204363) (lf 1204363)) (node (lf 95119232770189) (lf 1144046255204073488) (lf 95119232770189) (lf 95119232770189)) (node (lf 7315628113) (lf 963880277192015936) (lf 7315628113) (lf 7315628113)) (node (lf 1657386792662171752) (lf 9076842994153359736840) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11476770955) (lf 109962102112296) (lf 11476770955) (lf 11476770955)) (node (lf 134702322573477) (lf 819741997895434270) (lf 134702322573477) (lf 134702322573477)) (node (lf 794697) (lf 1130494775062216712) (lf 794697) (lf 794697)) (node (lf 2007225) (lf 8560027921910960783380) (lf 2007225) (lf 2007225))) (node (node (lf 3691241495) (lf 123151745310784) (lf 3691241495) (lf 3691241495)) (node (lf 516139) (lf 131948912214056) (lf 516139) (lf 516139)) (node (lf 1990885) (lf 828753601303609382) (lf 1990885) (lf 1990885)) (node (lf 3391773) (lf 96768029753380) (lf 3391773) (lf 3391773))) (node (node (lf 1368227) (lf 4295294992) (lf 1368227) (lf 1368227)) (node (lf 1663171) (lf 8265042160611307880494) (lf 1663171) (lf 1663171)) (node (lf 16175145189) (lf 792711608869699592) (lf 16175145189) (lf 16175145189)) (node (lf 3277145) (lf 127555160834128) (lf 3277145) (lf 3277145)))) (node (node (node (lf 10000343173) (lf 117653515821072) (lf 10000343173) (lf 10000343173)) (node (lf 1433647) (lf 6715425576528734748700) (lf 1433647) (lf 1433647)) (node (lf 130855441318030) (lf 1144037459110920256) (lf 130855441318030) (lf 130855441318030)) (node (lf 7986896947) (lf 738667310071709708) (lf 7986896947) (lf 7986896947))) (node (node (lf 94568470126730) (lf 94568939421740) (lf 94568470126730) (lf 94568470126730)) (node (lf 31339772698647) (lf 9371846796239801221150) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728715) (lf 138000521592844) (lf 1728715) (lf 1728715)) (node (lf 16980549869) (lf 1062930883168305172) (lf 16980549869) (lf 16980549869))) (node (node (lf 1543675913) (lf 117658683621460) (lf 1543675913) (lf 1543675913)) (node (lf 9224227824150015983770) (lf 6715425585324827770924) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7852630117) (lf 138004279984232) (lf 7852630117) (lf 7852630117)) (node (lf 3326247) (lf 9002893903664964468772) (lf 3326247) (lf 3326247))) (node (node (lf 30239724216359) (lf 95661806960656) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217821732469624815622) (lf 8855256909476329340980) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315742765) (lf 6125057697579801018376) (lf 7315742765) (lf 7315742765)) (node (lf 3309923) (lf 8707755016679445807160) (lf 3309923) (lf 3309923)))) (node (node (node (lf 2617368583) (lf 900805692213452828) (lf 2617368583) (lf 2617368583)) (node (lf 7010555477762724118670) (lf 1144000075715313692) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430134419) (lf 9372026963314640552008) (lf 14430134419) (lf 14430134419)) (node (lf 16980549813) (lf 8707908114877520871436) (lf 16980549813) (lf 16980549813))) (node (node (lf 11745222791) (lf 1144009973803499566) (lf 11745222791) (lf 11745222791)) (node (lf 101717107859607) (lf 1008900880973791272) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101304989) (lf 138000521658388) (lf 15101304989) (lf 15101304989)) (node (lf 2072801) (lf 8560036930209727168534) (lf 2072801) (lf 2072801))) (node (node (lf 10478020865789331144716) (lf 1144031964036055126) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 16980091053) (lf 1144008871808335916) (lf 16980091053) (lf 16980091053)) (node (lf 1892455) (lf 138001863278660) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 1062946280223637542) (lf 3424567) (lf 3424567))) (node (node (lf 22542605918217) (lf 900819985864507408) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874311) (lf 8855401024664405458996) (lf 57729796874311) (lf 57729796874311)) (node (lf 1080994218402152620) (lf 8781397851398063046664) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3482023) (lf 9076861041537218084932) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122313) (lf 900806791725080606) (lf 1122313) (lf 1122313)) (node (lf 16308936883) (lf 810734797835272222) (lf 16308936883) (lf 16308936883)) (node (lf 135804116066455) (lf 9372081014206750490710) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880279) (lf 6789149494732342476814) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013723795) (lf 1008906378532012067) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558581) (lf 1008906378532012072) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826975) (lf 1130494776941264932) (lf 1826975) (lf 1826975)) (node (lf 3293449) (lf 1062931982679932950) (lf 3293449) (lf 3293449))) (node (node (lf 12819095703) (lf 85764591550480) (lf 12819095703) (lf 12819095703)) (node (lf 17114325175) (lf 9372080991117006307372) (lf 17114325175) (lf 17114325175)) (node (lf 16040911047) (lf 138005219033168) (lf 16040911047) (lf 16040911047)) (node (lf 3293509) (lf 9076689888258703278118) (lf 3293509) (lf 3293509))) (node (node (lf 90068884478223274941366282) (lf 1080973869248479248) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595147913) (lf 8855337975369133785142) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175194343) (lf 9002839845076273135624) (lf 16175194343) (lf 16175194343)) (lf 3219847))))) (node (node (node (node (node (lf 548871) (lf 3473789) (lf 548871) (lf 548871)) (node (lf 15772016811) (lf 131948912214032) (lf 15772016811) (lf 15772016811)) (node (lf 1044945627757707400) (lf 1135007169977679926) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943791) (lf 8707745983091911983112) (lf 16040943791) (lf 16040943791))) (node (node (lf 4899282953) (lf 1008913529518686238) (lf 4899282953) (lf 4899282953)) (node (lf 1482805) (lf 1080950779504033822) (lf 1482805) (lf 1482805)) (node (lf 1108007568553853078) (lf 16845766683) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577781975) (lf 9002839848374808018958) (lf 16577781975) (lf 16577781975))) (node (node (lf 5704491029) (lf 1135007172595253302) (lf 5704491029) (lf 5704491029)) (node (lf 35737953542185) (lf 131948912050216) (lf 35737953542185) (lf 35737953542185)) (node (lf 1585320401457348688) (lf 891802896575283236) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244303) (lf 9076897045045469675542) (lf 3244303) (lf 3244303))) (node (node (lf 15100797085) (lf 1134992876326060048) (lf 15100797085) (lf 15100797085)) (node (lf 1441187619047702584) (lf 8264961095818015064110) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1908841) (lf 1130537662727225452) (lf 1908841) (lf 1908841)) (node (lf 3260743) (lf 891813893100847160) (lf 3260743) (lf 3260743)))) (node (node (node (lf 7158066364012550996100) (lf 95668450738192) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915728511117) (lf 1080949679992406044) (lf 103915728511117) (lf 103915728511117)) (node (lf 12249124497688330010636) (lf 117653516222528) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 132507192107185) (lf 6789041407241773760524) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 24740152582155) (lf 123156241842216) (lf 24740152582155) (lf 24740152582155)) (node (lf 134702591025317) (lf 9371765731446508404766) (lf 134702591025317) (lf 134702591025317)) (node (lf 778267) (lf 1130512367248523272) (lf 778267) (lf 778267)) (node (lf 1024123) (lf 7305658332095684329492) (lf 1024123) (lf 1024123))) (node (node (lf 118208171532435) (lf 138546787147840) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548467) (lf 1144031961552699432) (lf 1548467) (lf 1548467)) (node (lf 1892547) (lf 1130531060959739942) (lf 1892547) (lf 1892547)) (node (lf 3359007) (lf 7305739405685070168100) (lf 3359007) (lf 3359007))) (node (node (lf 88255274378863047984037892) (lf 138546786926608) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115941660810297348) (lf 8855401021365870575662) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449960491) (lf 6789068426640514777096) (lf 7449960491) (lf 7449960491)) (node (lf 3318163) (lf 1062977067220303976) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221601413) (lf 123158389325840) (lf 13221601413) (lf 13221601413)) (node (lf 11142328850567594852366) (lf 7379517370382741323804) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7583965257) (lf 1008916274136907848) (lf 7583965257) (lf 7583965257)) (node (lf 9224480056519836713138) (lf 9076536751577721241612) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 25840603766799) (lf 1080958476085461027) (lf 25840603766799) (lf 25840603766799)) (node (lf 65425170161703) (lf 8265105202209998159902) (lf 65425170161703) (lf 65425170161703)) (node (lf 1810525) (lf 1130533258238197772) (lf 1810525) (lf 1810525)) (node (lf 14093884496544902529086) (lf 6789140491931134230550) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 172041) (lf 131948912214083) (lf 172041) (lf 172041)) (node (lf 8389140541) (lf 7379517379178834346028) (lf 8389140541) (lf 8389140541)) (node (lf 15906709733) (lf 1130512370469748792) (lf 15906709733) (lf 15906709733)) (node (lf 3375405) (lf 1044925280483409956) (lf 3375405) (lf 3375405))) (node (node (lf 88859811120682653817520134) (lf 1080959575597105168) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 118210990497927) (lf 1008905279020466228) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315693613) (lf 8560027915313891016712) (lf 7315693613) (lf 7315693613)) (node (lf 3309929) (lf 1098979471933440056) (lf 3309929) (lf 3309929)))) (node (node (node (lf 9597689991) (lf 1008892084880957468) (lf 9597689991) (lf 9597689991)) (node (lf 8781505959233624260750) (lf 9371846795140289593372) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135043605) (lf 1144031961552699476) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826975260759) (lf 6125057700878335901710) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 44531361898505) (lf 1008905279020367907) (lf 44531361898505) (lf 44531361898505)) (node (lf 135801968418967) (lf 963865983540641832) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510338079) (lf 1130531059751780372) (lf 6510338079) (lf 6510338079)) (node (lf 3195139) (lf 96767090229270) (lf 3195139) (lf 3195139))) (node (node (lf 12684861589) (lf 1135030259721961507) (lf 12684861589) (lf 12684861589)) (node (lf 4362592303) (lf 1080958476085788716) (lf 4362592303) (lf 4362592303)) (node (lf 7986864231) (lf 1130538759554515012) (lf 7986864231) (lf 7986864231)) (node (lf 3350935) (lf 828753596270444582) (lf 3350935) (lf 3350935))) (node (node (lf 31338833158153) (lf 1135007169977434128) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874309) (lf 9298239976024551850036) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826572574827) (lf 891809492369981448) (lf 69826572574827) (lf 69826572574827)) (node (lf 3277173) (lf 9076897071433748742214) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 11068316684945203691532) (lf 1080981565829988368) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 876619) (lf 8855446061760190873654) (lf 876619) (lf 876619)) (node (lf 17114718383) (lf 8707754990291166740488) (lf 17114718383) (lf 17114718383))) (node (node (lf 109960357789828) (lf 1144003926154002462) (lf 109960357789828) (lf 109960357789828)) (node (lf 64324987297813) (lf 8855211861385427648542) (lf 64324987297813) (lf 64324987297813)) (node (lf 712789) (lf 1130480481410842632) (lf 712789) (lf 712789)) (node (lf 9372058511608756486326) (lf 6789077440436839301140) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 99516339626117) (lf 109964249595968) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416639157) (lf 963880277192015912) (lf 12416639157) (lf 12416639157)) (node (lf 876645) (lf 1044925283906158628) (lf 876645) (lf 876645)) (node (lf 3457297) (lf 7305658340891777351716) (lf 3457297) (lf 3457297))) (node (node (lf 1835166) (lf 900806791724777488) (lf 1835166) (lf 1835166)) (node (lf 175926223011896) (lf 95663149285422) (lf 175926223011896) (lf 175926223011896)) (node (lf 108807456308923179341512744) (lf 1130538762373087342) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3391821) (lf 1071957878195994680) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4630585349) (lf 4496818192) (lf 4630585349) (lf 4630585349)) (node (lf 130303739076749) (lf 8264916049926136627228) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040681671) (lf 139646433132608) (lf 16040681671) (lf 16040681671)) (node (lf 16175177961) (lf 6051207673089068548108) (lf 16175177961) (lf 16175177961))) (node (node (lf 3020136461) (lf 138549404860456) (lf 3020136461) (lf 3020136461)) (node (lf 6936804533563976614036) (lf 1008893184392560670) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810643) (lf 1130533257969762312) (lf 1810643) (lf 1810643)) (node (lf 2089211) (lf 96766956011540) (lf 2089211) (lf 2089211))) (node (node (lf 118209782210711) (lf 963880284506996808) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564843) (lf 1135039055815114792) (lf 1564843) (lf 1564843)) (node (lf 1990819) (lf 1130538757541249062) (lf 1990819) (lf 1990819)) (node (lf 3195173) (lf 9002839860469435924516) (lf 3195173) (lf 3195173))) (node (node (lf 125906229502117) (lf 900814488306286608) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026930679425286276) (lf 9298167915131978907694) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906726059) (lf 9002677715489687502856) (lf 15906726059) (lf 15906726059)) (node (lf 3490145) (lf 882806687403638840) (lf 3490145) (lf 3490145)))) (node (node (node (lf 7231862348606289805445) (lf 139646432993296) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318524477583) (lf 9371765730346996776988) (lf 97318524477583) (lf 97318524477583)) (node (lf 7583965201) (lf 8265105225299742343240) (lf 7583965201) (lf 7583965201)) (node (lf 68727329169461) (lf 828759097855115276) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9961448981879765196806) (lf 819750800632234030) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 93696104730989123407855638) (lf 8855446048566051340318) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321693) (lf 1130494775464869902) (lf 6510321693) (lf 6510321693)) (node (lf 17114783983) (lf 8560027923010472411158) (lf 17114783983) (lf 17114783983))) (node (node (lf 237595) (lf 139646433132611) (lf 237595) (lf 237595)) (node (lf 4094009373) (lf 9297978762848117375020) (lf 4094009373) (lf 4094009373)) (node (lf 16443613413) (lf 1130534360702631992) (lf 16443613413) (lf 16443613413)) (node (lf 3522861) (lf 8707908128071660404772) (lf 3522861) (lf 3522861))) (node (node (lf 127005338427527) (lf 98960341893136) (lf 127005338427527) (lf 127005338427527)) (node (lf 8486466154191170060422) (lf 8265042163909842763828) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104127639725) (lf 792724803009429512) (lf 139104127639725) (lf 139104127639725)) (node (lf 3211631) (lf 9076870042139403075640) (lf 3211631) (lf 3211631)))) (node (node (node (lf 10134610055) (lf 1134992876326379548) (lf 10134610055) (lf 10134610055)) (node (lf 16107577518) (lf 9298122869240100470812) (lf 16107577518) (lf 16107577518)) (node (lf 5839052823) (lf 1144046255204073556) (lf 5839052823) (lf 5839052823)) (node (lf 69826975162423) (lf 7305649321597894688782) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1225023080250851336) (lf 1080962877555081268) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 7010591510958326464662) (lf 900818886352863272) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101321431) (lf 1130504671606538262) (lf 15101321431) (lf 15101321431)) (node (lf 3350935) (lf 8560117995003019984918) (lf 3350935) (lf 3350935))) (node (node (lf 8117414155484147122316) (lf 1144037461594194016) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228309023) (lf 9298122878036193493036) (lf 4228309023) (lf 4228309023)) (node (lf 7986798631) (lf 1130533262130511942) (lf 7986798631) (lf 7986798631)) (node (lf 3473729) (lf 9002839861568947552294) (lf 3473729) (lf 3473729))) (node (node (lf 10920724715757726105608) (lf 117653516058640) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 7047094345) (lf 963870381587300406) (lf 7047094345) (lf 7047094345)) (node (lf 69826438324271) (lf 1098975075229401096) (lf 69826438324271) (lf 69826438324271)) (node (lf 3228023) (lf 9076861061328427384936) (lf 3228023) (lf 3228023))))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (node (lf 11068532865973856010252) (lf 1135030259721961488) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 7315529803) (lf 9372026953419035902006) (lf 7315529803) (lf 7315529803)) (node (lf 62129856946257) (lf 1098953083654373384) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1006739467) (lf 100066497314856) (lf 1006739467) (lf 1006739467)) (node (lf 101716973740181) (lf 9371729702649489375262) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510256201) (lf 738675560167014408) (lf 6510256201) (lf 6510256201)) (node (lf 2023609) (lf 7231862348601457147924) (lf 2023609) (lf 2023609))) (node (node (lf 98966046916740) (lf 117653516083264) (lf 98966046916740) (lf 98966046916740)) (node (lf 499755) (lf 1144024264971190312) (lf 499755) (lf 499755)) (node (lf 106994141370981130044981282) (lf 1130538757407031332) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424537) (lf 828759099465728036) (lf 3424537) (lf 3424537))) (node (node (lf 352291) (lf 1134993975837704208) (lf 352291) (lf 352291)) (node (lf 680003) (lf 1144009971319963694) (lf 680003) (lf 680003)) (node (lf 16175145191) (lf 7231754255613330292744) (lf 16175145191) (lf 16175145191)) (node (lf 3178833) (lf 108863462965318) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630683653) (lf 10939432976) (lf 4630683653) (lf 4630683653)) (node (lf 8707709976289488486540) (lf 7895990175650529263644) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040845455) (lf 1144031961552699456) (lf 16040845455) (lf 16040845455)) (node (lf 1085498367919587504) (lf 6789140486433576091660) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 774704907278172292) (lf 819749701120606252) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9002857884217955877012) (lf 900806792530427934) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827019) (lf 1130484879725854732) (lf 1827019) (lf 1827019)) (node (lf 14020088513050675347516) (lf 9002839851673342902292) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 963870386419851410) (lf 1080973874818842696) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 2056371) (lf 8264925065921484406828) (lf 2056371) (lf 2056371)) (node (lf 7852597349) (lf 138001864065092) (lf 7852597349) (lf 7852597349)) (node (lf 3211559) (lf 8560172045895129923620) (lf 3211559) (lf 3211559))) (node (node (lf 1026919682161262724) (lf 1144008871808172048) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12027736550504451858498) (lf 9372080992216517935150) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1941613) (lf 675614716265152520) (lf 1941613) (lf 1941613)) (node (lf 3195235) (lf 9002893914660080746552) (lf 3195235) (lf 3195235)))) (node (node (node (lf 2617319431) (lf 819744752848519196) (lf 2617319431) (lf 2617319431)) (node (lf 131403519221903) (lf 1008892084880932892) (lf 131403519221903) (lf 131403519221903)) (node (lf 5704933395) (lf 9298167929425630068808) (lf 5704933395) (lf 5704933395)) (node (lf 16443662517) (lf 9002839847275296391180) (lf 16443662517) (lf 16443662517))) (node (node (lf 11745222795) (lf 1008901984982138926) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669491) (lf 900814488306286632) (lf 135802102669491) (lf 135802102669491)) (node (lf 1024093) (lf 738675560972320788) (lf 1024093) (lf 1024093)) (node (lf 2089201) (lf 9076536757075279380502) (lf 2089201) (lf 2089201))) (node (node (lf 1269907) (lf 1080981565829988387) (lf 1269907) (lf 1269907)) (node (lf 12685058205) (lf 1008900880973955116) (lf 12685058205) (lf 12685058205)) (node (lf 16443547813) (lf 891820488761327684) (lf 16443547813) (lf 16443547813)) (node (lf 3424565) (lf 891809494383247398) (lf 3424565) (lf 3424565))) (node (node (lf 1035927981061849222) (lf 1080962874132037648) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259987013) (lf 1080962874132299828) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104127590573) (lf 747672310303211528) (lf 139104127590573) (lf 139104127590573)) (node (lf 3408241) (lf 1044942872669454404) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13355901063) (lf 86865713848350) (lf 13355901063) (lf 13355901063)) (node (lf 7717969971) (lf 9298239962830412316700) (lf 7717969971) (lf 7717969971)) (node (lf 118211661586583) (lf 9371954913417183887446) (lf 118211661586583) (lf 118211661586583)) (node (lf 13798700558169410289718) (lf 9002749776382260445198) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10134659219) (lf 100066497396790) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 1144013269854748712) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17114587351) (lf 1130533258909286422) (lf 17114587351) (lf 17114587351)) (node (lf 3383707) (lf 8560181045397803286550) (lf 3383707) (lf 3383707))) (node (node (lf 10551960982613777399830) (lf 1144046255204073539) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523341855) (lf 9371954890327439704108) (lf 8523341855) (lf 8523341855)) (node (lf 15638257863) (lf 138004547862608) (lf 15638257863) (lf 15638257863)) (node (lf 3178821) (lf 8707755006783841157158) (lf 3178821) (lf 3178821))) (node (node (lf 3154485291) (lf 139646432968720) (lf 3154485291) (lf 3154485291)) (node (lf 99135754491495030974873608) (lf 1144014369366474806) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 13503584176538450182190) (lf 828737103596027912) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3342711)))) (node (node (node (node (lf 1335435) (lf 86865915133968) (lf 1335435) (lf 1335435)) (node (lf 130303739125925) (lf 1144052852273938448) (lf 130303739125925) (lf 130303739125925)) (node (lf 7315529741) (lf 1008916274136809536) (lf 7315529741) (lf 7315529741)) (node (lf 1657386792662171728) (lf 9076861008551869251592) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 13624254603) (lf 109955995164712) (lf 13624254603) (lf 13624254603)) (node (lf 134702322573461) (lf 7379517371482252951582) (lf 134702322573461) (lf 134702322573461)) (node (lf 1549291054145634376) (lf 96766150270984) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 16443580601) (lf 8707601874500905631764) (lf 16443580601) (lf 16443580601))) (node (node (lf 5838725143) (lf 123158389325888) (lf 5838725143) (lf 5838725143)) (node (lf 417835) (lf 138546787287080) (lf 417835) (lf 417835)) (node (lf 1876163) (lf 1130504672680280102) (lf 1876163) (lf 1876163)) (node (lf 3440925) (lf 1044931881579905060) (lf 3440925) (lf 3440925))) (node (node (lf 1400995) (lf 109955994943504) (lf 1400995) (lf 1400995)) (node (lf 1728707) (lf 9298059828740921819182) (lf 1728707) (lf 1728707)) (node (lf 15638241481) (lf 6789041405042750504968) (lf 15638241481) (lf 15638241481)) (node (lf 3359067) (lf 129754184122448) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11074084997) (lf 117658683621392) (lf 11074084997) (lf 11074084997)) (node (lf 61026049810471) (lf 810733699129049116) (lf 61026049810471) (lf 61026049810471)) (node (lf 130856783528078) (lf 1135039055815114816) (lf 130856783528078) (lf 130856783528078)) (node (lf 16443662547) (lf 8560027917512914272268) (lf 16443662547) (lf 16443662547))) (node (node (lf 94568470126724) (lf 963864889196724268) (lf 94568470126724) (lf 94568470126724)) (node (lf 65424767508519) (lf 1008893184392724510) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056403) (lf 828739301008433164) (lf 2056403) (lf 2056403)) (node (lf 9335178535360133824700) (lf 9076861015148939018260) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 188437) (lf 123156241842260) (lf 188437) (lf 188437)) (node (lf 1548349) (lf 810742495222071340) (lf 1548349) (lf 1548349)) (node (lf 7315693605) (lf 138004548419692) (lf 7315693605) (lf 7315693605)) (node (lf 3375401) (lf 9076680879959936892964) (lf 3375401) (lf 3375401))) (node (node (lf 30239724199943) (lf 900815587817930768) (lf 30239724199943) (lf 30239724199943)) (node (lf 14430052551) (lf 9371765743541136310324) (lf 14430052551) (lf 14430052551)) (node (lf 8389533805) (lf 792723703497785352) (lf 8389533805) (lf 8389533805)) (node (lf 3178857) (lf 8781541992974418231352) (lf 3178857) (lf 3178857)))) (node (node (node (lf 4764852231) (lf 900827138327379996) (lf 4764852231) (lf 4764852231)) (node (lf 8781505959783715651750) (lf 900805693018800156) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1089988771729391762) (lf 9372081006510169096264) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443547829) (lf 9076861010750892507148) (lf 16443547829) (lf 16443547829))) (node (node (lf 11745353871) (lf 819754099167117364) (lf 11745353871) (lf 11745353871)) (node (lf 135802102669479) (lf 1080958476085461032) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980353181) (lf 1130504671472320532) (lf 16980353181) (lf 16980353181)) (node (lf 16980517089) (lf 8707610882799672016918) (lf 16980517089) (lf 16980517089))) (node (node (lf 10478164980977407000588) (lf 1144031961552699459) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16980091037) (lf 8265042159511796252716) (lf 16980091037) (lf 16980091037)) (node (lf 7449944167) (lf 1130531062973005892) (lf 7449944167) (lf 7449944167)) (node (lf 3506487) (lf 1098975077242667046) (lf 3506487) (lf 3506487))) (node (node (lf 57727112241189) (lf 100061195714576) (lf 57727112241189) (lf 57727112241189)) (node (lf 7047028807) (lf 9371909858729212428340) (lf 7047028807) (lf 7047028807)) (node (lf 1135039063399415980) (lf 9002758780282980319240) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3506545) (lf 1044943972181082182) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1140924423) (lf 900827138461597726) (lf 1140924423) (lf 1140924423)) (node (lf 12282388627) (lf 819741997224230942) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568553951430) (lf 9298240000213807661152) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880247) (lf 828759097989333006) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161207443) (lf 1008906383028650038) (lf 14161207443) (lf 14161207443)) (node (lf 3825655861) (lf 1080963973643681832) (lf 3825655861) (lf 3825655861)) (node (lf 17114587295) (lf 138000521789476) (lf 17114587295) (lf 17114587295)) (node (lf 3326217) (lf 1071939182068891670) (lf 3326217) (lf 3326217))) (node (node (lf 14966579351) (lf 85766202163216) (lf 14966579351) (lf 14966579351)) (node (lf 12819226783) (lf 810743594733699118) (lf 12819226783) (lf 12819226783)) (node (lf 16040911015) (lf 1130533264412213352) (lf 16040911015) (lf 16040911015)) (node (lf 3342661) (lf 1044926379995037734) (lf 3342661) (lf 3342661))) (node (node (lf 11745468587) (lf 1135017065582231568) (lf 11745468587) (lf 11745468587)) (node (lf 128106595131529) (lf 9298059833138968330294) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507192058031) (lf 9076626821371245559816) (lf 132507192058031) (lf 132507192058031)) (lf 3375485))))))
set_option maxRecDepth 524288 in
private def p28364 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1eda1d8c04b076142760f080570ade427283ac4e520e911068a28f34887b10f425b84408ff7150423386528e071fec38147d18fe21f428a3c17b02694516020808c8ec3203c3b08322a27f3b347a3c1431b8919e67a386790d4244fa8a1c311052e0a8c137825504960cf28a0c355056d44ae8959118a27f44f47948069028a3b3289ecf290296371289dc6390fe944e60ce903aa22700f4046509da13a18e433b91130e7944ce34582f48cf319e46e28f470d4244cc794512d812e44b289bc68b090944c609f9130a26b0e641d85133829244c674d912f807a022a896d1012257032c894d0d10f09449e25e84b708fd449601d808aa24700ec0465121857a071a88fc43b097a11fa3fac7890fea19da88ec2a3052e0cf284ec19521390b6e0b280b885af0b5c16d821aa23705940c450f5a1ea1e227a4cf49223315a41dd467b8cf614c288bc05922010bae17282eb067919e633c8f46a22b0fe42d151138ece1fda888c7fd0f6e145a3fac7a70fe9443e0ce81d68ddb1bb43be4679829619e284ec56f2139443616f81d68cf31a847944675840e0cf228ac6790a2a19d2885c02f090d44260ca8571038d441e2bc906aa20b050c766510382ca010c05f5101872615b423683bca0d3094483450ff9e3a09440ea50fd8c7219da113c1950c2609bc11e81c905921a5c7a6421b844e086c19e50fb828e3a6a87cd03d0f0543de1548116a1eb1e9c39d50e78f12439c2c650f38f4e1cec3e381c921e31634877c23d0c2609ba876c52b0c2143ae11480baa1d3438c2c850e78f4e1f1a872c3bb21c742143df50e182ca044a243c3910a8211841d343b987260ee2242c485096a121a86fc463074d429e0218165214d0ae616482b8a1bb00b40158e3ca1b715b423983bca1b305fc85f42f78f4e1bf217ac2f5065a0bda86bc03b216941fe0c9907e8573065415c50d5807e434e0368090a1a31fc438350cf801e002c09950cd801604d215cc56500c2071a15ac2b9064e0ad2865c4f5077e11fa81dc079207543261a3834106862d1209dc03b0116005405d41378276005c09b45e3833601140d945df8bc6146c2ef50c78d4e135c05690790b920854862c8070e971f743a5474f8eea1d3a861c5630b2143061bc82eea17f03dc09a50bd8a32146c30850bb8e26109c3ba8794841b1d9c3e441a7832600cc10681a6a17303dc08b50b78136038285ac09b017542ce817833d0c860a12858cf9f1f4218547ce41d98b060762857c45d09f211fa856c2cf1027204c3aec7f90eb942ae1cc8559076542a6119823b040202e2853c09b017142963c187e58ffa1f92851c297022142860cf8201004d427e36786108f0301643c0509d857e071a84dc0190a6142662b883bb87260eea84bc39300ca0ef23f3c7d30fcd42560ce857f0a61424e39a86f8a12313c421d507b80ce41ea847c7350f7d1e061c983bb01121e043fd86f8a11b35441448ceaa0171a9c805508b80820ec2844c3230ed2203c3b0508786ce0e1a842c7fb0f01420e0c981a68d6f1a9c35b508180d2023235ac6a70d6918fe358863f098941fe144853b006a06a283ec53907d2164283dc1ff0142038205fc0f7022502f605e800d017d0dbe0a8836f023a05da830c36720c141e61a885c90d7541de1a384cd09c6128e283838b085b1ebc3d88770884f109c251842c8233135c2df900a822b04540078118812b066c01f8557054e06da049c0950016024a374c04b07591b9e00486e90dcd41d628386cb20e73ffc3d447178ff21c5a838c3810da541be2a583aaa0db14ec0d3506b833a0b740eb5069833a15e40ea45118cee14442c8506782f604d407f843108661314832c18f09ba0622831c281067941861a3838aa0bf012c08b505d81ee04e2369c6af0da5416e2a883b28fd341642c847cd8ff61f32376c6ed0fd1416639787c0875f156402683aea0af1e9c3be505582d21312829c17b02660074070472f8ffa1cba828c0f906791cce15681168ddf1bbc39940a382b2028a827c24d04920cf23cec7d30f391c9e2f282628def1c9c37b87a90a0d413635781d90afe160c369504b8b06075a824c0fd0265411e07b8132a08b037c1315043833a16140ec50418db21b5461d503f8c6618bc7ce503d8ffa1de281dc58503ad1d264018748a07320043d550378efa1e9c39847578eae1fe438f50358ef21ff43e0480d901a187a402c7570ff22012819c1ff04bd1c8e3918808901b203440787d48fb7187c378c6f10fb5407e1a7901ea0633ffc3ff502f833e068419e502d83fe08da807c6a7201d40461b29010a0571bc438780eca0531dac38ec8030e39409e80b83868e231dc407686f38de61c42812c29320471dac3aac8030ea940861ce839f098940268048620a03f136c2e086baa03b09e480dc1ff06aa0cf280cc14f09b6058280bc8010ed540561378236a0270d9c1b28b82a02309d4167500f89b61ae239ac7fb0e691ed640b8773870e1bd637a87728dcb1b943da85168ea71f743a9500d848e1f543a8c80f0ea1402e30f86bb20131f5c400c8031001401e0a88369071605e4802c7692007203c3935001902a1cb63d8872c9fff203c4064ffd8a2e1efc3fd87b49ff7203440787689ff30d140a7838b01521dc40b187238de61c8a1c7c71d10061c321c6c38f06260e327fbc30306ca0e327fac4110871) (q (ReplayFast.packedGroup 6 0x1b22362c6a90d891e96353901e8d731a9c35c46bb8d4e1aea365c6a90d951dd61f490a28e4b1dd439247138eea1c4a3b1c7b10ec51e4e3d887ae8ecf1ec43c947198f621c62384c7670e1100263d380088f131e9c3c447918fba1e423c6c7dd0f191d0e3ee87428e1f1f7438747418ff21d023a2c8030e891bae40186ea8f1f200c3c745a9901e16a23b2c80f0ec91d6640787588f471f4c3f947998fe21e620fec7fd03f91c063fe87008b531f2c2d445178f7a145a3d0c7bb0a2d1e7e3dc851689571e8c25547658f3e12aa3b1c7a509551d163d084aa86471d9419146eb8ec60c8a0fec74503f900263758008a01f017c88c4f3580d24492794c065221114fe1f09116834f14fc0d34f1d80ca4262788c1e920fd1ba61cc86e89d370e6482d4e71873241ba080c1570201191e35886468413067c10441d5833a07520e9c19d03a505be0a9816e8373066c0dc41b7833606da0dac19b036907460ce81d0875b0e641d643b387320eca2dac6b30b690f3e1cd83ce850b0684142445f873e117a0d9c19b036506160aa81848d7f1ab435f4d0d86a6403a1d5c39907551e6e03a879a9a1713ec8a445818b02451233cc075220d11ee03c9042875f0e641d7422780be0194733416b82d6089c034808b0cf2448423d816b0b0e3d021dbc563072643a41db477d8732422a23dc16b044e1df481d8f2908f6052474d8069077e161486c839b01ee067401e8027082642fc0bd90ff087d11ee0b5822720763ca42c2819d073601a46858d0d079e11dc23d81491d3600f407b8027082613140b480be8efb3c4478e816b22420fec79a83d1044e01a46858d0d077e412c89f8e9b0efa01748338e708efb19e429c8565032a428c879877c9e8f0fa47a3514d8a1e17d287fc19d02d6089c03490fe838f15940ca8dc5038d44fe0b5873b044d412e1df82bb02d6089c11dc069209508d611a8329047544c6258843e9d9b180431b422782d6089c03591311d99089e766816b1e220184113806d226144f630a858ca243024c0b5510d812e032a851c037214543de0b28111003a02da871c5ab0bb1436e0b8818ea03b01ac045422782d619e42c382271d9a01a40498f4b81163d0602084008e7700f4220c0690115089e33c8f4107be158c1c9816b08de04fc0a283bd1d363ca43c4803d0f4e022c3e38017044e163429b90f71e95089e78e86791e82158c1c983df08de0ef43c487a70e760514794822708813d36137901b04e11de61bc901c888319e47a0816b1e2201ac3bc83d107ae11023bccf110ef205ac8718e9a85db03dc1764e3d850e045a3bcc16b1e2201ac33c91211e9a1e0c3fe8779224a38f401890a31e6a4176020808a9e9b05ac8868f4d00d619e47a0856307260ef486d846b1d9a0b7482e512182923ca2886c06b0df91cf63b3873ca20b078c89050fb86fe063a871c06b225d0bb61768138a1bf00f484050dd85aa0cf2838c067011941ae847858ea0bb05ac825c139001e022a7a4c4f720e13d1e01b907d206a428a6e2d08f0b211e6e0ce82ed20951c1e871858e8dff1b9c3c142e1897a12220b5c6791b8a0b840f68f2902d601648a68f4082d7371433c82e103da3ca478e8d0b1a1a0794788816b00f216140eb903b1d9a04f48ae416b8cf2371417081e51e2206740f68f291e820e4c2b183e302d611ac1de87850fe21c1c37f8e9b0286020476682dd00ea411c0bd81d102e239c411e80ce8dff371433c82e103ca3c440ce81ed1e523c7437f906b1d9905ae33c8dc51e820f8c17081e51e2206740f68f291e3a44fc16e807503a23d243c287f10e0e3c7433c8dc505c207947888075033a07b479482dd03a2093c738824d047a34346858137027205c400e800f01fa033c82780e31c7a086c0b580b685bf067416f858303a5075e0ce81d703aa0b5482746ff827a371237ec19d22190b866e2867907ea0b82288c8030f350b866e290dd1e22015c33c90dd1e22159482e839b05c211ac6e291651d363d1c766847d00ee3d3428882bb208e437c79a86fd0dfd437e33c907d0dfb1f1c3d386fd22ad437682e913d220a3712851c3910a72437a82ec2e108d6371433c85871e8210241c9856300b20ef43c487a70f8e051c74d90c320fa14cc79a83b187320ec237fc04b0cf2164429983b285c3371433c913d227e0b847a685610dfe03dc85180772076417478882bb032a015c0e3873d0ece1f248a950a38cf20b847a685871e8210242368b0e8dff43ec6e242e1a27e44f478e8dc51a1a342c17091651d3603dc82e8137002a002c028807700de05f47a08e710dfe43740b290a3043602da8b2c1471b89458e8148384a29f0e4c8a75161845209c28afc35703210e9e1c883a6a2bb3a6c0b382a30229456e0ca81c6a24306542b29120a0d70b7403a906b03a215fc127843ca2b309440ec515782f639c488190dd9c7a43748aac0e30111076603a819d05da07627a4c2511e911bfe37f87670f1619e43fbc563077514462b28195038e1cf43b387c90fee1442882d03b2209454e83e85911e6a14dc7a582a920bd40ee0ce903aa2a3035c013514f88de0ef28a6c057229a0674788514d80ae01547888ecd20770b7481d514b8a6e430a872c56321c944362c1910c841b1bfc106858ea293183c8384433886613128a2c39b00ee11f41e747b78b4a17d428b87cf0ffa) (ReplayFast.packedGroup 6 0x264784809307a214140b5809901e63b1416d8505013205ac04983d101e63b1434c846f0b0e01f438182fb01911c0e87e8ec485b7426401d9125002a0b6c3e446998132024c282816b1e3e0ed4200804107a23c7484287bf0ae2451474d8f208c4f14040c740f39e3a1e0c0ca805f072601a479a9099211638d40b88097217e04d474980f320b514160b5809301323c6c03683fb224a10ae78c841b1c690eee1bd818e844f01b4045409981260f440b5809907fa0ffc1dd8e671cde39b411385710856399423783bd0f0e1e8c0a28e6b0d321a7c73b442b9e6a388a1ddc09301320ffc0b583bb08563b0c0a286a11e1510ae79a8f0c877702641dd816b01260f442158f1d0e0614140728627007a022c00b90e11c5e05143508e368c4f05ac04983d11e3a10ac381850501ca1ce43bb86a1222d14160b5858700fa106c313803d0116005c8708e2f0dce1412313c58700fa05ac39c86270eef106409d82291da11ce687891068e071e0c81e8f35088200a4243841b0d363912215c09307a205ac78e878521a201741ff842b01ca38e401d91251e6a005c76490e121fd10ae04983ff0b0e01f42158ec90c4f11bc282c145019110ae0348f35088238e40078097223204d21ddc09301320ff41dd803b1e6a3b2c8928017027e14121ddc09301320ff41ff8f3302d6106c71d42a98c5a09ba04cc77701260f440b58401008202647338e731cde436411384411cca11bc1de878b210a1cf43df91451cea44147358ccd199604fc730843d0c4e09bc11e81c90576450a04cc0930eee100402083d102d602647898f0f00be158c1dd90850f7e451478a84411d860aa40728e33045204ea154cf0f08de01f44d1814503de1d043b6838d13dd026604987770802010403e816b21b21ee417d80991e86022c00b80691d9e11bc06480e51c7e04fc8708e9c8193268c4f781f30e821db41c640998082024c0458015002e01a41e8816b01320394064813f0e063c7484287bf228a10ac089905f02a6059414b82a91972391429b858d0c2618641378f4d04aa390a381ce3b0a0b438474c40c99d96032478e85350c36439a215ce9f21d638a204cc2fb00ba0e841e8816b0e063c743c2878b210a43443cc873d0f7e026422a86130c3609bc11e80cb019e072404b811d019338bc8758ed081331404282818f02e203240678099012e08f413786130b1a14d421587950dea0e3424989ee8e070f447658f2d027e3a6438190e11c751c0e0b580970e062834278843d087616c437086dd083e3d142a885d88e070174090811f01921c0c86887970e72115487781c89e5b124c85147b98eee024c20080410f723cac045806920d91ee60498777080201040458069002a43641e8816b0f723c9c7638f1d08de1e1484287990f7e44fc0728e3721d63cb48a2c5350c36163289fc3d102d6428c22a861b1d363cb2851c49914051ee60f181450f713ce67fd86ca8eef024c0b5806d07f61ddc8928f0c9e6f056c0c8477781260fec036816b0eee3cdc7364e238836388a79bc41b224a388a3bbc09300da0f440b58f37214644bc03691251e7201742b2877701ca38bc878c13f1c511dde76a85390eed3b563ba8ed48eef1ddc81e87030f821634309826f04e208f40678171031241941ad816ea14701b4897806d224a017479c85650a72428c072808b1c52003c3ba81390eee40f415d87350f8243c40e450a38a72449420d808b1c52003c3ba81350eee40f40b887030f8243c40674f39883638fa79bc09307f601b41e8816b1e6e428c03691251c72039403691251c72025c2b2805d0116003c09a813902e20aec064870321a21efc39c81c9047a090c79d826f0c26189c2c685351e71428e89790ff1d9141b60a28ece9dab106c71447078776186438347b987a23b2c78e90850f7e41b48518ecf0f721a4476a50e98ac60eec29c90e8a24314e42c8511982e2032288bc145027e3a52884cec9220f106c71750ff827e3a5a87ec1451e2d39e629b85908d331a6473c82c921f943de2a083a68f9304fc74947098e121f2287ac4fd06f60612879c601087943662b285711e85431e13d8100a03f01ac047473784fe04022cad01f1e2d164e03590108a1b165428685928dcf11bc7174513832a0af488281e3038e1cdc28986e6a1571efc2c64d0989fe0612683cd071a121312851c2bd057e3b5a84ec05f21163c343cd857903aa08f406790d10f0a0eec2b68f3f0836391a84cc0e51c69422e02f8f1d0f0a434406480971c693c36719841b1e1941fe83c8539006e1f0481e83a6a0f314e42c7506f8afa0f3a836cf1d21ea3ca2821d0431e39419e2a89134a0b700c4373505382923a72826c4b5097a10ea825c54b2269410e3c5873d0389407e78f81e31e114046128880f8afe07523f9c4ad0fe5200e3e885f48ffb16141e747f98aee0f3a3f9c4b10875046635381188fe3010c87b47dd86a2431a3e9c04d21551f2e03790528f7b067482647bb80ce022a176c07505d91ee61ef914a8f630afc84e47af832641b20b0c6a720f1053e0a7816082e705440b9417982a205e20d5c193035506a60c981a882c7053c0b1415d829e05720afc14f02bd1e9e17e901082ef05440bb417582a205d20e4c195039107060ca81c0877b0e4c1de41c5832a07120e1c19503851b1e35486c68d9b1aa436646c98d52))) (q (q (ReplayFast.packedGroup 6 0x4f470f422b80b6387c0f68fcb03ca3e0c81d813d1e0902c67f8822b1cbe02c402d80871c3d02c602d8e1f01623fbc07a8f5103ba079c7c18fcb0cf206ce0a18f0481eb016c70f8d8b1b1215340db81b31e0a03d47c181e1101e3f2a07ac07501e9203e02d8e1f054a1c060a38ebe8367016c70f8141027a3f2c1528ebe8163016c70f80810056362c6c481e503da07ac7c18fcb1f523d44407801700f201d40388fe51e0a3a2c09e8097201e3afc3c182a50e0206cc088820b02b602c2407c7e903ae14640db81b5052a0864827833d05b207423f4c221054206ca3e4c58503a91f0e10c833c8457016c70f822b1ea207ac0ee81e71fde3e0c7e586790f733c143ccc05b0286387a115c05b1c3e1ee47e5822b1f0607943cc47b980b6387c0f687999f523fbc11186fe8457362c6c48fa90456088c0da85e30a32146c14a81d7209e00540e9820905b20cf2115c2a104551e5e01c83d70352416486142a385461f023bfc27906f20bca3bbc4ad09051bfe2a681b4851300e42a286e705121dfc37781a880b7016c7d446e788c60e9a115c22b036503d62bc854d221e07540db8779036903362ac81b6812b0cbc11b405b8ef602547c187770b26016c21e408f8ab206d202dc0951f06164c7f8806b00b63afc07a8e5f0076023c1fd83fd1fba3fbc7f6855f0c32033207acfed01260fec20d8fdc812b1dec02d8ebf012a3fbc07a80690dce3f7401b846301260ff47f68fe51e3a1e0c81e83a70a66151420d8f511cbe00fc289c223036903d6782805b027e3afa04ac05b1d7e02540ef8f51007e110409f8f04806303d404b803107261bfc03140958aca1dec3bb8e8b00ba016c75f87971ea200fc04a8fcb1e8e3f742ac81b50446397c04b803108823c1407a8512812b1ddc745805b1d7e1dec3cb8f510aca017404a8ff30a6e16443df87350f3207123cbc56500ba00d429d87970f5e082c3dc87bf0e6a071411e826a8f73163c30982708f2f15943f4477b87a2024a261c2bd038d016e01e805b08823c12151c72f0351016e01e805b1fca01b404683fb0985016e01e901d1f061ddc745805b02360ed42378571090a1dec0458093002e0f44031878b0e7a1ee415d87970622063c0c882a3054a1ce40b2832f06fe08e413547b98eee3a2c0e48799847a090c137862d1fe11e5e01e811d022605940c38e5f132603947f6477b828a3f2a3bbc0670eee41747ee47778ad21c1672f841b1fd91c0e033842a8dcf01041ff808e8d33082c138456980ce4492154cfa904ae0aa2261cfed1fba106c8928e5e88ab00e471e81a8885700fc04543b98aca07940e2425b84b6203a10dc027024a0382065c37b05e5026614381148007000c04c806b02d6022c020803b1c4639b2031c063229d001631c84870cee1e8c3bd4003813201ac04983d102d600141fe857907fe075411e91250006039484c912f011638ec71c84551c5200a42b4900f08c61e0c3c2903d0fa20e9c227914c80070264002809307fe0f440b58699098601ac2bc81d5047a449410d805f08561b9c71783b90f061e1481e90d10196000c2438e45028a1a7c71b442b80be025c065910921a211bc3c283b88437017c215821b22520ee2261c69902d60264002806b224a15e40ea823d01260ffc1e886790f36130c83487030e0a42fc0b8909c8e0b106c71b81491c511c0e02f8e39225a3cfa34cc099000a024c1fe806b087a41a478d450f88de3b1a261c093000a0ff421e442b88de3b22002c005076a024c200809900824072172c58303a909260b282b4800b05ac002809900d6449404580410855086e7648e3900b644320b3c2070a61033e25a84bd087d001604c806b012644bc002808b224a0104200903b22720b6439c818f031241940b7835b0dc209c2002c16b000a0394067809902d6039403591251c5e051471b40cf813201ac897809307a205ac79a84551c7638fc714855f0c320924066c7750a720322002c0cf00b60014261809900d644bc808809307a205ac0668ed71d9e3b2c769858307f644e4124855f02ce0752067c0cf0d32130c04c806b202210f404c806b2022024c1e8816b07f6161489c824903aa449480e803d0836390c723855f02cf0b941bc85390c3216343e08419207a1dd40b38cd71d3e336410d863304e1130e04c806b202205ac287800500b6033421e8ecf0492106c8928e2e819b0264035809307a205ac79a8441001e010401e8139026a10040b8858503aa08f40668705207a130a287c0cf013201ac808843d0a1e1a668368f2a8a1f026480e803d00d644942c281d52272024c1fd901107a205ac2b0824902ce14e481e87c10836163430c8e42819f0264035809307a205ac2208041080216140ea806b0882003c09a8171047a033c382903d027200f40208f350987059c8298f2a82cf3b540b344bb8976130c21d45058a46176222ac06b202244947214249813201ac2c2809307f60f440b58f19227207540b380e5224a38e20b3c06b20223cec11e86190a1e09241268f251a063414282869905d611542808739031a059c381473989fa0612287c55f0f2e1e643e687c30bea143c2c647039d2e14040c683570d223cf4232828d13a11a667648f251e7e0bcc23882791346274c18389ee8a0b3c94220803d02923a5a16dc5b301e7027410440c9a06a163204cc0991cd2) (ReplayFast.packedGroup 6 0x1bb637687fa9937326c69281dd1a1d326e0f281eb19f5325e64d81df192d427631885791ff942662a9822f0369424e3188547101d3a661128e98a1170774044506d89da05e2834c53503ca163a82dc4db06a61aea82cd00507111f2603c87c8a0a71dac1c25037a01e0842106c3f30a7607ac106500f8e961dba7fec5470b453fce341847e9fe314840134fef873610e2198c339066205640aa80e1086a097a0c5c15302aa062a4e8c4ed13a10ef602c83bc9fdb16ac84a4fe587320e6c2034fdd8ac216427e5c1ad04613ea60a98155031131162368c449f070afc5754f518736110a7a7c369071105d608f81749e9b02bc0b149c19382125c4df4f45899a39127a1c4f90d1604bc2414f3f877e037c8794f3d86ca0b2c1c4875d0ed916c635985b109893cee0cf819d04b93c56093812d004d198610282628b9717442e585308cb3196433085308b8f020407845bd8b8e16f478a4f33810a03c210bc4bd096e120a109c217062e084a170c4f505c2110a796c34f0152058a790c5e10c6d1d8e35387629e2b3ff42c74e6f868639ba6e4cdc91e9e079478a4f1b89ea0f2c22142658c1e0986132832f04c13c663418d0a9e1b199417847638ec61aea782c3871dab3fec3644ed38b06074a768c1f70fb93b2e22e81009d9301c40e84ec5a27210f275fc5ed1d3f0ddc27686ca9d3b104c0514e998aa606d273bce770d7538de0818e369d2f14948764e9389ae1aea393c0c10e4d3a2e2f686c69cef07dc3ff88070ea21d2c37882450422077c30e4e758b0210f2739c5570aa61afa737c1f7042939b62e486b682c3135c0b04e6b8c9e1e0228bc1cb2181002600485168b9b174c2e685309cd30dac3644e67869a193c35c4ccd901a187c2528ccd0fad39962f681189cc317b43654e5f84f20aca404d0170d711d8e3b188089c8f409c35c480583ea2012722c3871c87405c35d4e3f8e02108a3c0c34d0f021ae271ec57f03a538ee0ee8f5a9c730f242984e378c920aca71ac1bd059938ce08182b49c5f01c40134e1f8bda2032681c44f0231335e03b9046901b20343654ccd8f1e10a24e8c3770d9240040bc4805834608c23ccc105029d1e0640282928ea70adc3a3c33504651cce2db84228e2b172453b47058ce21b22212c70508491be637c814c8e0b1e4439047018ece202237dc8070f2210a237cc71d0e290c8e08d866505e50aa6387872a84b70de486e8266848f153401f81b48367152c88a41118072274481b848681eb03e414240b18aca015c1dc80f522b500ae01582a9016103d613a836d048e1d4c191409988ce43da02dc07104b500ae02d8e1f0f323e0c717802b03ba04440248f50805706cc02d8e1f1d16014c0158fdd005e03d404482f70f8e1c0404c91211fdd026602d8e1f1d16014c0d9802b1fba00bc07a808901321bec81e86f88e0302640d9805b1c3e3a2c029802b1fba00bc07a80890df640f43cc8f830aca3fbc37cc05b1c3e00bc34f84871fe502667e5809900563f7471781650e0902660d9805b1c3e3a2c029802b1fba00bc07a80890df61cbc71786f900923d442a2809903511be602d8e1f1c5e050405f8f0481eb3a2c02d80f51c3d06ce0d9802b9c5e012c088802a854f1d843a38214822338bc3cc8f8300b6387c0ee81e103ca3d447e58ccd1fdd00ae745805b1c3e3fb40738cd7005503d60738fec805703d40158e5f1c5e012c02d8e1f1d16014c0448143029600b47828fcb02223d4207ac7991f06016c70f8e8b00a61be417b87350f8e1c047f7856507ea03d48ad82a70e663f2a380c6f9210a38bc02587991f06152c7f68cd71e3a340c7f240f585ee1f1c3cc8f8300b6387c2b283f50b2100ae717804b075a1e647c1805b1c3e00ac7f785651d1607941e887010df21cd4029915b05ee1f1c39980f51f951cce3cc8f830aca016c70f81e51c5e012c15e8f050b2203dc29d85371ea21ccc7f940f58f323e0c02d8e1f1d1600ac7f7856503ca1c0417b87c7054e1642015ce8b00b6387c071802b1c5e012c3cc8f831c663f942b883e10f02077407a8f509c6738bc2a5804b1a0538be75f805b028e387a153c5330a7614dc7a88ff3009a0a9a22ac54508a9190632082849c5307543bc910e9c4701242ab82ad036d362e02383ac8f331e647d449a38aaa0eca3dcc209067916ce2d982088f3302c4128857f03aa01d43dc47018056014c8aa40b18e020bdc3e38d8b13463fbc0588ff10a1a18647f647018f323c1402d8e1f0e02014402b80531f063a2c0bd805b1c3e051c0a58ebf1f960b7482347019b16016c70f87011cbe00ac058808901d23fb2153c2a7036d0836015855f01d2186410680889b17268c7f7805b07ea387a380c05b1c3e1e6478291030e01362612183b88223059407b82a502211c1e2af87069a070fe489a4cd780b60fc470f4433886210ca666c54d19970a940db49d18516150c0d449a380b6387c0a586a11f95203e2bb85a28cf309e417941d780f2075a115c56b00ae039c1218089027b424c0e240b19fe204f405841b39fba016c1f58e1e827b04f47f7805b1c3e06cc7c181dd1ea2012438041b380b6387c0d9805b1c3e19e40a58fca827b002c02d8e1f03ca07b40f58f831f963ea47a8804d009201147ee8ebf1cbe0fb41158fe500b204f478282dd03a208f41278e8b012e038c895413d80b6)) (q (ReplayFast.packedGroup 6 0x29d45dd84fb1a16063c3488f4923660e0406f90ff04e20bb28e3c0d3004d3d461ce8f5085db098c130833506520bb415951c5a3460cd419491bc8d6f192435b51c384fa191a35bc6b70d7217048e0c4d316c946fe3078a748ddb1bb404c51bd85620acc8ddc049036946e6269900aa36f0c0c5a551b58606303a4b0c96112ca14c28d9c60f031e46c61c0917903fe037c87f879b04cd3d263418f488b6b10442da51af84f6009a8d6c355203640bc13e8530a35745e40c751a999560ada8d3c649056d1bce379877089f729d45dd86d709f5469625e8438a347097c8ce8262a3430e0c0c74167a05e059c19e519f808a1bfa8c8c36723214676038910ea33745b48ccd0290719465e3ee8adca32b0ecc2055193845e0ada8c8c365170d463e13e833ca31b0e641cd8400a317031c0bc518984fa0ada8c3d14f056d3fbe1ce8feea30b01d43de5177a0b20dba73bd021214137b65748afd150a0d9c82c81728f870d5414a87c28cf7007409c44fba2ee13ec61c8b5706a217041878b0517e245c45c9836d0d2e063c27f838318521b4c26985e51ced13ee8bb84fb0cf51f8608d873889f716dc1878b0517e245c45c9836d037a1a5c0c7838309f51c4e0338d0889f730e422784fb0da6179430f81190faa0c5c3a882448cf745dc61c830f160a2fc4040867b04de2e4c0de85bf1bd919ee0ff8381160a020461c83551236247c35784d70b7e113c7d4901b05320a5411c80a501e21c34389878f0fc2109c21486210c3e0e8420685870bca156c2da867a9bdb37b47ae918380d607428bbd177068e0bec1c6876b10023a4e2db8e92a3030d540a9816f052e406a8bfc0a1041145f614a833ca2ef0bec187917722e22b3c1a3916b07192b3e17d838d0ed21d448018b731652303c5d6836503ee06f40b98245159e45ee34b85e522f313fc1c186d2a2ef0c3c17d917104de45d61c6876f0e861dac400871d06aa0d1c26b912d21d61ae45948c0f175a29cc3248081037a07bc0d1823504660cd40b282b6977729d45dd8be28cf719ec6854bbb8dae2eea8a4c5c922912eee5e38be117762e041a3916b20c12eee5e38be1068e44b440586f507160d945dd91738d0a342a8b8c6971a1545ae3b58801225905ce063817294eb29d45f247dd868e05843ee880b063a45a637a838aa2cb0dec19e51578e9639ba289c0450a2540262df844f201244b62df8e9294eb320461e83470dc629d42db912d22ae1aea53acc3d14ea45ac2d08b2d061a0e343b5880122d230f4186838d0eda1c5c3b787430ed21d64040835522de304c1b29171037a45945d8517183de068c1588273059a1994351516f84f20acc15881030346053463681ef091e046c0dd913318ed45b626d8f2ca2d70d1c8a5915790161bd41c6830d165929d62d08c3d068e0c3c6098ff70ed620048a5869714ea16dc8ab4a75987a304c7fb876b0e3a1db438b876f0e861c3c4008a7522d305845bb51678bca091253acb2d01020bec53a8355165a02046099165176206f40f781a3056e040c0a6811b0242439463b516584d23b3253ac35512e625bc19a829504f608e411980a50c5a43bc0758a75018202d40598027078610f28aec7a509b61c8c7965157a25a1aea8aac30d0719454e2988689039a0bc28a7c3350471453611a823903fe09ba8a5c649225a1ae2344c67f0d1214c28a4c0ad0429451e0d182730561450e3a88768a27f0594157513d8bf217f429840cb84f2032a896c4d318d944ae27a843ea25302b42e350e5877e12122fdc5fb0bfe14c283ac3030709387e1ba8e1e87a70f4c87247078d5241d2169c3d705a503261fa80c887bb0f7438350698aca41a27a2c3471e89075e2c281d6a243017c89547978a8a1e5a874c3d721d139861ba8e60a1b3157c86c509b8a6e3f726c4c543213505d627581748f330d2c3cc46e780de451a355c0571b1100de01b86e68b531aac2d441fd832e07f27a6c34f1e994436276910c8e0b0dc438250ef86a643ba733c4d31ccd06ce2bb81b2a2170fac8854099806e0262736c3511cd943fe27e90fea1c31554870408f809a023a3fec0790ff944661bb90031ffe13b488681770cca046c24151178996112c2834f4d89b23d3288ac80b0dea4182886c3770d9138de1a984db0e3a20040a78e371a194426269810706a6053a382c4e90e09441e1a183848b7b170c2de510589da400c7ff817705821b22875c4d921d543fe1bf80df03093bfe0a18efea1fb050c7734e2f84f638ba87bc4b302dd43d609790f4a1e73ffc36586c7094e0b0c3b042a982f20aa407750f189d6047c0bb5073a0e61b22717c25f04c6026c717474786aa1d1c15850ef89b6058a0b9c11d02e543b60b1872510161aea37bc6f702f143ae05581628d03195c298467b8d0219ea873c10d214134261c18d08877b00fc74c42d38ac614e4861802f0f821efc81e9085074e123c1de42d185a60c6c16843b980ae0ee2064c5390192442a22ac72f08a9438602583b2a1b314d489e509b851e06a2383c0650e0d41ae2f386729ad3140437141c5a0d607126adcdc50389355e6ad8d6907ca355a6adc3d507b6356a84cc067087534960328d24a10700e42a29082866301cc19850438036426a692c5712085343e2a88047076533ee18781369957011484c4c9b80923a6264bcc9b192e32aa3fdc68d05f1) (ReplayFast.packedGroup 6 0x6440a9835523ea32041c0921520360a5422780f1014a08e42db917b0c3d18167498b2b061a23f41c6819102a602048b892211d2625b44b4819102a6481460883650eda1c5c3b7870f0ed21d64801830d010223f463f91f519020e0490a901b23a609cc8ba91dd089e03bc0608d0902360b3c3329179070218128bac103021e05348e3921ea2e32cac186826f1bc645d48f891831ea545a68b4880a9d27488c9188e9311fa45c437152319d2606440a9923110161bd41c692171c6a1de490286af12dd48c647e82870da20d1c8969230a46b16dc310523198aa126c634522d89d23982749ce93244723f4910c6c10dc5487e08d8d089d270a1c3688e93061a48c2749c8fd04de06440a98e93061e45d613c8d350dc6063c1be868509fe1b4c17982f10afe04ac7144e9391fa09bc1c6876b10020d1c7499174a43b433c220520b84d245be0ff8c08a2970dfc80d4e35861a22a247ec8fd04d207fc6f6c18f18130dfc9054b23816a08c247ec8fd16560c340408baf06ce0e343b4876f20063ffc3a887590e861b5c640918b15a22a5413c837b061e31ac2478c75158f1a2c09782f2952b2cac5d791f118221c144428c7518ae2a160498a949263068c0f748fd868e0d5447e8931150a0dac1c5876b0ede1db440087430e2e2b1c1878279068e2e8c040830d09a61ae432482b10566068c08181ef029a06ec08d848f22662e92563c30f06aa0d1c1b5838b0eda1c5c3b787430ed620043b48fff200609e48c5922d05620acc0d1810301020c340f7814d0376046c17a913305de19941bd86c909d22b1a550c0670e712a1649888fd150a1b5c5d84a8586aa0d9c1a3838b0ed61dbc3b687430e2e0c34400830f01021b5c8a5916e926323f413c834703220d5445488a715d20d9c90e838b0ed21dac801880123162a141bd84fd061e2c6c26986b90c920ac415981ad021a1ef40c2812b2206009c8508e9c91fb0d1c8c89217070a1da43b5876f20063ffc3a8875910021c3c3a19223164623f40498931173a126c5d14931810224c45fd849b18052a566f681f09263184c38281bd03e207bc90f81930a762a546f689311c692a562c38c4f245e254e71e922091fb020447e8b870e0a2e949158a95120313b41b748fd87a2184c8c5888511fa2404550922b181213a436486cb0cda199c2f78953048648ce07580ef2157135c20f86ba92a707c40f7853b215522161e886130e0a06f40f881ef032614ec90f8e35110a48ac4a94e358cde1b1c71a85f104ee42aa337c6690cde42ae37290aaa43f07ec2f782449bdb489c90f4b23a322485c1c287691ffe2bf46f68705164648ac918cb1109362c6a917d21f1bb148b632484d70d7148ae27c85a1077e10242008041011601a406d9229a09a1202913ced308f6074403a8484a4470a1c368809323220d1c90b83850ede1d0c911921d01021b5c5d88c1318b206f40f88dcf08f6074c0e88de70a32002c89a83d71bc9489604080831621488e14386d1012646441a39217070a1dbc3a1921d01021b5c5d88c1318b206f40f8862d243e488623d8ec90879487e1f78dd6a43b1b5c596520584f247943bc86b12409486e1b29074a34f040c8d342d1824219c41685219807a0aba90bc30d06062bf290acad121e23c6463a4173975e2b440b98c10a3e347c46085213866a0ada908c3470d71483e34686d2a41b129c364513f82a644fc19e520b8c0241128f1c74d0892478a904d09504b9481e22785ed0c3d475e8eb86c6a40b09e43bc83790d66454a8e6d1cd041d480e2bd868e8d03477434082b4a4030d548a782ae8c17168420446058c1618148d64e6f9cde0d0c3a491ea840f081c2da4f3388923cca8d2d1a5090147fe1df8402a287450c87551fd83460ac28fdc3810c16097c2c19178a3f3029411c41d9870613fc71e81d922f147de1978238a3eb1abc3568c80a3e70d1487551f1965606f45d751ef877e10f2717c32d066a38ba8f6d00102ed0c8e886832302ed47ae3b5838aa3d306848d7477386d61dca393ce9f0e4e41b28d8c60f2361479e3598203067947961aa81af0cbe0ac28f1c3a30ece109a8c5c4ed231547868798244a20b1bcc07747738ffe202c8828772a3bf17040fb8210a3bb06bc32f82b4a05740ac39551db808a02ea3dec0db0f79476626d86baa3af0c7c11f82cca3ab0dcc0bc515181ba45428e9c15704f6406a8e5c4db06a6472c0a751c781b2471a8e8c305037a39fc7648f52a39f06b404551cd83460aba8e5c7231a1947263a58720a27f0d5410e913ea37f08e43198230a3670d542e981af047146ae086810f004d450e814838a94eb40141c546d185da1ade36b8a7485db0bb453a86b70da12eee59b8301169529ce22f84c48f7b035401341d983b21ef40388d088da346ac342834723220e2c3b588010d0644b4639848f18d11ade53a8bbb09f60bb436886cf0bca0d1c539826d236646441c5876f0de2450c35b85870c3a38f42e08b3716960c0456e46b7868e46441c5876b10021adc3515143a28606ec7a4514396e62eb41b381f720c2450c1224a738da21b3c1a386af14e646cc8c8916b071546ce13c82f305e215fc03a81d494e70d542f28bad06ce41843b4876b0ea229cc1378e3d1e9129ce13c82f11c6e06ec539824502a607d419e4f49975a303c5948301837a0c047a942eda37e)))) (q (q (q (ReplayFast.packedGroup 6 0x3a0e87d8417882e00a4356818b0322137c71486bd055b0d54156913f066a0a7411942ad86aa08d4156816e9c53137c35683550d7e38a419a8e83233a0ad2741c35505362c8a714c355067a087c1584417877600a41aa8191031e137c1c18e290cba1afc2db8417160a2ba457e8b2d16523fdc3edc44f0bda1f6c3b7441786aa0cb40c7832f1c524794014865d03221c6426f86bf056208bc2db81811da63d240e99183082e15e490b8e831c9e40660718de29e93406490b8f49071a39fc7a9844f0ede090c3ed5019a42a2fc2769cb931746485c7c884611f0938a636d8028964708bc0b74aa181021d72409c4411542022a255c355052a12aa3afcdbf03be373a38cc3b30fa6011c11846b786aa06b459140258026009408941738afe18420afc0ab02bd00a601490fb02e519be05980a285bf0d4c87542cd8bca3a7a0b9c029234200a40b982cd0d6e0b6423d8bf1187a2c1416f8e3d1d9207448c18075010219ba35bc2cd02e630f401487c9160a0cb40c786b701020dec0c0817d17e238f4769866f80e20b846184417960a43dc0c7808106f6378c1828bf085a30d4c80c42cd82e600a420b818f06f605f47148c3d172609bc58282cd0126204a166c02906f605cc582808117e206f419683550cde0b3417d867102420b44770875f0d261c6415b8103029919be5828081037a0bec0d181ef0e7e1d6416882cc882f38a40b98b93005209bc582818f06f605f45f881bd0cde2c140498305082d40061e0843c9c5305cc014818f06f605f45f88b93160a06f476c808102421d74618809324561b8a6ddc08100e12abe22d867d0cae470a2dac5cd01a716d429840718ce204846dd4029805201c40698aaf1c52063a557c18f01a600a40ff8c090dc5034e0c780710052093c12880d31a121e6c8bc407182e600a40389033155e00a40ff900100e3063c014807101a6183c911c69722f1034e01482690dc501c60b9802901a640cc0388aaf955e183c7af8c3c80e300a40698070a3db0ddc27691ed1d3d473e06f826681a7063c0b9802904d21b8c48d891f0322183c35791d303fe099c8bc80d901a6471c348810f244546760b282309c5305540ff86af23f61de4714919d00ea342286cc07521fd3d7e1bb8f5ea0af10d424247e386aa1f8a13bc27905dd01c60ff9000805301c48fa818f02e609dc0388b9321b2082c143830f17e20204398875d239e00a2389c0690e253d5622784288e63020490c875c806f400c4804029837a1d74784912f0126022c75183d1005201047aa854503561cc482b8036a1db0d4c26d90ec8ebb06f46e744ab843e0cf2038c27702e61d7487b9239031e01c413c891b123e07542c184ab05e548e65c98b0503a60744764857900ea3a0c0638739155d1d760b9923917e2063c13c82ef1236247c3ae523982e62e4c13b9215160938963de87389b3b367471280e91d013a0e6ce8e831cfd17c66508d3503da34f2038c0710be148de6ce8d9301ca37a287bc06b21ed3a0e0f68e82a46301a40994e7b9b9e39ec0718e48a45f34d468c81e11941488e1aa82b5056606b48d75221877e487e27a8438a43301a45505215837a0c147a950f786aa44bc892808b035a0abc19a823084ef09dc87b91f5861e074403a8ec90e72063a87bd0f7061e09da8d2c4f5234943de86c817304ee063c87b881381022e4c5f881bd04de0bec36b8c3d0d42204c9178c1ea1ef05cc8fa47c386aa1f0c11182a521ed47d6049818f04de30a491591dd891e30c2409d22b18621c1440982d0a1b305cc5824fcb867a13040514f6b82260aba68dc06701160034070412389d60ddc382812323d9295e1b985888df30d4c37c901892330a6c19e466f8102477213bc18f02e6246c48f82770cde09e448c82f30b0607540388738923309e43aec12b0957049425581908d6f0d5480e81ad243119be0e88ec90be301d439c427782e609bc5c9891b123e3f2c1aa86b7187a0dd413b827905e20bbc332812b024a04bc61884e90956295c3648e37102112ae0aa835508b24284013833d016613040bd80a288b30d540d6810f055d09de0b98b9304de1adc58280811f962fc48ee82770125105e76d8121059b48ac618427787a22c145c981bd060a346c61e837504de184c48e89190d4e18cc31686351ece3dac7b68f690a6a43642f785f10cde1f04888922b04ee30c426b8417059a13a422c875d09551ade0b98b0501020a1c36086b7012647748bd8bf0a3bb06f41828dd0a2f709e434282f08ca302d4328517180d204e23f1c7e30115400606f825c9f9705cc61d4f5f83fe097481980c10bca07c60f8906c9d2708ec76d4967801e04e247ec1cd04bd1f8e8928fca8ca30d540b280b3235e0aba302c3d10b2116262f6918b03e3400474f417391fa3a4c3029171175e0d9c595830d071a1da43b790030ea21d0c1378baf1656020463f896b12ce0a1c18791f102e607bc0f885890a761b8c0ec86970d3a3d848bc8f5f0c72179432882450fc607ec37251719d262cac18688fd18fe0e343b687170ede1c3c3b48fff20061814040819106aa0c3c608836522e21c144808c7515a2037c87f84fd023605340818c6b089e126c0788c57014a0efc0b784af0962432c22191758cca179436351719d2618141878c1106ca2cac18688fd18fe0e343b786f10e1e1da480181ff0102) (ReplayFast.packedGroup 6 0x6441ab84df0cba1afc0148bbb04e50a567fd85c684e70bb43a681f7032209241ab84df0cba1afc2db80290db609b42558273187a304c1a185c706061da43b58d331a621d24784876084e707dc0c8818f04920d5c26f865d0d7e16dc01486db04da1ab40a986a9052a3d241a185c70ed21dac7ff87491fda09cc37584a71a6239848da4f4982a60d5c356902f09be197435f8c39123e3d240b78f1b021e04343de8e251e2a3a7419a8f1e9e9317b42db80a502ca0ad40d182130e921f5c227861e852b07dc124819106ae137c32e86bf0b6e1b6c19682b103460a541a190370b8d0a5661c8295185139b62f68e830ed11d360c882ed04920d5c26f865d0d7e00a436d826d16ae1d345ddc2791e3d1d365bb8b730bda16dc5a591b71fee3e447c787690ede16ac0b986110ae615f47ff86f117763e2c7c3922d0c3e14dc22883b685db00a45c98bb1166e092436d8bad06d6171c3b7870f05d9171e1a1838a852b02b42e184d105290bb6056844f0b8e2ba2124c02904921d34736826d05da2dd461d81f706ce0d0c1c587690ea2063c27f83831e921a148bd86d30376459a7a4c1d918220c0c8f88f5285db09243a68e6d1da200a4360828716ae0bb45af849b16c939b60148b37175e1d345d685c106a209243608287031e13fc1c18b930da22e742288f491cda1a143698ba30bca46e27a4c029166e0d447a4876a8e9b1b5c124c6e3031e44fc3a68c810492304413c8ac718d6123c63a424980520dd461d8b7506860e2c3b486a903ee3a0c18185e5005230ec5ba834307161dac3a481f7032202b412482150d3616dc13586369c7310fc21e84111c711d3689f8ed10e992b1e1bd8ac69e374774614474da27e063c0c8835700522314461874d04f20dec83a82b316ca043c0868e25025e123c5b5474da27e00a45bb8375118623140c7819116962d5c83a90610ed23ffc3828b6b1e3613e401488c3118a06440a991810e9a043c08681690f7a389478a84131d3a0cec8b2474d80522d5c83087690eb246dc5a5819106ae0acc1399193018209ac3a6519389f200a40c2811b059606f48cb518189f20d5c0a9816d02ca0acc15a833704f601143de8e250176027c8b2c4c508ee413278dc357065a0acc087810d0f7a0cbc27c817d02ca3a7401383cb228e199436384810bca12f478d5147a09a122289fcbaf00522cdc3ee8b92864713b41bb90031ffe0c8a85dc2af0aae0aca714c0ad0b9211241d190bb01e132fe1bd82f084931d241ab8e29041e32fc0d18248a1ef01dc09c50c586ae02940b291cca0eb19245ab8b75068e41843b5880123821ae280dc27922c938a63a48e290dd5202673b84d310113fb6158833d034607d41084f4990021aec2698ba29e3f0ac42a991bc9e13451c108476781022caa3a6cb4b23a22b72254c215054e1d34254876708513b4e8e482149d070dd43a891e09cef0dac1c54e6da32241d45c34e3b80de04ca717c36d1ffe1d648eb87609c5309cc8fe820e9bb313e40c24d9f860a3336040814c900b0e2c81481d28fb3405c68646518cbe195c89e45d586a239b4862914889570db41ba8c12855b07a47ad429d9ba236f40f48dd8853303a46cf42978e26009a14ac44f06ea17b466641ef871e03c20e9c4d50ca100a614e82fb00521ab41aa81ef031606440c784df03a607fc1bf833d23a640bc8c0829705320a5434b86a1016a02cc35f838d0bae173c114876f055a1c3c25588a9235a471c76980268957029413e82870ebe12ac1cc8fed1c5d12ae0408da51bca37ac6f88def01e20f9c20bc6390dd9074e0148417005220142ea85b703de064426f818f03160a7417d86ad06aa197418786d50d420e343b786f11cee12ac3ec81d302de043c409875f1d92020491b41d3900a16dc01485d503de064432e86d5053a0bec1c6876f0de21f64356818b09be39dc2558355205e1a8418785d7031e02d4714827b03a51f665748b29240e2cb20e9c3b30fb21d7c0e981d10a4e01d4712475f8ebe3c7c71d8dea9cef0d54196832f1c5208c4152816e9c530d540b29192900b00a40c884df06aa197435f475f8ebe07940f58f088fb3024c892874180da10020bfc17f0256049473b41ef853a00a43568355123e246c0f781ff031606440c784df06fe474c80d91810cba09f405a86bf238e175c2e782292412098a0f7c029082e2e4c582829d00520bec1aa865d0db60c3c0c88c3917e2137c040836d037a1afc36a844f0b6e30f42f6861f101a1f543eb87d9094a12843a8878f0e8210a412281ef014a201232cc4d5068a1946083814e853b00a43288191053a19640c586ad203609f48e9877903fe0d5481784df031e197435f85d70b9e089411482b5021e3a0c4818e289d0700a43288191053a1964356818b0ef2063c1aa902f03fe474c80d827d0daa197426f86bf0bae173c1148225056a043c741921700521ab41aa902f03fe474c80d827d0cba1afc2eb85cf04523a0c1c687691ffe3d244b98e289e931c14714902109f22552741c91f1c5314c48e38e9d0c1a009c3f1c1cf04cd1966014841705391946014818f053a0dfc20bc6db04dd0ab60ff87e3053f019c035825c853b105c01486ad06aa3a0c0c58191031e406c81784df1c520a7c14e816f055a13f481042ad8d5a137c15685cf03fe1adc8e991c70ca21964769c1cf04b9)) (q (ReplayFast.packedGroup 6 0x1d415286a11e3609843af8e7b071a179456e8b2d15fa1da41a186a906d643ca2d9c35909be197435f8271031e0dfc2d9875d82ca46a23a6c6db039d1cc61a182148e2716b422146ff86b23c7c35f46d1856601241584183830640848e346b9802a002c05d466189da0ddc0bb45f18076407a2eac37720d9147e81491068a2f109c3808160852f0e2480289008493485c3a68bf0839f457c124818f039e076413c830f03220a5c0aa83790052145c28f8379061e145c13c861d0cea1a44009891f115238d4178808b0102328c82745178022246c81788a701160c340408ca2849309240c8818f0ece30ec0148b75068630441818365070a1dbc387851718fe113c05680f08a2f2cac0148b7503b202b479980eb18ae030487f86010ba9092601485170be2092228bc1cf005209c40c781910cc2485c28b4661839e00a4138818f03222fc458283050a2d17c604091968a2f076401480df21fe180408d85d50a2e19843ee85f08cc300a45ab8add068e0e3426b876b0eda200438b86b91b3e11945b245f1983e38a461445d589fa0d5c915843f087a12c420990f7001e043405d816e8a2f2fc43ee8b4a85db19247194277877e09ce27a9228839f073c18781cf0d2e0764685818f03b21b8c06f86011d8a09820e7c1d9005206440a98357039e09e41bc861d04e625a44b6818f0cea176a139c191039e07641bc827906ae054c0148273031e176c32485170d5e0cf40fa82770baa231213bc18f04f2176c13b82ec8bb709dc13c829706f20d5c0a9851f8566043c08681650a4e147c8de4527804e471c1028fca8a2f09dc1a386490e2609e4176c35706f2054c30e867484ef0de40ce8f3b02f609da139c191039e0764014818f04f20a5c48d891f06ae0de40a9861d0cea0acc158810f021a471c013820504e50a5e095851684e70de419e825d160a1bfc0e5808b0be1073e0ec81cf0dc6183c0ec81cf04e60cd40c786e323f622148d1427384e630ec608836500522dd418191070ed61d2469a8343110a06441ab8153067a07d43304273910a0764139818f052e183c19a904503b10a5e0e786e284e7073c442819106ae054c0ec8029050e18740c7875d0a4e0acc158810f021a05a40b2819b052e1cc440486e30d8213fc368902104e6471c27d4297918a0bb48e38d351cfe393c19e80e3040a378c14b86e28a4f00a40ec835702a6187432485db0a4e202419e81f50ba9202669a8d3f0b8246d23aecbf116ae30e42e0835710123c7c3ae480996ae30e42e0835702a618742ed875d9f1a1d361828b048bb7153c2ed41cf839e0cd46f681d88363043c0d882b4839f22140c8835702a600a40e78b75182230ec1b28343060634d4883833d0ed607d43a48661a18a02b472741cf8dae073a293c6491509073e442819103b2063c0e786010a4d17fe3da86ca8a4f076401485ff0a3e149c8e245ff86ae0ac40cd82b3021a043c0ec91c70cc2098486c8026839f06440ec8357110a054c32f8657039e17fc34d874d1286463424d89328e9b18742988167123623fc1818d34839f195c32f8649031e00a43488a8506a2073c48f871392e620244a141cf83b222143ae819106ae054c30e85310e261d7408781ce8e2706440ec8357110a00a4157874d001e002c022816f095e12b43898261030a44e423f8138950b2d5c1768b4b16ca0d941a384d31c8d073e08691c70cc209840e78026910b43ec0ec47db840a3a723aec19f033a097a3a6c2af217606d2398c5530bb51c4e06f81d88ceb09e432f865722a5187635986748c1b181c306853084c707d413141258256049401345b3866a12ae06f90ff095601d412e42c586e213b488682c502ed162e358918e8aff010c02282b48957098c12e857f221d028605085b28493020458241d983b21b54124830f095513ee91b8d9d01c6039c72844ab89f612ac0ec819109be00a41ac824905f6197435f86db0b1607dc30e8081160a2cb457e8b290686171c3548e6c8c3b00a427d81d90322197436d824905f60d6426f86bf0b1612ac05681d906b2064426f865d0d7e16dc014824904d613ec7378bf1160a18740de8d932306392230ec18f02ca32ac15b832d160a47d439891250eb9162e2db8b7716ae2dcc3ed838c89f7076436a8249061e2ec45c3824905f600a459b8b9306860dac1c287691ffe063c34b8705174a13e45d1874d077e432c24284bd02f610ea0ecc249061e0762139c713011907660c7888503b20e0c014826b04e62dd45d78b2b23e2304404087311b9e44940568e4884e700a40c7824904d622140ec86c105f60a1c35384fb0126162c139834723220e143b4876b0e9218740fb92251b9e327c3b086970d421b5c6f88deb159e0b0c8ef81df15f918760498b4b15ba48943ae427384e62fc22c5c2fb166e2e4c5748b9d06a246441c2876f0de21b5c9118bad0bca17042c5861c910b00a40c7817104920bec55084ab0dc622145428c8118762cac1a1838501021da43b78fff0ea21d643a18a94950b00a4124817115423b44442c4ab05f62dd45bb8b5716962b741a38385010206f43b4876f1ffe1d443ac87430e0a22145b58a8516bd2eee897912502dd2a8612482fb17622e4c5c3838d0ed23ffc3828ba50dc62e8c915874d89362e72139caa11609092612486d504e5129e22e84c485db46dc5ab42738492) (ReplayFast.packedGroup 6 0x43485091be80ab06bc0cd80db01aa05541aa852b0f7a0874298404f82f6036c06a84fd098601542808fef237218dc6e3875d0a0206446e3817b0302036c06a80df06aa0b948e0829d009e47a415789a923551d761aa869d0322470402791e90eba46fc0cf852a809f043c05a804ea383066c65581ad0a5546e6350869b0c5e1d1c0d686b6a36f067c11951a3868e39da8bdc5530bc13fc624e89ea9ed311145004ec98afe42d233cc49913d903262b380c88a570d5c8d591e922f5021617d8697090a46541c687710f26141c27284e3134e29cc0428c52898714040c780df04d606440c0852b02f6036c06a84fd06ae062c02a8fef0cf21ba417280d31bd646bc6f48f9d1f123e547738f590a720fb426140d38b2e167434d862f237a068419a80d28cf309ac36d830f0d42074431b8f692356468c8d7875f0aa617843598ff085cb3b241728678a36b0fac08851af888a11344cf46e9875e0eac3748555056946b60b49021235546a67c48de903c23d628d1ceaf028e37a235bc18f01b61ada8cac4990926309a8c3c36b22d1319624c849318c945f624c8c2e9eb7126463846b78d6e064202ac0550c1501360268f5a9e2713f40c74b219b3238542108e0294e7126459049a98932228a4c8c4991321269e2498a1280ab468402a80730736140431a8633031e060406f80d504d626748f489a723ca46524d3d1e906ae054c34e87c308160adc1d985212355267608780b5035a013c900869d1eb51b9e13d86e693371a7415b45d18ba20eca02ac05523411b9e19b827d14e51ade1e080d5031d0f061ab91e905660ac40cd91aa80ab01542d086371d36102a02ac10f06ae168431b840b0fa600441df83c107361b5c280818f01be1f2402a86b70b9a0cd432b82b680ab0d5c08786370816343c280818f0302003c373816f09be131c25987d30b6e054c789852b0b5e1d7c19e82790d1e01548be82fb056a1924226899b133a26a44d3837522d145f6226917c80ab1d7c1e88f9d1bd23b9c0b58f591f4a14ec02a82c9038d45f64cd899d1352269c1ba8f449fe316bc1504f698a4214b42f04f2b86d20e2a070c00d00160382790c44d13d53c4e1358f130aa218da789c26b1e4138d67f883b28ea70d543a9421d843a38d26e3c55107550a86150917c853b371c7958f1303be07ac14e4f2b9b8e07b40f1829c9e2737040f28f0a9b8f371c78981db03ce0a72789cf6903ba37e26e3cf2b1e2607846e34f5b86aa011c02591869bd737ac7a98f5b03da373a6f5d1a31bd6078c6f151a383ca07847c550a9a15208d41198043242511d623a8432a34314040c8519d86860d1c4645197899a48428c9c35702a640bc8d7833ca31f1e4c283518da02e0e328b4c34722d248428c5c3031e89460640081608a570d5c0a9852b22fe162a8bdc16f004e12bc0805167897a110a8a1cde3028e3ab24fcc49913f144161a183471369410e882838c8cf7005433d50319e9a40a42e347d986fe1f62173c15505ce061273dc3530e3a200487791d9014a39ea3ccc4d90f313b1681886ba8987015c26140219d8a008429842e785ce0cf27f6d0431c750b9e1739142810b02147f65043803a005c0704021a08600840705165886a10028afc2850679450e07e86438c860a1289fc4af219544c62a786628f6b1ed43825087a02e421a87bc0ab03de43aa824c075209143ce0ef8e12a1b30dd48c548c586f223123b3c76716e93d267a4912ea18b09d408541f986820a4a053c1f9014e0852165c37f059542b60248230a0eb0d041a18b40a0db04bc87f456b8ad615bc3635045845209b2717cfff0d524834717407b825a0f2c03d503786820e2a80fc3470d75406633e845b08fd3fb66f583df1bcd3f2e22e8101066e13127c7c44901e13e360fb83490dd53d2600b81169e7b003400e81169e7702d40b74c7f9e762dd42e18c7e9e7716fc2e48b729e670c248cc87989e3f0d7419e4f1b846216ac784c5530bb1042e1a5810b11093b1600f801901c11b4e34286d29d0b0bfc1674e7b8b6e08d23abc3530ead1f663ec82cb0ed139b6322845d050939ae17e87d8852f0ddc14b44ad895a44c272ac36b0bfd392613a82fd1e7938d6358828306791c9e8018fff0e4d38ce32784d302121e02714c3bf081137b61a291429b3f0d348964d9d910a1c8c73346ff8612458c3cc410b82161bfa6c9c5190c212b3e0908ace993f02948df496792ce1da25d6c36506d6304a5a5d0031ffe175474f80c116951c46388838c969717941334b3786fa483a594c5770a6109667338c6c8143096405042cb8eb21d840fa90ff01be046c12e81bb83760b2a567c3710ce242b43824aa183fe40b454ac233008a2a162a681b692cf400c2ea48c5a0063ffc19183350e4d22a62a48662910b0d2c26a810b029d204e26d810b1cd5202638e876b0fb30d941c4472786ee1c9a3b3ce6716c91d5e16f8723225912ae1bf84aa819b0134066474d8fb20e1237fc7570525176e0078017011516ce2278e648a4f007c00880b8842339546fb80e31d0907661a18210839f393c80c8e7e83071ae44b380ba805306440e781d9031e00a43a682710306197418785da8307073c36a81d90d5a06440a98359031e0dfc81784df00521d342d9816f021a043c0c1865d049209c487f84fd0956204c81081f5066a081429386ff1e2a))) (q (q (ReplayFast.packedGroup 6 0xe32451c2fb0d4522761a385c11c86171a44dc65d11351f6e2cd84008ec713242668b1e82bf13640af434f868a0d3a01ac0351b11181e06b87da840f181c1034753805a05aa058c1e501611d1e1a387628063017c018421b80de086a391c49d0932306a328c3450ca11c661b2918a8dd31a2c23f46bd96162be40918a808d030dac1b383651715195e24e84991619130e7f28e3508150d3e1a784c28ca3458c0b145f99bd207747ac45d18e4605822e5c36921e112d606391d4892f12e4260843e892313d424043d9896a459a095c5850a6101360268626819312745b1408f893a27e2042c79b08fd013e0f581dd1efd0136027808f0192013431683550c4a10dc2fe86010c5213f4042812b1bd6124421d86e9073a12341ec4491819218a43168085009e18042fe808f025637ac02683550c4a10dc1cd86510e8e06bc1ecd13d155e1242042c04f011e0324026862d06aa189421b85f90bfa18a427e869d0d2e0214826843b0b6a470c1ce848d0a6102161cd80c90c020c3c34e808f009a1b6c31683550c4a10dc31486d70b6a123489e8aaf0b950136314860b08160f0c7f2862d06aa189421b8651009a0d543e980850466439c3a942e59be60f5c6fa421d9f620f647dd40c98db6013c27e8f51011e1b5c28080c905ca18cc31a8269087a1744374848d043a124432b889d092e228a10ec04f011e13f428080c905ca18d4134843d10761b5c36d86330ba21ba4246843f09823d441aa829d0336086432b821d0b95174627e843f098212f47a8835502aa1a7418786970b6a470c24685cb042e38e40be902e8b97132c8ca8c65093a0d1c80989a709ca27e422684a285cb0b94047804f09fa172c28080c90ba112462488b0d09162c3a248c49709222c6232bcaaf07920f02246c65f091917468b7843d107637ac8d78e811f3a37a47ac8fa107ea090c57245cb9ea20d542cb859d0d2a1a6c317843f086e12f48e183c08b6b01341d6448d835e156a1e0c531040616d2172c6a10d2e1a7417d808f22de140402780c90db613f436b843f087a18dc25e84b1107616dc2e991c307820b940c843c189963d443af89a914e638e48ca8c65068e1aec400836b20a50b961aa82a51645032627e8f5106aa40042d0860b087e102c1e184bd0822104c3e980c90c660f0434e804d076647a429085cb056d032631b80c90ba60d5468787d307660b9402586808193174c1aa869d0d2e470c2e6819f0e31023e027808f091a189427e843f082210f431780c90db6178432f85530d461b9c2c087388193013c27e808f0c4a12346e3843f082210f4319862f0c261b6c34e830f0d2e178489c85530ebe46bc7d08fa5207e37a47d180c91f29123631284fd087e10447a8862f2002123420545cba3560642246c5510bc21af41ac85d10fa6004402591890b95023e027808f0c5a12342808635133a27041358191087a43fc03b837f0cbe195c27e843f0826104426084b11ea20d5c4598e390cea46ac0c1816e938310f4351858121fe09aa4d3c9a7089a41dc629849718cd267627e843f0826104421e8f5120020f0c20583c18fa60f0432b865f0a6200441d943c183220ad408783c091670554817837f04d5226e1ac86be9083463c40a47b1a0e6141a047c501011e064213ec4130875034e7c48de91eb23e943d88fa2811f123402784fd06ae034c31b85fd1d9a04ac6f585e5011e1b5c53984cb235e3a047ce8f9f1bd23d6438383f50a6a014c1b881c681a7167434d8629237a3d4413e80d2811f140404781908dcf0cb419282b0811f1234047412b9c7a07541bd812b0e71023e2d08ecd0c6e10243e48deb0b4210241df842f0816023c7f2835709fa05544d4865105620ad40b486e6907711ec87a87fc8d6f13941b58343094516f62728f5a891b12348d0450389ca0dac251448d89fa055402783570d3a1234316826b1ea210fc21e90ff06fe12c4260841303ae01dc133902f23560cd415b91db02dd123634b830f0d421a7436d82fb0dae1adc2f286011c7a20ec2818fa51f3a3e7c7d18de91eb2123431c83f50ac202040ca8ad7113e16f2281c503089a3fc47b4838d06d63ce241dc40b2456023c3af919514e60e341b584e51e711ade3508636891b3fc44e0836709963fc4882838d09461dac27288011eb605844db42a1885a0e3202ac01d001e02ea027d1a1009e0154314843509961024027862d0c520a8402d8deb0c4a46bc4ce8355086e179436b8501091a194435b448d91361f0c4594437833646da042c35521510156280818f05420d5402784370c5a17e42fe84350c52189436b8501030205ec34b8191090a182c4ce84cb010a0cec02a8232810b14040c8899d02f61a5c242869d0302036c06a815506aa40bc8d6875300ab0154042883b1082123441a4085889a021280dc4df0d7d0a86150804f0c5a10d4314805b1bd6406c37491af1f3a37a47cb82d31f29406e02784350c521022150c501031e013c050862d086a18a436b8155030205ec02d860b0542132c8d7808485431d7c1508d3d1942079468c47c386d61c1a3aec4b9098210e2261c35316b50b960cd819f237d08760aa901a809f14040c7817b0302036c06a84fd02aa130c280804f1fde0b940c8863306aa26748f4875d043a0aba3aec19b044614aa172c63306aa1a740c8899d0f8647a415b821da14e) (ReplayFast.packedGroup 6 0xb6486e405380a6039c1f98088874f14ec2c740e3812e038c89042a58b56364c2ec422780720e9a112c68708fd04ee0318cee80bf34e42368d4280b318e488090a50ca500be3e98059005e1f2403c83d700bd00be017805f844a34da017c02f00b23d4402f813b0832357a09dc02f044e017c3bd86b30d5e186c29a82251a4241a409d87bf047a1cd420f8cc10a263b5428c8cd10d56358c3168610844b017c20c802f80b23d441cd822700be1dec35986b1033608946b08d7f005e106c66382a51b0a15f429885571b0e119c694856503ca015c69f8ed519aa039c04482f70f8e39e2233c22500b20a946c28079202234fa152c2251a7e089402c82a51a521f242f283d2854b089402f8d610836331c02c8f511afe089c017877b03ca08ac66a8ed51a7d089602f8cab044a119c20d8cbc80b301641528d6f044a34e2152c0591ab2106402f422780b2089c653803f1fe1089e11382a5195e089465042a5854a3584233c2251a6d0a9602f841b00da3d2465582251979089e11382a487af40441e9c24f092d0a9602f84191949089e01f8226836b052c6a5413b83ca015c0e24113890e40d483e405f80be0f4c6bb405f80be3574210811280bf357402f8cc31c461acc356917a80bf35743bd80450bc606d414385571af6017c1528ce50dda18e434b8d7c80bf01646b58f511aea01140da8557195635dc09d8d7b1aba1ab42308ad90b922c7a02cc05900be330c69d83b5098212e41eb413b9a9207b4654813b1a75017e02f80591c460f4e1128d3a8227330c1118d3a80b3017c1da86b3098212e43578fe500b215342b981130c52184421d8257083234fa089c6b30d5a188c2ec405980be106420d80591afe32ac662405987a63f9402f8419083618b41da84c10972044c6bf8cc707ae01621e9cfe500b30ed426084b90876016c68c805903ca0f4a1ebc045044642d421d43d38e063282089c6b30d5a3c2202fc3b50d661ab402f8d5f0a9a044c1eb8d6082273574089841f1981044e02f8d5f0a9a119a02fcd5d0ef6158c0898cd100be1e243e38d37044a45146b042258d661ab42a982250bc1044e02c83b50e0632940f28d2100b61d7202fc05f0fed016602c86b30d5a044c6b085530bb218947f2411380b235743bd86b30d621ab4357819b0b6e044c6af85630a6a186c2c787bf0b32228458a8b130b92107c56b8cc1044618dc3358f1d212a359c1e98d208cd71dec3568557035e3e8c6b2459982260ed4200457180b610ea1e9d0850e6a0e4c0ca8f290ae219ac33886e50b762cca089c77b0336153408983b50d661ac445085310ae61d72089c54d00b235743bd86b30d62066c1e981130c2e358c69b857302e6349469044678a2634da1e9c3b50c521d72089c5a1115a200a02cc11308320f4c2a6811300b21dec0cd84670d3e05246a444678d661ac43568d7b207e119c58f88a50b7e14c42cc8b1c87a7044c02c877b0d5a1f6c2ab83d30ac610646bd8467163e16fc83f47db822610640898d3b0a26108466143d3883235d2089c0590ef61acc35681131aee154c2ec86130c5e35d42b1846320fd044e02c83b50ef61acc358819b0226155c2318b0d114a1f6a089c059076a1dec08985870802118c586411380b20ed43bd841b0226119c58688a508020f4c35986b10d5a066c6558553198a14c42cc85d88227361c6558cc880b33ec4024805919ee3a646618421022635da74cccab1aee3a6469d503f88c22c3274cc3b50ef61ab428982230a9a101458a85c915ad33de02c8d3b19ee330c09dc223027533de02c8fb119ee388e2108d7699ef0124089ce991a7501667d884190836044c02c43d78bb2188c3ae43d38a9a0f4c6634113809215340898cab07a7144c69f4113998e3a6465e4059883610647118113012633dc6628c8f00b20f4c1eb4cf7995635346578141220633da089c049076a101481f85db022540fe20d8049011601440b290e919893d268928cc69c47388c1da877b0d5a332c15285531b0e3e8c7a484049fe3130425c909901153f961da875c9f63339420c841b19d232ac65b47db8fb614c27d2c1451a953c7684286b30d62228429885831e3a34827d1cb15161a193c5774f49807e0a947a44fa18cd244420b9c6b30d5e09440b94ccb8092332a740c14b1aa9200e2cd85308ef71dec40183d1075e3a027b4cf69194e0fc46b54f6987c20f6c6544d6d87de0f6c6b64ecd9d9a0f941ea8d6a9d9b35641ed8d5c90070f4440190d51d99200e7b48f5107a20fd41d78d5e8fdf19dc2d288030fdd3b367b483d11d993da61f48f5107d632b41e890d49ea3066c2a68b2898a718e4629412b8d661ac41cd812a9e730fbc6544b298d661ac41cd8b289dab011411190b499b7051c66d4d258d661abc308823d1a493b361d78ca49d033a0465283e11ab13a061ea83eb194d38f61f483ef1ab914e62e185c914350f5e29c83d7218538d623085410ca515b6236856d0ced36262b2859098a70a3437641c58aca07125c5c5ed0e0d1bde22980c70ded225e1b484e709451bde27384cd0ded225644b889905fa2252591c02d21152c66111919e8ae315c484b41ab807206aa572c36b09d229ce76a91a293fb1c74168484189ca210473449f9889a11144fe47b189ca1ec24e0c7fd0d1644e24d3c5c315c1267626e816e92cf09d456748b392ce)) (q (ReplayFast.packedGroup 6 0x14e04d806104561bbc3508035108e00040038565032a1cbc029911081371bbc423822b0002017444f40618dde1a8401a88470456000402e8033000e0b0c163856505f61a9435686af0c7219a42c88c5f0f7e1a7439a8c8b1b1a30941dc823f068e42241c340538dde1a8401a88470456000402e80070d5e2c5c2b2802f0d4a16443df87c70e6a0bdc1dc85ef03f635e46898c89005a06a43d78053069202c2003c05d005e1ab467e8d231a5634640c9853b005a186404d855f074e001c3e0872f0d2e1ebc697820b00c244442d281be80c318e434e8d2c80bb00bc0f281eb19f900ce000822b108e1a843778035005e00cc6898d2b0a76015c0e34033800208ac423802f00c2015c02e80330d2e345a030c22b0abe000442386ef005e1ab467e8d231a3214ec0168619074e1f0439781a90f5e0a1c10580611976069c0dfc85f1a51018637780610001026e0178cfd005a157c30c83a70f821cbc3d7820b0a7606a4143820d197601863f88cda80bb157c017805722b61cd43df909b00661a7468a40338a76071a000c013012608ac42386a10dde00d417d802f0d4a32846548c9d1962326464281950aca186429d81df074e0f743e087bf194e1cbc39a87cd00ba32440398033014a026c0e28007000201840d487af192a0d241058581196a06fc0e1823f054e08f485b826d025e18cc1e78caf0a52106410d804719490a9e35286af18022fb436185ef070e44443b4863d0ec106fe1a48007032a06fc1638275054e3e842f942a78b4e169415341c5805e32640ef8565074e1f04397803300e61efc39a853b038a08f434b90b7196a0ae40bd8c94806700bc64c86ad191e00cc0d387af195e082c42fc6330bbd0176121805d038908ae350822b012632b2115c6a11aea1bbc01a8d81005e344469381dd108e00b411582fb0d5a1abc42f88690dc521fe2f3911090d31ab43578b01162a2c5c4cf91a3116603a43b58a830e3a061c8778a2490bf1a84377802f1a2235d469381dd108e1b848d78b10908f1a8409e8d75108e35b209ec093106900d609e8d3d1a760fbc09e8d3b1a7a00bc67f853b1a32077c2b285e50d3a1a5c2c88d411a861f043df872f0e6a00d415c8cdd19da437c3e382f70f7e1cd43e0872f1a7a00bc67f853b1a32077c64386a50d5a328401683b9162a014c3d781a903ee0d44058413d8c5a1a7434b8093027a095c137456f805e14ec29b8d14827b130425c843b005e1acc357857d0c2208f4423813d0ade32d464c8c91193a158429d805d03be356a2b7c56f0a7600b40f588690f7e217c39a83b91a4521a66c485910ac234ba42fc7bf0f8e1cd417b83b900a6333a2b7c02f19fa345468b81e50772423c84d413d805e34446ba8d271b06334c2b7805d195a0774073813c908f211c6ba83e507e2357c37e8cac908f38f437e883587ea3ce237ec06d20b91bbe37e805b098212e4377843a8fd746043b546fd8eba1bbe03c87fd097212fc81d86fd09050f4e1e987c8800b00e4002413d827a2c8a0d5c6390a8638d43f5859d0dde2f5c2e081aa90270104840480386120b923fbd061200a43623edc45309450b861e482e086530cd419482ae89c7003c866430789322da2012c307071900260c9854500720022009c02509c6004a3c4c34509e51dee04080ee8e0f1394730470388a61bde1ba8b8a873713941cd401380261bda2cac37721e10ab604082a883e316540f881db0559138619d84e08bf317e40b541f19ea6077c7c5402583e2009237bc49912590a8618682a08dcb0dc438346ab9d8a3a7a34fc3690b8d18961b3838a89c300bc11944d5820e057a1cfc5bf0c3d0e661a3912c85cb172c8028f4e8567112c4fc4025804a1b6c15984e0843b0b9410e8df88567247c4b68309071a1dac4008e671285009648f802506821382012c4e1123e0c244b2891f004a21a41c687690ed6400c40082b312e61b8c1b5839f09fa13d444390f112a90ace36a912d12d9009648f839912da0d1426a80250d3e25cc1b582b30c491a7e1cc86d512d900960ad802485670c0c184890311da09e415944d5923e0d1417d84d5061e240c1b28625870a1dac38e862489ab247c476894309aa3cca1f1c35f02dd0ace32e835905650b9617283e307da3eb2243c3471c8d0fce1a690271ccd0e7e356815309be40820a7d029029d0e761a3921a8737113428341f189c6004c487801307360e74278839f0876179406083f302a613740c3848710fe24ec1b481f087e7004c1cd839d09e210ec42f8345031205ec87f88d307e60d9c38e876b070a0c3445043f380260fca16cc2751025006e27784808027004c1e8801b011a0b62335c3e107ea0fac7ea45e389ee1312233c3d507be38121cfc4f11fdd0e661cf8f3707360e642f18d5708cd178e1cd83991d990b6616c839b0732178a312c1d31285178e2e88e0107b6380a2e8c3e507aa382a16cc3eb05b116662e88f4c8b1f0dcc37b455789b638fc82d453584ea3a12212c0ab08490e7e271839e89e70dac1c444e387320e6c201801b0026022a270c847005223b2233c5090a1640821cfc4f3126620d422684f31266136c1cd839f08ce141c27084e309ca24bc7f9893a8a27192408191ca89e720d43ab86e1126d121e35784f32041119e3d5871d05a2041c49643f383a624b216cc39b07320fc41f08fd28113) (ReplayFast.packedGroup 6 0xaf637980f085730dac153c34109b61bfa151c49918090a562478c04851b458c0e9422d8c12180c02b421f843e08b419e428985820af47b0423f9dd20afc76c422ba09a432a113c523061e09e429285190225086e8cc8f2c841b15142318226841716ac2be805683db0d1c79541e5a02e0e720e3c0471a1e0ecc2aa86be8027004c1e041c5802614aa0e1c013232506fe00991aa824b004c09241b7802619d20dac0130c1906ce0098e388357004c89e41a9802638920b9c01322a1059e00987bc8283004c8e3413d8026059a09dc013240904ae00985cc8227004c8a94111802617ea046c0130d11018e0098f1480bf004c8504057802614c2013c013004d00b62b280570a76079c016805f22b60bfc1518d8880bf159429d81e71b8901763189160806b00fc0db403380820eb2000c03300ba00d42c3800100be1a8c4e084c1097215c43ae405f8026067435984c10d6212e42aa812b212a10e201cc36b052a39a2019c05f00ba00d40008033022614ec01c8d451ab207a42b190c30f821efc39790851e22018c0a58ce119e2329401e8075011900e629d80391a8e158c08881eb1a6a328c2c98d4f0276163430c8d488277158c3e087bf207a42143ba806319be437c67741118ac614ec16990c31e8e328c3e087bf19be04f4842813a807314ec0f48111028205cc1698d71035600e429d86b10d5a1cbc0d482870cc6153c6b784191ad505ce29d86b109721ab425f8ca719661e5c86182870f821cbc84186630a9e1a44657847f196a17242368c50828307a4088853b028235c40b981ab8f823f743488d7282e70a24671813d028a33ca0a0c06b03d20a240888797050e444c2f886b10d5a33ac65b86630842153c674413d81ee00f422a4113805e130425c84b3097e34046828d0702d604f40898c98827b07b41694113805e17c420d8cb880670174000802f022633fc0178d010066052c64c411380ba0674095805f006a000409e8033022606ac30981730282358c30c8d5c828307a429981b321061cbc3e0907d1fba157c6588d8f0282160467c41b38c261ab410585df0b86361430c8d76835706740958033022607a4356850d0f821cbc0d98c5b0356420c2e4820b0bbe052c65741b38c5a0f4a0d5c14b1949044e6a28ca303d6044c3198d4d08323522089c03903561ab462d81731a9e157c08990791aa21f042a7872f1a9a172484141ab8c2605cc6a7855f0c2a044c6a6854f1aa104f60008d35002601743fe805f033a00d42c380010d6612e419986ad0d5e12fc0f491390f922c5458b8f430d162a0c35191190cea1ffc5778e671619017e09e803480bb00d4049883500ba00d4000802f0d5e017c58b86ad162a0cac19b86e116222c0426681b315de0ac4324918680bb1ab435786e3006a000401786af00be2c5c3568b1506560cdc580805d15de0ac43248b0d09a6461a02ec03500021abc02f8b1706d61ab458a83470a02017408181ab036a2bec13a82fd0f02347c1f983870a6e15943b485911ffe1f14382879d093d06d601a80010d5e017c58b86ad162a0ccc19b81b4836700d400086af00be2c5c3568b1506660cdc0d98afb036b0bc4345866515ca2c3a0d9c0350b0e000404986af00be2c5c1b586ad162a0d1c02e810304ea0bf43c08ca3070e19243b486a30eb219940a187a683571ab4000803500be00bc0498b15068e1abc58b84db144a0c246808ca31a3e14ec02b81c7030e0a5c541405d806a000401786af00be2c5c3568b1506560ccc19b82af15de0174324869105e22bec1b88b0105fa135c24340618dc2064202fc02f00c2017c6804061805e07a40f18cfc80bf07a40ef8d1e806b024c01a405380a617242df8b4280a72d142e18be6806b00d40298635000200bc19586ad066e017c6518c990d2a1a6c65a82b119660a2c0308579213a168c657854b194a11840d58bd880c332d40178c9919460ccc19b8c9d05e2076c7c1405f806a014c00086350d2a1a6c02f806107e200bc19b832b056206cc84981b503ce077468f817307a506d63568b13162a3e8c2df8d86836712fc25c847f005e0cdc19582b10366079c5778b0f051636442368d70836712fc25c847f036635546228d468367052c6a8846508c2337c6a281a78096412a030c02f0296340202fc02f02d618d434a805f0a9606cc2d185791ed201840f381dd1a3d018619b83330af20bc425f84b908fe1abc58b8b0f15f619c4740405f80be079c6a4405f8d3600bc19b832b0562069c6bd91b51ab9014e01a80930d5a1ac400080531152017c2a58d4100c2328469b846107d62f320d3c6ad1aa2069c7d1405f8d2a014c199833700be0674178819d1a6a48bc44a405f80261ac435986950d5a014c45484b9097e2ca4298847f0af2018402f922f15e1069e6a283eb194502c635986ad0a8e176204dc303052d01860178d3519fe0a2c6a0405d805e01746808d15051a336202ed08d05160a3c66f4053805e0cac19b869b056100d60008035036a32b201ac001006a352c840803d0292339a01ac0011f4a33d2019c59307a5001e01e816e800308ac000869d0add000600086ef0d4200d4423822b00ba00cc00382fb005e1a940298d890f821efc397873507720db434b8d17191a00b40d487af04ea3e343ad8143059d014e11586ef0d4200d4423800100ba001c02987c11b11))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa42f686a911d20d0413a82fd07161da43b5876f1d061d5438786f103ee230c227861f0b6e1afc11c8649014a0a4c0a380f0899312d41b184c90a3e144c4ba84e5089a12d41bd84cf1209147e490892908a62e2a264c4c912222514289c4df06ce114c28984a1099225343838e1f102e16dc37a889b07160d04471451388a60d9c5c58499129912e61bd837f11b2235c46e88cf104e12e42728453099f141c3d986f51fed12e626488d489172344416892110f2162449442c1807225a205bc10506161be2038c061068a01c426780b7129223c424589590a261bfa05bc0b70932238a0a7d05722f102de6ce84cf0a560da41b2888111f2124c2b1893c80e300e4030896911d2367449f40398072018405b8513068a01c41c540b780c2053c01c810b03361b8436c82c1016e0d9416c85631211053e03084b90db2042c18786e1029d12e617d803900c212e4289c36906d60d9444589790ba2241a25cc28d1291053e26d82fb033e066c0a78975121212e41b288cb059e19441aa85b723f1053e17d836b029e1e2414683550ed620044a287a5117902de0cd82c1016d0abe1aa82ae897346343d242ed8342066c8a040a98b820d9416740718ed61c7432c894880731b64085807105f612e41aa80a905da256446484e90606241c2af866500710bb6054810b00e20bec030819b0583136c8c391a30c921dac16082b48153042c03882fb09720d540308979119602a4877872510161b843d28974816f136c4ba889d016e0abe0d0819b0562144c15740b786aa232a038c10b00c214a40ce852f034201c4332868f061e12e4192835505de02dc4bc85fb119502a6054884c816f008c00c8135021612e41aa806103360bb44ac84e91192066c030810b05da0dac25c8355064a0674008819f003e147c05b8e4b220e05ec3b48e271ffe1b342f2824304ce236a28fc0a910910bb61b5834509b60bb2038c10b004600642af813900c20674008819b0a3e0d54304890712b225e4457867102423b5c77081dd011601c2304c10b029e18244ae414f86d6053a304c9091162048430486f901022132304c1071299147e08580230032157c09c80610c12004400c808b0a3e183448388af1b762122306c36b068a136c1c487691ffe1c1445b8ff91055147e4bc8909119621341b2851f22d9053e1a281a10336136c3a691a7029d1826085855f00c2256447d88bf09b60d947fc883e85db1d34176814e8abf0674187855f05e917ee26d821b1099143621983bf00010186030850d10c9018643680610bf6206408584b906aa1f7442945fb90321434432810b10a217ce04086a100220064045819d0342066c64b875f04e209bc0c4914b195a32640ef8c9c8a1b1264430431b8a1a0c6c71942c982aa0b22146c345051917c624c88368ba30dec0ce81a1025e1fea2e6c1812239164e1ab899c87c713348b442c98d5e0e0c817428989be0f8a11fc593051208fc771428985920a247a945939f260a24774457d8d96185c28345719e2e378c0ee8f528abf067400c8023034204d465f81388a6f201c405874b0dea1cc418e83868a6b241c3ee88b688ab0bf41c6429782b60622085c10b11c6042c36e8455052e061c36c894910c20ae44a6429788aa0c241a0810b0dba25244408837033a067c36c8f4f129a1da43fb829711aa15c447c45098d2e0be224fc6710a691156085891085b30da41b5888e82171b74290819d0022008c29781a10cc6045c29b855f03120b6422a837b0db2158c24f84d30216215447288f30cb213a438d814f1ffe0bec7868e688217004400c864f02162064045857d10a1127e247895888ab1b7429b855f03120b6422a849f068e193c42a88df0cb21424404449f8dba157c0c482d911e2127c43689070696202432c44558b2623c44368455120d164e2c991cb10a9164e2c991cb10ad164e184858d84ea38ca16cc8e110b2249424789150ac623dc28482d88ac706740d0837b025e1a2c17c455f8a6e004401181170a4214bc36e86630032061c2af8563124a20b4327808b113215f60408dae8ac7158c44588490afa1b644bc457d89da0da41848341033a067c81b829707721da448388db0ae30de45a545638ac61b64447856f86d614322b1c3690a1b1434733455f830e1b742af45378dba14dc08481870abf20a4470887511e20da426986d911e61fdc466853911de157c3ee88b48abf0d1c0ce826906b610dc7af85b706f21aec3b988de8a7316fc167410b910a1c743b5834b0612042c18d83848a6f041c08488548a63222c1bf88da8a570d2c37f450d90161bd481b450985fe0c0c47044b98022008c0d0819b1ed512d60a986ad06be40ba259c68d1a15127e47883091249119e19282ee88ab0bf4862442d8a7226cc2df89b487bb00a44fd40b98cd617442338e00802b005400580b887a741640bb43cf89b202ac32843c18d4e134c3a243b986d229d425a42f7885a40da151c4cb089a225a14ac2a3052a1b7460a4295980a2fcc0c3829505ee0efc24d8bfc85ef0a5428482f70db2305a17bcaa313ca24143fb8b8905ee0e9a14ac29518150e9e139843d023617948f642f781822744332848508fe433c07f817285a711740938482859f0d1c721838a858f0efc24842c386d640da06bc1ff0166035c74e414f868a053c3c442c1820627f2151c2a3181d) (ReplayFast.packedGroup 6 0x1852116c6dd17fe00862df8020844f11b489d910084173bac2368ef083fb07f4082810914bd07f652081071799071636e85d8837f16ac38941b7851e105a008c0110c1106d6008820a8367004411641ab8022089a0d4c0111651004e0088012834300440e2419d802206fa092c0110249066e00881b682e700440da4167802206ca0a0c011035504ee00881a8825700440b941138022059a088c0110281042e008813a811b004409540638022044a030c0110221015e008808c804f0044031401f8022015a00cc0270023042c030819b033a007c008801901161a843af410b854206740d0810b05e207f4149410b803e0674030819b03e21a6c373810b05260eec0fe42a1803e0674030819b0d2a07c2149c0110032018400f808b0ae107f6030830d060a23da0cfc13f02923b8a0c6c13f028e36ca038c68322f101860c6806111321bbc038406180c20636149882080c322bc438889906d220843ee889309ae0182038c9a9114d01861a3801f03360b3c1c585b70ed610dc73d835b10a100e66e480391f02077470d403983d6077c6ed40378dea468a011c36f200a3fda010c4d7059d007e010802304d200e445c8899105a00dc2f8852d0a420674008819b003e178405d85c9015a3904726863503be397201cc0390042008c030803704d217c41a38601031a0b641c5876b10021da40ce819f00e20a845a5837903fa14d2150c7dd119507f60a88fff200618040c682d9068e1a9c309823d0baa443474f82c50186159c3b085a70bea1f3c3ee81fc831b06740cf837f239d01c60b0887280c3008c0108039006e09a442688250fd6468a01cc6d7004500de01186d70be225e401080230be224941b58269233a23240ce819f0b8e1da401b86cd11162d2c04d8379120d00de01080230be224941b582691192171c3b48fff033a067c27286cb0bca00dc5a5826701be222a01bc021004617c44928269233a212411e82a30a61008e2f880231ad200dc01091b104e100de01083810d5e008c28080370319008e01085f10a52148429781a100461b8c0c5884300521abc1c0813d007206348d883608073008c2f886e30d5e00841c0803780c209c2011c5f10046249416086cd1116054c13885f100461b644bc89251092042c0108011003201c40458081061a0abc1c687790ed200dc48340238be21b6401186ef05b209c42f8803880e301c4458402384e220b449086d9125217c408580210a5a1484008819f0032008c00f80710542061c43c808b01020abc0a981c30ef2122c099811d0bb216fc6dc42af833a32742e081db03be328c3508cac854320b442c85f3055d01c62f888af11320dac01cc4d700710086010826e807300e416784c322d101860a9835b205d008636b826b0be2008449488dd12f2133c830876b0e3a200403084d722d20b3c32485b70cea059417686f8804317c4135819f033600844168925113201c41ad84d70542061c48d844d073602043d6870f193e03c2150c35b11322344416819f033621e406390d90e561c3c0408c9f01d501c62f8892510b20d4c26d882d033e066c29390eb01561c7487687ab0b6e0e6c11c891b06aa042a010c5f1004201c445788db0de625a426582a107351bce377888b018e0c3445940718be209ac26780710072135c8c382cf098719242db867502ca0bb40854071a3461dac400871d0be209ac261806180c20b4468681030c920bb403844c3899e0084135835b23461dc43c9876b100206840cd84d7230e0b3c32485b70cea059415b839b0de623a2010c5f100220064011801f1092209c83087710f26008442184e5099a141c22288310b42022c2614021904e212483087691ffe400c29685290a4214bc37784f1004220743308e9f023e179441f86ff819e446237cc8f31cce2532379ce67127d1bbe0c380388d9b0b040c389688d87113428146a589e23c4a344c5bf0cf7135c1b582ce8ceb067c0cd835b047119ae26682ce8be30a4c36e85f1108515c60ce819b0ae119a61a3809a8cc727c44f1855f13a9021689c808485d30ba4171833c8ca309fc76545598ab2332a319c4af077e3cfc3f987cb0901145e2e485168c3309a4816461586be406a306d0f901310b5616e82d5020117fe1b5830d0bfd182609290fe8a3f0efc89b41b7861e06da25bc4b70a3d087e017821e8bf70d0440145d185fe259a169c4f905a5138614a8a4a806b153401a432b865613822e0c02f193116d61b287d886730db4717417f867205fa089c3790225060e33d8182836f0de40db41b389ea06ca2c4c3671cdd158e6e385b4802706ac009455f86823922295c351229104ee187813a80f7036c03d44c982e2189a25cc2810c8d12d63568f1e86c70e0419e42fd8c2a0b3a0fcc2fd04ea07e2149c6dd0d5a12d41ae8293031640ba164c4e51c3d0a4e36e81910a260dfc1bd818106c61b6c16482930dba132425c88d085271b6c36e88ff059225bc01488e912360d0446b82fd070a1da47ff870512a212d41ae852d0a52184414984b122550b2625a835d0592144a28fc4bd085e11fa25ac011003e02ec25a448b86c623dc1bc837d0915144e36e818e896b1b740c8851304d61b7487d84b48a27004400c808b0dba06440c784b5030213ea115c3bf0455133e1b5836711b90a4e29685290a42067c297819b0dba246c4b088ff12de)) (q (ReplayFast.packedGroup 6 0x5dc43d86dd124e1b84491818710b60e441ca844f036d08b61c8839523e6136421241778dba05dc116895b091e252a116c1770db225ec0d1c4ed06ee05e60d180c102f227443968665102a0b341df820da24e48820bbc6d902ee13b4250892b06d214e4370897682ef1b640bb81510d4e083426b8096841b0da41a391ea82ef24ac0a88397072a08341bb88110e5244340bb90f10cca046c8728916844f1b844a3420d8782244a0f9c6832195079e2388ae483c3135c2df8746839316fc82d41b78b7e155a0d1c3bf074d06568d18912832705948568116822304440c240e38052285a04cc1ff064e09fc1198619008a006204bc395072e1d12048c0730ff101960ed8f5880b3132c1cd403588e211b4775403187ba2f3a002c091000a079c1c9869b0d420a842cd85750af215cc28c855d00b200d404c8f6f1fa23f34032846d22021e0c3c3903d0f4600c4797820d05da1df47db403180ca44043c287d121a2161c58c8e570062051c6fe4031834601940ca807d007e0ef40f990711f921cfc74385a52006090c018809701a219842fb409985421a8434d8005012201640a480358aea15e475b8ea91d82076c0f082bf1d4236bc1168035048e088472f4059800a079c35082a10b3615d42bc85190aba026402c877d01c63a946d381dd075e3a52071c0e31d5607846d840e381c601942368639057e098202cc099000a079c35082a10b3615d42bc809300b23a94071c14b1b45016603280e308c201641858eb91b4e440487c910a81c736a40f08eb280b3019407181e11b6201646d440e39d723acc02cc54100b102660a481e7013201942ae83930d361a84150859b0aea15cc28c80e30efa064c23691010f061e1c0a387a305da0ebc6e041938a3215d42cd86a10efa051c6ff40e3812601940a38dff1be6183488040998d42166c2ba857902923dc431c80991ec61bb40db82871e16051c01a8dd0813315e409f8edb028e204c6e84091800a1a842bc80911ea605247514091800a1a84150859b0aea02447588f9303b6078409f8f231be23ba401f90808123079c002869b0d42166c2ba85790ae615740c980651d5a3e4488080e30f0608fc8a1903d00d2026404880411f09064e0f3869b0ae6157415f80e380ca11b488087870f161e8c39e856d0a2a072431c85ed1f55018e0a48da4800b079c34d86a10542166c2ba85790aba001407180650326018c0f082bf045a0bd486f82271bdd09863fa910080c7064c0f380e3000a1a6c35082a10b36018c6f18f9103ba14fc78b8783207a442c1d78f8480c7064c071800503ce1a84150859b0aea15e42b9857721be0bd411681bd00c5064e07180050d420a842ba8f930b3615d42bc81e1032637c2071c0050d42166c2ba85791ea6038c0c9d0df05ea08fc116406388da018a071c14b1b9d018e86f803d090a41c41308b9a800b079c1c9869b0d420a842cd85750af215cc28c855d01260bc41b08063058200147b78dd11e1611b40c94005860a052c6de8ddf051611b431c8543000a19dc6e987ed00961f9416c865280c715cc2bc859b05421a840f3809305e20d8400085970a322c6415791bb00c60a6c1558219045a09bc182823d1a3a392c19e82531cfa038c6e843619eda052c6ee42f18b36024c0f3869b0542157417881db03c20d8415f822d00c601941138dca80c71a842cb85230a321494157829b00c609ba1b0c2a105e207840ed859b012615d42b98dcd1c42326c01586171c310bc62cd809303ce000434d86a10542165c2ba85730a3215741788b19055e46ec14d82ab04320d846a98fcf1bfe396419e826f047a094c0718e8886c3079c2ae85190ae615d42cd82a10d421a6c04982f1055e326c1b08fc91f9a185c7e3436183ce019488087870f461e0c3f2846d050e0654350859b0ae6157431c8e350ce60d841d78fb486c3079c1c9859b0d4215742f391110a7a0ebc7d942f185e237fc0ee8f3085e301941c9910108da1e0c3c3903d0f460bb46e08f2f22160ec479242ed832a07746fd8dfd0c72150c43f8672832718e429f81930a861e0c3c391110f4641aa16cc461226a374a160cde102963dc2157c0491509079e2bb857905421a8416082af05b20bc47b281e71e1e0bb42b98f7919363ddc30b8f7485b30bc42bb857905421a8416082af05da15cc16c81e103ba3c9c64d8fbd0c2e3ee2178c5770af20a8435082c1055e0bb42b98e111bea37540ed8dc31936383c30b8e0a855f0abc6f342ed85821a6c35082a10b3615d42bc857705da3d946ea8f7b1efa3a9c0f38c531e1e0ebc7b942ed8aee0a8435082c105da07840a48daa85db37d40a38eb485b33efc0f08e108583166c04942af9f0e07847ab42a38ee21e4c3b48fff06d61394266857d0cd50a862cd85750ae60a8c58882a1162e45e42648a828543166c1518b110896166c1518b1116020a8458a8763068e140a151c59b0dba2c542df8b150db22c5c33d8b0085431b742cd86d5162e2c4427282a305421dc2151c2a30b361b5458b836b0b0e1a6c22586210b6e18541c5834514490a8e2cd86d5162e1b7458884e50fbe0a863c99116845b166c2cb85750ae62ff41168c0122f22a7c68586d50db22e0c5ff8bfb0b1e2772116c5970b362ff45f685870d820dac34d822d17f61b8c272844b0996128c88b83450f5a291c3788293a46a) (ReplayFast.packedGroup 6 0x44b41fd44178fba2dc219dc6530fce0cea189c6b120c50806004820105461b64370831306d60da45664313868e0e2c3b588010ed23ffc26b912d059e45a44ab8c7b159216ec2e28e9f221a026c2b386390cee1e8c19d4201840207fc189826918110c4e1518201001208b40c391b1082e0b34189441794da1a245384097812e1e7a19dc0970f41080615186e10675049610081248677002419d82a287f71f745b6433b867608b41fd81b7174d0fee3ab822c867708b41fd833b15922e9c3fb86d918f50cee1a386d922d60cea1fdc22d068e1b640c38a6d146e16cc53843238b7e3d52189c75718f50aa62f685bf089e046430f831706264032004c2a30dc200220e2c1f70a5503160418f8e801300241168a550eae30ca061d02b0ba9002615186e1184e0a8c116831b18660c8c55686d9186e113c0048b5502c202b43ff880720061c3c330814301e1002600480811605002606b8c33155a1b6461b83770b7e13b4227880d0bca105c27882a90182030c062843d087e0f0c206841100120fec70a85510389002604b8aad06ee16fc276844f101a17ac2f384d702a21a9c2128bc5069a399c80487ff100e161c7ff87650f22102c886863b08ae108c215800902d5109655681530216067409b8bef023a3bcc2318e90882f307424d8c26864730cc556822d1722295c36c8c368637061c151c2a3045a31d4618802917b60c2418d8c6085473194116919505461134191433ba0c2468c5d543238dae0d1c266850306c105fe1bd873902fe0494260833b0cdd0a8e116832305450e461818e54854731948ca82a30fba08b217ec30d06122bc2151d195045a31940c782a3068e133417e8425068e44b41c8880b0dea0e341868b2685fb0d1c8d8917316da2d24804836505fa0462151c347099a0a8c20b84258a0631ea20bc4cd0b7e0e4416783dd86ce2eaa151c2a3068e13342df900b059e17941b3836522f21a145c243c1a3621b8a0bfc12502fe0ef6209866e8777132c35b43b1a3a61de409c43a7986e2e443818c32872f0c0c8bb439584f238da1c9c5e520150dce04081a51b7d0d8624c8c66855b031c1b982ac864712642298c6285471264631428b95962ea452b8c788483023404c422da146283436e82411326428c506822d1422428c50689ef05161b64509428b85460a2a162c347099a140a151c71d2212280a120c4c9141a1b6450984ed0546270c1628a0f1d7e20543c982411422445c19142c586c2090604b8a130546270c27683770d52054441e89ef234644541a387690ed6400c7ff85d50d921b2c2b382410bde0b14375863d09ae407c908853d22221fb433b43618db62842162c3770d5205448018fff058a1d8218cc6490d450a8e50983190546284426483238dba2832151c37713a627bc1a0838b0ed6200411e883d0546283489686e1141d0a8e04b84ed06ee0d041c587691ffe1b2c364856707c619ac151864b0c9a1eda18cca13099228341b084ed13de468c1a3809b0ed227841bc827906320c8a1c8c2a323450d8636e8a1086330c3c4f0802313dd08b60c38980812f025c0ad822c85e30d1490d42d98a9606ca123c6870cfa007a113c5d70d7d06de1b38dec813f027c00c41778ed23ffc106409782ee025c433891d108a250416c896b0daa25c41b581b711d60d04184810907220e5c1ca86db0712258c3b5878f0a22089c2278469048e108a16cc177012e250401488eb05830c2418d424389d239520fcc4f9004e06120cad02303f1053e0a78d08812f065417883610486089c24c82d909ca1aa41b586db128e0b043ed85070632025a0f0c5c703c21da21b7c217225508361df86cb0d921794332820c86c3126441c42f185e212644a742f1832a1b541214097812e1eaa176c5490a8e1852121c499129506560ca8499129e1264489819509320bb436b8243128d0bb624c894f05821b5c4a342d98932244a0cac49905b2133427285070f661bd40ca42d9889a20e2160c45310710a86843816084c31174093810d218d08b60bb8190844f05dc26584d11281078613888c4838f0d7c26f81c70512012c87083b30aa218520dbc177005221120bbc1b7122606dc0bb849b121906de0f081b7044d07860db817709361b8449a41b7845a06dc276815103c21b7413041e1872e0e540f0426182ee24e424d894a845b08b412186dd0db225ea123c5b70c921852121c391072a090a116c177045906de36e81b6845b111c2278832836f091c11681b704c1091e11681b702ee0e441ca85bf09ae0d1c89688070f22108c223818710b908b60bb8391072a21f422386dd048622320dbc22d02ee0a840db86dd048d0a862238832836f0e441ca81b6848f08b44254243868e135c150417782ee091c12186dd111a09860c3886e84871b741238243068a1b644bd836b07161dac38e8659129508b6227822c848f091c13082c104860b361b58dec8583098436c824302ee22444a78d9d11ea1964247871d12be1dac1ce838d12160bec14dc279158d098612386d904c20a6c16086e110d50b06121834707220e5422782a18b7e38fc896429b848605dc0c3889106d61b8429c888885171dac8d14287877e12448d2827308b61174314916502820ea4089426182ee136c2698863030e220a123c83902ee207c0c3881b04861b64427836b051a0c344114243905e))) (q (q (ReplayFast.packedGroup 6 0x68624c8a0a822309e417c4101a3ce080a002c501031e001413081010222059405980b50226105a02fc10f06b6054c03983c500be162c152808d047104461ad81110a02063c0028101063609840d0818f065206b408941a189f20d6c0b784af090612042588185065a0cbc05182e107960682170c35b035a116434982b6822314040c7800504c2043c0898110854b00bc48c41118a02063c27c8101000a0984087811106360d6c0c2832f079a0ecc22b81a105c20f2c24083d9054a405222bc0a3042e105412343cd865e06bc8d9826f04610c6e26f889b0b9e175c1238aaf04a20a24087865d0d5a098427c81530636085c1e68577033a017c35185cd014504062808005031e0984096817d02f60a4c080835b000e05bc2588453035a0ca637191bf066a266c1944453825a009c02f80a2800f043c00342938166114a080c4df1136173c2eb8247155e094432e86ad02a60a24087819d00be028c88e91270aee1a8a003c12d024e0a4a002c501031e001c08080050a021b8c14384568693044c22e8348882f13e40c2832d1d9600641e58272800f001400343bda0be00f420342038b36167c00f40078a02063c0bd8417016a04bc080917d06b61b8c0038203077a05ba1f1c311012637ac32b43bd816a12b4174c62d053b024c27d42038a02063c371920b02f604bc86f80490d02140437184fb0c6a18b421e8311244e1604351829d0c920f8c599400789f20efc31980070c150016280818f000a13e41ad831b07960f2423182d309060ef422d82510c2a196c00f80b504060ba414444638cfa1a441dd40058a02063c093812d077a0fec0be812f020213e40e386db06b6054c2319019050a479c24e8499189a31bc203800505da007a231c3bf08af127424c8c4c82230dfc088443786060c245df431b890a4064348868707750bde1638000820314040c78101086e0bdc02c831b0f523ffc2728375041a1c8a20bc12d024e017c20b4453816a009a21bc50124161b8a215c45b0905105e093835b004e045c059816f0962028a080c501031e0d6c36d8101025e049c096817d02f60ef405a83fb051201248a685d70b9e091c20b842584de13ea20bc4df0d5a14040c784f902a607fc25a80f50a4a116c88784c5096e099a080c6db0a02063c87f826f082e1ce41968273077e040404980b509f504061e583bd0116117427d81650201105e36d8501031e43fc13784df09f20d6c0a9842508b6117408980b50512064c0248203229a175c20b44258d5a10cc24044178762007a1fdc0b507bb00f414443bd822e006405982888777094430a43b18d0e0f2424243498866124217bc2f706910e9e22d864681a302cc06842e1955e0e9c34385fd05c10e9e04680130b3a12321cdc567068e465c80f87db0c721fba18dc4cb172a2dfc18d8b8e8693132c24c834917b10bde265836b05ee0e6a1b0c1ff04d208c21a4c3470d850c6e733903907350bf61df840685d3012411c42c985fe1632149c02700be0ef2109c0890626018412f40f9802e002c08b401d803a03e43dc40fd8dba002203fc0090dba01fc36d800881a302d400c40a78b0e1a6c149407f859208b407e8b6b18e60c6c63b844f186208b40c7802917b60d24184838d0ede1bc4387876b0f1e1d240b880ad0b86109c89480c501da03c42c480a70426187c310854500fe03442f587090b210b2611680fd232a0c6c22682c916da0eec63d42c9843e2dc402c87b30dea0e341868ada843f0d0c22984cb015a170c1649117094a10a43ca86f50e9e087a164c3430f561ecc3a486f5043f04e418e85c6827302b42e1821481fb06440c78139186208b40148009043e31cc227801101f904e6004821f045a063c8ca84df02a60b2409c801186ba0dfc0a981ff06261ab406b80df21fe004417480b504ce071c144817300920bb432d85d70ab504e622680fd82a607fc1bf84b501be43fc07e813922e2190403a861504ba08a418882fd04210b261bf81ff06ba1ab444d858b0bae173c00f837f03fe037c87f81730fc60ec2128c5d70b9e007a10fc009045a09bc10f8c3118e62e940148bdb06ce0c2481b876f0de2113c18d8c770bda187c2db86150d3a071c6308f850212108475681651c9d087e0c7831b074e08b4004844d09be054c1ae8251082e0fec1bd830f04f2197410f889a84a3094411682c9175601643d986f5071a0c3457342c987ba002426f889b0b6e0b241b0421f843e0ac21d3c22d00121b541d343fb84a2113463d8bdd09ca0d0426584a287bb0f741fd903687bb0f745ef441798f6302c7fb87710f2601621fdc76909323ffc3838c6687bb132c37b43a789960e9a18dc6d500110a8e262864508bd0a2e80291a284a30dac1ee41d7899a141c81c81608013002461a831b15960da411682a305161b6463e81d716de171c3b7870f164a44a422786e118f1075e004822d09da008c606837905460da46f68a6f02a60d6c0ff8b2501020c341c688b30ed21dbc060872716961c3c1348251039631e422780f1014a267421e8497225e075c6fb428b8db231f4370828a863700241168c3505460c6c5378ded06d61b6463e420189da0da401084d7068e0b3c8b4838b0b8a16ec3b48fff1cd23a7c2b38639012d0026116800904020a8c36c84170dc20fea04bc5f50fa2025a1fdc36b068e08b41c5876b1002) (ReplayFast.packedGroup 6 0x114144404d80760f72016c04d077e00b4305827d0142346c13b40a1877e09f490e860a805b14040c7804d005a140405080db01aa0efc27a81910f9606041ab8261033a12040f890e5027612bc348857f02dd028602683bf099d0136280818f005a01340a780db01aa028401680050a0206443e580d306ae137c0ce81f10cba3b240b7414f805a0134050814f01a60286016852708f6058c05083cb009a140421a80710dc60d6406a82b3000a06440c0826109be067409d816f21ae01142fc86568143058c280802d0796013455784f50142376468481910cba0d641968615031644ac0678167082614940ce90ba831742f40da4163805a01343e58162809b024c026416388ee0f2423d8155005a149c28082b301421b540c8865d155e13d426f8615091a059c17685530502195a050c5010dc60a74038403f869e058a016c02d000a14040c58191031e00fc1af84f5029e1f2c0c08481097a11640508438829f1b6c267403f8a02063c01684f5007e406413e86e30d06053c11f90af063509f62d0827d0c1508fe27a8683223d08261ce89ac807f00b406986d7000a00fc060843683e31a5c242403f805a14040c7852709ea10ec826848102fa023c22681d5007e195a0eac697224d034e280818f0dc61a0c26787cb029d00b6293847b005a0cc421a83bf000200142808191031e1f2c0c080d30db6137c1af82b3086611d422c917f0b5e185434e869b2162024c0ea823f15fd034e01684350a02063c03880c10a5100b61f183bf08f6149c27a800508d610fc208802d0db6034c31b85e10aa608240f88656841313d41f1843f082200b436d80050a4e11ac23d83bf0a02063c03880d30c6e178428e85b70996104c10480cf0316000417d82d3067e0fb41df87230d020e247a287710f2616f428340d38d421a5434d809301a60fb6226808e805b001427a83e3087e10442098209095a033c280818f00e206440c583bf000211ec29382b30dc60d7c0e3842d0d7e177428e82ed0aa605ac16980931f3a3e247ac8de91f2a0fb401642d38d2e1494169817d22bd10b632a865b02cd0f8e1df847b0a4e10b431483e2885b0efc280819103160f2423d852709ea0acc14e86d509be184424685ab08ee185434e8093094e195a14ec3bf056610bc2808191031e062c000852709ea00143718d0908ee13140b6829d0bbe10b47cf4529800a0efc21bc08f089a1c8c2658503086e132c28190430e22020c0568b628a4f001413545258d2e120a281d0c90a0507460ff81d0830b11640c245238b7e2822140c28102d5086602083b2835f08640d790b28a2b03440b28eca89770efc25d83bf09ea47bc28a904d091914862258a1c88a716ac2b986230c210a067ac81df1f3907460e581d11f520cf2120c1491b59074614081cd0481061635785e280cb1ce409381f90826114a01fc4f921ea061401f812d03a246a201fc4f921ea06148c18441007e05ac0328f8889ef13dc59b451f882244aa28ac3bf0fe5144606881650a0b04a432844cf89ea10f421d9127082215ec84f4237952a08da266cf9507d637a2264c0411345130e0b584c303d2076c7bf44c39f86077c7b34063a286052c03144b78a321412253cdeb0bf21a542a6880f0909075606d83b103aa37ac2d1854d0bf1128e0ab9050802b0054891448d8b621842245c3cb090911a611b85530461118e000833c8263072c098913288b312fc736833c848f091c32191e688af0fd41f48e02884b317c03e83bf0c15105e07c9046880f31043ab8c4287f71004020840887b30d941b389ba84fb3d0413e43ab875615542b143cd877e46921e3c36b06ca2a9a143c68d029d08d61d7823484fb0efc27a8287004e035413e43638082419a1aec157094d0ca674d8238844f0d7432d8226800b00148d0425186ba166c34d82510d7d0c6e7f691790226180c0d983a90406100216cc4090806152c1d941ad8d5e07fc1b14101877e48848ff82d9081100160028100814701bc8234005800a028c341831b0a0206b425790cb011d06b61ad81ad02dd028e2808101035a001408080a306361b5c78c835b02de41940bd809308490c6e34184f70a020c6c23b818f0d5e054c8bc842f20a90c6e34184f708fe063c141c17b2099028e28083bf031e1a0c27b83830145040600286830a02053c0c740a3825e0a4c169835b02a611fc89384af02de05ec229810f20320ef4142810080e70a0c7654007826204a400c4005800a0684002800700e6028c313429b8d0e118a051c1c70636132c1b584e5011e05dc36d836b0146112c14d87c28637137c44d8aaf0bae173c0478251048e166c1e28407090a0fec220429b8bca1b6c1b58153014617b414d81ff21fe037c1bf8127025a099c25a8011050a1494887429b86d640dc4dc40a3a06e275a039c0050cf1001e0028007011d017e187829a800f001428081a1031e01cc00380050cf2028c280805f0dc616848d1876b1002465c32482e186221a8a02fc0050cf20dac27282e10145001e00280a30cf2017c18d800680bf001405186790a02017c18dc36b09ca0b863328a7281471264504400781460a4c1ad8007227e05ba051c2d309f20d6c0c28485042e0b8419783c701a205bc051819c80e704bc28f405f84c20d6c0c0817b090a0b8403980d102de017c37142e1895e1dda0d6c293031d)) (q (ReplayFast.packedGroup 6 0xf7633f84b8877b13c426241778b9202b40bb816083c30dac0f0419b800a27c40cd89b081c700140714029800a00a2113c227003d0e9e1ad8153074d02360ff83790626018404643a781ae1804046c26903fe0de41898395039a0f7404682328737032c03f439780d204d21cac269206509f613e8105820a042452941ab89fe06aa1c8c8011b3d0df66cf8c428263362c098432386f60c8a0d7c0051701064e01781ae822b064c08a434982aa0d221b0c3bd022d023e2e4808e832b06547354359823604020c5c0cf03164132193c5bf16b50c1e780846f1fc10b0e1b3836b14750ade3828ffb08a90ace621812317e90ac60408de8854b08ec87f429d8a3a146434742798ed24552088c3b10b45016e1c190f509ee1a34097805b022109966fb8df907ce37ca123cb7507e62d9210fc69522f104a610f84570251087e1f283ef07e23812106ce1307be382a104c077026906360c68e8d02863692098cdc7026106ee13a81ba840b0c9c23341fb95e609d457e41f79762304c0de8b2c83b345d411541d78c7e0e9a0e8c1f7053a403c0ec41b1860606c20ddc309204a40da022c35f09be39cc02241b186d61ed20d5c37d0da5066620785e90b7207ec2d44197832e06643b041a186a240220cdc5c902c2455c4034091812210fa0b3c43f087a104c1e1819c82631f4c11c41299fae0fac7094125861e0e52065c121023e2a7204cc26906f60d6c0aa81ff0131015e1aa815506f60c3c13c8e5f0da20ac48f391e5054a015c06540d9a2aa2b82006c00d001602d405040cb824a032a04cc0990626174c046806111f903262518116813309a40ff837b06b6054c30c832b0166074419e825d01b20262002c493000a01fa053c68b06f2054c1ab830f035609e455783610262187400f8129033642ec0d880190562081415240598376099a026c369072d0076026808a800b189c00e8059000a1b5c27c90ff0966342c06f8479010a09c4132408f8b8630fa02cc627003a00140eb8059089611340478521056626cc06f906d09ca0d0c8f789e50bca0e42047c62700b21134915808e80b3075c02c80a7060e068410f82b6814f075c26584e506d6141c3d986f50b8e10a40eb84cb09ca141c3d986f50f561c7402c801d019247cc7fb800509ca141c3d986f50192059c235823d0f8621043d5880104120b0c3d686f10cca138459e865d071a029c451420986d613947fb820c82cf3fdc51540c989ca141c3d986f5000a3fdc4d640598db6059c0eb80050c4e0074836805901921f7460c83650411032602c8627000a48ac064405983ae132c35b816703ae01643d986f50f56200426588410f860dac272801d0c4e0014836823d08d648ac106839d093a2d82106c39b169d059e0eb8627003a1b6c002906d02ce26dc50f89e90b921c620b3d1050996139428387ab0f66200437a816709e6058418189e683af075c123917d003a189c0eb83e3041a02b426580590f561eb43c7870f0de244a42128b06841b0f8c26589f713e613942e185070f561e3c83689db0dca0dc42f287b10cca037c89589ed081a12f421183a3219627aa0ebc62703ae1114226922b13d5075e36d83e3041a13940eb8358841b310c4fb80ad041910a6313906d003902be1a19031063a02ba183c005060d10962e1842901da187c20680c10bca44aa1eec02f03a10d86187877e842707fc1b08fa908d200bc10943d38b861c521e3c5c9190502be7a680af1da50836265820c864704bc282813a82af055c7e542ab89ae0c8a0c5ce9703150a9615582a480df0dc403742e385c64122169c369078d06ae1bc81aa82ef0d0c29b410186d20f4a037c121093d00b606086fe803b01bc00e844d088a04040bb86db000a27fc4df802d135d05de03782b3003901be00e844d020205dc03783dd1322139c0bc844d034105de225844d245605dc36a82d282ef112c2268005138e26cc18d8521053a13940bb43eda3de12ec2bd822a87bb0d9c1b58369152d0c6e1b3836b13950b4e0028a1b138e00b44d942a181820dba080c01d0202111479041018c4e48ac150406f89ea0efc80c868321ca449c1159221020201bc30182031e950b1627a914685430074123c44d089627ca0a7c68b048d00b61b382a0803b189c00e846b029e001416284cb06360f7401682bb05a60fb41b584e50f862104283903907350fb63ee8b3a85a726ac16989ca8637132c4e48b39043e1adc5d986d7176d0b160a7831b07ba0b141b3800507da1f7418343ed854226da18dc14f000a00741ee802d00be132c2818f5a856f126463741b5856e16dc8a7414f803a132c0a78b95000a26f459a81b5041b075c0b085c9094a1bea0a7c01d099600141ee814f09ca0dd428387a90f5a3ffc387820d0636075c1f1c00509322d4a18dc9f516b60c6c61143dd805a0a1e097828686b31264616414f829e27da00ec6ad0a020014016837b025e43d40c8801d0db609b487e8de886630c0c3c4431b815a0312169c4e503ad0a862e4866a853b0d9c2e342818c720cea13ec107178508fe1a382a084131b5c5be8c19068602b418183850ede1c3c07880c5084906e65bd85bf16f906d60568b3482cf08244da4163955e197c00f414f98862e5c7688b5c81a7013486940a1833a0a2200ec4df06be055427a804d21ae044c144835d08220072022c1b90092) (ReplayFast.packedGroup 6 0x6ee2a1849f0aae13f429041b5889615042b685772026124c1a0864f0375066e22583090a8105b622585410ada05b422b418b889615042b684570db605b62b78492815313e424040a1801a3cf40c881f902d200342eb90b9058e00041a44087889e17b41cf40658af2154a02fc0ab015a13ca02dc57b00b6129c00685370582159a02dc00d0a6e15ec18483410daa11d41b5856700b643fc2c683870ed23ffc2f486db21ca15f43328e8a80b7003429b812f0b1e09d408d8567021215ec36a847506d60d0418490370b5e1dac3b687550e2e0a440a681dd0971003602f86d500ca003402f805b053600a42c7857d094e149c05484d30acd019636b805e801b017c36b800d01aa036c032819104c20344050406580be46c402d829b00520f64043857c801b00a42be819100be46c4014858d00b6163c1b68d0907060a6c1498065001a021e01084a680bf017c87f819120da04b4014857b08ea163c18185a90d5201ec04380a50526149c1a1816d0afa0e242e1876b0e92085418f832104e216d20b6c05f005206442bd906d0b1e0c0c2d490ff025a01ec04382930a4e05b436d84a682db0d0c3f58388810f00a41ab816f0512131c071834707121dac40086bb02c216dc2d986190a4d01ee0b286070339017e0148191031616342bd8aaf00be137c144865d113602942db85890a4e0eec1178293079207c415a405f8b1a062c2b3857b06ae017c2c7831b01c60e741a384d30ed6200435d808702de02940cd826100be034491385b300f648ac049408781c6159c269857b068e017c2c7839d0ed6200435d83030ede1d0c2c6816d0b6608fc9158527089a12e40da81bd010e24c20c5c05f0b1e15ec181831b08ea163427c81550b461394130810f022617ac35684df0db6226c2be85ed071a1da47ff86c70cca062c26284130032009c1e582c48bd7159c02f858f01c60e741a384d30ed6200435d85b30ace48ac2f4c49b0899168e02f858f0af60c0c18d828d0acd14fe0558a5289fb02b42e491e303890a6e2bd829b0dae14fa14dc0290a6201c42d185e5069a340a128c29b09be13f487283bf024e0a4c80c828904a20d82167c48f0aad06d61aa9169059e19240da45e79dda050c6fb404f82d6013c8798dd6841b08341f883ef07b638320f6c34703d9083610683f507c23f7a01ac0351f81178e236846f1e05173e19291f683db45ac0f6457d8afa173c36e8a1a8bc30dac78245cf8b9e26542be85e1030e26122f0c9f30bc21dac38e8659140d17862be85e1234627ca2e7c5cf13e5175e22e81168b9f175c50d85cf0582281a2ebc6dd0af9173e04d85d7061e173c08d811f045a1a2c89b91330efe1f222ebc9e50afa175c2f0c6d91439175e2be86dd143619a44f945cf93e6173c50e866120061da42be86dd2346286a2e7c6d90af9173661181c914a108d66e3823481b317342e786dd01b213cc16689b481b3173c36e8b6f030e2a442ca90030ed203622e7c0290a4d17361b580210a1f1734547850f16b2061c27986d916f61b745bc834706d620145b345cd96b22db41b490f120061da48aa8ade89e713cc37084f3145a173451a86dd14660dac0108a308b9b1b64279405983ea0c7c02c438f81e20e3c0ae45c7889e43da1e3c3c7029605246d043c79b6a051c74741b98372170c1e343d387a628c22dec11f02422a8a2bcc57f0af20b240d745b98aee126c2ae45b38afa16fc25345b185561c046cf457589d2387a180c54106de12cc18085768a5f127c0de857483f70d1c722409b8a5e1b64297809b153607ec0c38a4283f72fa45e4836b17ae0a341868af4800b00140fd41f7800a07da018c005006116be00286628b57001463f45a9800a2eb2124c0050491169e00291908b4700148204591800a23022c7c00513c5163600289c48aff00145d7457d800a28522bdc00513e115e60028b868aef00145fd4575800a2fc22b9c005182115c60028c128adb00146234567800a28122b1c005157d15760028c028aaf00146144553800a2e8a2a6c00518d5152e0028c6c8a9300146274545800a31d22a1c005187515060028c1e8a7f001461c453d800a239a29cc005168114de00289d48a6b00145ea4531800a2f1a297c00517c114b60028be28a5300145f24527800a26c2292c00516e914860028b568a1f00145b94507800a2d92282c00515e5140e0028ae88a03001456e44ff800a2bf227bc005160913d60028b2a89e7001451744e7800a2982272c0051305132e0028b2c8977001458d44b9800a2692259c0051621129e0028a16893f00145c9449d800a31a224cc00515a1124e0028c56891b001461e4479800a320223ac005143111a60028bb088cf00145bb4459800a315222bc00518b1113600289fa889700145e7436f800a2e72145c00516bd026e002844b17d20ddc5f0809b17ba43c436e8be705162f2204dc00508962fa42768be117921b745f3834701362ef4345828b0baa1984060811b06de17942ff8af48517112c1458be88897001436c8be082f313b40bc4439887211140ef8eef08de3eea222cf6508de3b6a21cc50f1e4d02362e98fa9011910de0ff8f1b205910a62a390e2884b0024091848f1555103e35886b3003d0256192809487cf00141f342a18bca0a8212cc00517ca096464043e78ece2d02123c005048e2d021f1c00520e9)))) (q (q (q (ReplayFast.packedGroup 6 0x123c2b340f38c260782071c4ed0045034e73f817b1dc502ee05d86db015102ee86d85730932038c29680bb0152174436b8478818b19c456783150bc102ee00685448153063c00e807f091e1272050c40f0279027604e85bf134d027656f85c9165d00962a180710a8a009424c807386d201ca012c09d0782009204ec57f013a016c24c409d8a860d9c038854500e743c4801827880e300340c740258a4a150c01284a680b7003403f848f0a990166006807e804b0d0c05680290fba14b427a8309004a06943b587490eaa083c18f829102121532021c19f1d1a0514756402784fa041451f400f887a05ec8d2400d801a1b6c00e400d803a1b5c915800f00b60034013837f21fe037c836920b0c02046c0b6808301260c441248da7008614c4084855680870f8c2d483850ed21dac3ac87490b72126c02c854d0a56141a013c01d0dae48ac0c8805b001a009c021816d00e6020c1ad8071086a43d404e8739065e04c405080930622092413240a188a618ac11b409d804e00749158043001a016c0c886d702da01cc0388293086a0ba2038c4af092205ec3f94043803a009c36b922b001e064402d800d09f205540b6807306b601940b78323075a0a4c059804300e20d74262801908b60f2c0a0859d013901c625e842f0921010e0c8800f06b605bc19984c100e1009e00e922b008600040134071801e064427c80650526055c09d4043801a007436b922b02da010c24d85348087003400e86d7245605b4021800d00b6007436b922b02da028418483410106131c258803b09f2112424d85530a9639148c39061208601c432487690ede0304062878d21ea110c210855d076a09d41fb83390b0e199417040a1801a007436b922b02da126c2ab403b8076127c1ba848c80e706ec050803b86d60d9c2344027803a1b5c915805b001a13e40aa803b098a009c039812f02da06ec2d380a1814214b40d7853509fa14e2050c1bb06120282039c05b003a1b5c915800d015202940b681bb00e60312054c19100b6007436b922b001e00340b783250e7203040b68083037601cc22480ee804f104c007819106b601940b7802701520f2c2188515065a07e204ec093037901ce1f180718e1e1dbc386880107160dac12c403b83220074915845d097a003c067921f022611dc01d806586b63cea01dc26b0126063200ec03b003a1b8c78c829b001a0a1c2d3806500e241843b5880100e614d424d803080e70c241f98d9f093901c624980438936153201dc191003a1b8c03886031e320a6c3418383001e003427c846b07a20efc87281f32032449c0979185095e06cc10185a700ca14cc01d833f06b60e2c2ef85ab04da1dac7d38f991eba20041db83e703be074201dc12f070605540c2816f05260b6a00ec00f0322003427c81550d5a0d7c144801d06fe43fc83681270526071c02183bf20320a1419e861d013a080c05d803b05f9010e00e90ff025a016c00781910512448c006906d038e0a4c09380df06fe029436a84df06be1ab427c81550086447c23b84c5082210bc21686150b6e177428e82ed050a04a419e844b0a8215b422b857708b20a2c0fa83410b5213443548275089e12a2021c01d21fe04b400781910512448c00680df06fe0d7c35684f908fa1a5c173843d0496018a00ec01d079205a200ec00f03220a241af86ad001a13e40aa807300860efc12890190d7209b400e812f02fa05ec142833d01e60b6c28f401d803a0632039c00f03220a2426f84f9024e055c03980550822089a021c0430322003c1448111099e0f2c06980d104da018a088c00f03220a2406d817b22460344136818c8087003c0c882890d3a1854822804301b605ec891818c8087003487a8310801f003c1bd800d0622010a050c1bb07c60e143b58749093615342a981c50a0d010e088800f06fe0dec050847b00b6003407c804322260cbc1928103032a09bc36d8180832b09246f1808306010606124826b026206d404182648223003c0218383032205f40c086e305da04420c0c05b001a03e40219113001e0dec1bf819106220924157818102ca073c31885cf04d50286007817d001e13e424081812099010e007800d09f20efc0be8481090a117434a8360801f064427c80a1007a012c00783bf24560bf480c859f04061a6c34a90e500861b8c0d9821e808713e40df400f801e003402186d70315010e02d800f0142010c01e800d0206112c2a0856d0336116416084930daa115c22781d5032a030406f843502f6410c1b785ed1dfd065600681910336112c2a0805b0582124c0ea84d1071a1dac3c784df0682000427c815521ea1ce4108857708ee1a740ca84c50c2a1184206873283ab016c27c81d702f610ec0ea821083af07c42f3416989f2089414183b0801f0284025803d02520f4402d800f0142010c025803d001a064434d816907923ff40ee8615086a087c371416980b61a543508485025e05a20dfc17b037e18520b4c083049237d41ea8df2801f0284025803d09f2003c80c80b90b2e167400f81411fe9003e02d8083014200f4025805b0252003402181dd01be10c41e4800f07ca13346cc8631029f108470a400f8322167405080430092012c01e800f001a13e40aa8de50c6209ac1ad814f0472004c0b4833503ad077687a8311049208441f283f11be506f618882490439) (ReplayFast.packedGroup 6 0x6d6242807e8053061c0144035841611bc01a40fd836a03f20e7c0d30096039a0a7c41b029d071e20c8d968213042406941c5838a1b842b141c5838a071c56141c5838a2aac56086891589071e36e8562838b1b642b141c3868a171a0dfc2bd071906f61a985c68377008451441b588de11b4783401d87d600720d9c3e9003906be224801c835b114400e41a5874a00720cfc3f10039067624a801c83370f8400e419787be00720cac3db0039064e1ea801c831b0fd400e418b87de007208cc5e3023106161868ccc82c709a40b141819b1608d20bec623085105d636e802882db08840c9416386f2084a0acc30d06120c0c57540d99d7a0364716415187ca00720a0cc2b013630fc6ce8a58827f12ec1608504827b009427a413b8172179a098c49b003904b633e842a825311bc2368ee881fb3f9c77c848508e203f2092cee508e23e6a08ccef708e23f8a076cb5916f22a3c463820116f502fe39d80f700f201dc205804b003202fc79e84dd030e42fc08284ef01da1a8a082c0f702661a2c85f40ed8cbe05641e2847702c6103c20a84c48107020c00e40e781ce05141e340a78422029c14c8e2681cf0f1c09f81431b4d02e60a580b881af035c09f81471b6d03767e281491d79035e74881431b59034e094840b0039030e223801c817305146db40a781ce03946ca407b9f12393c07280d280f31024106801c80e3101405c801c805300a4018404d87460072022c1e5073100c6038810504590076018801d0dba1502018c031027a007461183531836074c392880b003a150401885cd009900c6022801d006201363708c20806300c4022c01d0a8100c600e8031030e2aa2018c01d00622e340228a570db23092022c01d13d500c600e89eb02a600c436e801d030e2aa402281ff0002013403d80a717821de409d811d00f2179430791ed184901e600e843d079601e4004826702460e0461240a7803a308c26b834d014e10f41e58c1b091e0022053c01d0bca183c3558c2480f701340a986dd003a308c02281ff06b6113c000807b17820d34053899d2226306c164813b02322c042f280810616096c6fb40a789e2000426e80a501a216c4206835d212241bc21f407b82a61b7400e8c23030e2aa402280d709e207fc1ad800109ba01ec3bc899d00ca04ec05280d103860e046128901084a1ca41ae878f081a0aaa026c1530dba007461181871552011406b84f106b6113c00084dd01820374026899d014a03440538bc104f606b40618c24814f367c2d887ff081a400c1ae81750011013636e801d1846113c0ce8bc11b3e201c387877b1601011600e844f18462d44056835102c2046440385e50e1e1e4427880ed05560304206843e80631b7400e85bf18450076026801d024a2e841b380450062008462f4045824a01340c58c5c803b049400e804d008a060462e4045809a01140b68c5e808b013400e8369008a062c62e889d09a6313200ec04d003a049455e8185024a01340188c5f008a28048cd830d162d0116092801d009a011455e812d0dc2029c62e412d809a04945004045808a04c48d88155009a04f4096803118bd04b6026800109b63ccc5e98779027604b4181828d189904c60268b6321fe037c3078e751a15049636c801c809b0074026814102620544166818c809b063409287f7009a05f445d820082fb06343ee8125806204920a8c04502790136018804d024b00740a0817c809b468c3b4801d009a04f40c68141030e0494098c6e1157104961a3836b0d52054427683b9032e0802026c04d02760cc40c6876b0e3a47ca026c125068e0134018836b07161dac38e8130824b0d541a3836b024a47aa026c19b027a06541a0818d006205040cf8c5b157613b41dc804d173e0e9c09d419f832a066c09e82c1156e0d040c6814109da0ee40268b9902760e9c624419b852e065600e8195030a0dac1848031051a312a0cac01d06d6061c153813c831b05042be818b8dc200720b6c6df003905060b6801d03160dac05386dd028105b60c5801d131e07b40b6418b86d600740c5802102d9062e1b5801d030e37b409e4045830e0072018c6dd003b063c018818d08ae007409d82b7001a152200ec44d005206340c5818f006211340148191031a115c1b590370ed23ffc05486e3003a01fc916836f00220a2c02282710966024c1b9418d8daa124c01882c10ad906160c3813c8303029c500417d8dc2316a0b6c6dd13fd05a624789a082b70c2c1828bb882032bdc1848b0a81e703cc186830b0a6103ce27b83090a090366210841f1d75029e0ad816906d2008405386d918bd029e1b4802109da295c0718ded173e04ec09e80a717a20d0418485fb0202178472a900700fe046c33282a0814f054c30980a7061e042c07980d882d30da4010849302b705c428941578fee08020a0c021157504f609e8a650dba139a09eca5109ce04f43708a62827b04f43448a66827b1b6427340d98db203645b1413b97da05045ff89dd0aee1b640ab8bfd18021f745a3813b0aee482c0c3813c82af04b401041418dba15da09ecb83036e291a09dc13b061a2bea09dca9f09da15dc1b586dd17fe0d1c09d82e50712178472a8bf90ed2199480182a10ba904ee54f84ed06b1044627681108263056c0fe82d117a104b61b2836b180104461a381008213022c3a08092820b)) (q (ReplayFast.packedGroup 6 0x267405984dd00ca000c28880070d16122a001c0250db20d6c005899d014a054c0ff83790626061c03f800300722a84134802b00a200dc01e40518afa01444c689970d122662028c073139e27d44fb8d9f16961ffa01ec08101e21c2c386870f10021dbc8aa803d169631041be8bca807b2acc54c8d9f156100ae0388169006e03c40158082807301740be825e806f06bc015c2070405000e012807f0db20d6c26e800b133a02cc052806503fe0de40c3803d007201f4220808b0f76075c036826704d2088c2f2803700a2000c015808d023e01848f6876902020e34585408d889e2a1a015c08d014e0c2c21c81c5004a1a5c34e80fd0056193c56940a7889e026a046c5e5023e47b409286970056123c6374051804a1b641bc80f100a201c638688010e1601845408a8907322a1a030d0030b962d2c5854037804a0d6c005899d09ba019401c808b03ae088c036844100fe00dc0b4805183a61a5c2614037804a002c26e80650072022c0eb82690afa0d6c4ce82230f7601b42208187016600f403f815300064244260816900560b5c01b402b8232077c30d8f77005611cc76f4039804a054c0c381ff06b60de4005806100f20334028808d133a02cc01e823304d200e4012835b133a054c227809b00e2009436c811b041209fc19e80a7192617040a4828f19461a7465940a7829602045978b0716620444543408d81ae082413f833d1952051c6724039804a07fc1ad800b00c203340c3899d016600f4119826900fe15f40b48039091e148a038c0e70d2e0be413f83c301a10146012835b03fe061c4ce80b3007a08cc134805100ee00ec06b40618016009426e8065021101461bc835b03fe054c068827f08c500f61bc81ff19560234114825f04ba029c87184350aa201c2005c02502a607fc1bc835b0626061c02880b5009200f40258061047244c400586a101a503a62a381a88017012c01e800b01d2138c08286a3096e47fc7fe40e985ea1a540e7405186f20d6c0a980f301d100de012913300fe0d6c0c384dd1776009417a86650db20de415d81ff047a0144033806d04ce179409e81291d8e3b3c76181e3006d04f608f814508722a0454481e7151504a60ce8125006e11147778565038214ec8478604806f040427486c523da205c54080371511049621c81e903b63b72079c35b02a603241bc833721721422074c0c921720cdc1774061872a01842e9861881771a8407340a9819a0abc06940a7a0f615a41184099810606b40784025804a063a037c06f21f9025e24781c480df03a40a18e30804f009c02dc06f1855009e4f68083035a155c02d8c2d030e05d4529853f004e2f0c1a5838e80b7155c0de805a80df1b842ab405b830e294a02cc45d003500ee06181ec8063067c0ca81511c0100a61b886c6801b00a4049840107f611043dd8273087a01fc00686cf053a0862014c0930b3e176c1fe81870d2a00a403f8397001900a687290cb0456449c220845b01c205cc9104025800a0642009c48f00fd00460ce807e801b04a40924005805201640c38031001a020403f800506f603cc0098531007602a4227838d037e1dac05688010a720e641ad802509be004201dc53d0db61b5c296852909ae0d1c1b58ae50cce19b4121918703f616942e2848f0675004e006807f000a01bc0c386db00b6061c07980310db6025c01d82cf071a1dbc387876b100206bc36b808109ae05dc90890ab0d7602ec32480eb0b6e179406083e70b4212b4067900102fe0f7400980650092012c2ad409786820d342a1403b8dae1b6c309808101e604f4167838d037e1dac0568801007608f404c85250b22119c26b80a7242217142dd8ae50c9619b404b403b81e60e343b68717010206fc05680a52086030436d86d7027a17941bd803b0e72046c0c28103095a05bc1ad8246827b123c2ab80bb81e60e343b5880104860962053c4d7091e1aec40586f5071a155a037c00d00fe00140c3803101e602a4227806f0dc604f40d585bf09ae0d341c9406f830e00c4054844f06f60d7c26f82cf002300c4040838d208606fc3b680c1014a1c5c0b781030fc20612006c07f000a0dec0c3803101e613dc2828341001a02a41c687690ed63ffc3a48801073213d436a84cb245a13a42818e5501be00442f2850104e2098c09c400d830e003436d84f4801b061c09f84f6800b061c00280a709ee141427f84550ed21d64006807f00de1b5c26540a7830e00340c3800500fe0c4401880f3014e02ec090848f0ab9029e90590ff01be08ec0c180a6817700c4040831101e6254c05d852f1d26374205dc19d0dae184c05d83470b42056c2b88ae509ae199418c918682b706c429481f70abd00160c380310152113c0c380f3062200c4002808100b23e246fb82a504dd01660c3800c800b02a407984f70a0a13fc002838d06820d943b4802109ea056c138826f00b246c42654059959e01620adcfff09ee0d940548d331a620034165807f0a0648b436a84ca82b305640ad41f5a1be38520f9cfaf003a37da0cdc1f31c06066c7e941f3803a064c70541ed835e15f20f2c47f0d2a01e2042c4ef2272021400d41e187a6170c27941dd868a0d0c27940c983fe0de43bc80c883af0de40ff829e805b13bc801802d0ba9075627786e883a70c1c238846d1de907460b280e682b7056c57c82ff15d9) (ReplayFast.packedGroup 6 0x4400e8fc521be01a4019912300c103ee06482c700e103e600588150e5a204440080cb019215f408d8661131a00144bf81c901f1032e07d80c9800e002c2be80cb0732202c37a80c922aa2682065ca090193002c2be80c90cb21c9440583990e3a1dac1a280391cee287a064c0c9001615f44c3839910161bd48aa897c819300e406580c906d60402064c005019603244cb40cb943e032c080c00b004215f207ec7790005032e00280ca812b033404a40fb807227da07cc00713e903de352833705450176200805c81eb002c28740f380162cc2074c00b150d03960058b2e81b3002c51340d780162c1a068c00b04e1019600d8064819f002c45540cd801609ba065c0cb06ee0da44fb40cb931a0dac4cc40c986ee004c0bc8130805705c401c800b06d200ac0108c6e805707141a38f2b0ed2400c2e5807f0056446425e8fff1d3e17942ea80c1225502fe4ef8a49180e1d5c60240b98bb60e5a053c01b00da2eea04fc1d923dd01ce59080731b36053c703406f813e09c2004c04f000e002434b80a701a6035c2ac816b0d2e013c00380090022002c6db8efb1e021d4c0f5853b0ac205a430287c122361cbc03786990f5d02ce004839b0b7a047c09082d300422a92053c4710286386204fc00304dd013e00883bf03e100463508011012601e2008c04f0021011e02a8047013d02765fb811d156901c609889ec809f024c0058001003a1a8406983af0076001c038830f2272013c1d5809c80e31a84188807104e209bc83680a680e3007406983af007601c40c0809c816300e456a40a99f12051477340a1868a0282038c07102d5029e0018188814702042be40a186a630fa04bc30d060a2fca018c4030061024622780ab03de057a046cded037501de03b807881171a94262408985ca025a042c07d01a501d675780e51cc501ce20f81c680e337a40f58f9c80d709046fb401d80d6054400e8e1480d701c4035819f1fb101ae038806b1ce2067c7f4407180d6381c7388e1a80d706340c58e1480a30144049806b1fd6063470c406b8316067c70e405181260144738806a80a339c4028406b9c12054470c4051833e00747ed4001800201c4738806a803f002c01d40018002024c6e380d280031a9400f80010a8e18bc00386a10bb205f42d68dc7012602440288fa9098a11dc01d80b880e301741b1807880d7024c018406182920362018c03103350176030818b00b90186030819502a23f52030cfd703263f7a02ec19703663f4a02cc1dd1ced00b67ff8e9f0bca00b2028c1f302a2067c6f9402580b20092024c1d5004900b60168024806f02fc01240358b260092017c99d004900ae2778024803f142c012401b89ba009200bc02509ba2eea001c02509ba054c0c381ff06b6000c00b802b1776006c4ce80d1003e0de418981cd04fe028419e84bf0e6e0b543cd803707ae0caa00fc311026e074200dc02509ba0d6c0158bbb0006006c188802506b607fc0a98089039a061c88d840f005e07fc1ad8163047202c42a880d2803700940c38017005642fc26e835b1776000c0ff8153006a05641bc8313039a006c17584a301a2007c0548238803f009426e8153006e007c2d6845f077900de2a3854f0d45006e19b802f081e0bcc34a800108160d6c2a8801b047100d60128187002e00ac85f84dd06b62eec03f800303fe054c01a84f122721ff41bc8313223602a411882392022093c24b843f019216b410181ce806b00d42c1910f05d6351c2378cee805703e4012800300d601d40e5831106b6061c00d899c802f0094001835b030e137400b899d00ca407401581cb00ea0c4400d402b804a0344288845d0109005e07c8017022e00940a9818706b6000c00b80d1006e0934277802b03fe012411c8051209e12d425f86b1010a120c23f913105ba03a43514051804a13bc0159011049e0b8c10b843e806f0d6c0ff81148057160c345910e802f000c00b845d01ee00ac887868b004a13bc241402b804a13bc2c185850911006e88d80e6801b0efc2004003804a003401580510dc20d6c4ce801b006e000c0ac805d00c2362c01d81f280c31a54115405d804a137403280d300f20efc1d64051804a00ac02884bf0d621acc0008203017e0172028c0250006061c20b8025006e13bc001835b03fe054c09680f5067a014402ec0250056003401b84ef09061a541ad81ff030e446c06981cf01520ca2028c01b06b607fc07d811504aa033a00dc025006e13bc015800d00060d6c0ff818702a60144051812d01ea017419e8253003603ec08a401b804a13740a98433003501760128003030e0034015803700a2028c25f82f680a3009427784dd02a6039c71d845d0a1a079201ec5bf156100de012802b001a001c0018187007204dc03f8051007a00dc09080cb154a079c5534051823e00dc02881230b2a0ddc801876900ba276c81b89cc80bb020457c85fb15d5014601e805101022bdc2fd86bc80a327642fd89f6807b00f40288999131a0adc4c4405181022a0453e82b7151500f64c5808114fd00e636c8024806f05646da402b80060c42006c00302b20094001802b06b613745dd806d001900ae01284f106b607fc0c384dd02a60c4404985db243a2eec033806d087609dc21e84c100fe095419e86430069002e3708024800f1b740124003804a1b74012800b06b6))) (q (q (ReplayFast.packedGroup 6 0x1c01d800300fe13a400282c3000e005c01e804d016201043248057001a026a020d18709a6029a01ec07f09d200f43b48fff000e00147308021147100f6003800522aa468c5144037a1ca05ec082403581c213cc02f80590b861dac3b7878f0e1e1bc421380c70c420e8403e858701a500ce041806a805f008c616810701210076043804d015e40c41b580390219006e0858bea802f0c0c0624009805a002406e401398320d9401d400d8582029c15c80c880130d9418180f2800700340c4803d0026000c34b86a1002e002437e80e100ed00260708008802f1a8400880170752013a00bc0e10d42110403c811b05f60e343b687170ede1c3c34e8011000e005c00d83bf19f5006e85c814700de3aba00bc2fb029a031c6f48103014a00d4017835b0fd205ac05d8e151c2e0a3c0294003801a004c00180c301060eb4025804100d5000e0c4800d002e000c2cf83ff003a0eca001c00d0026062400b80390006438402586a30766147428c851b0066006c066403381c202a200dc0370d1e00cc06840038fa6006c01c815301ce010c02082190992407428e85190a361a8c15a80370d1e081401780cd0006430435c8055008e03da01bc277079a095c06040178072005c0348037009e1554351805d053a04cc2ed8e2880bb1a8c034868b026a176c03180d100660332027c219076638a4271401787f20ffc00b806301a2019416c401787fe0fe402582d8801b062401e801300c2003400b805d01a601b4084912f00ca02fa00bc00d00c20bec027807f00ba034c0368017067e0222006c06101a601cc00680b880c301cc2cf859b081e022c00380310d2a1a840708077243a110479a873b00e201947c480bb00c1022e03980e10d420ff400d813b0d360ff48ff8137041203fc04540738186020c0088001012601ac0b28072817f0344021407783a606d2034c06900ed01c6066807101a1022e2cf859b081e0f7410184111f52022a007c4d5001d002e00580be80df002c03740a180160282048c091001d0236046800e812f002c04b41138386003a03ac075001d026604c800e80f701ec007411180160502041c083001d017e02f800e821f002c0f0410d801606e2047c00b011d041600583ec820304e400740fd836e003a07dcded001d03e610d800e81e70f3c00740538016014a078d1f3001d03be352901881db1d5c00740eb85be003a074c7dd001d0396875800e81c7457400740ab8156003a070c44f001d03760058c16819f002c62040cb80162ed2064c00b18dd031e078800e8183002c30840bb8016177a040c081001d02c600584e0815b002c5f940a7801629a204dc00b0135028e0058b58813b002c5a6408780162de2042c00b16f5019e0058a58809b002c53b402d801629e2015c00b04d9008e0058c3e8027062401e800b001e00e40098007004600ac04091550ed21dac3b7802d10021c3c6418bb5068e031c919402b801e03cc067815701c9008e007800b047a00e40098007004603b434f87dd0ed200b464140238016003c1b48033052a047418180231fee038c250876d01e6320c2438717030a119401540138312002c007803915aa001c56991a30ede1c3c3b588010ed23ffc1a3804d038a02140d790ab00ce03ac060809f00250216007800b000e2b4c3ee8a8f038a04c401c8ad500ce003c00591a30ede1c3c07880ef014a030405d83ed0025019e00580a301d10136005836b016100ce0a98032807b00f40058ab10072310402681a300fe123c615404d801604c4615403d801e002c0c4809d10ee00e455a844f010a019c54985ed06ea001c559803d09ae021c1548e650aea387c3ea87d701820c5c1a6807f094a3ffc3a881990f1e20041f682450d8e108c35a856b00990216003800f151a02b42278ab302c2068428b88070b0e0e84387808501e1019e0e28039091e01fc005800f000605d4559803d02a6042c1ad8a810102029c0498017243a019c13b40a7817637a41148e14813b062404e800f014e032422781a3001e020c06680931bd10326005800f014e00e422780c907da038406687bb05622c2a064c131185d029e007803900fe13ac0538b97089e0ab458540a7801e295c2ca872b0e5a113c3878815221a0334571808122521dec23680f1166a03047cb80a506b6029c27d409d801e113c04e8188816b01fc2478c2e813b002c04e80070bbe02cc05a402da00600b42ca807e816b03447cf40b38b860c9a04ec1530006042c0ba809d007202cc2df82b300fe068c0988c2c816716fc621409d8006054c08580c922360274000801101b9027605a803902ea02740598137077e3cd416c40b39dfa08a4773409d801602740d180b2819300e405dc6a500060d6c017810d021e04ac0a9810b017604dc9188cd7209a079205dc00302ea054c08580bb02761a8400440bb8d4a002c001835b005e0434087812b03fe054c04980a702ce09dc21b825500fe162c90181d280e3054c07e404d834a0134140403b8016003c6f6803a8093002c203800e807729e40108a7a8067042c001400f801e08b4064848f13d9007602580ba801f032c064800f08ba00740d183bf131a41340bd811321ca00a634a83fa803b0324038400f81f603e406580c9003a068c1df90cb131a0124007866513b61794014401d801615f4064800713ea16fc07d803b0002) (ReplayFast.packedGroup 5 0x560028083002600e40aa801b0ed61db440087170732007418683030612005c00a401d810643fc08d814d0206006200dd155071a3fdc1848017149e468c00a40178216288200aca4d02ea28f2009c0ab01e20046390870f018d0036001800b0012020c00f8039000a017c00681dd002213cc07881130e3a03d43b5906d05e20272008c0c70e1a1c3c38e87490ede03c473b838b005a0c74080400d80060014005800900be02f4041801f018e1c3438e8801001a13cc0518799002605d459f400d82c23d340038a5a801300e406f80050012001c05d80bd00be003400880150026028c2cc8066802702ec0598012802b2d6c01185c30027038472d4011800e0dac008801d01f600d2008c36b00be001c07484d7004213cc01f80f5002a1c6a006c05f017602f4086800d1cb6038404280e9003900260038039000a05540088009188629ec26c80131e66006a004c0070072055426b8009021641b400b80b506123ccc1c6802d07221daa004c039001229740168045149d002602480ed0011005e52280ed013500460038005002200940148081000e005c017402981be296c8aa836b0ed23ffc04f807f091e29aa012c0050022009406f8005005245541b5876900423ffc04f807f091e029a014c1ff06fe43fc06f800502aa019c070802920da0efc11591ef024e12ac077869522b21a5c0b9816d098500a601e807e804b004404090ff023605541a980b701da03ac04d871f0e3a042c38b876b012e053473b810700b500567ff809e8023001c008801501da005c06b4015802e2c22008ca2301b20dac046400d819e297462180e316b9002e00680070006002c0158005017a02ec00880150206017c7298039021e04341a7815d0e3a1dac73b80e1011e028a00ac005017a00ac00a8043004a05ec03a8e2a802b0bec00880070176001405e802b002a038407a805f1ca6043c047841d01f10096021811b029201ea00ac039006e041434b817b0085004600280bd0056017c728400d801600ac008801f1f12052404180a91d5e437c6f4400b800600340038005004a0004005801500f2069c0184015a226005404a92188017002c03691128017007c0418011000a37dc09d817b0b0206740988051107601fc6eb812f057e002a012c01f003300440498032801b00e4001800d077e00dc082817b01b60354012802900310036001800500fe003401d803d891e294a01dc07f000e02d401d80a10046039438d87251ffe202c3828d0d015a192402b81108077001c076848f18590036006803b002e0d1400380ed176e18943b5871d0cb231c201dc01701fa032a00bc36b01f5003600180050586)) (q (ReplayFast.packedGroup 1 0x40fa8018801f0014004801f002600540078026802b007c00880ab0e421c3c04c40118106019c0558011001e016a009c083000a004c00a8131014d) (ReplayFast.packedGroup 0 0x3001600340048083003e43fc00280130022001c0078a5b0b7e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28364 : (runProg 6 (evenMask 217) (s28364,get4 s28364 0) p28364).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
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
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h38 h44 h64 h72 h76 h80 h84 h96 h103 h104 h106 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u102 := (R u38 Z1924 38)
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s28364 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3874,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1076 93),(R Z4867 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5671,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u103 Z2823 103),Z6839,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u12 Z158 12),(R Z4226 u106 106),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u93 Z1293 93),(R (R Z5197 u84 84) u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2237 u108 108),Z5868,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3030 124),(R (R Z7110 u24 24) u104 104),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z455,Z4495,Z455,Z455⟩,⟨Z1418,(R (R Z5363 u84 84) u96 96),Z1418,Z1418⟩,⟨Z2435,Z6360,Z2435,Z2435⟩,⟨Z3373,(R Z7375 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u80 Z758 80),(R Z4762 u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1594 93),Z5516,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2615 113),Z6660,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3642,Z7618,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3986 u72 72) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1132,(R Z5075 u84 84),Z1132,Z1132⟩,⟨(R u38 Z1943 38),(R Z5713 u96 96),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6879,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4276 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1344,Z5253,Z1344,Z1344⟩,⟨(R u45 Z2297 45),(R Z5984 u24 24),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7212,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4538 u96 96),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1480 29),(R (R Z5402 u84 84) u106 106),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u113 Z2510 113),Z6412,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3455,(R Z7507 u24 24),Z3455,Z3455⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4792 u72 72) u84 84) u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1712,Z5550,Z1712,Z1712⟩,⟨(R u124 Z2671 124),Z6748,(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3735,(R (R Z7663 u24 24) u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4028 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1164,Z5117,Z1164,Z1164⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z5749 u96 96),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u113 Z2928 113),Z6954,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z300,Z4349,Z300,Z300⟩,⟨Z1370,(R Z5294 u106 106),Z1370,Z1370⟩,⟨(R u109 Z2325 109),Z6064,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3211,Z7290,Z3211,Z3211⟩⟩,⟨⟨(R u12 Z573 12),(R Z4655 u106 106),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1501 29),Z5438,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2530 49),(R Z6484 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3510,(R Z7531 u104 104),Z3510,Z3510⟩⟩,⟨⟨Z957,(R (R Z4819 u72 72) u106 106),Z957,Z957⟩,⟨(R u103 Z1797 103),(R Z5598 u96 96),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2749,Z6795,Z2749,Z2749⟩,⟨Z3794,Z7703,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4162 u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1197,Z5152,Z1197,Z1197⟩,⟨(R u44 Z2150 44),(R Z5838 u106 106),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2990,Z7039,Z2990,Z2990⟩⟩,⟨⟨(R Z347 u72 72),(R Z4426 u96 96),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1396,(R Z5325 u84 84),Z1396,Z1396⟩,⟨Z2382,Z6196,Z2382,Z2382⟩,⟨(R u128 (R u124 Z3307 124) 128),Z7330,(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩,⟨⟨(R Z694 u16 16),Z4694,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1552 u96 96),Z5471,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u49 Z2577 49),Z6552,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3589,(R Z7576 u24 24),Z3589,Z3589⟩⟩,⟨⟨Z997,(R Z4843 u72 72),Z997,Z997⟩,⟨(R u44 Z1827 44),Z5643,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2785 u102 102),Z6816,(R Z2785 u102 102),(R Z2785 u102 102)⟩,⟨Z3832,(R Z7774 u104 104),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3878,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1091,(R (R Z4887 u72 72) u106 106),Z1091,Z1091⟩,⟨(R (R Z1869 u104 104) u108 108),Z5693,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u103 Z2830 103),Z6846,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z164,Z4239,Z164,Z164⟩,⟨Z1321,(R Z5206 u84 84),Z1321,Z1321⟩,⟨Z2241,Z5938,Z2241,Z2241⟩,⟨(R u124 Z3034 124),Z7126,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u12 Z475 12),Z4510,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u12 Z1425 12),(R (R Z5371 u84 84) u96 96),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6368,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3390,(R Z7489 u24 24),Z3390,Z3390⟩⟩,⟨⟨(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R Z4771 u72 72),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5528,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2635,Z6682,Z2635,Z2635⟩,⟨Z3649,(R (R Z7635 u24 24) u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z35,(R Z3998 u72 72),Z35,Z35⟩,⟨Z1137,(R Z5086 u84 84),Z1137,Z1137⟩,⟨(R u38 Z1948 38),(R (R Z5733 u96 96) u106 106),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u128 Z2871 128),Z6903,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z261,(R Z4296 u84 84),Z261,Z261⟩,⟨Z1349,(R Z5258 u96 96),Z1349,Z1349⟩,⟨(R u45 Z2310 45),(R Z6000 u104 104),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7224,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z554,(R Z4550 u96 96),Z554,Z554⟩,⟨(R u93 Z1486 93),(R Z5408 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2514 113),Z6432,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3462,(R Z7514 u104 104),Z3462,Z3462⟩⟩,⟨⟨Z907,(R (R Z4798 u72 72) u84 84),Z907,Z907⟩,⟨Z1754,Z5575,Z1754,Z1754⟩,⟨Z2705,Z6754,Z2705,Z2705⟩,⟨Z3758,(R Z7680 u24 24),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4042 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1175,(R Z5131 u106 106),Z1175,Z1175⟩,⟨(R u38 Z2043 38),(R Z5770 u106 106),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2946,(R Z6959 u24 24),Z2946,Z2946⟩⟩,⟨⟨(R Z322 u39 39),Z4362,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1380,Z5299,Z1380,Z1380⟩,⟨(R u45 Z2330 45),Z6092,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3234 u64 64),Z7310,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R Z4666 u106 106),(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R u29 Z1505 29),Z5448,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2550 113),(R Z6504 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3528,(R Z7542 u104 104),Z3528,Z3528⟩⟩,⟨⟨Z962,(R Z4824 u72 72),Z962,Z962⟩,⟨(R u103 Z1808 103),(R Z5604 u96 96),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u38 Z2754 38),Z6801,(R u38 Z2754 38),(R u38 Z2754 38)⟩,⟨Z3800,Z7724,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4172,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1231,(R Z5174 u106 106),Z1231,Z1231⟩,⟨Z2161,(R Z5843 u106 106),Z2161,Z2161⟩,⟨Z3012,(R Z7083 u24 24),Z3012,Z3012⟩⟩,⟨⟨Z366,Z4450,Z366,Z366⟩,⟨Z1403,(R Z5335 u84 84),Z1403,Z1403⟩,⟨(R u45 Z2394 45),Z6216,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3320,(R Z7341 u24 24),Z3320,Z3320⟩⟩,⟨⟨(R u80 Z710 80),Z4702,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1556 29),(R Z5493 u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2587 49),(R Z6570 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3614,Z7582,Z3614,Z3614⟩⟩,⟨⟨Z1004,(R Z4848 u72 72),Z1004,Z1004⟩,⟨(R u44 Z1832 44),Z5649,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2791,(R (R Z6821 u24 24) u104 104),Z2791,Z2791⟩,⟨Z3848,(R Z7803 u104 104),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1117 u24 24),(R Z4892 u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5700,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2835,Z6852,Z2835,Z2835⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4251,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1328,Z5220,Z1328,Z1328⟩,⟨(R u44 Z2247 44),Z5960,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u128 (R u124 Z3079 124) 128),(R Z7180 u104 104),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4526 u96 96) u106 106),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R (R Z1460 u76 76) u84 84) u96 96),(R Z5377 u84 84),(R (R (R Z1460 u76 76) u84 84) u96 96),(R (R (R Z1460 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2492 49),Z6380,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3397,(R Z7493 u104 104),Z3397,Z3397⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R (R Z4777 u72 72) u106 106),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5536 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2652 u60 60),Z6704,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3675,(R Z7640 u24 24),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4010 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1142,Z5098,Z1142,Z1142⟩,⟨(R u103 Z2016 103),(R Z5738 u96 96),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2879,(R Z6920 u24 24),Z2879,Z2879⟩⟩,⟨⟨Z268,(R Z4310 u84 84),Z268,Z268⟩,⟨Z1355,(R Z5264 u96 96),Z1355,Z1355⟩,⟨(R u109 Z2315 109),Z6016,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7236 u24 24),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z558,Z4571,Z558,Z558⟩,⟨(R u93 Z1491 93),(R Z5414 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2521 113),(R Z6449 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3495,Z7520,Z3495,Z3495⟩⟩,⟨⟨Z929,(R Z4808 u72 72),Z929,Z929⟩,⟨(R Z1762 u106 106),Z5580,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2719 113),Z6762,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3763,Z7691,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z88,(R Z4126 u84 84),Z88,Z88⟩,⟨Z1181,(R Z5138 u96 96),Z1181,Z1181⟩,⟨Z2049,Z5777,Z2049,Z2049⟩,⟨(R Z2968 u60 60),(R (R Z6974 u24 24) u104 104),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z326 u39 39),(R Z4378 u96 96),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1384,Z5305,Z1384,Z1384⟩,⟨(R u45 (R u38 Z2334 38) 45),Z6132,(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,⟨(R u128 Z3246 128),Z7315,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4674,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1509 29),(R Z5454 u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2554 113),Z6524,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3536,Z7559,Z3536,Z3536⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4831 u72 72) u106 106),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1818,Z5615,Z1818,Z1818⟩,⟨Z2771,Z6807,Z2771,Z2771⟩,⟨Z3821,Z7730,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4190 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u96 96),Z5182,(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R (R Z1253 u72 72) u84 84) u96 96)⟩,⟨(R u44 Z2199 44),(R Z5852 u106 106),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3018,(R Z7087 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4462,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1408,(R Z5346 u84 84),Z1408,Z1408⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6256,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3335,Z7351,Z3335,Z3335⟩⟩,⟨⟨Z724,Z4707,Z724,Z724⟩,⟨(R u29 Z1566 29),Z5498,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2591 49),Z6592,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3618,Z7586,Z3618,Z3618⟩⟩,⟨⟨(R Z1014 u24 24),(R (R Z4854 u72 72) u96 96),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u44 Z1836 44),(R Z5658 u96 96),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2805,(R Z6827 u24 24),Z2805,Z2805⟩,⟨Z3854,Z7844,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3978 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1122,(R Z4897 u72 72),Z1122,Z1122⟩,⟨(R u38 Z1936 38),Z5707,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2846,(R Z6861 u104 104),Z2846,Z2846⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4270 u84 84) u96 96),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1337,(R Z5236 u96 96),Z1337,Z1337⟩,⟨(R u44 (R u12 Z2255 12) 44),Z5976,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨(R u124 Z3087 124),Z7206,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4533 u96 96),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u29 Z1471 29),(R (R Z5397 u84 84) u106 106),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2506 113),(R Z6404 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3437,(R Z7502 u24 24),Z3437,Z3437⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4783 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5544 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2660,(R Z6723 u104 104),Z2660,Z2660⟩,⟨Z3691,(R Z7655 u24 24),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4023 u72 72) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1146,Z5113,Z1146,Z1146⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z5743 u96 96),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u49 Z2895 49),Z6949,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4326 u96 96),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1359,Z5273,Z1359,Z1359⟩,⟨(R u109 Z2320 109),Z6048,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3181 u64 64),Z7246,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z562 u76 76),Z4583,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1496 93),Z5429,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2525 49),(R Z6460 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3501,Z7526,Z3501,Z3501⟩⟩,⟨⟨Z934,(R Z4813 u72 72),Z934,Z934⟩,⟨(R Z1787 u39 39),(R Z5587 u96 96),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u38 Z2737 38),Z6774,(R u38 Z2737 38),(R u38 Z2737 38)⟩,⟨Z3769,(R Z7697 u104 104),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4146 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1190,(R Z5144 u96 96),Z1190,Z1190⟩,⟨(R u45 Z2095 45),Z5782,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2979,Z6990,Z2979,Z2979⟩⟩,⟨⟨Z343,Z4406,Z343,Z343⟩,⟨Z1391,(R (R Z5320 u84 84) u106 106),Z1391,Z1391⟩,⟨(R u45 (R u38 Z2338 38) 45),Z6180,(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R Z7320 u24 24),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4686,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1533 93),(R Z5460 u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2558 113),Z6536,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3572,(R (R Z7570 u24 24) u104 104),Z3572,Z3572⟩⟩,⟨⟨Z988,(R Z4837 u72 72),Z988,Z988⟩,⟨Z1822,(R Z5636 u106 106),Z1822,Z1822⟩,⟨(R Z2781 u102 102),Z6812,(R Z2781 u102 102),(R Z2781 u102 102)⟩,⟨Z3828,(R Z7743 u104 104),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4210 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1281 93),Z5189,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2231,Z5858,Z2231,Z2231⟩,⟨(R Z3024 u60 60),Z7093,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4486 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1412,(R (R Z5352 u84 84) u96 96),Z1412,Z1412⟩,⟨(R u109 Z2421 109),Z6280,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3351,Z7367,Z3351,Z3351⟩⟩,⟨⟨(R Z748 u16 16),Z4730,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1590 93),Z5504,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2605 113),(R Z6616 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3633,Z7601,Z3633,Z3633⟩⟩,⟨⟨(R u29 Z1050 29),(R (R Z4861 u72 72) u106 106),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1847,Z5666,Z1847,Z1847⟩,⟨(R u103 Z2816 103),Z6833,(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1077 93),(R (R Z4883 u72 72) u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5688 u106 106),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u103 Z2827 103),(R Z6840 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u12 Z159 12),(R Z4227 u106 106),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u93 Z1299 93),(R Z5198 u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2238 u108 108),Z5871,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3031 124),(R Z7112 u24 24),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z459,Z4496,Z459,Z459⟩,⟨(R u12 Z1419 12),(R (R Z5367 u84 84) u96 96),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u44 Z2440 44),Z6362,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3382,Z7386,Z3382,Z3382⟩⟩,⟨⟨(R u80 Z759 80),(R Z4763 u72 72),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1595 93),Z5522,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2616 113),Z6668,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3644,Z7625,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3987 u72 72) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1133,(R (R Z5077 u84 84) u96 96),Z1133,Z1133⟩,⟨(R u38 Z1945 38),(R Z5715 u96 96),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨Z2867,Z6887,Z2867,Z2867⟩⟩,⟨⟨Z244,(R (R Z4286 u84 84) u106 106),Z244,Z244⟩,⟨Z1345,Z5254,Z1345,Z1345⟩,⟨(R u45 Z2299 45),Z5988,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7215 u24 24),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z531,(R Z4539 u96 96),Z531,Z531⟩,⟨(R u29 Z1483 29),(R Z5403 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2511 113),(R Z6420 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3456,(R Z7510 u24 24),Z3456,Z3456⟩⟩,⟨⟨Z883,(R (R Z4793 u72 72) u84 84),Z883,Z883⟩,⟨(R u38 Z1723 38),(R Z5567 u106 106),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R Z2677 u84 84),Z6751,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3737,(R (R Z7664 u24 24) u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4030 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1167,Z5123,Z1167,Z1167⟩,⟨(R u103 Z2029 103),(R Z5752 u96 96),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u113 Z2934 113),Z6955,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z302,Z4350,Z302,Z302⟩,⟨Z1375,(R Z5296 u106 106),Z1375,Z1375⟩,⟨(R u109 Z2326 109),(R Z6072 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3229,Z7307,Z3229,Z3229⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R Z4656 u106 106),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u29 Z1502 29),Z5439,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2531 49),(R Z6488 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3512,Z7533,Z3512,Z3512⟩⟩,⟨⟨Z958,(R Z4820 u72 72),Z958,Z958⟩,⟨(R u103 Z1798 103),(R (R Z5601 u96 96) u106 106),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u38 Z2750 38),Z6797,(R u38 Z2750 38),(R u38 Z2750 38)⟩,⟨Z3795,(R Z7706 u104 104),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4163 u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1198,Z5153,Z1198,Z1198⟩,⟨(R u44 Z2151 44),(R Z5839 u106 106),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z2997 u106 106),(R Z7041 u24 24),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z354,(R Z4442 u106 106),Z354,Z354⟩,⟨Z1400,(R (R Z5329 u84 84) u96 96),Z1400,Z1400⟩,⟨(R u45 Z2383 45),Z6200,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u128 (R Z3314 u96 96) 128),(R Z7332 u24 24),(R u128 (R Z3314 u96 96) 128),(R u128 (R Z3314 u96 96) 128)⟩⟩,⟨⟨(R Z695 u16 16),Z4695,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1553,Z5472,Z1553,Z1553⟩,⟨(R u49 Z2578 49),Z6556,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3591,Z7578,Z3591,Z3591⟩⟩,⟨⟨Z998,(R Z4844 u72 72),Z998,Z998⟩,⟨Z1828,Z5645,Z1828,Z1828⟩,⟨(R Z2786 u102 102),(R Z6818 u24 24),(R Z2786 u102 102),(R Z2786 u102 102)⟩,⟨Z3842,Z7785,Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3879,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1095,(R (R Z4888 u72 72) u106 106),Z1095,Z1095⟩,⟨(R (R Z1870 u104 104) u108 108),Z5694,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2831,(R Z6848 u104 104),Z2831,Z2831⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z4246,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1322,(R Z5207 u84 84),Z1322,Z1322⟩,⟨(R u44 Z2243 44),Z5942,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u124 Z3035 124),Z7165,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z478,Z4511,Z478,Z478⟩,⟨(R u12 Z1427 12),(R (R Z5372 u84 84) u96 96),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z6370 u104 104),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3392,Z7490,Z3392,Z3392⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),(R Z4772 u72 72),(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5531,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2647,Z6684,Z2647,Z2647⟩,⟨Z3651,(R Z7637 u24 24),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4002 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1138,Z5090,Z1138,Z1138⟩,⟨(R u38 Z1949 38),(R (R Z5734 u96 96) u106 106),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨Z2873,(R Z6905 u24 24),Z2873,Z2873⟩⟩,⟨⟨(R u38 Z262 38),(R Z4297 u84 84),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1350,(R (R Z5261 u96 96) u106 106),Z1350,Z1350⟩,⟨(R u45 Z2312 45),Z6006,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7225,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z555,(R Z4551 u96 96),Z555,Z555⟩,⟨(R u93 Z1488 93),(R Z5410 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2515 113),Z6436,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3464,Z7516,Z3464,Z3464⟩⟩,⟨⟨Z908,(R Z4799 u72 72),Z908,Z908⟩,⟨(R (R Z1759 u102 102) u106 106),Z5576,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2708 113),Z6755,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3759,(R Z7682 u24 24),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4043 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1178,Z5134,Z1178,Z1178⟩,⟨(R u38 Z2044 38),(R Z5772 u106 106),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2953,Z6960,Z2953,Z2953⟩⟩,⟨⟨(R Z323 u39 39),Z4366,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1381,Z5301,Z1381,Z1381⟩,⟨(R u45 (R u38 Z2331 38) 45),Z6114,(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,⟨(R Z3235 u64 64),Z7311,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R Z4667 u106 106),(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u29 Z1506 29),Z5449,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2551 113),Z6512,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3531,(R Z7543 u104 104),Z3531,Z3531⟩⟩,⟨⟨Z979,(R Z4825 u72 72),Z979,Z979⟩,⟨(R u103 Z1809 103),(R Z5607 u96 96),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2762,Z6803,Z2762,Z2762⟩,⟨Z3801,Z7725,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4175,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u96 96),(R Z5176 u106 106),(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨Z2189,(R Z5845 u106 106),Z2189,Z2189⟩,⟨Z3015,Z7084,Z3015,Z3015⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4451,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1404,(R Z5340 u84 84),Z1404,Z1404⟩,⟨(R u45 Z2395 45),Z6224,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3325,Z7344,Z3325,Z3325⟩⟩,⟨⟨(R u80 Z711 80),Z4703,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1557 29),Z5494,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2588 49),(R Z6572 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3615,Z7583,Z3615,Z3615⟩⟩,⟨⟨Z1005,(R (R Z4849 u72 72) u96 96),Z1005,Z1005⟩,⟨(R u44 Z1833 44),Z5652,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2792,(R Z6823 u24 24),Z2792,Z2792⟩,⟨Z3849,(R Z7806 u104 104),Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1118 u24 24),(R Z4893 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5701,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2840,(R Z6857 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z4254 u84 84),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1330,(R Z5224 u96 96),Z1330,Z1330⟩,⟨(R u44 (R u12 Z2249 12) 44),Z5964,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R u124 Z3082 124),(R Z7203 u24 24),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4527 u96 96) u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u29 Z1468 29),(R Z5378 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2493 49),Z6388,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3399,Z7495,Z3399,Z3399⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4778 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5537 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2653 u60 60),(R Z6719 u24 24),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3677,(R Z7641 u24 24),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4011 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1143,Z5100,Z1143,Z1143⟩,⟨(R u103 Z2021 103),(R Z5739 u96 96),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u128 Z2881 128),Z6946,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨Z281,(R Z4312 u84 84),Z281,Z281⟩,⟨Z1356,(R Z5266 u96 96),Z1356,Z1356⟩,⟨(R u109 Z2316 109),Z6020,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7238,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z559 u76 76),Z4572,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1492 93),(R Z5417 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2522,(R Z6451 u24 24),Z2522,Z2522⟩,⟨Z3496,Z7522,Z3496,Z3496⟩⟩,⟨⟨(R Z930 u84 84),(R Z4809 u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5582,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2720 113),(R Z6767 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3764,Z7692,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4130,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1182,(R (R Z5141 u96 96) u106 106),Z1182,Z1182⟩,⟨Z2050,Z5778,Z2050,Z2050⟩,⟨(R Z2970 u60 60),(R Z6977 u24 24),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z340,Z4384,Z340,Z340⟩,⟨Z1385,Z5308,Z1385,Z1385⟩,⟨(R u45 Z2335 45),Z6148,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3263,Z7316,Z3263,Z3263⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4675,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1510 29),(R (R Z5457 u96 96) u106 106),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2555 113),Z6526,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3540,(R Z7567 u24 24),Z3540,Z3540⟩⟩,⟨⟨(R Z984 u84 84),(R Z4832 u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1819,Z5616,Z1819,Z1819⟩,⟨Z2773,Z6808,Z2773,Z2773⟩,⟨Z3823,(R Z7733 u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4194,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1254,Z5183,Z1254,Z1254⟩,⟨Z2209,Z5853,Z2209,Z2209⟩,⟨(R Z3020 u60 60),Z7089,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z406,Z4466,Z406,Z406⟩,⟨Z1409,(R Z5347 u84 84),Z1409,Z1409⟩,⟨(R u109 Z2411 109),Z6260,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3337,(R Z7354 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R Z745 u16 16),Z4708,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1567 29),Z5499,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2602 113),Z6596,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3619,Z7588,Z3619,Z3619⟩⟩,⟨⟨(R Z1015 u24 24),(R (R Z4855 u72 72) u96 96),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1837,(R Z5659 u96 96),Z1837,Z1837⟩,⟨Z2809,Z6829,Z2809,Z2809⟩,⟨Z3855,Z7846,Z3855,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3979 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1124,(R Z4899 u72 72),Z1124,Z1124⟩,⟨(R u38 Z1937 38),(R (R Z5710 u96 96) u106 106),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2852,Z6869,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4272 u84 84) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1341,Z5243,Z1341,Z1341⟩,⟨(R u44 (R u12 Z2257 12) 44),Z5978,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z7207 u104 104),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z512,(R Z4534 u96 96),Z512,Z512⟩,⟨(R u29 Z1473 29),(R (R Z5398 u84 84) u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2507 113),Z6405,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3451,(R Z7503 u24 24),Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4785 u72 72) u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5545,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u124 Z2662 124),Z6726,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3708,(R Z7658 u24 24),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4024 u72 72) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1147,Z5114,Z1147,Z1147⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z5745 u96 96),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u49 Z2907 49),Z6950,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4329,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1360,Z5275,Z1360,Z1360⟩,⟨(R u109 Z2321 109),Z6052,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3182 u64 64),(R Z7249 u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z563 u76 76),Z4588,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1497 93),Z5430,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2526 49),(R (R Z6464 u24 24) u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3505,Z7527,Z3505,Z3505⟩⟩,⟨⟨Z936,(R Z4814 u72 72),Z936,Z936⟩,⟨(R Z1788 u39 39),Z5593,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u38 Z2742 38),Z6777,(R u38 Z2742 38),(R u38 Z2742 38)⟩,⟨Z3771,Z7699,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4147 u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1193,(R Z5146 u96 96),Z1193,Z1193⟩,⟨(R u109 Z2121 109),Z5784,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2983 124),(R Z7011 u104 104),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u103 Z344 103),Z4414,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1393,(R Z5321 u84 84),Z1393,Z1393⟩,⟨(R u45 Z2339 45),Z6184,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u128 (R u124 Z3301 124) 128),Z7321,(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩,⟨⟨Z671,Z4687,Z671,Z671⟩,⟨(R u93 Z1534 93),(R Z5462 u96 96),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2574,(R Z6538 u104 104),Z2574,Z2574⟩,⟨Z3574,(R Z7572 u24 24),Z3574,Z3574⟩⟩,⟨⟨Z991,(R (R Z4838 u72 72) u96 96),Z991,Z991⟩,⟨(R u44 Z1823 44),Z5638,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2782,Z6813,Z2782,Z2782⟩,⟨Z3829,(R Z7746 u104 104),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z139,(R Z4211 u96 96),Z139,Z139⟩,⟨(R u93 Z1286 93),Z5192,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2233,Z5859,Z2233,Z2233⟩,⟨(R u124 Z3026 124),(R Z7095 u24 24),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4490,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1413,(R Z5353 u84 84),Z1413,Z1413⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6350,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3352,(R Z7371 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u80 Z755 80),Z4731,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1591 93),Z5505,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2612 113),(R Z6620 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3637,Z7602,Z3637,Z3637⟩⟩,⟨⟨(R u29 Z1057 29),(R Z4863 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1848,Z5667,Z1848,Z1848⟩,⟨Z2817,Z6835,Z2817,Z2817⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3876,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1082 93),(R (R Z4884 u72 72) u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1867 u104 104),(R Z5689 u106 106),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2828,Z6842,Z2828,Z2828⟩⟩,⟨⟨Z160,Z4235,Z160,Z160⟩,⟨Z1304,(R Z5203 u84 84),Z1304,Z1304⟩,⟨(R Z2239 u108 108),Z5874,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3032 124),(R Z7120 u104 104),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u12 Z471 12),Z4498,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u12 Z1421 12),(R (R Z5368 u84 84) u96 96),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u44 Z2446 44),Z6364,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3384,Z7390,Z3384,Z3384⟩⟩,⟨⟨Z776,(R Z4764 u72 72),Z776,Z776⟩,⟨(R (R Z1627 u16 16) u24 24),Z5526,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2617 113),Z6676,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3645,(R Z7633 u24 24),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3990 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1134,(R Z5078 u84 84),Z1134,Z1134⟩,⟨(R u38 Z1946 38),(R Z5716 u96 96),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u128 Z2868 128),(R Z6889 u24 24),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z247,(R (R Z4288 u84 84) u106 106),Z247,Z247⟩,⟨Z1347,Z5256,Z1347,Z1347⟩,⟨(R u45 Z2303 45),Z5992,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3105,Z7216,Z3105,Z3105⟩⟩,⟨⟨Z550,(R Z4546 u96 96),Z550,Z550⟩,⟨(R u93 Z1484 93),(R Z5406 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2512 113),Z6426,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3458,Z7512,Z3458,Z3458⟩⟩,⟨⟨Z894,(R (R Z4794 u72 72) u84 84),Z894,Z894⟩,⟨(R u38 Z1724 38),Z5572,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u49 Z2682 49),(R Z6752 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3739,(R (R Z7665 u24 24) u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4031 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1170 u24 24),Z5126,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u38 Z2041 38),(R Z5768 u106 106),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u113 Z2939 113),Z6956,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z305,Z4352,Z305,Z305⟩,⟨Z1376,(R Z5297 u106 106),Z1376,Z1376⟩,⟨(R u109 Z2328 109),Z6080,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3232 u64 64),(R Z7308 u24 24),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),(R Z4658 u106 106),(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨(R u29 Z1503 29),Z5441,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2532 49),Z6496,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3519,Z7534,Z3519,Z3519⟩⟩,⟨⟨Z959,(R Z4821 u72 72),Z959,Z959⟩,⟨Z1799,(R Z5602 u96 96),Z1799,Z1799⟩,⟨(R u38 Z2751 38),(R Z6798 u104 104),(R u38 Z2751 38),(R u38 Z2751 38)⟩,⟨Z3797,(R Z7707 u104 104),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4170,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1199,Z5155,Z1199,Z1199⟩,⟨(R u44 Z2152 44),(R Z5841 u106 106),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2999,Z7054,Z2999,Z2999⟩⟩,⟨⟨Z357,Z4446,Z357,Z357⟩,⟨Z1401,(R Z5330 u84 84),Z1401,Z1401⟩,⟨(R u45 Z2385 45),(R Z6204 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3318,(R Z7334 u24 24),Z3318,Z3318⟩⟩,⟨⟨(R u80 Z708 80),Z4696,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1554 29),(R Z5489 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2579 49),Z6560,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3594,Z7579,Z3594,Z3594⟩⟩,⟨⟨Z999,(R Z4845 u72 72),Z999,Z999⟩,⟨(R u44 Z1829 44),Z5646,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2787,(R Z6819 u24 24),Z2787,Z2787⟩,⟨Z3843,Z7789,Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1114,(R Z4889 u72 72),Z1114,Z1114⟩,⟨Z1871,Z5696,Z1871,Z1871⟩,⟨(R u103 Z2832 103),Z6850,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z4247,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1323,(R Z5211 u96 96),Z1323,Z1323⟩,⟨(R u44 Z2244 44),Z5946,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3044,(R Z7176 u24 24),Z3044,Z3044⟩⟩,⟨⟨Z491,(R Z4515 u96 96),Z491,Z491⟩,⟨(R u12 Z1430 12),(R (R Z5375 u84 84) u106 106),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u49 Z2490 49),(R Z6372 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3393,Z7491,Z3393,Z3393⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R Z4773 u72 72) u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5532 u96 96),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R Z2649 u60 60),Z6692,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3656,(R Z7638 u24 24),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4006 u72 72) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1139,(R Z5091 u96 96),Z1139,Z1139⟩,⟨(R u38 Z1950 38),(R (R Z5736 u96 96) u106 106),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u128 Z2875 128),(R Z6909 u104 104),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4300 u84 84),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1353,(R Z5262 u96 96),Z1353,Z1353⟩,⟨(R u109 Z2313 109),Z6008,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7227 u24 24),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z556,(R Z4564 u106 106),Z556,Z556⟩,⟨(R u93 Z1489 93),(R Z5411 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2517 113),Z6440,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3465,Z7517,Z3465,Z3465⟩⟩,⟨⟨Z926,(R Z4801 u72 72),Z926,Z926⟩,⟨(R (R Z1760 u102 102) u106 106),Z5577,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2713 113),(R Z6756 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3761,Z7688,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4046 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1179,Z5136,Z1179,Z1179⟩,⟨(R u38 Z2045 38),(R Z5773 u106 106),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2964,Z6966,Z2964,Z2964⟩⟩,⟨⟨(R Z324 u39 39),Z4370,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1382,Z5302,Z1382,Z1382⟩,⟨(R u45 Z2332 45),Z6116,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3237,(R Z7312 u104 104),Z3237,Z3237⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4670 u106 106),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1507 29),Z5450,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2552 113),Z6516,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3533,(R Z7544 u104 104),Z3533,Z3533⟩⟩,⟨⟨Z980,(R Z4826 u72 72),Z980,Z980⟩,⟨Z1811,(R Z5610 u106 106),Z1811,Z1811⟩,⟨Z2764,Z6804,Z2764,Z2764⟩,⟨Z3818,Z7727,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4182,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1251 u72 72) u96 96),Z5179,(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R u44 Z2197 44),(R Z5846 u106 106),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3016,Z7085,Z3016,Z3016⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4452,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1406,(R (R Z5341 u84 84) u96 96),Z1406,Z1406⟩,⟨(R u45 Z2398 45),(R Z6248 u24 24),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3326,(R Z7345 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u80 Z712 80),Z4704,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1564 29),Z5495,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2589 49),Z6580,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3616,Z7584,Z3616,Z3616⟩⟩,⟨⟨Z1009,(R (R (R Z4852 u72 72) u96 96) u106 106),Z1009,Z1009⟩,⟨Z1834,(R Z5653 u96 96),Z1834,Z1834⟩,⟨Z2796,(R Z6824 u24 24),Z2796,Z2796⟩,⟨Z3852,(R Z7810 u104 104),Z3852,Z3852⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1119 u24 24),(R Z4894 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 Z1917 109),Z5703,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2841,(R Z6858 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z4262 u84 84),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1335,Z5230,Z1335,Z1335⟩,⟨(R u44 (R u12 Z2251 12) 44),Z5968,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7204,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4530 u96 96),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u29 Z1469 29),(R Z5380 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2496 49),Z6392,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3433,Z7496,Z3433,Z3433⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4780 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5540 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2654 u60 60),Z6720,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3679,(R (R Z7644 u24 24) u104 104),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4012 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1144,Z5101,Z1144,Z1144⟩,⟨(R u103 Z2022 103),(R Z5741 u96 96),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u128 Z2884 128),(R Z6947 u24 24),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨Z290,Z4318,Z290,Z290⟩,⟨Z1357,(R Z5267 u96 96),Z1357,Z1357⟩,⟨(R u109 Z2318 109),Z6024,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3179 u64 64),Z7239,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z560 u76 76),Z4575,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1493 93),(R Z5420 u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2523 49),(R Z6452 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3498,(R Z7523 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R Z932 u84 84),(R Z4811 u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1765,Z5583,Z1765,Z1765⟩,⟨Z2731,Z6768,Z2731,Z2731⟩,⟨Z3765,Z7693,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4138,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1183,(R Z5142 u96 96),Z1183,Z1183⟩,⟨(R Z2055 u39 39),Z5779,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u124 Z2973 124),(R Z6984 u104 104),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4394 u106 106),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1388,Z5309,Z1388,Z1388⟩,⟨(R u45 Z2336 45),Z6152,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u128 (R u124 Z3291 124) 128),Z7317,(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4676,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1531 93),(R Z5458 u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2556 113),Z6528,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3564,(R Z7568 u24 24),Z3564,Z3564⟩⟩,⟨⟨(R Z985 u84 84),(R Z4833 u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u44 Z1820 44),(R Z5633 u106 106),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2775,Z6809,Z2775,Z2775⟩,⟨Z3826,Z7735,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4202,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1255 29),Z5186,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2229,Z5855,Z2229,Z2229⟩,⟨(R Z3022 u60 60),Z7090,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u1 Z408 1),Z4467,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1410,(R Z5348 u84 84),Z1410,Z1410⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6272,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3339,(R Z7362 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R Z746 u16 16),Z4718,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1568 29),Z5501,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2603 113),(R Z6608 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3620,(R Z7597 u104 104),Z3620,Z3620⟩⟩,⟨⟨Z1042,(R (R Z4857 u72 72) u96 96),Z1042,Z1042⟩,⟨(R u44 Z1838 44),(R Z5661 u96 96),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2810 u39 39),Z6830,(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3982 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1127,(R Z4900 u72 72),Z1127,Z1127⟩,⟨(R u38 Z1938 38),(R Z5711 u96 96),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R (R Z2862 u24 24) u64 64),Z6872,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4274 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1342,(R Z5247 u96 96),Z1342,Z1342⟩,⟨(R u44 (R u12 Z2260 12) 44),Z5980,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z7209,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4535 u96 96),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1474 29),(R (R Z5399 u84 84) u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2508 113),Z6406,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3452,(R (R Z7504 u24 24) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4788 u72 72) u84 84) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5546,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u124 Z2665 124),(R Z6736 u24 24),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3729,(R (R Z7661 u24 24) u104 104),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4025 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1148,Z5115,Z1148,Z1148⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z5746 u96 96),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u49 Z2908 49),(R Z6951 u104 104),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4342 u106 106),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1368,Z5276,Z1368,Z1368⟩,⟨(R u109 Z2322 109),(R Z6056 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u128 Z3195 128),(R Z7267 u104 104),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4650 u106 106),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1499 93),Z5431,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2527 49),(R Z6472 u24 24),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3506,Z7528,Z3506,Z3506⟩⟩,⟨⟨Z941,(R (R Z4815 u72 72) u96 96),Z941,Z941⟩,⟨Z1789,Z5594,Z1789,Z1789⟩,⟨(R u38 Z2744 38),Z6793,(R u38 Z2744 38),(R u38 Z2744 38)⟩,⟨Z3773,Z7700,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4151,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1195,(R Z5147 u96 96),Z1195,Z1195⟩,⟨(R u109 Z2122 109),Z5785,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2985 124),Z7022,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u103 Z345 103),Z4418,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1394,(R Z5322 u84 84),Z1394,Z1394⟩,⟨(R u109 Z2359 109),(R Z6188 u24 24),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u128 (R u124 Z3302 124) 128),Z7326,(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨(R Z692 u16 16),Z4690,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1535 93),(R Z5463 u96 96),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2575,(R Z6540 u104 104),Z2575,Z2575⟩,⟨Z3575,(R Z7573 u24 24),Z3575,Z3575⟩⟩,⟨⟨Z992,(R Z4839 u72 72),Z992,Z992⟩,⟨Z1824,Z5639,Z1824,Z1824⟩,⟨(R Z2783 u102 102),Z6814,(R Z2783 u102 102),(R Z2783 u102 102)⟩,⟨Z3830,Z7761,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z141,Z4215,Z141,Z141⟩,⟨(R u93 Z1287 93),(R Z5195 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2235,Z5862,Z2235,Z2235⟩,⟨(R u124 Z3028 124),Z7096,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4493,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1414,(R Z5358 u84 84),Z1414,Z1414⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6352,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3357,(R Z7372 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4752 u72 72) u84 84),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1592 93),Z5508,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2613 113),(R Z6624 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3639,Z7603,Z3639,Z3639⟩⟩,⟨⟨Z1065,(R Z4864 u72 72),Z1065,Z1065⟩,⟨Z1854,Z5668,Z1854,Z1854⟩,⟨(R u103 Z2819 103),Z6836,(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3877,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u93 Z1083 93),(R (R Z4885 u72 72) u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1868 u108 108),(R Z5691 u106 106),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u103 Z2829 103),Z6843,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u12 Z161 12),Z4236,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1307,(R Z5204 u84 84),Z1307,Z1307⟩,⟨(R Z2240 u108 108),(R Z5906 u24 24),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3033 124),Z7125,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u12 Z472 12),Z4506,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1424,(R (R Z5369 u84 84) u96 96),Z1424,Z1424⟩,⟨(R (R Z2459 u16 16) u64 64),Z6366,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3385,Z7395,Z3385,Z3385⟩⟩,⟨⟨(R u80 Z807 80),(R Z4766 u72 72),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5527,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2628,Z6680,Z2628,Z2628⟩,⟨Z3647,(R Z7634 u24 24),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3994 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1135,(R Z5084 u84 84),Z1135,Z1135⟩,⟨(R u38 Z1947 38),(R (R Z5732 u96 96) u106 106),(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨Z2870,Z6890,Z2870,Z2870⟩⟩,⟨⟨Z250,(R Z4294 u84 84),Z250,Z250⟩,⟨Z1348,Z5257,Z1348,Z1348⟩,⟨(R u45 Z2305 45),Z5996,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7218,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z551,(R Z4547 u96 96),Z551,Z551⟩,⟨(R u93 Z1485 93),(R Z5407 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2513 113),Z6428,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3460,Z7513,Z3460,Z3460⟩⟩,⟨⟨Z906,(R (R Z4797 u72 72) u84 84),Z906,Z906⟩,⟨Z1736,Z5573,Z1736,Z1736⟩,⟨(R u49 Z2694 49),Z6753,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3756,(R Z7673 u24 24),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4032 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1172 u24 24),Z5128,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u38 Z2042 38),(R Z5769 u106 106),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2942,Z6957,Z2942,Z2942⟩⟩,⟨⟨Z308,Z4353,Z308,Z308⟩,⟨Z1378,Z5298,Z1378,Z1378⟩,⟨Z2329,Z6084,Z2329,Z2329⟩,⟨(R Z3233 u64 64),Z7309,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R Z4659 u106 106),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u29 Z1504 29),Z5444,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2549 113),Z6500,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3527,(R Z7540 u104 104),Z3527,Z3527⟩⟩,⟨⟨Z960,(R Z4822 u72 72),Z960,Z960⟩,⟨Z1800,(R Z5603 u96 96),Z1800,Z1800⟩,⟨(R u38 Z2753 38),Z6800,(R u38 Z2753 38),(R u38 Z2753 38)⟩,⟨Z3799,(R Z7709 u104 104),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4171,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1200,Z5156,Z1200,Z1200⟩,⟨Z2156,(R Z5842 u106 106),Z2156,Z2156⟩,⟨Z3011,Z7082,Z3011,Z3011⟩⟩,⟨⟨Z360,Z4449,Z360,Z360⟩,⟨Z1402,(R Z5334 u84 84),Z1402,Z1402⟩,⟨(R u45 Z2386 45),Z6212,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3319,(R (R Z7335 u24 24) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u80 Z709 80),Z4701,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1555 29),(R Z5490 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2586 49),Z6564,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3613,(R Z7580 u104 104),Z3613,Z3613⟩⟩,⟨⟨Z1003,(R Z4847 u72 72),Z1003,Z1003⟩,⟨Z1830,Z5648,Z1830,Z1830⟩,⟨Z2789,(R Z6820 u24 24),Z2789,Z2789⟩,⟨Z3847,Z7794,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1116 u24 24),(R Z4890 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u45 (R u38 Z1879 38) 45),Z5698,(R u45 (R u38 Z1879 38) 45),(R u45 (R u38 Z1879 38) 45)⟩,⟨(R u103 Z2833 103),Z6851,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4250,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1327,Z5218,Z1327,Z1327⟩,⟨(R u44 (R u12 Z2246 12) 44),Z5956,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z3051,Z7177,Z3051,Z3051⟩⟩,⟨⟨Z502,(R Z4516 u96 96),Z502,Z502⟩,⟨(R u124 Z1443 124),(R Z5376 u84 84),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u49 Z2491 49),Z6378,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3395,Z7492,Z3395,Z3395⟩⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R Z4774 u72 72),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5535 u96 96) u106 106),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2651,Z6696,Z2651,Z2651⟩,⟨Z3672,(R Z7639 u24 24),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4007 u72 72) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1140,Z5097,Z1140,Z1140⟩,⟨(R u103 Z2015 103),(R (R Z5737 u96 96) u106 106),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u128 Z2877 128),Z6918,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4306 u84 84),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1354,(R Z5263 u96 96),Z1354,Z1354⟩,⟨(R u109 Z2314 109),Z6012,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7230 u24 24) u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z557,Z4568,Z557,Z557⟩,⟨(R u93 Z1490 93),(R Z5413 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2519 113),Z6444,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3489,Z7519,Z3489,Z3489⟩⟩,⟨⟨Z927,(R Z4803 u72 72),Z927,Z927⟩,⟨(R Z1761 u102 102),Z5579,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2714 113),Z6761,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3762,(R Z7689 u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z87,(R Z4047 u72 72),Z87,Z87⟩,⟨Z1180,Z5137,Z1180,Z1180⟩,⟨(R u38 Z2046 38),Z5774,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2965,(R Z6971 u24 24),Z2965,Z2965⟩⟩,⟨⟨(R Z325 u39 39),Z4374,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1383,Z5303,Z1383,Z1383⟩,⟨(R u45 Z2333 45),Z6120,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u128 Z3242 128),Z7314,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4671 u106 106),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1508 29),Z5452,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2553 113),Z6520,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3534,Z7552,Z3534,Z3534⟩⟩,⟨⟨Z981,(R (R Z4827 u72 72) u96 96),Z981,Z981⟩,⟨Z1815,Z5612,Z1815,Z1815⟩,⟨Z2769,(R Z6806 u24 24),Z2769,Z2769⟩,⟨Z3820,Z7728,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4183,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u96 96),Z5181,(R (R (R Z1252 u72 72) u84 84) u96 96),(R (R (R Z1252 u72 72) u84 84) u96 96)⟩,⟨(R u44 Z2198 44),(R Z5849 u106 106),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3017,Z7086,Z3017,Z3017⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4454,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1407,(R Z5342 u84 84),Z1407,Z1407⟩,⟨(R u109 Z2409 109),Z6252,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3328,Z7347,Z3328,Z3328⟩⟩,⟨⟨Z722,Z4706,Z722,Z722⟩,⟨(R u29 Z1565 29),Z5497,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2590 49),Z6584,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3617,Z7585,Z3617,Z3617⟩⟩,⟨⟨(R Z1010 u24 24),(R (R Z4853 u72 72) u96 96),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u44 Z1835 44),(R Z5657 u96 96),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2802,(R Z6826 u24 24),Z2802,Z2802⟩,⟨Z3853,Z7835,Z3853,Z3853⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1121 u24 24),(R Z4896 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u38 Z1927 38),Z5704,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2843,(R Z6860 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R u1 Z195 1),(R Z4266 u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1336,Z5234,Z1336,Z1336⟩,⟨(R u44 Z2253 44),Z5974,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z7205,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4531 u96 96),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1470 29),(R Z5381 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2505 49),Z6396,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3434,(R Z7501 u24 24),Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4782 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5541 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u124 Z2659 124),Z6721,(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3689,(R (R Z7652 u24 24) u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4022 u72 72) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1145,Z5109,Z1145,Z1145⟩,⟨(R u103 Z2023 103),(R Z5742 u96 96),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2889 u104 104),Z6948,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R Z294 u72 72),Z4322,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1358,(R Z5270 u106 106),Z1358,Z1358⟩,⟨(R u109 Z2319 109),Z6036,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3180 u64 64),Z7245,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z561 u76 76),Z4576,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1495 93),Z5426,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2524 49),(R Z6456 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3500,Z7525,Z3500,Z3500⟩⟩,⟨⟨(R Z933 u84 84),(R Z4812 u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1786 u39 39),Z5586,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2734,(R Z6771 u104 104),Z2734,Z2734⟩,⟨Z3767,Z7694,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4142,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1184,(R Z5143 u96 96),Z1184,Z1184⟩,⟨(R u45 Z2090 45),Z5781,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u124 Z2976 124),Z6989,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u103 Z342 103),Z4402,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1390,(R Z5317 u84 84),Z1390,Z1390⟩,⟨(R u45 (R u38 Z2337 38) 45),Z6178,(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,⟨(R u128 (R u124 Z3295 124) 128),Z7318,(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4677,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1532 93),(R Z5459 u96 96),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2557 113),Z6534,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3566,(R Z7569 u24 24),Z3566,Z3566⟩⟩,⟨⟨(R Z986 u84 84),(R Z4834 u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1821,(R Z5634 u106 106),Z1821,Z1821⟩,⟨Z2778,(R Z6810 u104 104),Z2778,Z2778⟩,⟨Z3827,(R Z7742 u104 104),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4209 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1267 29),Z5188,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2230,Z5856,Z2230,Z2230⟩,⟨(R Z3023 u60 60),Z7092,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4470 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1411,(R Z5351 u84 84),Z1411,Z1411⟩,⟨(R u109 Z2420 109),Z6276,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3341,Z7364,Z3341,Z3341⟩⟩,⟨⟨(R Z747 u16 16),Z4719,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1569 29),Z5502,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2604 113),(R Z6612 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3632,Z7600,Z3632,Z3632⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4858 u72 72) u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1841,(R Z5662 u96 96),Z1841,Z1841⟩,⟨(R Z2813 u39 39),(R Z6831 u104 104),(R Z2813 u39 39),(R Z2813 u39 39)⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3983 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1128,(R Z4903 u72 72),Z1128,Z1128⟩,⟨(R u38 Z1940 38),(R Z5712 u96 96),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6876,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4275 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1343,Z5248,Z1343,Z1343⟩,⟨(R (R u44 Z2263 44) u60 60),(R Z5981 u24 24),(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨(R u124 Z3093 124),Z7210,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u12 Z519 12),(R Z4536 u96 96),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1477 29),(R (R Z5401 u84 84) u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2509 113),Z6408,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3454,(R Z7506 u24 24),Z3454,Z3454⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4789 u72 72) u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5549,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u124 Z2668 124),Z6737,(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3733,(R (R Z7662 u24 24) u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4026 u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1161,(R Z5116 u96 96),Z1161,Z1161⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z5748 u96 96),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u113 Z2927 113),Z6953,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z4346,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1369,(R Z5293 u106 106),Z1369,Z1369⟩,⟨(R u109 Z2323 109),Z6057,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3209,Z7285,Z3209,Z3209⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R Z4654 u106 106),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨Z1500,(R Z5432 u96 96),Z1500,Z1500⟩,⟨(R u49 Z2529 49),(R Z6476 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3508,Z7529,Z3508,Z3508⟩⟩,⟨⟨Z953,(R Z4816 u72 72),Z953,Z953⟩,⟨(R u103 Z1796 103),Z5597,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u38 Z2748 38),(R Z6794 u24 24),(R u38 Z2748 38),(R u38 Z2748 38)⟩,⟨Z3793,Z7701,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4152,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1196,(R Z5150 u106 106),Z1196,Z1196⟩,⟨(R Z2133 u106 106),Z5788,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u124 Z2987 124),Z7029,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u103 Z346 103),Z4422,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1395,(R Z5323 u84 84),Z1395,Z1395⟩,⟨(R u109 Z2365 109),Z6192,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u128 Z3304 128),Z7327,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨(R Z693 u16 16),Z4691,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1536 93),Z5468,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2576 49),Z6548,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3578,(R Z7575 u24 24),Z3578,Z3578⟩⟩,⟨⟨Z993,(R (R Z4842 u72 72) u106 106),Z993,Z993⟩,⟨(R u44 Z1826 44),Z5642,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2784 u102 102),Z6815,(R Z2784 u102 102),(R Z2784 u102 102)⟩,⟨Z3831,(R Z7770 u104 104),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4216,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u93 Z1292 93),(R Z5196 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2236 u108 108),Z5864,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3029 124),(R Z7107 u24 24),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4494,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u12 Z1416 12),(R Z5359 u84 84),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2424 109),(R Z6356 u24 24),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3359,(R Z7373 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4757 u72 72) u96 96),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1593 93),(R Z5510 u96 96),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2614 113),Z6656,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3641,(R Z7606 u104 104),Z3641,Z3641⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4866 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1860,Z5670,Z1860,Z1860⟩,⟨Z2820,Z6837,Z2820,Z2820⟩,Z3873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28364 ok28364)
