import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s41839 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 7969885253729721565240) (lf 57349)) (node (lf 56628003266567) (lf 954862087988478004) (lf 56628003266567) (lf 56628003266567)) (node (lf 1035937878814244998) (lf 95665565319214) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990885) (lf 127553751547984) (lf 1990885) (lf 1990885))) (node (node (lf 7305658333200028598407) (lf 3424567) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11142328850567594852390) (lf 7527082309176361648144) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130306960629901) (lf 954873077803106376) (lf 130306960629901) (lf 130306960629901)) (node (lf 13282196222757368004680) (lf 1062924286098538504) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 81604190059559036492267526) (lf 3490145) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 65424633159703) (lf 100067638165556) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308436063486623812) (lf 972862741059141644) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1144046262788341934) (lf 1044913185855504398) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 118209782145171) (lf 11543085091) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523341879) (lf 139654083887216) (lf 8523341879) (lf 8523341879)) (node (lf 12691900407449987481672) (lf 91269867634726) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 140204310323383) (lf 11006509092) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1335435) (lf 3490065) (lf 8781713129760258621496) (lf 1335435)) (node (lf 15637733541) (lf 963880282359513160) (lf 15637733541) (lf 15637733541)) (node (lf 44535120437257) (lf 7822320306140008218676) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258181) (lf 1099009161364930670) (lf 7047258181) (lf 7047258181))) (node (node (lf 1006739467) (lf 3178821) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 918813496874467344) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364581849158054887438) (lf 1144026463994495052) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16040943819) (lf 108861046964236) (lf 16040943819) (lf 16040943819))) (node (node (lf 9346855575561) (lf 3211631) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651925158) (lf 117659958689846) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9002984002601856041108) (lf 1130485979774369812) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1990771) (lf 127553281785876) (lf 1990771) (lf 1990771))) (node (node (lf 2326540) (lf 13423108168) (lf 2326540) (lf 2326540)) (node (lf 175926223028280) (lf 9371864810638310735902) (lf 175926223028280) (lf 175926223028280)) (node (lf 2056413) (lf 1269840) (lf 2056413) (lf 2056413)) (node (lf 66528306077753) (lf 8707745999584586399782) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 9463472261) (lf 3408159) (lf 972886377069412422) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 117658683899990) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119310502109321) (lf 864791192066850870) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443547813) (lf 8707538817509052563464) (lf 16443547813) (lf 16443547813))) (node (node (lf 1140957189) (lf 3457357) (lf 1140957189) (lf 1140957189)) (node (lf 64325255864357) (lf 10603839518) (lf 64325255864357) (lf 64325255864357)) (node (lf 62128917192781) (lf 9372026971011221946454) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057823949) (lf 6125057700878335901710) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3422740499) (lf 3424633) (lf 3422740499) (lf 3422740499)) (node (lf 105565532897460) (lf 116561655005256) (lf 105565532897460) (lf 105565532897460)) (node (lf 122610110881943) (lf 16845553686) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121131093) (lf 9076536757075279380502) (lf 8121131093) (lf 8121131093))) (node (node (lf 15101075601) (lf 14362632278) (lf 15101075601) (lf 15101075601)) (node (lf 1728707) (lf 8265006130714777223212) (lf 1728707) (lf 1728707)) (node (lf 1826911) (lf 101165472284728) (lf 1826911) (lf 1826911)) (node (lf 1720444884563640382) (lf 130855037943876) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1543626759) (lf 3326247) (lf 1098997064119550032) (lf 1543626759)) (node (lf 95119232770189) (lf 123154966773776) (lf 95119232770189) (lf 95119232770189)) (node (lf 1053954476615417994) (lf 8855401025763917086774) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638257863) (lf 7231952413996934955016) (lf 15638257863) (lf 15638257863))) (node (node (lf 774698310208405636) (lf 3490135) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702859460773) (lf 123156845821996) (lf 134702859460773) (lf 134702859460773)) (node (lf 5839151123) (lf 1130537656016338952) (lf 5839151123) (lf 5839151123)) (node (lf 69826438324271) (lf 134149948997646) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 117110136283283) (lf 3473791) (lf 117110136283283) (lf 117110136283283)) (node (lf 2056371) (lf 16107044942) (lf 2056371) (lf 2056371)) (node (lf 1777753) (lf 1130494776941264932) (lf 1777753) (lf 1777753)) (node (lf 69827109511283) (lf 8560181045397803286550) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 10773348927599370608674) (lf 17046683715) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8412670172895966150788) (lf 6715425586424339398702) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17114587295) (lf 1130537660042870852) (lf 17114587295) (lf 17114587295)) (node (lf 139654084690112) (lf 127557845188696) (lf 139654084690112) (lf 139654084690112))))) (node (node (node (node (lf 548871) (lf 3211529) (lf 1044936275599687736) (lf 548871)) (node (lf 88859811120685952352403462) (lf 900819985864613942) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453701) (lf 8855401021365870575662) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990887) (lf 134150821412944) (lf 1990887) (lf 1990887))) (node (node (lf 9740205138888510980100) (lf 3359035) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 96218744414351) (lf 810727105817378832) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062970472097464460) (lf 1144024264971239496) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175145191) (lf 8707836055084459556872) (lf 16175145191) (lf 16175145191))) (node (node (lf 87420906365063) (lf 3195235) (lf 87420906365063) (lf 87420906365063)) (node (lf 93696104703966975552176150) (lf 12080234548) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 117112149942421) (lf 1130484879860072462) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856946257) (lf 1107963581578215438) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118209782145159) (lf 11678277678) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953575607) (lf 783713204634501150) (lf 12953575607) (lf 12953575607)) (node (lf 123709622493385) (lf 1044926383417786406) (lf 123709622493385) (lf 123709622493385)) (node (lf 1144050111280365750) (lf 130852890460196) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 7158066364012550996100) (lf 3277077) (lf 972885277557784644) (lf 7158066364012550996100)) (node (lf 12416491657) (lf 109964249989192) (lf 12416491657) (lf 12416491657)) (node (lf 57730333810761) (lf 9371846808334429126708) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315693605) (lf 1130538762775740532) (lf 7315693605) (lf 7315693605))) (node (node (lf 9597722763) (lf 3293509) (lf 9597722763) (lf 9597722763)) (node (lf 7717969971) (lf 1143993478645661712) (lf 7717969971) (lf 7717969971)) (node (lf 53331750412365) (lf 116556286296142) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584194667) (lf 135249326424076) (lf 7584194667) (lf 7584194667))) (node (node (lf 10035389073414974177288) (lf 3375473) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9076653868811560468630) (lf 139650191573046) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426915254355) (lf 16845537300) (lf 65426915254355) (lf 65426915254355)) (node (lf 13651122103080490516530) (lf 135249863294996) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 1288081172555022350) (lf 13691543628) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12953575609) (lf 1144001175227056158) (lf 12953575609) (lf 12953575609)) (node (lf 2056415) (lf 15570526312) (lf 2056415) (lf 2056415)) (node (lf 13872496543863466033208) (lf 8560262118987189125158) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 10000375941) (lf 3522847) (lf 1107994367903793222) (lf 10000375941)) (node (lf 11745452171) (lf 139651063988344) (lf 11745452171) (lf 11745452171)) (node (lf 972888033719779464) (lf 7822320307239519846454) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7449944167) (lf 91268592222216) (lf 7449944167) (lf 7449944167))) (node (node (lf 3020005381) (lf 3457359) (lf 3020005381) (lf 3020005381)) (node (lf 11363716797751741530132) (lf 131951999451166) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 53331750363153) (lf 16845438984) (lf 53331750363153) (lf 53331750363153)) (node (lf 1080994218402152652) (lf 7305649321597894688782) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 14161191059) (lf 3219847) (lf 14161191059) (lf 14161191059)) (node (lf 172627486720042) (lf 13422755912) (lf 172627486720042) (lf 172627486720042)) (node (lf 135804116164807) (lf 1130512368188047382) (lf 135804116164807) (lf 135804116164807)) (node (lf 7852564533) (lf 107762206408726) (lf 7852564533) (lf 7852564533))) (node (node (lf 123158188507280) (lf 15033172035) (lf 123158188507280) (lf 123158188507280)) (node (lf 97926681079912863791333380) (lf 7822320301741961707564) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510338079) (lf 1130537659237564472) (lf 6510338079) (lf 6510338079)) (node (lf 17114783983) (lf 118760544075846) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 4764917767) (lf 3326251) (lf 1099005860212703312) (lf 4764917767)) (node (lf 130303739076749) (lf 6420178585559972954128) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 9371954895824997842998) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911015) (lf 882780299124572168) (lf 16040911015) (lf 16040911015))) (node (node (lf 918828891447050372) (lf 3293529) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857885867424759956) (lf 98967723868206) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916691) (lf 1130484879725854732) (lf 14295916691) (lf 14295916691)) (node (lf 110620845065368920025317422) (lf 828740402130911246) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 116560313360530) (lf 10939924496) (lf 116560313360530) (lf 116560313360530)) (node (lf 9224227824150015983770) (lf 123159530176596) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 53332287348809) (lf 1130511269615927332) (lf 53332287348809) (lf 53332287348809)) (node (lf 69827109511223) (lf 1107967979624726550) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 11611185285) (lf 918821190502998046) (lf 11611185285) (lf 11611185285)) (node (lf 56630687948871) (lf 8264961095818015064110) (lf 56630687948871) (lf 56630687948871)) (node (lf 193520556818520) (lf 972886381565771846) (lf 193520556818520) (lf 193520556818520)) (node (lf 3195139) (lf 135254426697816) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 1107986671322398776) (lf 1204357)) (node (lf 12282290311) (lf 1080963977066709046) (lf 12282290311) (lf 12282290311)) (node (lf 48933703852103) (lf 7379517383576880857140) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925315) (lf 1044953871208480856) (lf 1925315) (lf 1925315))) (node (node (lf 9731907719) (lf 3350935) (lf 9731907719) (lf 9731907719)) (node (lf 131404458746023) (lf 9371765723749927010320) (lf 131404458746023) (lf 131404458746023)) (node (lf 61028331806791) (lf 9371909869724328706120) (lf 61028331806791) (lf 61028331806791)) (node (lf 15638241481) (lf 8781713103371979554824) (lf 15638241481) (lf 15638241481))) (node (node (lf 96217938911367) (lf 3178857) (lf 96217938911367) (lf 96217938911367)) (node (lf 135802102669463) (lf 131953475846196) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704738771093) (lf 747682759824424974) (lf 134704738771093) (lf 134704738771093)) (node (lf 1657386792662171728) (lf 8781695092272004923406) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 963870385950048390) (lf 12080144436) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819292335) (lf 819741998834958366) (lf 12819292335) (lf 12819292335)) (node (lf 123159866671304) (lf 1107976778201088038) (lf 123159866671304) (lf 123159866671304)) (node (lf 9372058511608756486326) (lf 9076680879959936892964) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 2483101701) (lf 3277079) (lf 1098986069003206724) (lf 2483101701)) (node (lf 101166211170440) (lf 112163272900684) (lf 101166211170440) (lf 101166211170440)) (node (lf 99135754491495030974873608) (lf 1080962874132250676) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15906709733) (lf 8707493781512778776584) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624270987) (lf 3227975) (lf 13624270987) (lf 13624270987)) (node (lf 16308936883) (lf 1143993478646005776) (lf 16308936883) (lf 16308936883)) (node (lf 62127843434569) (lf 123153356161102) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584194605) (lf 972854491232206860) (lf 7584194605) (lf 7584194605))) (node (node (lf 9731956877) (lf 3539313) (lf 9731956877) (lf 9731956877)) (node (lf 66524816023607) (lf 116561118134336) (lf 66524816023607) (lf 66524816023607)) (node (lf 47834326425623) (lf 1130522263658627092) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577880275) (lf 8707745989688981749780) (lf 16577880275) (lf 16577880275))) (node (node (lf 10671546511) (lf 1335374) (lf 10671546511) (lf 10671546511)) (node (lf 1581241) (lf 8855220876281263800364) (lf 1581241) (lf 1581241)) (node (lf 1728667) (lf 15973179502) (lf 1728667) (lf 1728667)) (node (lf 2056435) (lf 12348686392) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221666949) (lf 3260709) (lf 9002983994349209714758) (lf 13221666949)) (node (lf 1417261) (lf 98965710602256) (lf 1417261) (lf 1417261)) (node (lf 1044953874296242312) (lf 900819989085880374) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7986864231) (lf 107761266884616) (lf 7986864231) (lf 7986864231))) (node (node (lf 81000834017446539126980612) (lf 3342673) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 134702322573461) (lf 98967589650476) (lf 134702322573461) (lf 134702322573461)) (node (lf 101553310987325458780586000) (lf 1130512367248523272) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1080994217999302828) (lf 9076536752677232869390) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 7748434236364146507923) (lf 3441021) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548443) (lf 117661435084876) (lf 1548443) (lf 1548443)) (node (lf 122609976533143) (lf 1130522263792844822) (lf 122609976533143) (lf 122609976533143)) (node (lf 134705544077493) (lf 129752439291926) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 319523) (lf 16107044931) (lf 319523) (lf 319523)) (node (lf 112713432342661) (lf 9371846803936382615596) (lf 112713432342661) (lf 112713432342661)) (node (lf 8523604047) (lf 1130512371275055172) (lf 8523604047) (lf 8523604047)) (node (lf 17114734817) (lf 134153707094086) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 11208302727) (lf 3359023) (lf 8781695132953935151192) (lf 11208302727)) (node (lf 1062952877763674252) (lf 7379409277394614468624) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12248998395249496195084) (lf 900825486644019264) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 9076870068535266164902) (lf 8781532959386884407304) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 25840603766799) (lf 3440987) (lf 25840603766799) (lf 25840603766799)) (node (lf 1499191) (lf 112161863598126) (lf 1499191) (lf 1499191)) (node (lf 8929188018558074372242) (lf 747682759690207244) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192058031) (lf 8560172033800502018062) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 30238650327059) (lf 900799095143424016) (lf 30238650327059) (lf 30238650327059)) (node (lf 105565801316524) (lf 123159664394326) (lf 105565801316524) (lf 105565801316524)) (node (lf 66526963769429) (lf 1130537657895387172) (lf 66526963769429) (lf 66526963769429)) (node (lf 69826975162455) (lf 9076897045045469675542) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 15369281669) (lf 819749701120606252) (lf 15369281669) (lf 15369281669)) (node (lf 98531217785703672605851654) (lf 9371810776238875213870) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1843421) (lf 1130533262130511942) (lf 1843421) (lf 1843421)) (node (lf 3285391) (lf 135255500439656) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204359) (lf 3244303) (lf 8707908139066776682552) (lf 1204359)) (node (lf 127005875364007) (lf 1144021519950659638) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166964745) (lf 7379562419573154644020) (lf 48933166964745) (lf 48933166964745)) (node (lf 8929278100447367282850) (lf 1130538760896692312) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13490004101) (lf 3473729) (lf 13490004101) (lf 13490004101)) (node (lf 1071961176664260774) (lf 900799098364952592) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 61028197556239) (lf 9372026963314640552008) (lf 61028197556239) (lf 61028197556239)) (node (lf 7449960523) (lf 90169349013516) (lf 7449960523) (lf 7449960523))) (node (node (lf 783713206245908618) (lf 3342697) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 105015642742935) (lf 109963377180726) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704470204565) (lf 1130512367651176462) (lf 134704470204565) (lf 134704470204565)) (node (lf 16175194349) (lf 107762072190996) (lf 16175194349) (lf 16175194349))) (node (node (lf 1269907) (lf 12885426211) (lf 1269907) (lf 1269907)) (node (lf 17114325167) (lf 900806792127774750) (lf 17114325167) (lf 17114325167)) (node (lf 190221820510282) (lf 13154607172) (lf 190221820510282) (lf 190221820510282)) (node (lf 66528440295513) (lf 11140726822) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 4630618117) (lf 3473693) (lf 9002983993249698086980) (lf 4630618117)) (node (lf 127555698196616) (lf 117658683621454) (lf 127555698196616) (lf 127555698196616)) (node (lf 128107668906183) (lf 9371900851529957670964) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443613413) (lf 9076437670186895654920) (lf 16443613413) (lf 16443613413))) (node (node (lf 1140957195) (lf 3375433) (lf 1140957195) (lf 1140957195)) (node (lf 8929043885775664726162) (lf 100066161770526) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843434513) (lf 9372026969911710318676) (lf 62127843434513) (lf 62127843434513)) (node (lf 110016382146554406048989228) (lf 6051198666989325418510) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1204243) (lf 3342709) (lf 1204243) (lf 1204243)) (node (lf 106115288719541) (lf 12885884992) (lf 106115288719541) (lf 106115288719541)) (node (lf 103367511432038939215151126) (lf 1130493676490096662) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007157) (lf 9076897043945958047764) (lf 2007157) (lf 2007157))) (node (node (lf 8191210140077751713934) (lf 14228414548) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 680003) (lf 8855247897879028072492) (lf 680003) (lf 680003)) (node (lf 15101305045) (lf 16510050422) (lf 15101305045) (lf 15101305045)) (node (lf 3113068) (lf 108864805060676) (lf 3113068) (lf 3113068)))) (node (node (node (lf 1006706695) (lf 3211559) (lf 9076897071433748742214) (lf 1006706695)) (node (lf 59926403915789) (lf 112159850332176) (lf 59926403915789) (lf 59926403915789)) (node (lf 99740291179273090748661770) (lf 100063611830326) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986798631) (lf 127552476479496) (lf 7986798631) (lf 7986798631))) (node (node (lf 95117487743109) (lf 3539285) (lf 95117487743109) (lf 95117487743109)) (node (lf 101716973625493) (lf 112161729380396) (lf 101716973625493) (lf 101716973625493)) (node (lf 101553901350691461164236816) (lf 1130522262853320712) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 69826572574799) (lf 118756785979406) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3556941829) (lf 3359103) (lf 3556941829) (lf 3556941829)) (node (lf 1564827) (lf 139651667968076) (lf 1564827) (lf 1564827)) (node (lf 9076798002144061571222) (lf 1130537656955863062) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1103514964915290292) (lf 9076626829067826954262) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1368227) (lf 983107) (lf 1368227) (lf 1368227)) (node (lf 8412670172896167502018) (lf 94566053691436) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17114603743) (lf 1130522266879852612) (lf 17114603743) (lf 17114603743)) (node (lf 17047617760) (lf 15838576720) (lf 17047617760) (lf 17047617760)))) (node (node (node (lf 13355835527) (lf 3424565) (lf 9076897081329353392216) (lf 13355835527)) (node (lf 61026049810471) (lf 6641611572038928285712) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886871693) (lf 954868682172563520) (lf 130305886871693) (lf 130305886871693)) (node (lf 66528037642313) (lf 8707754990291166740488) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 43432789794827) (lf 3318163) (lf 43432789794827) (lf 43432789794827)) (node (lf 65424767508503) (lf 123156980039726) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327403610181) (lf 1130511268005314572) (lf 64327403610181) (lf 64327403610181)) (node (lf 1144046262788374758) (lf 8560181040999756775438) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 47832447049751) (lf 963859940119330832) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362592287) (lf 131956428636256) (lf 4362592287) (lf 4362592287)) (node (lf 12691792317210438565960) (lf 1130504672680280102) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 140204310421719) (lf 9076545771971115532324) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8412526040113556504708) (lf 1144008874291871788) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118210990497927) (lf 9371846805035894243374) (lf 118210990497927) (lf 118210990497927)) (node (lf 942183) (lf 1107994370387132486) (lf 942183) (lf 942183)) (node (lf 3350935) (lf 135255903092846) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 548869) (lf 3547567) (lf 8781541992974418231352) (lf 548869)) (node (lf 10847144912193109418018) (lf 963869287243235380) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8486466154191170060422) (lf 8265096203806836424750) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876163) (lf 138004279394384) (lf 1876163) (lf 1876163))) (node (node (lf 1122313) (lf 3506487) (lf 1122313) (lf 1122313)) (node (lf 11142328842320922066958) (lf 810727102998806544) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1062970472097464516) (lf 963880277192065096) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13282196226605860044872) (lf 1071931485487497224) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 81605370723237347941498886) (lf 3514795) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 93694038668630720082395158) (lf 105565196386356) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12544308436063486623764) (lf 1044920335097200652) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1144045712696983726) (lf 1062927584633421838) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 100615985488007) (lf 11544059948) (lf 100615985488007) (lf 100615985488007)) (node (lf 4228243487) (lf 17046683768) (lf 4228243487) (lf 4228243487)) (node (lf 123709622509781) (lf 137999850012710) (lf 123709622509781) (lf 123709622509781)) (node (lf 140204310192311) (lf 118758262374436) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1597579) (lf 3522833) (lf 9076897063737167347768) (lf 1597579)) (node (lf 12416508041) (lf 963880284506996808) (lf 12416508041) (lf 12416508041)) (node (lf 57730333745221) (lf 7896107282434980642868) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047258149) (lf 1108016360619688046) (lf 7047258149) (lf 7047258149))) (node (node (lf 2885787659) (lf 3195205) (lf 2885787659) (lf 2885787659)) (node (lf 1466419) (lf 9371864802941729341456) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465358) (lf 1080976068808933452) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943787) (lf 9395896332) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361898509) (lf 3285391) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076653869361651925142) (lf 123157516910646) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002017000365523092) (lf 1130493676355878932) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986913395) (lf 129752305074196) (lf 7986913395) (lf 7986913395))) (node (node (lf 19059081228) (lf 13422362691) (lf 19059081228) (lf 19059081228)) (node (lf 175926223028280) (lf 963857187447881758) (lf 175926223028280) (lf 175926223028280)) (node (lf 1810587) (lf 2056272) (lf 1810587) (lf 1810587)) (node (lf 66528305946681) (lf 9076689888258703278118) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 10000343173) (lf 3440927) (lf 1044943972181082182) (lf 10000343173)) (node (lf 11745468587) (lf 117660831383638) (lf 11745468587) (lf 11745468587)) (node (lf 128106595131529) (lf 9371810780636921724982) (lf 128106595131529) (lf 128106595131529)) (node (lf 15369543845) (lf 90169080578056) (lf 15369543845) (lf 15369543845))) (node (node (lf 3020038157) (lf 3490125) (lf 3020038157) (lf 3020038157)) (node (lf 64325255864341) (lf 116558836432926) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750395921) (lf 1144037459111116896) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057823917) (lf 90169483231246) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5570224147) (lf 3449251) (lf 5570224147) (lf 5570224147)) (node (lf 516147) (lf 117661166649416) (lf 516147) (lf 516147)) (node (lf 135804250415303) (lf 1130504671606538262) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121131061) (lf 91269531746326) (lf 8121131061) (lf 8121131061))) (node (node (lf 12886196368) (lf 14362001475) (lf 12886196368) (lf 12886196368)) (node (lf 1613893) (lf 8855301941074556616748) (lf 1613893) (lf 1613893)) (node (lf 6510338135) (lf 138001057972280) (lf 6510338135) (lf 6510338135)) (node (lf 1720444884563509310) (lf 134153572876356) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 2617368583) (lf 3162411) (lf 1108004263508508752) (lf 2617368583)) (node (lf 130303739125925) (lf 131951059927056) (lf 130303739125925) (lf 130303739125925)) (node (lf 1679437) (lf 963870383869182006) (lf 1679437) (lf 1679437)) (node (lf 15638257831) (lf 828737103596027912) (lf 15638257831) (lf 15638257831))) (node (node (lf 918813498284261508) (lf 3178841) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702322458773) (lf 131952938975276) (lf 134702322458773) (lf 134702322458773)) (node (lf 102158438002440724053245970) (lf 1130538755527983112) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 69826438291535) (lf 135249460641806) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 117110136283269) (lf 3506559) (lf 117110136283269) (lf 117110136283269)) (node (lf 1400987) (lf 983118) (lf 1400987) (lf 1400987)) (node (lf 53332287348821) (lf 11007123492) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528440377431) (lf 9002902903167637831702) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 10773348923200854310916) (lf 783715955963707422) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630279) (lf 810743598491795502) (lf 1630279) (lf 1630279)) (node (lf 1843297) (lf 1130538759554515012) (lf 1843297) (lf 1843297)) (node (lf 16107962560) (lf 129756868477016) (lf 16107962560) (lf 16107962560))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227913) (lf 1062950674377605176) (lf 77978150488493595035746308)) (node (lf 12282355879) (lf 900827140072210486) (lf 12282355879) (lf 12282355879)) (node (lf 48933166964805) (lf 9371909855430677545006) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892547) (lf 138005084799056) (lf 1892547) (lf 1892547))) (node (node (lf 1188989884648439812) (lf 3391803) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 131403384971431) (lf 7379517363785671557136) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707854107422429315212) (lf 8265105225299742343240) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15638257865) (lf 9076770936559321677832) (lf 15638257865) (lf 15638257865))) (node (node (lf 96216999387271) (lf 3228003) (lf 96216999387271) (lf 96216999387271)) (node (lf 93696104730989123407757334) (lf 116560312827956) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510599237781) (lf 698140415144149006) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129856913489) (lf 8560262105793049591822) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 819742003734659206) (lf 11677491246) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953575599) (lf 7379508364282998194206) (lf 12953575599) (lf 12953575599)) (node (lf 123159866687700) (lf 1071947981182058534) (lf 123159866687700) (lf 123159866687700)) (node (lf 1144050111280234678) (lf 134151425392676) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 1089541) (lf 3326229) (lf 1044942872669454404) (lf 1089541)) (node (lf 15637880997) (lf 1144024267454660680) (lf 15637880997) (lf 15637880997)) (node (lf 48933703852041) (lf 918833285265195060) (lf 48933703852041) (lf 48933703852041)) (node (lf 7852564549) (lf 76974940848136) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476770955) (lf 3342661) (lf 11476770955) (lf 11476770955)) (node (lf 7717937171) (lf 954842293893496848) (lf 7717937171) (lf 7717937171)) (node (lf 62127843434573) (lf 1080981565829988430) (lf 62127843434573) (lf 62127843434573)) (node (lf 7315742797) (lf 7231952416195958210572) (lf 7315742797) (lf 7315742797))) (node (node (lf 1225023080250851340) (lf 3408241) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1515577) (lf 109964048269376) (lf 1515577) (lf 1515577)) (node (lf 65426915254343) (lf 1130504671472320532) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577896691) (lf 7305739396888977145876) (lf 16577896691) (lf 16577896691))) (node (node (lf 1288081174635470870) (lf 13690830915) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1581247) (lf 9371909846634584522782) (lf 1581247) (lf 1581247)) (node (lf 1826971) (lf 16846225512) (lf 1826971) (lf 1826971)) (node (lf 13872496543862660726840) (lf 8707836071577133973542) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 11074117765) (lf 3178789) (lf 8560262136579375169606) (lf 11074117765)) (node (lf 15772016811) (lf 86871082516496) (lf 15772016811) (lf 15772016811)) (node (lf 1044945627757707400) (lf 7896107283534492270646) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7986815079) (lf 7305658325498614562824) (lf 7986815079) (lf 7986815079))) (node (node (lf 5167489029) (lf 3178833) (lf 5167489029) (lf 5167489029)) (node (lf 101716973740197) (lf 10604183582) (lf 101716973740197) (lf 101716973740197)) (node (lf 62127843385361) (lf 1130504670667014152) (lf 62127843385361) (lf 62127843385361)) (node (lf 1080994218402152620) (lf 7969732108252646506510) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 12013723795) (lf 3375485) (lf 12013723795) (lf 12013723795)) (node (lf 1564861) (lf 139651399532616) (lf 1564861) (lf 1564861)) (node (lf 118211661586583) (lf 85222218137622) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852433461) (lf 108861718052886) (lf 7852433461) (lf 7852433461))) (node (node (lf 15033958544) (lf 15033983072) (lf 15033958544) (lf 15033958544)) (node (lf 97926681115941660810297348) (lf 8265042159511796252716) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6376054863) (lf 1107986673805738040) (lf 6376054863) (lf 6376054863)) (node (lf 17114783935) (lf 127556637229126) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 4765048839) (lf 3391789) (lf 1108013059601662032) (lf 4765048839)) (node (lf 846771849111306380) (lf 6641539514444890226704) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928820162573) (lf 1144014369366933558) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577781959) (lf 7969876220142187741192) (lf 16577781959) (lf 16577781959))) (node (node (lf 918828891648401540) (lf 3342681) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 9002839869819446395028) (lf 100067235512366) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309215443) (lf 698140415009931276) (lf 16309215443) (lf 16309215443)) (node (lf 140203907735787) (lf 8781478919489890746382) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 954862087049461892) (lf 9664225296) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953559221) (lf 131955623329876) (lf 12953559221) (lf 12953559221)) (node (lf 66526963769431) (lf 891802896575283236) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528440148023) (lf 8560262110191096102934) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 15369347237) (lf 89620801503262) (lf 15369347237) (lf 15369347237)) (node (lf 47834057990151) (lf 819750797746552878) (lf 47834057990151) (lf 47834057990151)) (node (lf 193520556818512) (lf 1130522267014070342) (lf 193520556818512) (lf 193520556818512)) (node (lf 3219847) (lf 129757942218856) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 3178765) (lf 8560262128882793775160) (lf 1335429)) (node (lf 15503646887) (lf 100066497855542) (lf 15503646887) (lf 15503646887)) (node (lf 57729796874311) (lf 7527091336166825705524) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925283) (lf 1071975468972752984) (lf 1925283) (lf 1925283))) (node (node (lf 110510650499207) (lf 3375425) (lf 110510650499207) (lf 110510650499207)) (node (lf 131403384938639) (lf 900799095546380304) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523106831) (lf 1008916275747618888) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175145161) (lf 9003074032256896827400) (lf 16175145161) (lf 16175145161))) (node (node (lf 6420178585566483398790) (lf 3211625) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 100617327796375) (lf 12080578612) (lf 100617327796375) (lf 100617327796375)) (node (lf 134705007206597) (lf 10403037198) (lf 134705007206597) (lf 134705007206597)) (node (lf 1657386792662138960) (lf 90169885884436) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 963870386419851398) (lf 12214255651) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12819292319) (lf 8264961087021922041886) (lf 12819292319) (lf 12819292319)) (node (lf 778323) (lf 1130538757541249062) (lf 778323) (lf 778323)) (node (lf 66528440393833) (lf 8560262117887677497380) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 4630585349) (lf 3326231) (lf 1107993268392165444) (lf 4630585349)) (node (lf 127555698213028) (lf 1008918477656555596) (lf 127555698213028) (lf 127555698213028)) (node (lf 119310502125765) (lf 98964100202548) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443580645) (lf 9076428662987640897544) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624500363) (lf 3260743) (lf 13624500363) (lf 13624500363)) (node (lf 12282388627) (lf 94568603549726) (lf 12282388627) (lf 12282388627)) (node (lf 44535523123217) (lf 131949449314382) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129722466349) (lf 1044912086343876620) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9731956873) (lf 3359091) (lf 9731956873) (lf 9731956873)) (node (lf 66524816023605) (lf 117660629778496) (lf 66524816023605) (lf 66524816023605)) (node (lf 65426781003799) (lf 1130534358286712852) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577880243) (lf 9002893894868871446548) (lf 16577880243) (lf 16577880243))) (node (node (lf 12819095703) (lf 639043) (lf 12819095703) (lf 12819095703)) (node (lf 565315) (lf 783720901215895596) (lf 565315) (lf 565315)) (node (lf 2056395) (lf 16846274670) (lf 2056395) (lf 2056395)) (node (lf 2056427) (lf 118759604551736) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13221798021) (lf 3309861) (lf 9076770970644182138950) (lf 13221798021)) (node (lf 24741897609229) (lf 100065222246416) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 9371846809433940754486) (lf 1663051) (lf 1663051)) (node (lf 7449927751) (lf 108860778528776) (lf 7449927751) (lf 7449927751))) (node (node (lf 95117487743115) (lf 3293523) (lf 95117487743115) (lf 95117487743115)) (node (lf 103916265447589) (lf 100067101294636) (lf 103916265447589) (lf 103916265447589)) (node (lf 101553901283135817486237712) (lf 85221278613512) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1957999) (lf 101164599672846) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 3473789) (lf 1220629) (lf 1220629)) (node (lf 2056381) (lf 123158993305676) (lf 2056381) (lf 2056381)) (node (lf 135804116066455) (lf 1044920335768289302) (lf 135804116066455) (lf 135804116066455)) (node (lf 134706416615636) (lf 135249997512726) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 352291) (lf 16107724912) (lf 352291) (lf 352291)) (node (lf 125908377215173) (lf 963864884029276204) (lf 125908377215173) (lf 125908377215173)) (node (lf 6375989279) (lf 107762542051396) (lf 6375989279) (lf 6375989279)) (node (lf 17114734785) (lf 135253218738246) (lf 17114734785) (lf 17114734785)))) (node (node (node (lf 13355786375) (lf 3457327) (lf 9003056061838852423768) (lf 13355786375)) (node (lf 8707709974640019669132) (lf 711647914015047696) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124497688531386380) (lf 918839885153534016) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1908841) (lf 891787498379329544) (lf 1908841) (lf 1908841))) (node (node (lf 43432789811215) (lf 3473755) (lf 43432789811215) (lf 43432789811215)) (node (lf 65424767508531) (lf 11677581358) (lf 65424767508531) (lf 65424767508531)) (node (lf 1744981) (lf 10403020812) (lf 1744981) (lf 1744981)) (node (lf 140203907735727) (lf 8707745986390446866446) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 47830836371475) (lf 918813493921603600) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564735) (lf 131955757547606) (lf 1564735) (lf 1564735)) (node (lf 66526426865737) (lf 1130538757407031332) (lf 66526426865737) (lf 66526426865737)) (node (lf 69826975162423) (lf 91270471270436) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 99517413499013) (lf 918828892922937388) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821732469624815622) (lf 900815588220796974) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1843417) (lf 1071965573368102982) (lf 1843417) (lf 1843417)) (node (lf 3293443) (lf 130857722298476) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335431) (lf 3326223) (lf 8781695115361749106744) (lf 1335431)) (node (lf 8486322024707295297670) (lf 918844288233209928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259986953) (lf 7822284277342989189172) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876069) (lf 1130533264412213352) (lf 1876069) (lf 1876069))) (node (node (lf 13490069641) (lf 3506497) (lf 13490069641) (lf 13490069641)) (node (lf 1071952929991475342) (lf 9371846788543219826704) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 61028197523471) (lf 1144024264971583560) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040960235) (lf 6789140486433576091660) (lf 16040960235) (lf 16040960235))) (node (node (lf 783713206245908614) (lf 3178861) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 135802505322663) (lf 112162400469046) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002018649834406084) (lf 137998239399950) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16175194345) (lf 108861583835156) (lf 16175194345) (lf 16175194345))) (node (node (lf 1269899) (lf 12886237248) (lf 1269899) (lf 1269899)) (node (lf 17114325151) (lf 7822320294045380313118) (lf 17114325151) (lf 17114325151)) (node (lf 1827037) (lf 16845930564) (lf 1827037) (lf 1827037)) (node (lf 66528440295481) (lf 118758396592166) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 2483200005) (lf 3490077) (lf 8707908145663846449220) (lf 2483200005)) (node (lf 1400875) (lf 117660831105102) (lf 1400875) (lf 1400875)) (node (lf 119310502125705) (lf 1008905280631341108) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906676933) (lf 6789068426640514777096) (lf 15906676933) (lf 15906676933))) (node (node (lf 42332338626571) (lf 3293515) (lf 42332338626571) (lf 42332338626571)) (node (lf 1482805) (lf 105563719991326) (lf 1482805) (lf 1482805)) (node (lf 53331750395977) (lf 1144030862041350228) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057873101) (lf 81373390077966) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1543675923) (lf 3252619) (lf 1543675923) (lf 1543675923)) (node (lf 12416639157) (lf 139650862661696) (lf 12416639157) (lf 12416639157)) (node (lf 103367511432038939215052822) (lf 747682760361295894) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121131123) (lf 6125057705276382412822) (lf 8121131123) (lf 8121131123))) (node (node (lf 12953313425) (lf 14227767363) (lf 12953313425) (lf 12953313425)) (node (lf 1614019) (lf 7379517379178834346028) (lf 1614019) (lf 1614019)) (node (lf 15101305037) (lf 16846340214) (lf 15101305037) (lf 15101305037)) (node (lf 25502318700) (lf 13153992772) (lf 25502318700) (lf 25502318700)))) (node (node (node (lf 1543577607) (lf 3227943) (lf 1044953867785797712) (lf 1543577607)) (node (lf 1351104630041640972) (lf 9664315408) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 15772262603) (lf 1144014369366589494) (lf 15772262603) (lf 15772262603)) (node (lf 6912794663) (lf 129751499767816) (lf 6912794663) (lf 6912794663))) (node (node (lf 112709673787525) (lf 3359063) (lf 112709673787525) (lf 112709673787525)) (node (lf 134702591025317) (lf 11543363628) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728595) (lf 1044920334828765192) (lf 1728595) (lf 1728595)) (node (lf 69826572574767) (lf 127552879132686) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5704425477) (lf 3383707) (lf 5704425477) (lf 5704425477)) (node (lf 2056383) (lf 14227767374) (lf 2056383) (lf 2056383)) (node (lf 9076770979996205891734) (lf 1107970730551590934) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1103514964915290292) (lf 882787995705966614) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1400995) (lf 1597560) (lf 1400995) (lf 1400995)) (node (lf 7822338331541218279556) (lf 8855401020266358947884) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101321375) (lf 1044942876092203076) (lf 15101321375) (lf 15101321375)) (node (lf 17047617728) (lf 15972810832) (lf 17047617728) (lf 17047617728)))) (node (node (node (lf 11208417415) (lf 3522869) (lf 9076897090125446414440) (lf 11208417415)) (node (lf 61026049810447) (lf 6715398548333900709904) (lf 61026049810447) (lf 61026049810447)) (node (lf 130306960629957) (lf 1008911877701107776) (lf 130306960629957) (lf 130306960629957)) (node (lf 108807751488355205487820872) (lf 9076689871766028861448) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 25840603750407) (lf 3375457) (lf 25840603750407) (lf 25840603750407)) (node (lf 30239992635415) (lf 131953073193006) (lf 30239992635415) (lf 30239992635415)) (node (lf 48933972254741) (lf 891797947766325260) (lf 48933972254741) (lf 48933972254741)) (node (lf 9372026984762366017710) (lf 8781541969884674048014) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10256777044238822162438) (lf 1144003925214478352) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8523358271) (lf 15033368672) (lf 8523358271) (lf 8523358271)) (node (lf 12691900407449987498068) (lf 1130511269750145062) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 140204310421687) (lf 101166076067876) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1368103) (lf 819750800632234030) (lf 1368103) (lf 1368103)) (node (lf 127008023044231) (lf 918829989548884014) (lf 127008023044231) (lf 127008023044231)) (node (lf 106994141370981130044981282) (lf 1130538759688732742) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3416479) (lf 882806687403638840) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 90119) (lf 3383707) (lf 9076689898154307928120) (lf 90119)) (node (lf 10847144907794593103878) (lf 98966986227764) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1035945575395639430) (lf 8855392014166615818286) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876131) (lf 130852286480464) (lf 1876131) (lf 1876131))) (node (node (lf 1188959098322862084) (lf 3522871) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11142328850567594852366) (lf 7822230214356251344912) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 990904631520952460) (lf 1080973869248528456) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13282196226605860028488) (lf 1107960283043332104) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 87420906365067) (lf 3539297) (lf 87420906365067) (lf 87420906365067)) (node (lf 93696104730989123407855654) (lf 109963242962996) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311307530389) (lf 1107970729880502284) (lf 119311307530389) (lf 119311307530389)) (node (lf 1974385) (lf 1071934784022380558) (lf 1974385) (lf 1974385))) (node (node (lf 118208171532423) (lf 11543273516) (lf 118208171532423) (lf 118208171532423)) (node (lf 8523341871) (lf 7379472335485979164702) (lf 8523341871) (lf 8523341871)) (node (lf 119311441764553) (lf 972868789379727398) (lf 119311441764553) (lf 119311441764553)) (node (lf 135805189939383) (lf 127554355527716) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1335443) (lf 3178773) (lf 891820483728162884) (lf 1335443)) (node (lf 15637880999) (lf 1080973869248479299) (lf 15637880999) (lf 15637880999)) (node (lf 48933166948361) (lf 8265042163909842763828) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852630117) (lf 1130538762373087342) (lf 7852630117) (lf 7852630117))) (node (node (lf 2885804043) (lf 3227973) (lf 2885804043) (lf 2885804043)) (node (lf 3691421747) (lf 1080943082922950672) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644900102929432590) (lf 1008922871206674510) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9224444023324234301610) (lf 118756651761676) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 44531361898505) (lf 3309935) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076626847213796245654) (lf 131953610063926) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002018649834291348) (lf 1130494775867523092) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7852679219) (lf 130851816718356) (lf 7852679219) (lf 7852679219))) (node (node (lf 1302559) (lf 13423370312) (lf 1302559) (lf 1302559)) (node (lf 21475369022) (lf 1080950779504345118) (lf 21475369022) (lf 21475369022)) (node (lf 1827027) (lf 14496784472) (lf 1827027) (lf 1827027)) (node (lf 66527500640313) (lf 972868784883367974) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 11074084997) (lf 3473695) (lf 1062958370958999622) (lf 11074084997)) (node (lf 11611234443) (lf 1144031964036055126) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906121) (lf 7527172402059630149686) (lf 128107668906121) (lf 128107668906121)) (node (lf 9003074085041038983332) (lf 6789140484234552836104) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5167521805) (lf 3539277) (lf 5167521805) (lf 5167521805)) (node (lf 64324987297813) (lf 117658348077086) (lf 64324987297813) (lf 64324987297813)) (node (lf 62127843418129) (lf 1130494775062216712) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057627309) (lf 6789140487533087719438) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10134659219) (lf 3539321) (lf 10134659219) (lf 10134659219)) (node (lf 516139) (lf 123158724870216) (lf 516139) (lf 516139)) (node (lf 119311441649815) (lf 1130511268676403222) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528305913909) (lf 7305658333195195957270) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 15033680016) (lf 15033172003) (lf 15033680016) (lf 15033680016)) (node (lf 97926681115943860034904130) (lf 864785694508711980) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6510338127) (lf 1130522266074546232) (lf 6510338127) (lf 6510338127)) (node (lf 1720444884026638398) (lf 135253084520516) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 4764852231) (lf 3244331) (lf 1062977062656868432) (lf 4764852231)) (node (lf 103915460010125) (lf 9664659472) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551710733) (lf 9371909859828724056118) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577847527) (lf 7969822176946659196936) (lf 16577847527) (lf 16577847527))) (node (node (lf 7527046280383705464964) (lf 3211609) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 6936804533563976614036) (lf 11543707692) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430150867) (lf 698136016963354636) (lf 14430150867) (lf 14430150867)) (node (lf 69826438291503) (lf 7231952417295469838350) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 98966046916740) (lf 3539327) (lf 98966046916740) (lf 98966046916740)) (node (lf 2056363) (lf 17046683726) (lf 2056363) (lf 2056363)) (node (lf 48934106603593) (lf 16845668388) (lf 48934106603593) (lf 48934106603593)) (node (lf 69827109511271) (lf 972859988790345750) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 10773348927598900822020) (lf 900809546275553310) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 47834058006599) (lf 7084369475098456277038) (lf 47834058006599) (lf 47834058006599)) (node (lf 1585320401457315920) (lf 108862053679174) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162371) (lf 130856380121176) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1106053) (lf 3260681) (lf 1071957873766563896) (lf 1106053)) (node (lf 11745419399) (lf 963870386754863158) (lf 11745419399) (lf 11745419399)) (node (lf 57729259987013) (lf 1008901982096457774) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892515) (lf 135250333057104) (lf 1892515) (lf 1892515))) (node (node (lf 1188989885118226438) (lf 3473723) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 131403384971407) (lf 7527091316375616405520) (lf 131403384971407) (lf 131403384971407)) (node (lf 1062970472097415308) (lf 8855401035659521736776) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132506789388489) (lf 8707908112678497615880) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 96217938927759) (lf 3309923) (lf 96217938927759) (lf 96217938927759)) (node (lf 101717107859607) (lf 117659824472116) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704738771141) (lf 1130485979371716622) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129722695761) (lf 8707836058382994440206) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 963857191810515078) (lf 12080021539) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953575583) (lf 7379517371482252951582) (lf 12953575583) (lf 12953575583)) (node (lf 119311374647496) (lf 1130534359494672422) (lf 119311374647496) (lf 119311374647496)) (node (lf 1112522164304265398) (lf 135250937036836) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 872488965) (lf 3162391) (lf 1062957271447371844) (lf 872488965)) (node (lf 15637717129) (lf 1144024269602144328) (lf 15637717129) (lf 15637717129)) (node (lf 57729796874249) (lf 7822338320538517733428) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564517) (lf 7231754255613330292744) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624254603) (lf 3162439) (lf 13624254603) (lf 13624254603)) (node (lf 12282405043) (lf 1008885489422041104) (lf 12282405043) (lf 12282405043)) (node (lf 44535523155985) (lf 117655797940302) (lf 44535523155985) (lf 44535523155985)) (node (lf 7315742765) (lf 8560117989505461846028) (lf 7315742765) (lf 7315742765))) (node (node (lf 1225023080250851336) (lf 3457393) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 35737953558581) (lf 112163071557696) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106488855) (lf 1130512368053829652) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662547) (lf 828743700665794580) (lf 16443662547) (lf 16443662547))) (node (node (lf 1288081174635470862) (lf 13691805772) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12953559225) (lf 1008893186003435550) (lf 12953559225) (lf 12953559225)) (node (lf 1728715) (lf 15838961772) (lf 1728715) (lf 1728715)) (node (lf 13872496542763149099064) (lf 107764488110136) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 13221601413) (lf 3195173) (lf 8707836089169320017990) (lf 13221601413)) (node (lf 15771984011) (lf 94567664025616) (lf 15771984011) (lf 15771984011)) (node (lf 8560262138234951729288) (lf 8265042165009354391606) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047274567) (lf 8707610875103090622472) (lf 7047274567) (lf 7047274567))) (node (node (lf 42334217674757) (lf 3211601) (lf 42334217674757) (lf 42334217674757)) (node (lf 101716973740181) (lf 139648580960286) (lf 101716973740181) (lf 101716973740181)) (node (lf 62128917192721) (lf 882790748243132424) (lf 62128917192721) (lf 62128917192721)) (node (lf 8855504637150434525356) (lf 8781388847497343172622) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14161207443) (lf 3391869) (lf 14161207443) (lf 14161207443)) (node (lf 1548467) (lf 13690847308) (lf 1548467) (lf 1548467)) (node (lf 135804116164759) (lf 137998776270870) (lf 135804116164759) (lf 135804116164759)) (node (lf 112434528969722038816768052) (lf 10066984982) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1335331) (lf 16107044899) (lf 1335331) (lf 1335331)) (node (lf 117111747322053) (lf 8855337969871575646252) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523604055) (lf 1130538758749208632) (lf 8523604055) (lf 8523604055)) (node (lf 17114718399) (lf 129755660517446) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 9597689991) (lf 3457325) (lf 1071986461069115472) (lf 9597689991)) (node (lf 1062952877763674276) (lf 6715326490739862650896) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928551661581) (lf 8265042170506912530496) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577781927) (lf 8560172030501967134728) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 3359067) (lf 1171471) (lf 1171471)) (node (lf 9002857884217955877012) (lf 105564793733166) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134419) (lf 1130485979237498892) (lf 14430134419) (lf 14430134419)) (node (lf 132507192090799) (lf 7305793436785970806798) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 116560313360516) (lf 734173610343907344) (lf 116560313360516) (lf 116560313360516)) (node (lf 12953559213) (lf 14228062292) (lf 12953559213) (lf 12953559213)) (node (lf 66526426882121) (lf 1130512369127571492) (lf 66526426882121) (lf 66526426882121)) (node (lf 69826975260759) (lf 9002983967960930648086) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 12148056197) (lf 86866653634590) (lf 12148056197) (lf 12148056197)) (node (lf 98531217821735768226848834) (lf 9371765740242601426990) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 193520556769360) (lf 1044943975603830854) (lf 193520556769360) (lf 193520556769360)) (node (lf 3227907) (lf 130857453863016) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597573) (lf 3244301) (lf 9002983986652628320312) (lf 1597573)) (node (lf 15503515783) (lf 107214598504502) (lf 15503515783) (lf 15503515783)) (node (lf 44535120453641) (lf 819754093462863924) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990851) (lf 1130534362850115672) (lf 1990851) (lf 1990851))) (node (node (lf 13490004103) (lf 3408193) (lf 13490004103) (lf 13490004103)) (node (lf 131404458745999) (lf 7896107262643771342864) (lf 131404458745999) (lf 131404458745999)) (node (lf 61028331806735) (lf 9371954905720602493000) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080992019110461640) (lf 78074720927756) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 711647915559436422) (lf 3260777) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 135801968418983) (lf 139650057355316) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510330671253) (lf 16845488142) (lf 121510330671253) (lf 121510330671253)) (node (lf 1657386792527921232) (lf 9002749779680795328532) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 7896026205551422750854) (lf 12215148598) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 17114325175) (lf 9371765731446508404766) (lf 17114325175) (lf 17114325175)) (node (lf 778315) (lf 12349300792) (lf 778315) (lf 778315)) (node (lf 66528440393817) (lf 101166210285606) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 1409392645) (lf 3375389) (lf 8560262135479863541828) (lf 1409392645)) (node (lf 127554490237064) (lf 1008918479804039244) (lf 127554490237064) (lf 127554490237064)) (node (lf 128106595147973) (lf 1144013269854961716) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241477) (lf 78074452492296) (lf 15638241477) (lf 15638241477))) (node (node (lf 7453250302387237781643) (lf 3293511) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308953267) (lf 95668115193886) (lf 16308953267) (lf 16308953267)) (node (lf 62128917192783) (lf 139646433427534) (lf 62128917192783) (lf 62128917192783)) (node (lf 7315693645) (lf 8707836057283482812428) (lf 7315693645) (lf 7315693645))) (node (node (lf 9731940489) (lf 3277173) (lf 9731940489) (lf 9731940489)) (node (lf 1405189058262908980) (lf 123158187999296) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 65426780905495) (lf 1130537656821645332) (lf 65426780905495) (lf 65426780905495)) (node (lf 16309182643) (lf 1062930883168305172) (lf 16309182643) (lf 16309182643))) (node (node (lf 12819095695) (lf 1597518) (lf 12819095695) (lf 12819095695)) (node (lf 581699) (lf 7527082324569524437036) (lf 581699) (lf 581699)) (node (lf 1663131) (lf 16375832692) (lf 1663131) (lf 1663131)) (node (lf 25502318700) (lf 127555697705016) (lf 25502318700) (lf 25502318700)))) (node (node (node (lf 7231862348606289805445) (lf 3326245) (lf 8781695123058330501190) (lf 7231862348606289805445)) (node (lf 59926403964965) (lf 105562780467216) (lf 59926403964965) (lf 59926403964965)) (node (lf 5302231115) (lf 918834384776822838) (lf 5302231115) (lf 5302231115)) (node (lf 7449927719) (lf 9127460872) (lf 7449927719) (lf 7449927719))) (node (node (lf 112709673787531) (lf 3342675) (lf 112709673787531) (lf 112709673787531)) (node (lf 103916265447573) (lf 105564659515436) (lf 103916265447573) (lf 103916265447573)) (node (lf 101553901350691461298487312) (lf 137997836746760) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 62129856929839) (lf 107761669537806) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 3556941843) (lf 3506557) (lf 3556941843) (lf 3556941843)) (node (lf 1564851) (lf 131955086458956) (lf 1564851) (lf 1564851)) (node (lf 9076798002144061571270) (lf 1071941933532561430) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 134706416615604) (lf 7305739397988488773654) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 417827) (lf 983075) (lf 417827) (lf 417827)) (node (lf 125908377247941) (lf 1008900880974069804) (lf 125908377247941) (lf 125908377247941)) (node (lf 8523603999) (lf 138001863278660) (lf 8523603999) (lf 8523603999)) (node (lf 17114603713) (lf 14496235600) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 10134610055) (lf 3506479) (lf 9076843038133824847960) (lf 10134610055)) (node (lf 1062952877763625100) (lf 9371657637358869921808) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886871749) (lf 1144019866924728384) (lf 130305886871749) (lf 130305886871749)) (node (lf 66528037642343) (lf 7969885227341442498568) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 43433863553039) (lf 3490139) (lf 43433863553039) (lf 43433863553039)) (node (lf 31339772698647) (lf 116559910174766) (lf 31339772698647) (lf 31339772698647)) (node (lf 46734814781461) (lf 16845471756) (lf 46734814781461) (lf 46734814781461)) (node (lf 140203773485231) (lf 891790796914212878) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 30238650327047) (lf 918841536031588368) (lf 30238650327047) (lf 30238650327047)) (node (lf 4362592311) (lf 14362280022) (lf 4362592311) (lf 4362592311)) (node (lf 66526963769417) (lf 11141341222) (lf 66526963769417) (lf 66526963769417)) (node (lf 69826975031351) (lf 7969741127546529169444) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 125906229502117) (lf 918841537910636588) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768159698950) (lf 7896107279136445759534) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 843877) (lf 1130534361642156102) (lf 843877) (lf 843877)) (node (lf 3318163) (lf 135255768875116) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597575) (lf 3408145) (lf 9003056044246666379320) (lf 1597575)) (node (lf 12416508069) (lf 109962102161480) (lf 12416508069) (lf 12416508069)) (node (lf 48933703852101) (lf 864790092555223092) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315726437) (lf 1108013062084804712) (lf 7315726437) (lf 7315726437))) (node (node (lf 900799099506311300) (lf 3522881) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1071961176664260750) (lf 918813494055895056) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100949364644900102929465414) (lf 1080976068271784012) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726091) (lf 101164465455116) (lf 15906726091) (lf 15906726091))) (node (node (lf 783713206178758790) (lf 3195245) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135801968320663) (lf 12214452278) (lf 135801968320663) (lf 135801968320663)) (node (lf 8117540287063797563540) (lf 972862741193359374) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16175177961) (lf 9932767252) (lf 16175177961) (lf 16175177961))) (node (node (lf 19059081228) (lf 12885450816) (lf 19059081228) (lf 19059081228)) (node (lf 1581121) (lf 7896107270340352737310) (lf 1581121) (lf 1581121)) (node (lf 1810643) (lf 13288824902) (lf 1810643) (lf 1810643)) (node (lf 66528440164409) (lf 135251071254566) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 4630683653) (lf 3522845) (lf 9003056050843736145988) (lf 4630683653)) (node (lf 3154485291) (lf 123158389325902) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147913) (lf 1144013269855305780) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676901) (lf 6124994647185017716744) (lf 15906676901) (lf 15906676901))) (node (node (lf 3020005387) (lf 3375437) (lf 3020005387) (lf 3020005387)) (node (lf 64324987412501) (lf 109961766567966) (lf 64324987412501) (lf 64324987412501)) (node (lf 62127843418185) (lf 1008923972329013334) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057873069) (lf 666610815545278478) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3422724115) (lf 3277175) (lf 3422724115) (lf 3422724115)) (node (lf 12953526455) (lf 112163608428616) (lf 12953526455) (lf 12953526455)) (node (lf 119311441748167) (lf 1130494776001740822) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852679221) (lf 90170020102166) (lf 7852679221) (lf 7852679221))) (node (node (lf 15100797073) (lf 14228676692) (lf 15100797073) (lf 15100797073)) (node (lf 1630403) (lf 8855256905078282829868) (lf 1630403) (lf 1630403)) (node (lf 14832804045) (lf 1130511270958104632) (lf 14832804045) (lf 14832804045)) (node (lf 2089087) (lf 118760409858116) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2617319431) (lf 3260711) (lf 1062968266563715152) (lf 2617319431)) (node (lf 1351139264859291684) (lf 116557896908816) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 13758980235) (lf 8855392018564662329398) (lf 13758980235) (lf 13758980235)) (node (lf 16040927463) (lf 130851011411976) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552868493) (lf 3408215) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702591025301) (lf 116559775957036) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839167571) (lf 1130531058946473992) (lf 5839167571) (lf 5839167571)) (node (lf 62129856700463) (lf 129751902421006) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 5704687637) (lf 3408255) (lf 5704687637) (lf 5704687637)) (node (lf 1466539) (lf 14362001486) (lf 1466539) (lf 1466539)) (node (lf 9076798002144061472918) (lf 1130538756467507222) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 134705476960436) (lf 8707745990788493377558) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 1466531) (lf 17046683683) (lf 1466531) (lf 1466531)) (node (lf 8412634141899923931268) (lf 1008900882584829996) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114587351) (lf 1130533261996294212) (lf 17114587351) (lf 17114587351)) (node (lf 17047486656) (lf 16375513168) (lf 17047486656) (lf 17047486656)))) (node (node (node (lf 13355901063) (lf 3359031) (lf 13355901063) (lf 13355901063)) (node (lf 61026049777679) (lf 7895990169053459496976) (lf 61026049777679) (lf 61026049777679)) (node (lf 121509793800333) (lf 1144019866925072448) (lf 121509793800333) (lf 121509793800333)) (node (lf 13282196226605860044900) (lf 972852292208951304) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 43432789794823) (lf 3408225) (lf 43432789794823) (lf 43432789794823)) (node (lf 65424633258023) (lf 11677925422) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327403610133) (lf 85221547048972) (lf 64327403610133) (lf 64327403610133)) (node (lf 1080995317913796782) (lf 9076689875064563744782) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 100615985488019) (lf 10940039198) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228309039) (lf 139653010145376) (lf 4228309039) (lf 4228309039)) (node (lf 12691900403601495457864) (lf 891803996086911014) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 135805995245751) (lf 107763145932836) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 30239724199943) (lf 900815593925050414) (lf 30239724199943) (lf 30239724199943)) (node (lf 1035945575462789314) (lf 9371864819434403758126) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892581) (lf 118757658394704) (lf 1892581) (lf 1892581)) (node (lf 3449251) (lf 7969876246530466807864) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 155655) (lf 3178761) (lf 972878680488017976) (lf 155655)) (node (lf 10847144912192639614982) (lf 1144013272338382900) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1646665) (lf 954858786567913518) (lf 1646665) (lf 1646665)) (node (lf 1925351) (lf 138004682096720) (lf 1925351) (lf 1925351))) (node (node (lf 9740205138888510980100) (lf 3178809) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11142328850567594819598) (lf 8855247882485865283600) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1062962225558880396) (lf 109959216480328) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132506789404873) (lf 8560262102494514708488) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 96216999387275) (lf 3162467) (lf 96216999387275) (lf 96216999387275)) (node (lf 93696104730989123407855638) (lf 112162266251316) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470319301) (lf 1130538755796418572) (lf 134704470319301) (lf 134704470319301)) (node (lf 62129856946281) (lf 1098956382189256718) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118209782210711) (lf 11677319203) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341855) (lf 8264925058224903012382) (lf 8523341855) (lf 8523341855)) (node (lf 123709622509769) (lf 1130522264866586662) (lf 123709622509769) (lf 123709622509769)) (node (lf 1144050111280365782) (lf 129753378816036) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 1597587) (lf 3195157) (lf 9076689904751377694788) (lf 1597587)) (node (lf 15637733513) (lf 109962102505544) (lf 15637733513) (lf 15637733513)) (node (lf 57729259970569) (lf 900818889574252596) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693637) (lf 1108019659154571380) (lf 7315693637) (lf 7315693637))) (node (node (lf 5033287691) (lf 3260741) (lf 5033287691) (lf 5033287691)) (node (lf 3691405331) (lf 79172890902544) (lf 3691405331) (lf 3691405331)) (node (lf 44535523156041) (lf 1080980466318344270) (lf 44535523156041) (lf 44535523156041)) (node (lf 1941613) (lf 130851279847436) (lf 1941613) (lf 1941613))) (node (node (lf 44531361882121) (lf 3342703) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651826838) (lf 12214796342) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1761367) (lf 10403086356) (lf 1761367) (lf 1761367)) (node (lf 7986896979) (lf 134150351650836) (lf 7986896979) (lf 7986896979))) (node (node (lf 1288063580368977934) (lf 13690830883) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 21475369016) (lf 86869472296990) (lf 21475369016) (lf 21475369016)) (node (lf 1827019) (lf 16846094424) (lf 1827019) (lf 1827019)) (node (lf 13872496543863466164312) (lf 1062940778772955174) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 13221568645) (lf 3490079) (lf 1071965570347958342) (lf 13221568645)) (node (lf 15772000427) (lf 139648916504696) (lf 15772000427) (lf 15772000427)) (node (lf 1044953874296258756) (lf 900819986267308086) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1892455) (lf 8707601867903835865096) (lf 1892455) (lf 1892455))) (node (node (lf 42334217707533) (lf 3359055) (lf 42334217707533) (lf 42334217707533)) (node (lf 11363716797751741530148) (lf 123155906297886) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 62128917192777) (lf 10402988040) (lf 62128917192777) (lf 62128917192777)) (node (lf 130307497500845) (lf 7231862345302922264590) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12013707411) (lf 3187075) (lf 12013707411) (lf 12013707411)) (node (lf 417835) (lf 131954818023496) (lf 417835) (lf 417835)) (node (lf 135804250415255) (lf 891797948437413910) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852564565) (lf 101165136543766) (lf 7852564565) (lf 7852564565))) (node (node (lf 15033958558) (lf 15033720928) (lf 15033958558) (lf 15033958558)) (node (lf 97926090784102505085681668) (lf 7527172396562072010796) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8523620447) (lf 1071957876786708536) (lf 8523620447) (lf 8523620447)) (node (lf 14093884494345342271550) (lf 13288210502) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 2617434119) (lf 3309867) (lf 1071984262045827152) (lf 2617434119)) (node (lf 130304812884133) (lf 139647641436176) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928820162629) (lf 1008906380142968886) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911047) (lf 9076626821371245559816) (lf 16040911047) (lf 16040911047))) (node (node (lf 918828891648401546) (lf 3277145) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 9002857885867424759972) (lf 139649520484396) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309199059) (lf 698139315498287116) (lf 16309199059) (lf 16309199059)) (node (lf 69826438094895) (lf 7305739393590442262542) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 116558232961156) (lf 1335363) (lf 116558232961156) (lf 116558232961156)) (node (lf 2056347) (lf 117661971955796) (lf 2056347) (lf 2056347)) (node (lf 66526426882133) (lf 1130504672546062372) (lf 66526426882133) (lf 66526426882133)) (node (lf 69827109511255) (lf 1062931982679932950) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12148121765) (lf 900806791725080606) (lf 12148121765) (lf 12148121765)) (node (lf 47833655336967) (lf 7896026214343152943150) (lf 47833655336967) (lf 47833655336967)) (node (lf 1585320401457315920) (lf 138001997496390) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3187075) (lf 134154915053656) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 3293449) (lf 1098979471933440056) (lf 1138821)) (node (lf 15503581351) (lf 963877534855512118) (lf 15503581351) (lf 15503581351)) (node (lf 40136939708425) (lf 1080959576134516782) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990891) (lf 138005219033168) (lf 1990891) (lf 1990891))) (node (node (lf 1188989885118226436) (lf 3506491) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 105015105872015) (lf 819734305072136208) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028331806795) (lf 963880279473832008) (lf 61028331806795) (lf 61028331806795)) (node (lf 16175145189) (lf 9076842994153359736840) (lf 16175145189) (lf 16175145189))) (node (node (lf 96217938911371) (lf 3342691) (lf 96217938911371) (lf 96217938911371)) (node (lf 135802102669479) (lf 123157382692916) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307415701) (lf 738675560569667598) (lf 119311307415701) (lf 119311307415701)) (node (lf 13577312605488510992464) (lf 8781623034677966864398) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 963870386419851410) (lf 12080930868) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 17114341567) (lf 7527091324072197799966) (lf 17114341567) (lf 17114341567)) (node (lf 123159866687688) (lf 1130537658029604902) (lf 123159866687688) (lf 123159866687688)) (node (lf 1144050110474928310) (lf 9002893903664964468772) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 1409359877) (lf 3211543) (lf 1071964470836330564) (lf 1409359877)) (node (lf 15637880969) (lf 112155421147203) (lf 15637880969) (lf 15637880969)) (node (lf 57730333745161) (lf 9371864822732938641460) (lf 57730333745161) (lf 57730333745161)) (node (lf 6778560549) (lf 630578719991365640) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476787339) (lf 3211591) (lf 11476787339) (lf 11476787339)) (node (lf 12148170899) (lf 1080943083460100112) (lf 12148170899) (lf 12148170899)) (node (lf 53331750412361) (lf 1144031961552699470) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584194637) (lf 9076626823570268815372) (lf 7584194637) (lf 7584194637))) (node (node (lf 79724190736521) (lf 3482023) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524279136309) (lf 12885540928) (lf 66524279136309) (lf 66524279136309)) (node (lf 65426915254295) (lf 137998642053140) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443662515) (lf 9002839851673342902292) (lf 16443662515) (lf 16443662515))) (node (node (lf 10551960982613777367054) (lf 639011) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1581245) (lf 9371954882630858309662) (lf 1581245) (lf 1581245)) (node (lf 2056403) (lf 16846258284) (lf 2056403) (lf 2056403)) (node (lf 2089211) (lf 108863999754296) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11074183301) (lf 3227941) (lf 8781623065464292442182) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 95667175669776) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044953874296258696) (lf 8855337975369133785142) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7047274535) (lf 101164197019656) (lf 7047274535) (lf 7047274535))) (node (node (lf 5167751181) (lf 3244369) (lf 5167751181) (lf 5167751181)) (node (lf 99517816152213) (lf 95669054717996) (lf 99517816152213) (lf 99517816152213)) (node (lf 101553901350691461298487368) (lf 1130511267736879112) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1080994218401956012) (lf 9002749776382260445198) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 14161436819) (lf 3416479) (lf 14161436819) (lf 14161436819)) (node (lf 1548459) (lf 116561923440716) (lf 1548459) (lf 1548459)) (node (lf 135804653068487) (lf 972862741730230294) (lf 135804653068487) (lf 135804653068487)) (node (lf 134706483601589) (lf 118757322850326) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 303139) (lf 16107462768) (lf 303139) (lf 303139)) (node (lf 125907840344261) (lf 900814491527741484) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376054815) (lf 891820488761327684) (lf 6376054815) (lf 6376054815)) (node (lf 9408965512754617893054) (lf 130855172161606) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10134560903) (lf 3506477) (lf 1099008059235991632) (lf 10134560903)) (node (lf 1062944631225090188) (lf 7084261372214724771856) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12249124497688531386436) (lf 8855337980866691924032) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15503777959) (lf 8707745983091911983112) (lf 15503777959) (lf 15503777959))) (node (node (lf 25839664226315) (lf 3391835) (lf 25839664226315) (lf 25839664226315)) (node (lf 9002857885867424645268) (lf 109962840309806) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309182611) (lf 738675560435449868) (lf 16309182611) (lf 16309182611)) (node (lf 140203907735783) (lf 882783597659455502) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1237015) (lf 783715955024183312) (lf 1237015) (lf 1237015)) (node (lf 12685058221) (lf 139652204838996) (lf 12685058221) (lf 12685058221)) (node (lf 53332287332425) (lf 1130522264732368932) (lf 53332287332425) (lf 53332287332425)) (node (lf 69826975260727) (lf 9076843001849941131286) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 15369412773) (lf 1144003926154002462) (lf 15369412773) (lf 15369412773)) (node (lf 98530627489893313900199942) (lf 864786794020339758) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1843423) (lf 1130531063107223622) (lf 1843423) (lf 1843423)) (node (lf 3260675) (lf 134155988795496) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1138823) (lf 3162383) (lf 9076770962947600744504) (lf 1138823)) (node (lf 100617059360903) (lf 1144014371850010678) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333745223) (lf 7896026217641687826484) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990819) (lf 1130537661385048152) (lf 1990819) (lf 1990819))) (node (node (lf 9731907717) (lf 3440961) (lf 9731907717) (lf 9731907717)) (node (lf 855780147877691534) (lf 8265042144118633463824) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 43435743043599) (lf 1080973869785677896) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449976939) (lf 7231790286609372577804) (lf 7449976939) (lf 7449976939))) (node (node (lf 783705509597364358) (lf 3309929) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 135801968418967) (lf 105565330604086) (lf 135801968418967) (lf 135801968418967)) (node (lf 134705007206549) (lf 1130511268139532302) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507192107241) (lf 91269397528596) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1302683) (lf 12214362166) (lf 1302683) (lf 1302683)) (node (lf 12819226783) (lf 8265006123018195828766) (lf 12819226783) (lf 12819226783)) (node (lf 680011) (lf 16845832248) (lf 680011) (lf 680011)) (node (lf 66528440393785) (lf 108862791794726) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 2483134469) (lf 3391773) (lf 8707836088069808390212) (lf 2483134469)) (node (lf 127555698213000) (lf 117653516173347) (lf 127555698213000) (lf 127555698213000)) (node (lf 110514274869385) (lf 8265096207105371308084) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241445) (lf 8707502788712033533960) (lf 15638241445) (lf 15638241445))) (node (node (lf 1155085) (lf 3342663) (lf 1155085) (lf 1155085)) (node (lf 16308920467) (lf 98966650126366) (lf 16308920467) (lf 16308920467)) (node (lf 53331750412305) (lf 1008922872817385556) (lf 53331750412305) (lf 53331750412305)) (node (lf 7315497005) (lf 9076842996352382992396) (lf 7315497005) (lf 7315497005))) (node (node (lf 79724123619464) (lf 3309941) (lf 79724123619464) (lf 79724123619464)) (node (lf 1405189058732695604) (lf 131954281152576) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 103367511432038939215151174) (lf 1130538756333289492) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9224480056519836713138) (lf 9002983966861419020308) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14966579343) (lf 14227767331) (lf 14966579343) (lf 14966579343)) (node (lf 614467) (lf 7822230229749414133804) (lf 614467) (lf 614467)) (node (lf 9224371956932425629850) (lf 16846323828) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3113076) (lf 135252279214136) (lf 3113076) (lf 3113076)))) (node (node (node (lf 1105927) (lf 3162407) (lf 9076843028238220197958) (lf 1105927)) (node (lf 59926403964941) (lf 109960827043856) (lf 59926403964941) (lf 59926403964941)) (node (lf 7181295691) (lf 1008906378532208694) (lf 7181295691) (lf 7181295691)) (node (lf 7986798663) (lf 118756383326216) (lf 7986798663) (lf 7986798663))) (node (node (lf 112711552835723) (lf 3424597) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702859493557) (lf 109962706092076) (lf 134702859493557) (lf 134702859493557)) (node (lf 101553901350691461298454544) (lf 972862740790706184) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129856897071) (lf 9530114062) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5704425491) (lf 3539325) (lf 5704425491) (lf 5704425491)) (node (lf 1564843) (lf 13691191372) (lf 1564843) (lf 1564843)) (node (lf 8191327264458147414166) (lf 1130534358420930582) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 134706416484532) (lf 7969822184643240591382) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 1351843) (lf 1335416) (lf 1351843) (lf 1351843)) (node (lf 117111747289221) (lf 1080958476085739564) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101321431) (lf 972885282054144068) (lf 15101321431) (lf 15101321431)) (node (lf 16175079617) (lf 15570108496) (lf 16175079617) (lf 16175079617)))) (node (node (node (lf 11208351879) (lf 3391797) (lf 8781713147352444665944) (lf 11208351879)) (node (lf 1433647) (lf 774698308798349328) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 8265096213702441074752) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528037642341) (lf 8560181037701221892104) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 25840603750411) (lf 3539291) (lf 25840603750411) (lf 25840603750411)) (node (lf 65424767508519) (lf 117659421818926) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327135158293) (lf 882790748511567884) (lf 64327135158293) (lf 64327135158293)) (node (lf 140203773452463) (lf 7969885230639977381902) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 47830836371463) (lf 89619861979152) (lf 47830836371463) (lf 47830836371463)) (node (lf 4362592303) (lf 139652339056726) (lf 4362592303) (lf 4362592303)) (node (lf 103972048137830297584173128) (lf 16845684774) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 113038991888536552793096246) (lf 9002758795676143108132) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 125906229436549) (lf 963864889196724268) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023060679) (lf 8855337970971087274030) (lf 127008023060679) (lf 127008023060679)) (node (lf 942181) (lf 1130537660177088582) (lf 942181) (lf 942181)) (node (lf 3326211) (lf 134156391448686) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204363) (lf 3457297) (lf 9076843020541638803512) (lf 1204363)) (node (lf 11208532105) (lf 109956397858883) (lf 11208532105) (lf 11208532105)) (node (lf 57729796874309) (lf 7527172400960118521908) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852597349) (lf 1130538761970434152) (lf 7852597349) (lf 7852597349))) (node (node (lf 1138699) (lf 3547567) (lf 1138699) (lf 1138699)) (node (lf 1071961176664227982) (lf 8855355968876922372112) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100948774286038799349235726) (lf 112158239735884) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726059) (lf 107761535320076) (lf 15906726059) (lf 15906726059))) (node (node (lf 1187857) (lf 3244397) (lf 1187857) (lf 1187857)) (node (lf 7010591510958326464662) (lf 116560447045686) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834406036) (lf 1130534357884059662) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507124990184) (lf 118757188632596) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 2326548) (lf 13422362659) (lf 2326548) (lf 2326548)) (node (lf 175926223028280) (lf 8855337962174994251806) (lf 175926223028280) (lf 175926223028280)) (node (lf 1810635) (lf 16845946950) (lf 1810635) (lf 1810635)) (node (lf 66528306077785) (lf 882796791798988838) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 4630814725) (lf 3359007) (lf 9076843027138708570180) (lf 4630814725)) (node (lf 7181033515) (lf 116559172272212) (lf 7181033515) (lf 7181033515)) (node (lf 128107668906181) (lf 7379562420672666271798) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443547845) (lf 7305586267904576503816) (lf 16443547845) (lf 16443547845))) (node (node (lf 5167489035) (lf 3391821) (lf 5167489035) (lf 5167489035)) (node (lf 31339638464533) (lf 112160789856286) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535388905489) (lf 9371954913417183887446) (lf 44535388905489) (lf 44535388905489)) (node (lf 130307900154029) (lf 6051207674188580175886) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5570207763) (lf 3342711) (lf 5570207763) (lf 5570207763)) (node (lf 12953526453) (lf 13422411848) (lf 12953526453) (lf 12953526453)) (node (lf 119311441748119) (lf 10403102742) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121131109) (lf 7231862349700968775702) (lf 8121131109) (lf 8121131109))) (node (node (lf 15101075615) (lf 14362001443) (lf 15101075615) (lf 15101075615)) (node (lf 1663171) (lf 7379562415175108132908) (lf 1663171) (lf 1663171)) (node (lf 123160135106764) (lf 1130512370469748792) (lf 123160135106764) (lf 123160135106764)) (node (lf 1720444884563640414) (lf 127556503011396) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 4764803079) (lf 3309863) (lf 1071975465952673872) (lf 4764803079)) (node (lf 1351139264859291660) (lf 117657408552976) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 15772246155) (lf 8265105215404137693238) (lf 15772246155) (lf 15772246155)) (node (lf 16577798375) (lf 134149546344456) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552835717) (lf 3424599) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915996881045) (lf 117659287601196) (lf 103915996881045) (lf 103915996881045)) (node (lf 7718232147) (lf 1130533257969762312) (lf 7718232147) (lf 7718232147)) (node (lf 69826438324303) (lf 130851414065166) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10182981059645083369476) (lf 3441023) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1466523) (lf 15033172046) (lf 1466523) (lf 1466523)) (node (lf 9076798001593970114710) (lf 747687708499165220) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 891795194960723990) (lf 2023543) (lf 2023543))) (node (node (lf 1351717) (lf 17046986878) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 1144008871808794668) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14967038111) (lf 1130534361507938372) (lf 14967038111) (lf 14967038111)) (node (lf 139654084690112) (lf 16509747280) (lf 139654084690112) (lf 139654084690112)))) (node (node (node (lf 13356032135) (lf 3408183) (lf 13356032135) (lf 13356032135)) (node (lf 11142112669538808283150) (lf 783705508053106704) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130305886822541) (lf 918844280381472840) (lf 130305886822541) (lf 130305886822541)) (node (lf 13282160193960349040712) (lf 1044909887320621064) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 43433863667727) (lf 3473761) (lf 43433863667727) (lf 43433863667727)) (node (lf 65424633258007) (lf 139649654702126) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327135043605) (lf 137998105182220) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144046262788374702) (lf 972855590743834638) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 118208171532435) (lf 10603749406) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228309023) (lf 16107110512) (lf 4228309023) (lf 4228309023)) (node (lf 12691900407449987498056) (lf 1130512369261789222) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 140204310323415) (lf 108862657576996) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 56628540203047) (lf 95668451000366) (lf 56628540203047) (lf 56628540203047)) (node (lf 963880284776317062) (lf 963865983540903982) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1925349) (lf 138003205521488) (lf 1925349) (lf 1925349)) (node (lf 3482023) (lf 891813886658396216) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p41839 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x392902c7af0fb91e3e39587588f171e2c304878ea4073f647ed87071fad25061a48941129548060ec91ff8cda086a8fec38b225d47ee7ee8fd70f3e3f528fcc117048a02a413951f7877616e42dd83e09103250c44051f58ed61d9c59451f38cca1f243c451f184da09d412280e2a3df1e243c3831d0aad47b605480e2a3d7066c07151e989ce1cda8c0c0a9022945fe8bf9180a3cf076c1228028a3cb017c8e551e385ee081a8f0c01b0c31477e32d83f1876a0fc2811d0230f421e7c80b5023a0461e9483c51dd876a01ac1f94935924624d28edc2ad06d1404e3cb8795202547660288166a3af07643348618a3ab1c0440351d38e861d04542484d909a47464a48808a39f1c0448851cda372232a8e5c3b507e2472604488ad915a471e4a38806a29b00648a651c5885a104c66851c384860a5a8e0cdc9057e34d28dfc50112a2235e4a188d6a37b0eec220804707bd253630c87b10e6216da4a0c95b11111fee4a687fb11fa17a23d4c9510f521ff63fe894087930ecc1e44e97806e00fc74b51bb876a0fb28dcc947115946de2d185b5090946d60e781e2a36701bc04e51b1846608e4106809ca35f197434a51a98f6246a28d6c3b30c42107c1e451ab902a213a8d4c72d0b6d469e15f8623007607928d2c62108461a0219ac33510ae251c44351a3848602bc08951a1828a059a075c45508e1039e073800f01d5464e8c985e8a33f16f41e68484a33b0e0c07f81aca3370ddc1d251998ece1efa8cbc6b70f7146562f59193874a464648089031135463e357871082db17a427e819e82d305a4008816ca31b007c00c85df02291fae40487e980161fac3f4518b8d4211828c4c54d0b6d101603e8404a30f17ac8c2c7c52307429447d4405877a154c3358404a2ef154c8bb51819fc23ed43ce8ff0a2ff45fc7d9879b1fd145fe3d287991f6d45f61cc87cea2f718d41ec51798c46078a8afd15f024e016c7a645138a86100a283c5070a2616da8bbc31d22a117de3bb85f70d01457e093805d22be3e628bac1b1031a453600f811480130024000914ca2e70ad41b451718b7a12228b7c2ad064145b60d887f1022545ae028816aa2d345a480390090f3240428b4d16920b61e7483551698f4a1e6c83148e78a8a10123f8c01f031915f63f888e70af9457e09380591dae047c8a9820b024e016402b915ea2cf05140c847cf8f5e1f3a8b2c3bb03ae014c014516389ca16da8b0c435229d457e08f88551dad24de121826a904f252441347f58fea24da8aed1551225456e321805307b9456647c88a8a2af06c40c5801f022544363cd910ca2ab25244265153836204628a8c72b0f19453e3309146a177051c1b44855836242ea3fcc7f910a920ae3fc882a816b066c05a514d8c421a0488583caa29724548a4c92311cd445e0588114907f445c41f43ff877a0ffa8a3c3bd08014516333866f053144e61de9138a2134424689514383d200a2898d131107d4506369829ca27f1ffc42250bb822a007c0c548c9a176232289ec69b0df144ee3d7821b0cd219b43e751398cde100289bc1d9043544d60a5818aa26705140c5513192b623ea897c2430539231e2de851c900b171424f8805118d44b61de8404a257446c2f55129877a19bc202512783b219bc10d512589ca148a40ac93b1029448e4ad88c69053248c414491f9276247a890c72b0ea521ee2dd84849007200c43d511f9292228a46dc95b11b5447641b88fc8fff1ffc464486b929e21aa402c80511f617aa88dd0b111f9446646d911792b6252a470c90311c1237e3fe88dea22b22a447c8852a2270db4872511191462524472510f8486437a886c009000218841e486812217228c4a48912a213065c0cd8114a20f1a6c365510590f2250c4a8510384860a62880c65f0d2943fe12186c703d609b287ec6330eaa182434a50fb8bfa1e2287cc6090c1e1be287bc5fd0bfe1be287ac83b12a943ce05b86a721c943c6332878892b31b6487589298e2625644ad8928925b1ffc49650efa14a252a876d0b121c143ae2e886d90f7d43a6194835d0541439e0ed81dd06d143961218270a13b1b6484e50e388ba16da870c7430f6d218e44a8837929e20da410d0cb0741200640088208fcf1f9c4318240a1bf079c1b7826a90ef22544a78876a1bb0efc1e085b6a1b7159c26e8502a1b3037c0f98272a1af0b2c86650b3a1661c5286ac1530e72147a869c6b104bd434635887b8a19f0ab4866c24306de0da2865d0b1112943263588710a18f1fec4a687b8a18b0ccc58250c3854a0c1a860c63f07bd42ae4258701928e215a37fc6ff0c0e1c0208dc0f32155046608c8017023542fe4b290bd87422276401889c920f1f9c48385faa17342e43e250bb925e258285cc96110e724bc439487192b621c285bc145005142d6272851e8e231c443dc90b3925642c64a7894ca15f224c856c95b107d42ae2e986d9070e1f14854c1ad214f258c423c903108d42964ad8958a14702dc13850a192b220144a587b8a13f0dbc136509d86f617443e2909b874a42664ac895b1125425e2e285c9174d42561bb9093874a030c44d9091834220ee400883aa11f030c846c1a10256207641b894f1039422e25a90898b8a17aa843c5c906f206aa842c6dd0e25420e22d8482a10341fc65184a9196541fe25a84c1193d41f635283630b6d) (q (ReplayFast.packedGroup 6 0x1a963d986a488070ef420142b983ba0ae2278c3c109e106e60cb81b887bb0eec1ee43d987760f6297fc66b25fd449e03f9126a2b70eec8ad4861876a196c9488861112222dc8ef856d07e94d1e032806b1d814d161ae83570641499e14986fe87db19341da926707d94d0e27285548a2f145c8d053418266454a484c42312114c8e335827586224542103c64f03a24c8c103426f84de0d3c13a533f886e451a99ec66b228d4cee0399146a4a700f4929533982ca4cde00f80e0a66b01cc999c667228d4cc6325932324990c9e21d83bd0a860c9a959c63b2565433e1c890cea6570514995532f857605aa996c89110c14cae18e8190a653117424448338e4614d41808832a64f003c08b53158cca4c528e7d1cf0cfd4c9634d8618921300f48d2910b24a520ce0bd8777121220ca991d1cf0d0145d6037813322e94c86931867e98970be429a8c4a832719ac0c952178c7e448427992170576057a929c3b30c42494a98fc03301154c76431839ea61b0ed4986531b8cda0c3c8a84515a35216dc0a684f08a13145428445f78c9617da98cc1d104fa08121e5c3b307954c5e0e88206a58f074432792c6a513074496f827d25114c563e48786a3ff0484044493f80f6076418e91fe923318e489045f7923224fc2fb53138c3e1e7c9115311805e022a987c47f0d914c3629683f28b1b143c2c6530b815a16da91cc0792259215e4a3885724714a96395863f25494c26279858aa38f1a6c3e486f891cf0ef433788e6902f471c40b5307879a162a982c3b10fc54c0e03f9128a603442c91152af8d361b22906c811241a19fa2a7c54f255d48fe03e923e8a0b14142db52ff877a01f42a98402a46f019c91b51878b8e461a97ec56f16d94bee1ce81c292931c6c34a491d9292247297cc62b09fe1d3219ac2f7066a023a97bc947102d48d602f813b24694bd600f811ca46b0c0429a923525214bce286858c924f1ba44308891124d4a3e31a928ea5e3092414b493990c21d344488938a5df06c40c652ed82660272975c71b05394a3e287928e9113256c4448348906320c4491880ca5d31c6c951c66125454b9e39187950eed4b961b782eca5ab14b496a52e38c624b8634d87170d994b7e329849b07e14b7630786fca5ab0ed432d92d525b70bd494852d980860272200c3bd0cc210f420045258eee242443045218a42167429252c580d64b1296bc36d04d50f7e1dd83dea5ab49cc1f952d38bfe1bf2968c5ad0b4e1552967c35d052d4b361a78296a59718043c352c9808204d404e482d928e20b2963c2f5040d4ace1dd804d25650b3616a82cd06d14b169419273011f074404748a3914613ec4a488e50b014b0e34b86b8a58304ec0bd523f8cc20ef421c923ea57f06c408a52bd8c16183401452bb876a0c04924929124e749cc45a52b98362460295bc8a31292202404552b5877a18c40268435256711fc1ee52b188fa11dc2db52a38c6a4a8a957c5490b6d4ab605481168a270ef432f84390a254aae02480e2a553017c941431b862a0c6c1b452a78e2e4a7a484c891127d22a64a489090bf51fd63fa88a8a54b146416e8758a3c7074402e808f8cb2478a046c08d0002023a951c4350d294a861d9803307954a7e34d86fca53b1c5c32e86fca5371c7434a528f87764a3a92fd25f0d914a6641b8840a52f092c1b451d1a3a2228a94ac03324b94a4e0e886590602081a947c051251d4a460e8865b040d4a3e21f83dea517074417a82072516215a946c3b503a2196c10383f305e2149c3c6528b928e201c0465289916a49cc102528782720642942c04923414a0e1da86570a560fca940c5350e461dda93fc2f50f420b0c19a9238a4fb003400e863f0a1a0f7a93dc50f02cd49e62f9858aa4ef17cc2c75275a23e22ba939c8f910bd49c633287c923e6183c37d526f8c3a1a02936c6650f2249ae3078702a4d3150429f85b6a4cf498c34052658d020fc4931d1b912214986365925f8c1e1d4a92ec3b30c5613e41e5525b8362063a92cc7c90f1515763c486f50c31156e2ad85a50ab944e603f9138a4af13942ac52558e5618fc30c525389f60f2a928c63f0a1a46f2860c3bb2181493e02491eca49b0c0491c524b8a5a2d0a924c6570a6a0fca923d22300be245c922c08b101f23e440743278cd601cc2014325864a0d541935243808204bc07251a7839e469a920c75305621b4291cc1d12471216e42d88199276206291fc545080548f6008800d031548ee006818ca473193c033820687fb0ef41fe523783a204ec17a8207246b05ec42e9233924620c2918c07908010bbe0f6816305d70bbc1a682eaa45f171c1c3922d8f8648ae85381aa8327150c1fe418f832600640c7475d86f217248c94757828a0592368c75d0c021d5a367c6d10bfe1b3a914c5bb0919489e06391970d6e097c912c95310db24bc43652238c9a1a02910c64303f1142628485b6a43f1b6490ec4b92191486e05480e0a4331cac3aa52178e5618fc3aa421b87260e5c10d521387220c7a807c6170051402680790092426416a90ac1450319483e25c920ea013403c80452138f4641a2805d009201a1c1c805521189de16da907c0f50dba3c1285cd0b905094836448891883c7073c01b825903c5403e80790610f42401a807c7a50f3e403a905c72b23e548260a2816aa40f02a408940e58152) (ReplayFast.packedGroup 6 0x1e6c3d083f11d8e46e479f45198a320f82932c64d0c424992894c81900e244a29b3c6a30156093a9a5ca5d0ace29929a3c7a504463dea991d10b0cf54c3e5bf856b16e54b1e0d292898bc6071a943c467235949e627d83c69f23178c0e24f8fa29222ca767d2830a563b3a7bcc61d0e1a19ea7bbc63b07c13b4603792149d9f22cc8a4857e9d97199c8964ec980ce4b1a760c2dd0a35228e45d883490af228c44f48199036101c04a8857088a10f4221868b045e20647b98f811d823b147658ec90f461e747678ed10e564c4c3c68ecd26cd3b067c18f7f1ef64b143d18ec090333dcc7c08ec31efe3e0c7be8f7b09264b1440c92891f1a3cf417881910f1a05143958f130a4213ec5b6485790ae3e1275fc5b90a393ae62dc85b690af3b0c7c0881b1d723afc42b8f7310363e0403084071eed215e203843b086e3dcc7c187990f3e3b1c3278f7d1f1a3e2c95d866b22a2244417888569d7f101c75f8ec31ee601847bbcf7f0926240c4a392891f1a3ddc7c44ebf880e10ec21b8ebf1d853dde17892589d7f3afc7b94f3b8762072a75fc0610c9e3e0c7be8621234a4cc410389111f1a0bc4380820504fa49647c44eb99d863e0440d82331d723afc79e8f3b1ee53dd62b58a5e9e773e049a38f3a9e7f244495d4f3b9f02101c79d80951e7e0bc48b38f7f1f063c4c9a58441115e3df488f8621007a0f2c27992789e7f101c9448f7e9e771e643cf8ec19f1a018c7bf8f8b128e4c4c7c44ebf812a101c21d84371e763b0475f8ecb0f321e7c76893231d9d3cee79d8f750f321e7c7bc93231eed3b067c1864f00c61e643cf8ec10c423b1c33f89131222447c380889f26ea4c5a763c70b1f123e349898f8a9d833cfc7c893231f1d3ae61198095080e3ae47618f3d1ee6018c3278f7f09264d2c4a3928723723e2448886830d0249bc382861b0c423e1c7be869b261d3ae604a8099080e10ec21b93771d7e3b047658ec70c9e18844848eb9028a459c178833b040e05ac2798008a6ef3dcc7c18f7d0c9e018c3108909040e4dd61788f3d22ce3c4a40cc49310314dce1ae9212a6e30be42978b20a6271cac98a52498b76120a40dcec31036492403884031f024c4c7bf536f82c205429b6c61f0f421a02925c03924954926761881b1f024c4c924536b8c560f2a924d24926ae3dfa924d2491d854da628783dea4934d6440d92491f024d1c79e80611f0a3dfc7b9894725124d2c4818f8905e246e47c689110cca45447c5890d24ee3e0a9b3c2f125111fb67c1852f1f19040e3f6810289ab13540815365808e494e31a83dc903749dc40d48d1855a0b9a40dcf8126b2494a26ac4d51036234240cc2f525111fb640c87eca6c716f49b0c51d26bf16b42424849919e2292342c8490b311a0e34285f50d054d7605087e8a6b71464860535980e60ffa9abc07322754d562f081b89adb117405a4d6b9ad635b42db50e9872243a27a0c2f505ee3d029a9c7f310bd4d4623483c8a69f0f242fa83f0a68f124c7bf533982463a62995d10b25754c4e2498b3ea50f3dcc94392891e260bc48b352db8ad62d0a943d347076a3b0c7b98e9903a2477c94480a1006a22dc17892870fed4b5632683f0a577188433f528da39a135a924d27724914a268ef9255a4e64a42924cf8100de0ffc9248f8124a73dfc2088f82a49711a48d6524987fe2cfc7bf84931d85491e0de8b0ea3df18ec1ee5199a1ee46ba8bcd0f926293b3624984911d99216e081885b040945b6178818ea2af20a400549278d2e249a201c66f080544ee3308402a0fb01ac9464515a1ba14522aec6650ab9404e33691ee92b7106c923486180d621824a7c0492671251e329928892871064925493d80d64b5249dc07522ad24ce03a916c90ab01d442a492f83b244ea491c7b320f9243e03d932a921b105c989490b87764952481c06b257524061da924891f301ac96d48f78f26404a47ac1cf22f123ce2e6919881d712a407541e1839e07820f2c1cf03c90f161d983c4878f0ecc1e3420983a208221f9c3b507e508160e882048407074410143ef876a0fba1fac3b507e9227e2119252910b227c4424849913e212241ec89f1079208e44f8822911f240c44748c392062402448c90311851fbe44887ee8fef22443fb481b9122206a408c8911021222e47c888a88b323e422c47f391f21fca474c8f911d122d647c88b4918324bc460481f925e207a43cc94310f122364a7888c90cf253c43348bf929e22fa394c95b0e5122ee4ad88ba90fb256c43e48f1924624f2432c93b10c9233e49d88ce8fcb251c3f2472992661ca22fdc90f0bf523be48685fa91db242c2fd459991ee166246ac8f10b31234e4798598917723b42cc488f91ea1662446c8ef0b31138e46a84e29117234c2714459917611621a4c88f069121a6446834890cf222c1a4424190ce0902432c86504811fbe434824080171fbc00547ed8fda002a3f2c7e500151fce3f9800a8fef1fdc00552618c7249829a6c60f0d954d2e32d806b09260fc29a4c66707f94b7e03292dea52301ac94852a988324aa2918c3bd2461086e0ec821aa443075c91051e98f6247a20f1c62903c5477e03591de9d2f00ec74b518b877e462a8cec5d3233945ee1dd917a82a306640a847378f621cda127c1db049d11861df846083f3075c0fc43db87760f6a1f0c3bb07c1))) (q (ReplayFast.packedGroup 6 0x17f43ac54c188a21124a5fc661225952f61c286e721714fee1c093faa97752a4a5cd11d0bd152de25b85c5296b52a4a59d11d0bd5208e4118904a9631a1c1fb8446a95f16b42d38558a95b06b4a55d1310bd152a606181a0a94f40ac73f840f20855296105829aa947084419251d5a3aa4c5a14fc64103f10a6e14f83570535528626e88baa93f082c192549da8aa1ee2a4dc20b268a0a62a4cc76728e5525e1d09495a1321f0aa49c87104fd524611e9226a91f13b40a85477870e51da0d7c5d5070e1dd40d7548d847a03fc142548ba5fe100c19054898db6521e1c385d50f8951de8509438a85b054ca1653f7a7ee1d2c41e895728ed521639884f0a9070c3403d9132828f1ccc0a347a98f521eda0d7c1790f8e429c0d7514181da4502a40c28510eb211c43a5105a20a0b1aa3fd0a527f951f61058298a8f715c42f253fb8b8e4feaa3cc23d04bd51de35b87baa8eb4294a1c447388aa11caa39c4dd0ace14e2a38c217242551be3f988eea8db1b0c35e8618a8d70deca1bc5cd286d51a61bd87c2a8731744a1c546792ae501aa32c74b0f6d4fd62e783870ece4fd4a03545b81b2516aa31c24307320a72a30c5d3070e50e2a2fc6630d29517636d87c4a8b7034c01454598b4e1222280c8d708a614041e18484a8af18ec1ef5455911e255246cc8210f6d200e40188d8a8a7084418f54518baa4ff2a27c3a1289b432c3dc544b8a3e51262d68488a88f2244237544588aa11baa21c2a5282350443db484386fe173c0bc876b035e0c1c4408842a88318fc1ee543fa14a1f12a1ec21702160a5aa1dc83d11b1251644e8944a8731b643e254378ece1f0aa1ac5d301fe06baa19c6a70f7150c60f382e6a85f13942ab542d8e720ba2a15c455094550a60a982eaa84f01dc014518f898a463aa12c7410e863082a11c95511861792a10c6c501ba09c2a0fc6b121a2489412e541d8ad617b2a0dc38721521f0aa0cc66b07f9505e464849ca82b174422a940ca8271b9c3e25411a20a0b22a07d0ed12b950363e288c90945502e176835d04d9068e05b81a2a81317449fe54078e821edaa02d0ef0f6d500e46b8500a8030e2c14e53ff8eea1f0a9fec38127f71da43e153f9854a22229f8d3f108e14fde067815d03454fd687787c2a7e7043414e53f1918220e2470c8e112c54fbe335933a912322444aa53ed92a21ff43d653eb92a6230423953e984d6091c36453e78c721d5430786c89e8b05bc3af83229c97082c14b4e3f80fa0ffa71ecf451c7e01ac0348e3c9c7f3d1472580671c7d3d1602d805d00be3d12456c05d0832196c04588ad07e54f9652d8a4f01fe292a9abc43d26ad4f8e01f93b1222a497285bc075216d4f8632d8204828f051c15c512980ee44a297ac1b100ea4bd40ca52ef80ea4bba9efc853101e4f0e9e1808a90d3193c02e930d262e0a941be828510e621a29eec0a90262045a9e9c4b9098a4f4a9edc07926654ade95b925ca6d713fc9b553d98c9e1e948d252dd8c124b729ebc04d08fa0f729eac89307494f4e1e49275a4ea477a9dfc643277d213642681e4a65718bc99553d186d24f3e39782b8a79b2d842548b78a79701341ed536988664da29e4c55122594f1e321805307c1462e056918aa41b193420d80310c4648329e2c6a3049d47fe016805923fd4f0e8af808ca78315142198402a77f014c1ef520da41a0222414c82903c94ae609892b8a77b0124942875709e60aec9c683caa77709f498648d38c42234a990c6490e16124499040e58c5e0f248da846304a203929adc05126b5234e1e583c909ba11cc46088d2a77304c490d53b78a4e44b28b0c07f22c14ec616093b0a76b01f48a753b38c5e0f229d2c655005a04849d253b18c5a07929a8c62f26a14ebe22d86a4a75b0ab419148299052057a9d5c407269d4ea603c914ea74f195402e8125274b09f49d1c08923aa08128e5c65300be00b4248812723954c9e993809ca7431f9440980d0a6434c841f8539f8792442c33f539d807a0afc0f2539b80ce0bd498b53998a8a4d629cbc03f081a07948ae9222a72b166c2ac53938bfa451a9c8c36f21c94e3e06e8486a71700fc317938b057e4e3645587f903c94e2e27d83caa71312a452d5387808202729c2c52d08220fca4a4c65d12914e0e022809ca69f18bc8da9115079510060398400a68f01cc8a7532f80da0272414c82910a14cae01f83cb03ca13cc997530d8c9e0812246c05d2621121e243859f091945e63e49178a4f300f493c53018d8a1c7a932c6212602492a894c2931ef319a489b4f3fa656492a763c39306452436277873302a1142e32689131222447c8dc91ad095a0fc2282c50b0a09233615d8168903701a498648199d862064113881b0446206240dcf811036101c894890d08823b1c7c244d3807211a426948cb8bd2223447e44d389a62334465911f23724d3a763c06509263cfc9328f7c921b44a40328f8109260f8c40c881b080e111c023938326723e147c193470c9a0fc445991b9229224447bc8f870c7611fc1f084f30d0624342668ec70a5615da9c1cf8510363e0c04d88191f0244a424980651036101c32683f1237224449a38683121a3b1c2958a5ea70315ac5ae537f8e163e229bec2ad05c94dee15a91e8a25344a47bf5379849618629bbc30d031d4dd63cd8f8c9e7f3e147be8f7b0c9a) (q (ReplayFast.packedGroup 6 0x7941628db51502485c6dc4a818c961e643404943805634fc2b08da90b5616c41f1864d082e14b440d80690aae22bc45b911f10221d646638943010e11341e880c516a11d6602380431b32227c69342538a2636a412987591502331c2168da09503011c6cc841f1b411d661298cf30b6a168c3ac80471b323684242846901322cf23acc5131b52094c4668a81005636946798005198e2a148de910d0eb236528ded00f0111233631086231b32014c6b147599012455488f802b237a36e491a929b1b3223340278d2726d636d439582db0eb123360158d63119a015294dc02b00a601446b18d2703ca0aec162878f1b6948d68aa911f005613cc1e58d9900a6358c9ef81e4a37b203c48b8809223e00ac325867f0d021c143c98db5237a13cc28683cb1b3146f61b1835124c21b448d3c1f304d544364049155223e3cfc6cc924b1b413cfe02980511ac6469c6934a858332065c02f805d00b636746ba8d3f278215140ca831d1b3236841868db908d23654325910c9503094c01585131b5233cc002836306a2065c30d863b0c7a18e46cc826b1ac636d45428cc700aa109c79f84f3079622ac40887f927623654807808900ba016c540500f824e368279fcda9198e109c6b18f3f10a6233646681e49e7f45649a88da0976f047c0e14a859b6a358c6cc83510b460d7c2d880431a4e148c17684ff058a2edc04b80c31509094e1298da490d306640cd8615201d094e2898da919e600141b1819906a2066c6d092350052075c0ec86050c2609ac6b18d75006e188c3278f3f25364af433f89131222245c8aa8701101e46d40f2825327be515c8de8433198e36748e591ff10d14f7e287850d1a4e0b146da52bd83ae358c302835106be101c216841307be331c6ce850f0a1a0c9c69382ed1b6a36e4162879314094a6e002819b033248d401486050c260d441b181d704d61c1436552798be60ec40e34f3f9b4233cc2da85a31b32121420f8f3f0e0a1b3291acda10a2636a467980050b6a168c1dd83bd0c0618446cc84851b3a48d438286c8a46b492c88f89130c9a107c95d4513800a16d40cc85a30336144c91a80290776121430886310e3a1b2291ac00503ae0d441b1826b0c2646de31889f38e3a1b2a4bac19903364af2289c975000a18c42da836306a2168c4f987170d36144c663804504d64a6a289c9f3000a18c434d87170a2625d40418da51b3233cc6d091b7290648d24f9c5131b4a25d46cc802b19e627cc66384251b4211a4a418d2727be49e2a41c4250056013c6b1935127bf22ac40893c2950334fca418d7493e725d46cc8043008a2a04679451392ea3664679836306b2144c32e86630cc236c46ba82991b3a27cc663804500862a066d091b708d22a024f9c06b0336065c20793a513e5144e4ba8d9900560014679836306a2144c021804f198e09ac6b193df1b623684093842123964d446ce88ab247e204469f805b0111538620384391b3a472c6d053df8c6216d42d187170d364a6e24286cc8a2725d400286310a261c5c34d93df088a46dc91ac05503d21b32289cd2712ea36640158cf31b6248d40228cc71b42049c21091cb1b3a10e428982211ae948d64ba80050c62015422286950e3a0012540cd631a4e0d8c1a8835906be066c0cb8097044e08bc14c8d9505ca044c15f8d1302462a024bac0050c6233cc1b1835100a6011c028826b12ea10fc91a929aa7bf18c4970c7170d29144e02e923f2276144c69f85271b7204ec0428301106205ea91acd27198e0d8c1ac819b032e191c32e86630cc2197c6d88d75053236746dc805d246a34fc5da8527247a0bc4948885f116a0fd424d89f2976b06640cb818c92eb011c663802b1b4a25d447386630cc2197c6ba8d9d1b7214ac4564975808e331c318840707a210d46d08d9d23964b846d848e78c624a6a002c9751b5a33cc4738d9927be014c6b18259008e331c01581e3109e214c40a880f176a36a46d0846b024e10b4068800501112ed60298051087e33cc6d68d6304b2349c1a8836304e216d42d1835f091236848bd846b0a1a36d417682c517694f7e0238cc71b4a4f7c2038419085e53ba9efc047198e014c6b1802b27be078a473ccf31b5a25d42da85a30b620f0c313846d0916538412c8d63009e349c4738da50a3a13ec5a748e7808a331c01588e7080e109c20794efa9de36a2473c3c911562044061808700be017402d8d9d1aea239c69f54e18b4616d41e1848b19e636b41a8836304e25382a77d14f1b39021602d8084a9db101c04654eb880e10b49ed8deca9d31724a5652c180b64b02a70c46d15b127d60cd8197023927ce08e8d1292eb0d441b182710b6a168c6d68cf312ea12246b1825913e611ac6d0497599e636b41a8836304e216d40cc85a30336075c8b28029091636641de846d0c4e00e46ce89f5018625d4a748a1b0792026c4558cc710225382a74c40d081e36a41168cc6a9cf0de41d149f38332066c4f989f50051539621b84350469538e04d8234a9c3017c04454df819e0682a6ec6bb0d821862a6dc63b0c72146aa6cc20f0ce10c0e1ba83030746535e4408896a9ab1ecc35085b6a9a7076c0ec8296a9a30f4422854cf82fe061401454cd8b8e2232a65c55b0abe13942c854c984920a72a63c3bb077e120aa62c5c727f6460c2f454bd847a03d4a5e54c38c12) (ReplayFast.packedGroup 6 0x94e01582528bef36740ec8077128606640cd802b006600a41dd8d9884a700cc0188d991ac611fc13480e8811b001404680771aea023412991ff278236a4a80864f201e17dc6ce8943a90647922fbc00500ae193c807807700ea35546c5928b24f2371a129c5f71b5a1a6c002808d00ea01dc8ff894319ca094c6f68d891aa6240ca7d8e1c84a747fc0468943000a01d402b800d201e094c42f880f116a022467b802d005e33ec6758ce724f6193440d8d0084a747fc04685f7128633946d6869b000a01d403b94fb04a635f46a3924d1bf1094e002808d00ea01dc02b900f04a600b40448807237233be69f89011b713396002807700ae09dc6778ded1afa33949864cef800a015c8078cef1a063624016865b274533be002805719ca4c346ba4ce5800a015c807885f101e54040444943a9d6380420d8de48bef1c646d642539a0633ac6788d050836240a046d1ff1b3a33bc8ff800500ae403c6d4841b0c9a45b4046802d011247944048807101e447c8dc89171a26001403d84930936352c326805707e6149c00d890104a607ec4a1864d1b5a374c7028e0d0d36242c704936d29e63702129c1fb128619346d6862125760f241e5870508c613cc129821d0bed094e4a18dad26da094a2fbc7050bed0236326841b19ca023440391b907e2124c67e516da2da54060168cf2a2db106c326800500ae403c044880723720fcc2938701010602040cb8d7522da4a426e5c621079133be8ff800506c60d646ce8cef1a1f083414b4cef800a020c11a8215201e33bc8ff93c11b5219348f295011b5a1a6c37e87051b96343c7c05501a78236746898da91b62192424d91e4a6a336a42138d98a5f31954102827d1a2547fe1ac800500f20d8c03f829700fa006c6d68d751a2636a46798d3f1b42193c016842d274e47fc6d88809100e203c34d8667223e1c0448b924b249a36646dc890b1b6a187c33f87050f921bea895d12b0f714a6e88d87b89b031c746adc3b10fb5353e3c183288feb1fd497c4093812653f2685d3511a1534ee2968b2116860bd42088d809a1716ac1b18359054216c42ab8d4f1a1634ec6a38d551ab614ac13e929aa9ff003402080048c2306640cd86110c2600a2a7ec13500094d462d5816f0b62157c1ac8363052e36846898d9d1aea36c46dc935104fa14d45ff54fb8cca1bf263fc5b50b461214002806d00e6403c6d08d1319e636646ce849318fd20a631682c5105142ae85591b4a9f30d8c1a8819b01c6039c025826ca9ef047c8f254f58332066c0ec807f005153ce1879258a4f3065c93c54f18b6a168c0cd80e701c201342414c7f88d2102454e809318fd216e13e8655092a216a043c407010d53be2ea81aca9d71054a754df380ee04726c5cdf31aaa362c91a8e12a90736842488d9ca7bf46749e1d0af07454f066d4841b1b394d4624a84931be54cc64368898a4f7066493d5325832e070a95ec19f253b20f44ab87b8a2af455c0af529b89362ffa49ec419127948d629688aca01f0014679900f1a26048c6d0500f80da403c66352178ab24d626edcddb242e10342118de89bb7373c6ed84171bad485e6f6840b1c2148361d881c2a39344541e451bd886e4f6a8d7c69b253946ae0cc819b0776011c0144d0f8926343a4fac36306b227d2886c717238d3cfe3188717235d27d614c89f499ef00b40198cf69d83065c0e24e278ca64792711d1ab01a133be018802d19dd388602f91c92551372e02f920c9b231c6433291c6950b00b49e14943928619a43328d909287388c3368d8a8f1f017c1f945f79b8e471c6e545138332013c0b3425384a638848e38e2684a718e448c92af1c45081e34d91d6800b001467985131b52094c1038d950f4a17dc663802d085e4f0c404880f223e455448b878f07760ef46cc8d9d0c9a46923c7c7a50f1e3664310925d27b246945408db51aea191c3248db90c721cac0ec93251b611e3e0cc819b22ca3cfc6b180290c460764340864f1ae917de28982070bee1d660eb81d9046517de2898da904a6081c6ca89430bee15840cc819b00520eec1de8447077636642898da904a6250c67985b50b4636842428469143517de0238045008636646b1938b1a4d081e12985131b5206640cb878f031a062c178830d062235d46dc85f7150a23343cc8207150201744898cc7223e1d622fbc5b10ac216ac2aa83bd1b721e6432785270332066c0cb89430052075c6b18623040e17dc02e8063265a331c689820304ee04cc089478f84a606640cd878f1d820eec886802903b235d2760c5610332168c2d8819b1b323b04693851d09f626f44dc80289d8306642d185b102ce3b040b2510d8a2636a40fd82530f1e250c679836303320d440cd83bb22ca00a413589a11306030c11a809b12d1250e2148da08f1f34fc12985131b5233cc002878f1aea250c542c42f0846331c0238d989287193c466856119e60d8c1a885a30b62250c6dc8a850cfe1a04382879f1b6a18e439589190eaa058c16d851d04d60f5c3674a858056244c48b911f101e1d649e18cc692871e64998478f8446250c6ce866f1b5223340158d3f0ac216ac2d88cc7085e2a146cc878f0ab244b23c7c21d2786358c404911f22aa49741e581e51b6a13cc15d86390f1d2a1602d842f119a00ac02980511ac6349c09d93111012203c4139155122e)))) (q (q (ReplayFast.packedGroup 6 0x47ac23f82528127024c2d585b10ff20014807807300de155c3088da91b3a34fc6d288f50a5a2a5247acda1082610a46f446118ff200146d68f3f06b201c41b1806d052e01cc3088d748ff353fc0498dad25661fe44ba807300e201b403782531bb6197432f8d0a84a736b44fa82528ff336b4a7f92b30ff223d404e48698c5e21a247ad4ff1b5a27d404980731bb6094a3fcc0930b560d641af85b1044e08bc99d87f900de155c18f8d9d1a7e365469d8da48ff353fc04e45f78c5e00fc47a40938ff2024c039843b128d024e3fc8093128e17dc049835900e20d8c0368297032e36746d08d130826124c5f98b99012203c454945f78bee36a24a3d2c90009024e3fc844129fe251c0498bb493eb066c4fa4bb59b5a066c63f89f584d203824a3cc7f080e04d41294869807e21a2129cd631b3200fc129494380d6251a47ad36b058a4e323fcc08d198d17de04685f7088a331a2fbcdad0c6217dca2f8dad1e7e17dc6d68631011a1fe2469c03f0c5e46d23fcc36306b20a646638d750c22001402089750d2918466ce8db100da344c24d827d15e517de38e8dac84eb1b1407140e5803a4782046cdad011a18c40728db10cba09d497042539b5a066c07180e108c609441348d630c5e21a2072cdad04a609d46d088f5128636744fa805f0336194ca4191cb23ca0fc4679811f024a22bc95980e11a26447c8aa8d9904d203946b14253805a094c67942759b4223d44a18d9d13ea023413a843f1b3200cc2fb865f19ce25d22fbc08d04ea10fc6cc8033128636744fa836306b2065c3fc85f70c22344c03b8d750cb6234c6d88299290653dc08c48d3a21a36b2434c3c9222a46d2308c0331b4236b44a18d9d13ea0234092849323ca194c8868db08bef023413a87f919ca10fc6cc80331b4236b447a89431b3a27d402f836306b221a430888d30112201c38091b920fa35d42fb8d1325be124c6d883ef0e2e1bf42938e4b0f1917de4a18d9d13ea234c5da8db10ca617da5dac19b032e0a4c098811291a7234c6d047f9811a09d421f8d99006636844a18d9d13ea36e432b8ce7176a36c4a4187f923c92ed64a18d9d00be36b44fa82751b42023421f8d990066339c5da8db90cae339434d871719de479424986fd0526344a677c197023e04946898293240d2ed66dc86570332065c6ba89031a7e2ed429383f3031622dc178932d2521339e6dc8ce7024a344c03b80751aea240c69f4ce79b72195c02f808923ca201c24991b91a2601d46774ce5811a09d421f8d99006636846d689431b3a27d402f86310b6a0d8c1a885a3000a403c6798485003a006c04494e108d220244038db1223e1c0434d865d25c60f2430c826b0c5608ac1108db51b2a35d4395808f1b7109d66d08dad128636744fa808d010636942248275201e33cc01691cb1c4236c46dc87170cba471a13ac3bb1b4236b447a89431b3a27d402f808d0c62020c0cd825308fe03a48f5825104d2047c6b180891c4220244038db922aa46e432f91b50bea18b49c291e507e636d469f94830a4e1cac6d882750d36475c11849f5882a36824a1cce5080e250c03c807d1a7e0ef447a94f51aea01740468dad1e7e36c497c885f101e27d48078cf3005a02124fad2b513ea3662672c94300f2344c1ac83bd11ea53d41b182971aea017404686611b5a339c67993a519c9339e4a18359077a23d4a7a836300f20a5c6ba805d011a19846d682530116201c38092f919cb4a9c6d84943877a23d4a7a8d7500ba02346d68199033600140148253256a075c6cc8d630c5e27d40458809223e45549d991b508c6250a47ac00d000a01346cc88f513eb10846d048f5801a00140248d270096358c0268d99005602344fa8d9d11ea08946ca938b19ca369402d923f1a7d23d60068005005602346d68d751b42339c6d893a711ea344a673c00d000a18c467349f5801a00140248d270096358c0268d99005636b4046863100be33946ca822519ce35d46d889f5128e344a672cce5248a214a678c131230133ae2488e2699cf1a6c38b86c901be1b2a672c62f2739142e0ae8a50811b36b4046850b080e4acc9a8450b8a1636a2466c1d7009600a2285cda1011a3394285800d009a234c02580491ac636644668d2711ea344c02c80891012447c8aa83cb02ba079247ac131032e4602469c197023e04948c08d128ff3047c09291088a17339428583bd011a36b4a7a88f50ff2234c6758ce7011133ae0cc819b00ae017401481d71abd234e28583bd29ea020c0ef82348ff336b40cd811f01c21fe488a88d299cf202488f88d291eb142c1de94f519ca02340cd80e923d6094408f8ce711ea214c407808900ba01640988d1099cf36b40cd80e904d2358a672c08d04a636b2285c08d1b5a066c6ce805f0c9a142c12980891012203c88f9155122e1fe446980e9009a01244668d991a4e19fc1e5936b0e0a13cc9308db491a7118c23f8da1235a36623fccdad04a209a447a8d6284a7066c129450b80be36b40cd811f0a1600ac01980e308fe3662285c11f1b5a066c28580e301c2118c23f8da104a209a46cc91ad1ac622ac3fc88f48a17047c32680b7009a012c4668d991ac6142c073825111ea212c42991b922b20fc41f983c908aa172c25688d28a1701346cc88cd0c9a118c1e48da11142142c8dc92bb09720fc24a1c25101d1) (q (ReplayFast.packedGroup 6 0x48aaabbc3832aed561e1c29436859f0b3c1b45585aac2560e0378190aad755ac59a558191020c22abfc04104d555d61218297220603b4369957529dd1c1e7f28fe10e0e3f8aabec4070d0155ee11c82332af301c49004f7980e23de29dec03f277955de36d93bb2aeb429ca4354538306514a83ec62f007e41f2ab5c39d2ad5554e1cc9552aae713f43db5279a4f2255aab8c397219944563619114aadf061c191556d88d61ee2ab5c11f039555a61c8824306de079c19d820b04da440c38b8232aacf067c3db94e182a65382ab2c1850ab5558e2de944a850b17841cd8284aac30abc0a282e4aabf1e0c3e7427984f21f02aaec5d10f85556e35d93aeaab3083c14c555783ce09baaaac6f722f9554e37b86f529ed5546362826eaa9f51e44359514aa1f546c67d5299a53233ea183c2a3060d54360f682e48dab02dc0d04285aa1e5434986423f847e1b5414254138ba2504aaa6c379269d552e1fc855a9e8b36247a281aaaa9316742d6848aaa8f0774a7e553986f654e28a0d487228253baaa2c0b72a871ee4aa0d0f5034154fe858883703421ee405b953d8d4e4e42a2cc59b28b154ee3d9824706d14eee2ea93baaa73252c4ab95379aaa42f2a9ac673046d545644a83a490df173ca8a4801825620044374347816e45c213cc34704f20c12a99c383035954c60cc82af219954bea95819eaa030444a8052e18f060c8a448d19711224b82a96c077022d22164428956aa5743d43db552990da20e2a93c7390f6d4e76361939caa4b35f4420549386ee466c11e94931125548e2df85b6aa431d4c174551f96f60cc4591551d86ba0a62a8dc86307494d562de9354aa3342bc1d25515aa2a0e92a8bc3cd090d545685781aca5c31adc9704b8786ee0de45c355138d3609b2a88c36f06ba0b3c135550f927e24bc03b8cf6a5a717f4969550da25224bc03d81b8aa1708ec1b45509879e4d92a83c35d069e0d8c9bc550596e205e4563550386ba0d3c1735501821e00a2150c111041a0a82a7fc2b10e6d1fd63fa8ddaa9fb0abc01454f786de433487382b10c3153d62de83cd23fe146aa40d19d070652026a5c0711a954a7694e94a8a9d742b40d654e18e720bb2971c78125c552f61248028a9070834088829aa60f112c983844ea8bb0924150543187321ebc3c0877b26f150b60268450a6f3439c9bc8368a84f0de41ba8b92a837012c90d53d386ee4f4a9ffc863074d4f860f38234a7a70dd45f453c98152437a9e0c2b106d14eee07881ac87a70f4c3a88644a76718042fe878ca307460c17653a586d2439c1238618a74701ec497539d83ea09ba9c6c245022d47e68fc938d00f2113a9cbc91123724b7a9c6c06d23f14e1602683e0a6d7007c0c847318e6218629b4c06d19ed4d96228844700e644b286bc24306de023486b826a860f05bc1835355879a120a9a8c0af049d4d3e07985d303594cae0f9826ea6430b2c1b4530d8bc20e6c3e752f98dee1862971c77b0c314b860638473895a11ca8b6c6b722d94b6e12393aea56b1bcc953c6930e3d4a562e781aca5170de40d6527b8dea4eba913d197244e255c1a29279913a0e92932c39306d1497e0f38d0305c9493e0bc92458b9e06aa910c36f03ce502a8ffc5ad0905479635787b8a3c307bc11c51cf8486427a8e5c3cf0c89471e86890f52951460e1ae8272a2db031c12f4ec7855a3b1a8abc1e7047144561b781f5221b090c13651098dda1bc430c507d89964f4a269c40909a5256e206895a90b7018c42d502388264c8280ac62f272d3cfe209926490af108c42b4947870a517247ac61f128d18b631688f49c971744a5e4085805e0212713c5d5283538861b79430891b10bc2464e1d882a472a706c0692709382602e93ba9c0b00fc9a74df98aea4b6a445c3b91115138e1dc84e28483074c12047ef83a61fba3f3c1d30fcd21960e9886488b30edc22c4d898baa36226afc3811abd37b601f93b29bd301ac9f04de5884a4a526edc03d26d5375e33393c89ba701449b44193877a064a480c0691201373e81187930f361e6480a4cf38c7a33ca28cc63f0a31371e1de94f49b83110c9b2440380fe100a6dcc053244136c61c390ad214a36c26dad4612306422a6d8c5d51b1206ac3af8da982de15626d2c3990dee083c8814d9d898217aa6ccc3a310c6537a6cad15b256609aa6c5c957113a466a6c4c3870f8535f641b90b1033e50b43db4d758416484a6afc5cd27fd35562ea90ad214a06ac17c87c29aa7171c2f44d4b80da0a6a6a3cd3f0c321ec415890cc9a7f083c37891029a77170c2f44d2786ae0d2c1364d13814200d48ab4d118bd2342e8c187c29a0b0e447254d0386ba0d340f3826c9a030a6414e80a9284d33f603b92008393178c0e44cfb818a068267bc39b26a933ce025826903f133be23a847b0b6d256e01986210c9a022c4ad8809100e447c8dc83cb0ace1e3a185c131249d0c2618583430611339e02e930c99cb447c8aa932a8a33014428c4cc788864d1a63fc06f22cd23360cc819b11992ed62a1878a952b199c37c49f58c72497a4a3c64b0f261a0247ac2c503c91fe600691468c23473c102409380ea0472046c08d0126331a129c2531bd2379420e8dce84a7094c6eb84111ba5094e20584091bf9024e049809129f9024ea7f8dad0126101c30882530009184604a809284a7) (ReplayFast.packedGroup 6 0xacc191563d929620d40cf82bd0f6d58ee1bd8333074558e644990a5286d58de12b8888ac6b1cac3c4555f872a557ab19c95d1b110b260ae8745059158c63308618ac5f1b7425155cf801a045aa94c3932b9d51e6a3c952929bd58b61058d05053606761ae819cac5703b40b79629ac523412a8ec1a902de527c6ba87c92a3958a61ae8d74ac4f13a427382b8a78b0a349e2562584164d14a4f81b11a09588e0aa81590fed588610b8296ac3f0c4c14b561da15a42947a2835d22810a1e12190f312ba21048a04283850e0d14141561ba1c243bca1b56198c6e09bab0bc83d12ae4382b0ad0ed108119161ea8644a397472c870561382ba067ab08c375074543ce41b90b121e545061c39140ac1f010c0b2560d99f643d48f2524f86fe493ab05c7432a5558262fe8754ac0f252c87050f3834243cc3dc5605a81e5142b01c837033d56be41b90b1033e0b0c3db4877873e21dc1634cc38c661d5265fd5af034132f6010801301c5317e65e8c5f18d132f665e8cc30ed632fa65ec7690eea32f2aeed5dd112558061bd9438a5f31bd497c55ff8d2608e2afed0a528d157ee33486f8abf300340b355f785d2013c1734d558702355441a55f58baa0e1c0d554ef870e53ba4acc76912b157ce1eb8163118d122e2de848b0b5a148aaf8c047090d57be5bd8b690ae62d12af6d23d013957ae8529450aa3f547c59a545d8c161994a2e8028abc3252c3db55d387ee113aa14c7392851574631b863305d5030e08f80c3039557361bd85d12b6b0e8c84c93fc81870ec406155ab8da603b414d556b8c1e181c3c654bd8b0a1394a3fc3cd118d51c631c86ca83ef07dc175543f8cda1e3294bc07b053542fe85f87c4833b1f240ce518183b6076414c50a98c7a36ba75bc21728e201d414d4c678bba1f3a3e0d487070e17548544615853a0a6403b918084ab083c14d40c3823e030c0e541ff8f664a5a061d5ad032e095415681ff07160dac30a80c30fb21ebc3e48369033b0a2c19040c3ab5a065c12a82ad2ba207fc1c5836b2ad6573417482e7009e047c061819d06ca33d490d829c8c2b185412ac2552ba2471c5bc425586d61f4c0ff838b2b5a065cae8956b023e0954369871b2b9a3adc63380c30f8254aa633c36b2b5657a46334255aba256b4ae9836b0fa607fc1c5956b023e54aca1f82552bd2486aa1fc7d3032e51fa8d8c4e50b0a16f41e6851a9d5f181c3654ea9a14a56d41bf90ad214a53bc17f80ed111208ec14e4c6787160dac38c80e724360384a7894d300464f048d84255a01e1ce40ff80c329524a7474e8cf510761a9c0ce82a306ba0ac438f82990d1208843c48e991d5209543cb8c6706913ab60c1817d005118561b581ff07161f4c156811f1d820714a1f82e905ce013c75786f128a6082c6ba83210362061c8d08d050f0e0d9430a8eac9d5f0ab4757543f841635d47578321030e4c4a757cd7503625292756c38b06d6439c174836902c252f217fc3810baa362417f81aa8f831f0475694a91986319c658943f10691f0675795950f813ade3c591f30bbe185415893c105d20b9c124804f0c2e0a34af047c19986319c3e04eaf9d5e1e8475b4ead8f2e1e4c7565595ab8652a2a3fc38b06d6534c14e829b29920d741b2950305d2013ca41820f03de272c0149379028a05240dc95950e6d319e661838118cd472e4a585d128fd46c638d8719221207bc8e591b0a7831ec49e055e98092012c17555ab86ba0924070950d809254328e4d1c903c9458e2de9162a78b02bc9e24e95ab563a5409081251d453cee9b4809c83ff047c79d81fea5c30e6c0c392e0aa6b020ca9a4a3589da16da519ca33146a00a27a2c5d5070e42b48528f44abcf0b9432082e8abcb0e4c19055e380fa0642a29c39328a549961569264abc3533c0dc55c7847a571a863d0c71081577e119823900e244daa85cedd04b23b0a0ced50b033957768528d88a8df07ec190483986f60e920ffc11f1072072a0fec1ff03fa51ba0cec2e705d2077c0a9819c90732be41b595d32ba2030c11e94a9107221b412d81df05ce0ab4aee427986fa429443e8279111157060b082e8833b57040ce55ddaba2030c11e94a9106a20e4436825b03be0b9c151888906fa2c8aaedc5df0371576686587b6aadf0ab4ab755d788ce37b2aeac5bd0905574eae695d1aad62b8238ac6790e29573e2ef81870371573639c952aab9719ac3c455c982de1e0c9d655c78dba5202ae2c66d0f11570e41d89628fd71fac045552baa5652a2ae0d52904b556be41e95aeaab71bacaad559d8cba5672adfc4ad025703d409555bd809247c2addc6870e3d56e62569414a81b1744a0655b786de07ccabf522d8ebe05bc91655b58da6521aad1c7671c4d48ae1c385d52456521aab5d56b0762568a62fcc670ece317aa3ac38128e956ce2068e72aaeb0e1caba55b1855a0c7aa1fc5d1287d4da60379368a12302dc84855af92ae1eea13ac27504d556b608f81c49d2b38d474a81271dad56ae71a8e2b02463952ad1c1e706de568cad4ce212b4f0b94ad2c73902a654baad1c35d1a06437cad0c6a72a89567e3448618ab3b197c3e7559ba346481c13855998f461edaacbc35d04d556562ef878aab27054c17255918cbe1e22a33c19f107a519aac7c00f0225563627885b6ab17211c4b18d88ab13173c1c38d5f02f2))) (q (ReplayFast.packedGroup 6 0x13cc1e58511007a34a29ecc64f26da36dc3d993d90f4a366c341890b0cca5df66d9870b1b455dee327936d1b6e1e6c34186810c42366cbbb92511b4e368c96297798e16367c3338db2aeef1ecc3d881d70776190c30c57758c4a13e423383c4aee719343278d7e9bc3188430f8de0aee320f467d576f8c7e42d2bb6c4c10d5e44aabb5c621081a488abb4c65d0cd208d2bb3c0690a6a0fd23fac2c30fe94d7e2de935f0a4518463278610ac3f0d74b0f573f86f65cfabb2c6db230d5d8e1bc85c92329571e07f95c6aec31ac489555538f5e554ab50c5c92d415d7e1b690f2aebb225444d975b906e42c4461975982da1edababc3312c215d562fc874caea70bc4948575188b612228eec65b23b95d3ea8d819ea92b0dec2e6949510715ab62e396ad28d15d362dc851a8b3f16b42cf851aae97175ca175749826a121a685c5c71a155d1e2de851aabf30064afc574581ba09baba1d11d0bcd42d62dc85832169460e1b781e723055d06b7085e4ae7f354c68888fd120a42c444e973d8f6e1e5c1d1573b8d625ce6a2683a4ae6f1d9c8315735873a5ac2b99c66107f95cc61c39436ae5f170c2b585e8ae5b0e146885709ae12109c20d8fb8ae5722741d35729867a5892150c3970541256e02f895aa4f7092c93d5413870a504a316c03b0c59596615b96589baf01f46eb572786c60234353835104e15c960188f809a034604680483380d620caa45c07d29152f961c08be4acab0664b2a51858b8e46142f456a986f60ddc1ba8bec9cd739ac20f8e86a5fb15d497e4f9b9db25aa47cd5723803e059ab90d31d03415bd631a96f49757171c2e485c317555c7e7dd8e55081e3f1ab8ec63f07c129d62e385c914e95c6e87a9196ae3320dc0d080b706de09c4b8bc35d1af9428e6be81a106ba428ab8ac2b10e9e1cda53eca7d14d154ce0789532ae2723f42f55711802e00340705131a26217aab87c66f0c315c3602683dcae172e0c2ba8b4aa70b11fc9c246a5849a1a92b84cfbf081e3f2ab83ce591ca2103472957058b5a167c28f56adad5a258a685cd0b0bd55c0e2e39468ae03171c1bd9194adff05240b356f383ae5bcab7ed3c708955b661bd9186adaf449c11b56cbadae295a9b7c4e926dd0656274819495470ac4b654a8d95365b645468aa295372a6454d94c515155bee2139028a4cb065c93256f982ce0baab7bc30b05c95bd602683deade7076c1364aa3954612ec54d56f182de156ab77c6a701192a3625d94c515195bb63449136add7130c2648b3cadd318cc31b82e6adb35b6454c56e78c6a0f7ab72c33f0fb95b8e1bd9278adc3446c3db56df87120e2c89356dd87621f72688c5c71a215b6e49f8554ad87075cb6156d989762a82b6bc57514c95b560f68054ada7036c014536f855e4dbab68c379074929f653d924f14f95b3e3a882e6ad9b009430c56cb8e9e47a2b64c75105d93dd67ba8a64ad8f18ec38f55c18e9e57029d2c36f27495b1627587790ab15b0e0ec8230ad83410482d841b1cf95afe1ca87cea8170dbca0553858c764e12b5ec35506960bb2b5dc2af05d95ae602182ecad6b0e543bd965ea26344c40d554ab8b9252ac0d55321ad6a15ac2b88b6685a70b4c99056b78c7e1d4ab5acb750ac62db2b59c35d069e0bb2b58c5e303955abe03a80772b6153f687394fd06d15ab646185eaad57432c1d356a984fa3f92b53c6090bfa1d4ab52cacb0ae22b0a93cd2790f6d208641094069fc73f8c75282591f055a8e2e483792d4317ac89881acad3f2b942b58adea95b17241bc94acad3b37e45ba856916915a6e174872b2a43579ca905699918617b2b4bca650662294a9b5c01726d5450685290ad04860e448a04715897a1c52b4ad51b29bd2ebe1bd8379175d1ace06786b328f15a360cb968d03715a4e03d8556accf20dc85881a10f7202dcb335691928e43bc8f254118e865042a82d50516455a3e2068e04a20f18c488356858c821d5261bc743186d59beb3796850c31563e036958f01395a36b3f8368ad1718c4119568986220d02b3fc3172cfd573e00795cead0f003c00681148227007c00c81128e63437439885b6ad0b03940118112ad070774012801b031a0ca2b40c2b906d159fe0a5967d8e660ae2b22c5d101ea5912b13d62728fd4eee1c293baacf7177c92b561d8722587261bc741186d1ed635887b4acf358d43959608acef13ac2db567589da05441b085b6929b19ac4a656478bfa591a634c37f070e31a23dac7430f6959163739644ace717f431e95deacc71824935522d8722082c1c385d51aea48b4190546f908221144338873054651bc13f4305854a0dd4b0894d7060956fe0f49662a5334a649a7481d903a56fab38c1eb0465567e347959eacdf008400d81128ceb1b5c33a8712acdb02c4230566b803e006408b56698b7a16dc23b8522accf1a9c13753f986fa4fe2397c72f0ea959960f586c704dd598e06f826aacc31cd427682b8850f0e2c1b68286acbf0ad4190565d84160e44aba565b84160e4488150bf86f642fab2cc4ef0e6d0c0e1528302acaf59243e24303865a0c0ab2ac7b1056e0da2b29c01f0022038ab28d0ad214a4502b27c01123d921de152832d10ed5936b0990f528c9592e39e88a8ac9325744b290bdab5e42f2b23c5ff0e05591622a84ad0945590e0f480df04dd590602080e2ac7f) (q (ReplayFast.packedGroup 6 0x1a0447a879f1b76369c3c48bb50a32367a05dc62100660ecc4898917223e203c6e592a11bb6022423184f31a52013c16c816b02721fa407780bb1a2a0c2c67a491d8f6228b2001ca290eee1ecc2d987b106ce16a42d081d70776190c0018a15129a36ec47a891c942b000cbbb805d0f62367c28c891d945a36da28cc61f11ea36ec3328db32046368a001d7770c9e017498b82f1122246e40018db30cce19946cf8dbb25aa49346a08a151a2a124c6d1400399ce09dc7048d151b461c2c48b880f1226247432183bb00ba193c0e887b30b660d9c2d485a103ae290c6dc825114920224001802d005e33d46948cf31b5e187434b90230d7222a46cf8463129a14646dd87231b6d292608f812719ea33cc0548daf0c3a408c6cf8079022d290e16c93111a5128b616d968494531ddc1158daa94330ec49024a15a3724774293925a8eef00243bb8236941f1ec43d787870f12149c1788c60906745349774777906616a41ad83610b5e075c31b8bf90eee1a2432f832114321ebc3ec87db037e063a505cb1906622caa3bbc1d70c6e2fe46258d97106600243d987b12eee18646cf8777081e318c6dd836106b60c843d78a15141e1a4c5168a290ed2282a507c7af141e290c524879d1996361a521c5a90b5e1dd43b48a191485283e1b0835b064216a43d785af141e28666658554942b0bdc50c8a150ece3182631c777081e1ec43d787870a8e11244d24c61a4aa47723bbc7b10f5e35ec32d8c611bc61e1c3c485270a8e0bc43bb929124e61e3a630cd7b0cb60d6c1b0875f23c60bdc190885f116a1ebc50c805f142a1d9c1f984151ba9312e0048cc897f31ecc3d883bd2c612fde32187b112712fb6330823697d7332c6e24be797f21b645fb493d922e203c48149398a1a1d4a481c427263d20ce1b0835b063e00242d485af046e0b8c41986470d121a2c32e86610abe240c6718dcd1b2635746fd893d19963862481ce3d06ca0d6c14c8361063e365c6cf8beb1272240c6258d3c92071ebc17b890318a6313c5f386db1aad2fae1b2835b05321ebc5f58d3d1b1a0be429a8be718ca1b6c6304beb811e217c45a8c631a812f9e5f58be70ece2fb2631c2f70f5e14d4bb38c6318ca318491b879d0db234cc9478e149273332c3bb483383ae0d841ad831f001208dc31b82e30f661ec4bbb8619046e24e42d485af077a157c1b0835b063e33e44198cc519fe338c6fd840f1bc533fe3d78a0f05ee0c046a14cc5998a35fc2078d7a99f31a4c6654a0f9432283c3b38a1499971ebc2f987d8944735e46a18dbf1206373249cc3bd06c20d6c18f8a23199635e46a18dc51b7e24e46de4a238b5216bc1de855f144634f46bf8d871b2614ac17c8a0e94470ef43bb85a90b5e157c5118d5d1aa24b146a44a23877a1ebc17a8a19141e28543b38ce31bf6378c70c8939806648d2419c5a90b5e0ef42af836106b60c7c3d78a0b144628b43ba8dcd1b260bd46ae47778eee33646f5840f1bb11dde3bb8ccf083237423bbc40b084a3342171c7b10f5e5642004c21f0452002420392ed1a5e0b8c9f79775080e0c9c70593bf064e382c287977306c20d6c18f87af0f16149c6bb8d971a5248dc6a045118a221d4a171cd2f25da00242038229043e0b8c67c8e0b0b5216bc2af93bf24a213cc28787771b9a364c6ae8d3724fe38a23bbc35306c20ba4bb9835b063e1ddc6bc8d431b7e34ac6e4813b0f2620ca3bbd7730eee34f46bf8d251b1e0be429a82c3182d1dde3cd82f70eee35646908d490c3e0b0c391893925211dde3cd8ec910ba23c43bb85351bee49fc696477785ee48dc60b87770e7a34d267cc5a90b5e157c1b0835b063e5d4c6f58dbf1afe35246fd8e0f05ea14bc63142e39a5e002420385a90b5e485c69792ed001208a410f8073077a101c02287b306ca16cc1ad87af06c216bc0eb92c9013a047c0998297016a00a409c81511ba633fc1718cf899ff0ecc20f8d4d1b06370c67f8d1b00ce3b240e8803901424d4a67ccd7b19f2375468b8ddf23bf028442d4dd38c86374a697c009080e34bc8ef93998a8a38fa8efcda700124bb42148da29c1f1e643d28dcc9a5f4bb40048229043e5dd420393d91c164efc2a3850f1a5d382e7058413083e3742705cde7081a3752697d773080e4efc92884f31b3e104c70793991b86477c6c18d2f1c160bdc3cd8723262e0b0c49c53d9a7b25dd66cf9753882e104c6ff53d9880e49da9ccc61f1c154bb61168daaa4db01b49764009845a36acbbf8229043e00228efcd8300d6379a171c6670e05080e3cd87991b890026380835b06c235dc6cb864f1d9235049ec8913223e477c1908dbb05ee023c948820300c6367c68a800908764e62004cd971b761e6c3d78da70012366c21b91bd18a636cc3738c468013000402289090012497469484f31b6e0b8c90451df8e02365c9ec8913223e3b246a091b90f6616cc1b385a90b42075c8ef8da724da367c1de866b129a5ddc31e86411b36368c6d797751b6d49b66cb8ec91a821ebc6f4929123ba09dc178852724da36cc4a191751a29477e8dc87010f5e0c9c2a38d9f1bd24a448ef827705e249b46d984911b454f667648d410f5e075cbbd8dbb27b2369c19385471b3e5d4c3c5577f8452087c11681d7114224446d58d771b2e193c9b68db70c825dec6dd93d91b4e49446cd91210c42) (ReplayFast.packedGroup 6 0x4612519c8fd21625192518c4c30bd5272e800852f1ea926d625c8f04935b175c2aa4765a1de501a305ccd91f91180e2eb85568b833f347bf82591d410efe1c591c2877b0e54b1643bb826a09ba129d69912a9008e2ee85b6803b17241bf9130802b0efc00a85f3077a0eec00e82531a3d00761de83bb041100561dd83bd002a00741df8023083a3ee2011c3bd1f8d00761df83bb0822102c7dd4015877e0ef400e802308421024729841f08120052253c2f10f1100561de80151f95008e00e8023139511b621395b2804f177c0e34023877617b447e8837216211b468c401d87763eec1de83bb1f720efc2098415080e0eec00e8e6d135a04cc7788493136900761df8ce7082a101c305860307761a544a4871d002a1d946668e710922007405b81a1106e23f451e8407097617a42e090dd146216f42c8401d877639bc2438e2d08d628c200ac603080e182c34a871d003a0eec9648487002a28c425d8a3c802b009c00e80150046129c2578a3299cf0eec7de49bdae36537a4d6c01d002a02724d2c1d303aa219a387d4470f710f06496870e877f26b44e585f3077e17c41e08dff1bfa26921e0c3c11a0e339c4de4a3b81e653ba4d2c5ef21b90f064d28a3b0b120f02692c1650a4128ee4e589ad877e28ec69289ad077623f441b90b103421ee405b86a7090d34966838d2511fa11b641b90b1034211b43dc4d25877e28ea68bc0c527e1341e1df83bb1f7533e61d897189477341c2f549d38fa6072a1dfc9a5077e33fc4e98cf91a2e23f44e985f31475345e2c389ca99f333e41dfc3bf21621ee41dd88371a2e06821dfc8fd077e274c2b089cb1a0e17a251dc9d30ac2272c51d85e8877f0efc4d649d3877a0eec223869313a5276e1bd83a293a7276c4e589d3077f16ec1df49d393a626b425589b49a3f17bc2f890dc93b70eec68389db11fa20dc8588cff1a3306843dc8d17816e1a9c24389ac9a0f17144da4a3b8b8a170c51d4cff906e42c4671d56d0341276e4ed89bd19c626b467cc4a91369276e2f4857113b50f061dd83c10b7233e4ad2851c99f30eec1e0974c877f0efc1dd94c72b421212673c4f909f654ba671c3bf07760f042de851b2baa121465fc7390d4e02dc65f4c4b8922312a66ec041285933667f485351e9d3356216862100660f248e88088999f492c20f93228d3f1a6c34f829c998b4aac073801f04a2059c2798e0481130164092842d0111328e311867e99335c24b834c838c724862632c0472181318e28e94410a3d312e20492752bad0f2e01f83ca985f0fdc2aa42038406383c70c4c2d9bea38942958e14983f367c6dd852b1b4d2fde0359282943317cc50c4beb8bc61f625dac4930922347a5cccc831912311cac48b989493130c6514a43892a3462516c7b30cba1ebc37c4a298f660d941ad87af0df21bfc3348296943719a438144d380ca124c09184d2942b019424992d4941f1ec43d7866d061e1e224a6c4f302d124f63c98db6923b378c7fa846d1a0d1e3e3c786dd0dce32623c7cc890db632123b2c765082a103c6ea476599aa1024667474d8e9a33542088cd88e9b105420c8dfe8bf333746f784151c0517d68e28cd50836379a104c2090bea37ac2048dfe8beb10742058de6841337446ea84111bb100260e88723060217ec99682088007000c004840722721d92004cda30f1e000c0eb80090c8217d2004cc4b000608840eb80090bf21d9433783672eee186c6d5870d0cfe244c88f874d1b3523d659e86b715ad1d963c78d9e8e9b00cc94345f9a1521e3c00181d70beb367c1b3c7b30f620ef4b87400998961e3c001821d044200243d987b103ae191cbbb85f506ce37bc70d83bd0c7a18621b3c003044208743c78c4b0c8e5ddc00481d70bea192c3c787b30b660d9c2d485a103ae367c6dd8daf077a18f44a645f58bea1c346d545f58b66168435384830c8e1ecc3d88d9b08ce17d48f08619077a112c50d45f58b66168435384830bea00cc23383c9114e447c49a89131b56192c34185f91bee372471487770f4a150c70b45f98e821d0c2fc85f50b421ebc2d7874d185e30b460f87650a3616143bb8e1f0f4237323c7c0090f1e33223f4c5470f211e3e00182211b56000c3d987b10c9a106c3f483bb0c865ddc8eb866d11ea1e3c9b6891d0f4a1e6c70c8bf71c512476bbe868292031c2c6d9478f80061fa4bbb866d0426083c3d987b10c860eec8eb841b0c9a24448dc878f0a4e36ec6d9890125be350497a8d1491eb000c10e8d968fd31fa46cd8db700be1ec432089031012447c3a984f301dd1e463d887af0cda0c743c847e99b36000c10e841b00be256c49e87e88eef1ec43d787768fd3193495d936d0e0a2faa3bbc66d0f0d000e0018d7681771ec43d780ba8a331ec43d795ca800700240018cc8817719ac2a18786800728a40018701122202ec3bb87e9083601746cd891d2ed636dc3c98519141e36ea3f4ca290176106c0018701122201743bb9777123a14646db40ef8c42109c95040bb80061c044888a290c9e1ddc48e80bb2eee03bc30f8db681df368c21697790cfd02ee3bb891d00061c04488885f101e216488f8a291bc202ec21684271ba902ee6cd864f0cfe01740198dcb011213146d140039452000c2168da280071ddc51480030c9e017498b82f119ce07443d887af1b36188448e8db70176))))) (q (q (q (ReplayFast.packedGroup 6 0x16bc2f98ccb0a22164438e82e70912370429180430ead19f605d85a906b60d842d7867d24ee089c18f82e3268e157a33ec0bb0b520d6c1b085af0cfa0b8c898831f2272155a33ec2270b5e16a42ac935706ca0d4c00180bb066a09ac33e806d0266027402180470b5e168428e85b300060d841a982e506b60c8c24282090f1e288c3a68f411ac11d363a682f505f2364a3c7cc11177631149fb8c488e9b3544690938b1a8919f61ad85a9037216bc2ac836101760c8c19a93570e9a18d434782090cf91d3600a93570b660d941ad829706a6000c13587b30f6216843d789f3091237041048b990cfa1a2430c8a2b13fa38944f2467d86ca0d6c14b87af14521e3c6d94611802a330c28d86351b82186434486cb09110cd6001836506a616a41ad87af06c216bc0208135044e027400b801900ae01cc037806d063e0a5c0dc86110aae0b8c19a92ab02ca5c440e181c508c65ba41288a270fae2524104881910d21e3c6ef433586b616a40dc8361063e000c19a867d1a8634e415f8d208cfb000c6cb862d26e234c415f8d6e8c5b000c6b982bf1a6d0cd6001836106a60b941ad831f066a37346e28d791a8614bc1808c16866b0cd45808ab702f22c3219acd3d1aa235743ce83348c2316a493b85f305c6532a2fcc05f08323b3a2c6d1391b3d129e0018d64817717e43a680bb000608d205dc58d01761d342fc84a70c5a000c6bb8da31aca36cc68a89010c4609f403186108c5b04cc03680031aee368c6b2864f1202328c04e8913008e010488f8d9b249633d22c6c74d1b5502ee3a68dab0e9a163405d8da30852369a05dcda31896107c05d8d9b1b7618b449e458d8bf21d342c6462d8f6218fc49c458d894e000c6bb8da31aca312c3278901085a10a420f86230cfa33246d38d9b1226244405d925122aa1c046dd8db70c5a49346948d410a8a1632253cdab1b46129c2148a24894f36ac6bb87b1141e129c6cf8c0918c2149c98a8a19183d30266d58a0f0f621ebc17890f11b761e64512ca191b4d129e0018d651aee193c3d983650f620d6c3d793db0cce0a5c68a86fb00c61c1450c8ca31b4e24443cc87011b76129c98b4a0f9b56000c6b286231aee193c3d78c9b0d0208d448887012372283c99a8d9e941f1ec403583f32522149c3ba93151b7517e63a685f91b56286400a87b10f66475c30d8c091b46369c68a8429000635941118cc90062022440789171502283c6dd45f98e9a17e4bbe8daa8bf31d346d58da31b6617e46cf80031aca188c111902300be33222fcc0031aca073c6d98dab0c92188c6d18cc103b20d9c1118ca31992244c8aa85f9006207946cd863f0c7636dc6d7871f0d2e2894b2545f98006359465189130c4600fc9cf84671b5e18e486e8db68beb17d42fc4cc1a272312e6d58c2d9b46104c6cf4c0ba2660cec3ab4c098f661ebc5f9c66905261c0a513c00306ca0d4c13592b31a351d36112874c941308242d785a10a36000c2d985a91ad63e046b48ecd19011d363d9836506b61ebc3a68a090cc24f6c38d82970df5282650c87af1b0208bc00187af1b4e35dc6d18d651b6633246d7865500ba10ac01886970c521c249d38d1500f244ec2938bf325fe36ec6048a09144e1e543b48db7145618cc5fc4a27944e2f9c64b4a0983a24c5c5048c5318a221643b088a8981308bc664805d0f620bc419d9317198621746db88f125cd2fce0018d65006201742d485af0ab20b8c17891d501152f9e3478bf88e9b28643a64a219aee368c6d78db31896366a3a6c7af0e9a1c6c6ad474da286367c11787af0b520d946d9835b053216bc2aa874d183e28845f38c090db2302a5f3c6e70dba3302510ccaf17fe1b6c655478f8f1e2f9c5f9474d802a16bc2d485550f661ec43d786890d1e1d3430c8a21145628744fe86e71859450e2d485af05c644c41888a190aad44c63d887af0cbe1e1a86ec03f223e45541e5874b03c9436e5e887691775432e03992c88a23000c3d8835306c218cc2888cc2a153010c8d950a78bfa1e1a844c4b721114286a8d81a09f9b13942c1851a9edb466c85793ba9e9f0054138826d0152450a782c0150722090c15690cf2a62066cb93950d00525abcb104c67871e319a764c35d069e0b92738c01501aa5b4a71ec0150c7a081a466c015119a0012716c011247538a600a96b525f13896a0990a72339387e195961c9c331d9ca344e179aa646444ed4e15821a383e1cb912e9c1712548c24e09872e4fca667c621199d37ae1c48dea9c0f0ce48b74e038b8e251a6ffc4cd1beb0e14bb24def8716440a518c5c7146137ae19c93ac9bcf0ec411c4de3a1c215aca114d8f84b23f626b4c0031ade35a427c8d708ff71fec3dc4d1b86ca363a5dacbb51c0e126c68d4a439bea290c6f34de181ba12126edc00304d5376608695288a2314441724dd59fae3eec2068fc69ba70e048c34dd1a142521a6e5c131000937262e285e69b8706ec3f14dbd8bc61f8a6c7c00304d936361c391849b0f000c1b2835304d9360e08681ca9aff106c7344d33873234ca6bdd1910745355e25485ea9a931d1486d4503ac2650ec2814d35847a03fca404d338de60a72697c23d283d347e86594e69a330dec68c4cd986d6336268cd6392c75341e29a8f6c99cf340c710486390c6067a66cc2ad06720ba2666c2ad06720e2418f4a3d870a) (q (ReplayFast.packedGroup 6 0x34043189157026a071467695310092059c27982430d8e0c2c14b820d013a101c282861b0d4e023486682d111a61c641348251057633dc3e481e122fe42040618aac83c33e040f093bd10a245547fd9031205624d448983ec8a0b090c1c58d010d8e18c467686a7011a0124a9888d30e3217cc0b39157026a59040e280ad0fb217842824d01871633b4353808d04860dac9e080492a62234c134869b127a1a0432e823299eb18645c5865d088d33b61b0836b000633a6ad382e699cb0a748c089f299c31a0414b4cd180060d9468d826b0e32234a664c017001a038a661c179065e1dac1bf90c299834f0c0d54ca38b720f3443d85890b5a147264dc0c52e4132461f2856d20a5323e1bb969498c3172c2598c4b87ca1292624d0af2339311631991209047208c0964c2d89da05fc2ac4c298efe1de430c4c23a86e42644ed4c21ab0600448d94c1f8b9254ca60bc243052e439471e826a90c7218c4ed4c0982a6580a5fad5fd10692f9e41b90b1033e43543db450382ba140a5e5c03100ba42ac98b426384c6099c1b44bc78cbe1ccc30c42f585f20bd47ce42f79ea60bdc7a144cf8826133c8e692d4802b02a4024801497374ffca5443cb8c5e13ec1e54b9980f20ffa5c5c69b0cce18623add1a90a0e1d6a515c95d12c620dc4238a27835a28960cf8d130341288e2eb934294431a7450ec0ad08c1005600a90b6943700549d24a19802a551a507c01529f9282600a8eac93fb005497c49f3802a54024f2c0152aa524f600a94f6927300549bc491d802a541a480c01525c523d600a943091a70054680481b802a351a103c015040d1fee00a946c8fd3005488447a1802a533a3cdc01529b91e4600a945a8abb00542ae478f802a479a340c01523ad186600a8618805300540144647a28e181c23045a988264a3450a458d8b1a3c3c249904e8b1b124424a8ef68a1f01cc99f43ed8c3e1e84baa936c866b143c8b542e38b8e0b06b7085e8817702ec3c742098b8e1fea101c049277102ee10486730176000c11c82c105c602ec104820322720fb419a80031aca36cc6cf8da31a82188c0349022866b0b8c19a43ed866a1fa489c83ed026606c4ac743ed8006365c6b28db31b76367c68a86230f364e5c91142c18582082219ac7b30f5e286a171c0bb041219cc00182390412080c160807119961584001836506a60d6c3d785f3259248142c8826b066a04cc0dd829d0da61c641718bcb17a236345c24335802a0d941a9800304d601c40ec87b30b661ec42d087af0b5e4b6404e820f0416011c30c8789090a148c31c82e3179e436c48e8bc6858344e461642bf808e0f6a101c78f22721e3c6d382bf0b5e16cc00185a90b4235ac16080bb0412080c2c683350ebe155464743358f1e0afc2d780030b521ec43d790131ae50b0600185270a5614b46b987911a710afe00a80bb04121e3c10188d30b1a076400187b30f620d4c2d487af06c216bc31182c10c7e4d6c30c82e50c8e19b434085551226455415f8c2918460794109803b18221dd469b42bf802a082431180bb0f1e080c2c687b10f66076446982c10c7e18649ad85af0b5219b42aa87391b4e1ebc19a82bf0a5632441f6820f0f6e2fd44a5862da14a504a15fcdbf057e34b219ac62d1b990b06001836106a602ec17382090c461e3c1018da711a6163447a8335058a19349118051122246e440d82c10eae350a160c2c10eae356247ac00306c20d4c05d82e704121e3c101858d184d234e6d3858d0f1e082405d8901094e366c4698d9684071ec42d487af0b5e404c10148d38f4a4f8c46988f512b6367a47ac62319a2338480a92230576244c88f83cb09e61b42469c6230f6216a43d785af1272234c4898a81202637ea469d3e31bee00fc3d8911f22aa0f2c6f688d303ca13cc231825105761d6c31c88f51be124e69c587a50c4619349118913122246e440d89391a5224f46a649398c46488c489915511a6094488f8ded08c624448dc8f3f142a24e46768ce9127b05140218ce49273490c68693bd1a11240689c878e8b1b08243c78da7082e16323c7c0bb0006082433982328e9b1ec42d085af0eaa1b4431f851c866b37dc1608dbe841336ac05d87b30f62082419a8ccb0cfb0054b61959e866b02ec2d787b10e9a330c2d0867d0c6a146c6d38db71b460cd46cd8cc909f210ac610467d802a000c3d987b10cf91d3600a80030f661ec41a983612dd219f6b6186190c23198c11845118f6618c436443358006365c6b282c11b6d0b1600182c51ace35c41618d22858b470416082c51a550b8e0018d6519ea09646d742099b56089c05d867d0a220d941a98003066a09ac3d985b30f620d6c2d087af06c216bc17183210ebe4bfc89881870e9a1c6c4a48a290c0a18d4b74861101da08243c78e2716951e3e5c5964d17351d3633e80bb0a220b8c1b0835b064244c40c0818725fe197c037836506a6000c19a826b0f6616cc2d087af05324d043a6860513e612246e0820913ca28ac4fe8e2514391d3600a83650b6602d43d987b10052186402386330c6228245108d9e85c701bc2d485af05c61d3490293b50aaa063c0c881bb002202723a6c2e300de1ecc3d885a90f5e16bc3a68011002648f40c881bf0aaa2f9c3ed474d802a01bc04e81c1037a1f6c0c586890d1e5b32288c335000616cc1a985a106c2) (ReplayFast.packedGroup 6 0xdec6948187142d270639c8d5c931f1d540b290b5140d259e41b8d608b530e944fc927885eb0dbc4fb401b85ea006c4d489d70b520ccc4c7836f13061f444e791c71a4116a617a801b135216a468a836f130606f45cd89688b535aac3db41cd892616a200dc025003606340e689d712ce27044be83790b9e28e450994e71042330415d8893112a05cc0bb90ad106e289a51cc9d706560cc468d89949427284c4ab8d150f6d284e44e94e712f92836b5590d0940f28045db952e94070cec67049f98e72225460482ea93ef07740eb8ce892f30dec4bc497b86f625ea4f7c375263a52a24bdc1dd03ae2364a70886292f32364a14886285eb0bd44eb86170c1a1e1c0ec8979065634c4192497993be0dec30b860d0f0e07640ee81d712f6236443187390e86054c50182ed06960dbcb4189f7173606f44bc497b86f6308a17ac1dd03ae0bd45228a17148e29041ba975711b2224c44a87390e8642b441b8a07249e067c4f7815305da0dbc4fc94a9037a25ea17ac37b05ea276c44990a5142650dc506940914710bd64eb832b03ae0cc450687671a460bd2520ca170662291a509ca411abe284a6b3c893215a42944304d4f865a26c26a1c8952ead34f63a085670f51347e1998d1f21c127ee88d972e938f15aca5542fb85f61ce417a832b140a266c4e389b11329271e302861706761d524d8d5d92c2126a60cb8d3c90c353bcad5948685f721844d482fb12d206f44e34989872607640ee81871a9d0bee2f189a9032e281417d83711a7a1f7217dc9a9140a178c0e58d4313620bd4195833b13f628142f181cb1a86260c1d197211126513c353825704b222244ca82fb13110bf62e285e885f707640eb8f730c2e0bec17e8f3d1f1a06c48f9950b04fa3e226b2c5710bd126a64d882f5065628144eb898312fa0de4a738895106e42c40e385f10be636644d49407289e067c0d089b90d4e054c05b944a9ac3067c6aec1532169356e3b58f529aa309f47cc4d4383b2076c1cb8d4290c3275c4d8886105ea0cac6a88b9b13e135464d89757112a20dca5489829a9b112411784469a8f183430281d90026006c0eb809d0d2a08d269ec7af0736439a4d8ca051335218617a833b023e34f450281db03ba21841c989b10f5e34de1b8836893630bd419d89b0976f34dc4dc49b190c20e4c08f8d3d140a181400980250c2e1f742f985f102ca1d541b890e70b5e36dc28f8a00934312dc6e44861940a2eda17aca0513360bd4b61875903b2075c4eb89a101361a4c2228443087a25a44e78d4703ae0cc419989b11aa235347c18f8110c23dfa6a8cfbd1f763ee4430c4b910c13536317803f03ca212c429870122b24a446f684c51f8d26c60ec8f99097226c26a3cfad1f5e3dec7ca907d1f6125162a3858e8f571c6c98643738f560e8a17ad6c3080e1d643398a051336275c6a68d51138e15d46a382f50ebe0dcc4ca83312eae1eae4a287aa86e71d7c0ec81dd063e1e0c1b989df21365c0a6a3d6c30026006c203809d0266076c6a38d05030e35744c48d5b12f9351e2ba89952eae226c4618d470bd935760b781d903ba061c190897d06e654648434d51ad86004c00d809d026618343ac86050d2a07640ed802503ba06f44be83791aa205bc0c58d051312356c190839513be5464afa4d5b8f06277c71289b09aa30de44eb82f50ebe354419889950f06277c84d8d889aa31d7c6a8878313be3566aee89da9aa3183430b87d10f110bd60ec832505ea26526a6c9d70026006c203809d0c1a009430b89c11a9a06f40c6897d1a3626543c683310ed605e47ac4d4d93ae27042b684070b1e271c7ea8d47895e26c217bc5c92ed90bd66a382f505ee3d1a17ac30105ea3e526a3cfb705ea3d4a6a2c6b1098e44aa502c3ab140906be37380ff035d250611e8940940b351468a8d450c0a185c50287551b6d3516502835303ba075c19f8ce8947f1f1438485ea940b28141d781db003607741b480050026008409a80e0940b0ec4b614a01947e28043a08a049a87043414b4d41883e4e7a51fc7430e9628fa69ec0130036008407080049a73076c0ee836d2de65bbc1b44d3782ba263a139c6130c0a076c0eb8cbd0d9209ca13ac36d0026076c0eb802104ea5bca698c1d9003600940ee818d2bca0642696c32d074d27ee1ba837713f534ae44a89da9a530de41bd89ee9a471734a34966712b934860de89689a3718340ec861703ba0c7c19283950f0d34564eb8743131d344e255942a9a1b07a41184d098de61f3a680c661247133b626484c7095e2a92670c20b22dd331626684b717ad24d60cc819b0052372ca6941e186d6078449a835f03ce0b922d5c5ab0b6215542f98ec0997f32fc26684b514b532fe53184b716c12ab62f18aad279a2d52556c4b509822d32103c29d040e0a5a49ac38b19da433468181e1221e09a465f82ea90a312d48954505aebe23f21f6c0c3152d07861218ced06d60e2c0f095112e4e0da20f0c24303c20c2e0f3909e83c30124676838b2a62090c469836b0d4e1a6c04693c103c211fc31d830b19c10786282824307160dac68086c706160a5c31885fd19da1a9c04690cd05a2433c9e08269009254c48ab820d026a02740b3840703c206fc2f887d51f9a1e240c58819198a3d247e28fad26e23ef20f0cd010716090c0248ced2a62234c38c90f70716))) (q (ReplayFast.packedGroup 6 0x36ce84181d89317262c86789969b3f580436c941691ab1ce461646859b3e23543428db313b136ee85688471126258ca73879d28d11a16342899d1b6f1f544f04685870e17544ce83b9076e07044b589b30d0a4d3a6d1c7d70382368a6d9c3b9076e22ec449894b2b32539a6cfc5d313653666357870e91ab367c4e189d911aa36bc6cc89ba9b5f0ecc1dc8741237e501a6ccc5d71b3213946d789e10fa227441dc83b71366174c447949d12aa1abc3db89ab0e7246c26d7c99d1b6236ae449883891ab175c4ec8d990faa1f5c4f089d10baa23544dd84e51b6220d40e0896b2aee52a44c582871309369e1dc83b70b32227441c4da39366274408d896a9b3f27642e783b9076a0edc446888f112a23744aa85370ece27843ea899d1b370de4b9e4d998ac2161c2c489c313b226ec2e788d587660ee41db8741280623526cbc8412339364e2ef942e9ae70dac8ed4d478cd6143a692c1eb0d1e08e2691c60d03710d36121834d056609b4872804b005128c65188cf5a23a33ea65ec1e72af530de1db83b9111930b62de952f0f6e054c4aa909126c130a6198832f16052fe6589832d16712ede03c913a971730dc61d874b196d28fe14980a92a592826a0793fa940b0e4419e949a94030decb9f83a30f3a1e8ca02970293fb0d1412b90a093f30e1425b86e7230d27ce3629112939f0ec40f04801818e08f4400916c935314bc2958f5487db0fb4612499b9136230c44990a506f6171c51f97389313043414d43c18782254a4bec6af2e7125b67aa8f590a563d5a4b4cb0502ba2d02485c73723d216742d68489278d240631c869d03b1004e0098c2c802b004c00a486980262e2a40dc01318511fee0098cf48fd3004c78247a180263d3a3cdc0131ce11e460098e288eb3004c5fc473180261cc230cc0131411185e00989f88c27004c4fe460d802627ca302c0131201168e009881a8abb004c3fd43bb80261fa21d4c01323550bee00987a085ab004c3cd427580261e42139c0130ab9076e009890a83b3004c30c4029802600a20ebc067252500963738d34803700ec691401380360bec0ec81d700260db4b7986a7011a273c1d882330e3a1f62009c01b038e072c00980250fc61f7413981db13520b540b242738036071c0e582fb0c0a004c30b81d70fc61f744b689d713520f741b7875503b60d044c492770a422edc5008f2683b70bec0ec81d7046608c438e83ba8043175c896401b85f6006c13a8d7280370bec128860d0c0a076400980250c2e075c3098021046208d434a840700361d540b28d7306da07041d496f304e625f42d1847f08c61d6200dc1d903ae0084118801b10d1008600d81db004221a619f899a8043181430b87550c2604d46a3840703b60bec1288013004a0084071801b02ca118c2dd899b06da0ea4b79897d08fe1d662d785231b25076e306860503b2075c1198695088a110c0ed8613940a35ca0edc60d0c0a07640eb82330d2a101c3ac81db197a181430b875505f60944009802508c634946c941db8c1a18140ec81d704661a54203875905f6094430981db0c2e427c36484630036266c0df81e12cde25a476188691da925de2ba85c5095e508c870496f870a42e24b6c1d903ae1a4ca71496992d225dc4b680ff12dd364e30286170eaa004c012816503ae2edc5008f1510d23cca13ac1c104e928160ed81d725ae2812624cc492335363e3588d7a9b1b12d407f96a29b03230c8454d7b896a1c426bcc0cf28f1260e05089829aef1abca274d738036266a2d1c5a10b46439a6b8c74324f135be26697609ad75014b984d6989ca160c2ac4d6783e628626b0c237008a08ca6aec31906260da26a4c13b00c21f92081c0610142040a679c2bb19e534e63348293253d34c6159948e9a53149c9604d23827620a2690c033084a4ada68dc26504c20c6a68ac011001a0642684c13b05f205ea670c3792e7530b60cc87912e4d308e1bd85c72cad30263db87952e052f1e6c78ea2833b0e540ce4967896e259a131c00304c5291e2e38e18948b05746a44a41832e55c2236c41f08d928e61aa961e83bb07745e347178e2e441a511c5831445289e2ef8c2c94430e646844a178712381a50ac5b91f99284e02487569423104c50a4a078c6648621b2c35706c927fe23c8a2086cf07641b341fd8d7e4b6a0e8c1d103f9206e88a881a93f319b4a2e4305865a0c1243bc37510ed27de1bb954e8c5f18bc9de49f18c6259ca48ec2b12b810b4e00182d286cb0d9448e49eb856a1cda4f1c4e90a39277e6bd85e893af0374aa849cf83b607743d7838f06d126e61cc8368932b359ca73498f8ed209e24c1c0371c4646d23acc60d0c0a1d64b61809b0d2925f669c8a0492f717148ca49798b8e52ca4b4c96901ea03cc4f1496993fe03c44f5412b896e04aa4b3c0f5211d16a616e834085eb1d2439e85fa8037006c4b382f512d207640ee81d70b5225e44fb897b06960c843c189de92f7075c4bc897b13e2285c50687d1142125ee1ba961113f223622d4c5a913ae0cc44ca45a983b207740eb89f7069656c41908783139e16a24b4c01b0c0a004c0128617131d0bd600d86050026009430b898f05ea259e00d86050026009430b898f00360cac4b4897d13ae0de4a73882111b222544dc873912cd25a619581bd12d22e6c4c1836f12f626a44ef49cf86ea) (q (ReplayFast.packedGroup 6 0x2dcc35780c516ba11ccbb888c49e7f2ccc79987d71e7d436e94c8b5c9e7f297c7998b33037e2b1479f90d58faa2dda0c6d3370319430eb8892c8a1730e5c0dc50b7872e065c362836f048644549c893c11b0e037c1dd953119c942ae1b7922103ce058c8f8509b8d4e590a84cc447212319ac9b250818c6212f283ec6dd243940563629516a0270acc3064f339e66072a7e6c8fd120a56bcb954f339e662dc2464d6451192504a7e2c5c516b93cce7998a5f16ba52dc844850515bd235646a819e9e673ccc57b87d316ea297c5b9960d16a213345ae85c5211603d436e912b1d9a23ec47e86a716ce448c41b84a303423e7622983469f2b1ce4353848b891645c47acc3cd0b1e5c127aad66b05713d3e6fb969c9e67297c57b8f3316ed377e6ef87b69e9343cc47e49c38672270a7a1c20b077a03b4a8e4f41a61e53a279fcaf72aee2dca799c9f916b93c9e2ae834c9e2b1b9c25494149e1f174c36e80ff233a44fc6894ce986de079c1568ce8928f0dec84d89469e0b090cb2d8d050da603b46894e29829638a2767c37b2136504a766d40722363592756c377232939c60a583bf147238a603d81909c470eec14e4e1989521b9cb6c4e07896a5d824ecc837216227626fdc383096a355607f96a099c7224c47d894b074656642f449eda32e446c6ab49d98766067c0d091e5027600d49d042ff870e42b485282ff1111270e1b582ad137735f434249b3855a0cec91649aba7fa4264bab49a384860e4486795752782361c10c855c9337266c41c499d834a0712417c3872e4235540d0474587661d0c03090e12a5e255409d8159107605ec0d0935d105d1a16420895d1b1257d42ccc75f02de37aa235c3d129810ede2de879b07ae4d821d9c9ed13b2270c4f68561134611ac4dd8745076627642cc89b30b8a0edc2f58905113a1a144ce43b7876626cc2e284a913760edc4d549bb876626ec4f64c378cd637ea451c81b145d0ee605b9720876f0ecc1dc83b711961584451497f906a23ec4a581a12ada17aa451c3b9076e22ec45188351296054c0d087b70f7202dc4b9c7390d4e558a235c46b12fd223e6d781d88b3311ac4bf83b31366171461b88fd1aae0ecc1db83b91366171444789550f721a9c4f68ce30b3220f40d080b71146054c2b087b70e725c1461b88fd22e242244b949ed87660ee41db88cb076617144d9446b876611ac4f649e18f0637aa235cce3076e0ee41d985c9111e25544f0952708d527861d985c902a6228a235c3b707720ecc2e4888f12aa50cc1d985c9076e0ee42cc883d034202dc2b09705111e25548b887b9076617241db83b90b3220f40d08c3711fa17ac23589aa9347268c4f04ce393760eca4e1cce30765268e1d983b9076e171c46585611c0e20f4a6688fd13762764b9785751386268c272819f02a651fc4d98d571355381e1d983b9076e171c2cc4973837625ca6fdd12d080a373603c8cf69b930ce40f048a387720edc4514dc5856a184a6dfd5f70c3136de1ca877b0f9d36be27594fe943f4c3427285e119ee287c2ac4da78f0628826d1c3772a1d367e36e8383291936661bc88209ad3177c17d81b89a2f0f342cf848499c715ac4e14cd999ee364c03c80b10c1a045a4ddc9bb0ae227624b7c23d12dd28be2ee84e507360bec98681b92cf6287e2af858527b527ee1ba89de93930e6c3c1956e87670ecc4e449ed87720edc2e488ca93a3171424f49c182120414014499793f643824c8c04728ad25ae02391b291ab054c66c470fa90e1254a7743b38e1e0ecc4ce48bd88b60762451c8a3033d1c3e6db81bf1b4625fa342d757132d12f6ace8694876b42c441b819f13821eda1d9c685134627641dc83b7136622f425e8a1f076627443e889e10ba237b43d188bb2bc10ece4ec870f117a12f450f84e50b720ecc4d585610bb6065c4d98685076a278405d85b708ba116c46a83d707aa0bec40d967a91ab235428d48bd8e1e06f44d985f31faa12cc4b5470f92fe1c3c4d948b98bae35a225fc37927a912f62b989ba876b12c41da44718a5e3622237c0bb0b6d0ed62e883b5076e367a218c3fd07fe17f400683dc876712f44e887d1097a274425f89e10d0a268c4c8894b106a338c4f68991117a22e41ce83b3076e11bc23886a7016e10c40e149ed8baa3712218c3b9076e223c4468963108225fca7780ed07660ed4a4386d30e3e04dc3398083086126461dc83b713220ee41db89ed0ba222ea50fc9c30ada27624f4c66b2461279e1ed83d9001a4e4a4c8c5d5117512fe0de896b1a2e1a1425f89a29317011c039809c897b262c0d284630979262e4bf8dbf037a25aa25ec68513161a1425e86af145e1c3e1bc83b9076e174c447889b074912f61dc83b7293a174c50f8a2f07660edc25e870e93170ecc1db89e713d212f46cc46859b9206f43424985a1c20cccb554745830e1e0cb3d45038e8a140a342c6850b1215844dd8daf13b11a164b58dfb1b9a25ac6d3868512fe27644f081970f5e26eca0387412c9a255ca958991130a22748cd9757131537ee6d38df713c226ac3e88dbf13a137de1e68c2d0e7253d42cf86a72a8a467a6d3cda70ba226ca6f8c3311041369e6d38dcc9bdb0dec43189c111b1377e39c87b90d4e53d26e6c99d037e3726342897e9b8b17444f64dbf87660edc2628d989a2f0ecc1db8d1719f5) (ReplayFast.packedGroup 6 0x2522a18c78f0f4146262ef81970f5e4c342df9188a85b156c27591f2a85313b43c79360a84716fc07191eb2615507e2ee892f224e5a4a96fd11325be09b2a0bd35d0abd505600f80112cd635a2a02c5df0389500e1b493612cfa156265cc7b12486361a653c447089e011cb8e4c05994e32e44fc8c04a7ff2dacb268b10a7ef4ed42aa53f3a48643629f8c07700da08da9f4c1e904654f8e0018de699cb43fc121823704720a4c10781e919ca07f4b2a81d8a7b321048568837216223ecbac53cd836207129e1c3b12d614ef61218937182e35b40f4965500514ee61c5824306da444c31e869f0d914e9e0e283ab2bb542ee0cc90baa74b037c9d0c0d7273f07141d58d68a72f4fa4137539583ce540c86f5393838a06c4b3d538ba24e48042ad53898bbe06e40c29389046e08cc0f4809ca713177c49f91390aa94c9e036932681e303c407a8ac08adf2bd42b78aee8c7b09c431e826aa6f3439c9215371acaa490a9b6c5c715994d862d7966106d14d7627596612a760762882c68f2ce12e9e07a80f1174d1eee88287ba9cd310bc2118e68a6b752c42ae535392ba5d6c4b147a78f4e0be43d650d986de43628ffc59d23fd4d360c4818123b94d1e1b781e70676555cade925ea68748f48d0533f8efe1de42ae836f03ce1a4c13683d3048e206a99bc1e701325be299ac2472ab5497e1b7925ea6471c649998cc904e14c7e0b0947ea5f31f2497c51e78ea2479a6b2c4e50aaa01f492b4b9586f60dd45ca45938b26359298ec6610ab54bfe3a09278a5f307f440d4a87896a2a1a129d4070ae2094a97ad1b12b4a52f26d3c5dd1b4d4bb6b42826ea5cf0f5c06f8486a5c730f4b098cba9e0f1e0c78352bb8c6e1a52676c5432575321625b8ced099a321296fc04b23d92a268e98a88a28723f4482889d22854b6e67d8b5895572104856889322852a265448aaa946b066451a52d789d6490a8eed1dd154b035c0144a9f8a16297254eca9d096a12a454f4a9d954a130454e49b98f5e090c4dc52d5ab9e35fc22452c5ad2e2952961d53b1035344e2e28d129e0f4aec2ad4ebd848e09c23facebd1e0e3ba43fa8eeea5774c349ed8cf6a56f0adca4752a195fa15c457a52998d4259b2946d28d17f22c5a524c4cd14914a365fc928ca52706240c08028a51b2c9c1998b00a50f17145b14c798b8a3b3260ecc1b183a1d2c63c4c1b8e861d0460d52838e822cc293fc6bd0d86206c93ac719261949561bd88fb2a6e2412239c27b014a11ca926d38914b148ee2ce939495131d2c5444c29a47629725fccc2917f1490e36386bf03b147768ee8028a47715c453240e58f0a1df40725237aa92155a91ac7850ce1327626684b7098632728fcc571181d35fe1f093c70c6a18ec8fc42cf80060b3a236d4a708da35fc8124be586f60e145f2522d830a0bec3c780b4a44b2ca41968b14a447132425b8c88a4330ddc4104ca1896e130c6504d23872e348a557caaf0b8a2d92323c6470b6d485e3459137046147a6a6a81fca3cf0f54ba351dd8f1e35b28ebc4e50bbe364c2af85610ebe34428ead13927b6440a8e8c5e30fb91cde2758736a38b12dc65451c3970615c45b751c196c615c45ad4aaf96b22c545b784c3155d32a62618b4c993f2bf44fc8b62986712dc2618c9e97c72f8c4fc8c32980f301c4fc8ca8955f28cc2f54a0994d629b45048a7295432a842608aaea37f1714254947aa36b0fe42ab51ab8e861d2c5b65191a6422dc28c0c3cd0b12112279fcb7506662c322fdcf3f0bf538a67148296903b207467d517f83fa0762005c17b2466002a8b9c14d2bc545be1a08fb0a2db0e44a3e516b99f6326c41e879712ae1eda8a1d5af29cd44fe18d8733287d44ee312891ea26356044af51158c024d32883c6a72a9143be8779460a1b70f44243491f923e4b0a851d0d1244a434a432c5c910c91fce3f988ee84831fcc1204ba38bd6446c8cb48ed906e428a462d0e1107e4672432c5c5174511ce43288ec847f297c79988c5047e2ddc1bd847321262b7a239c47304a20dec4df88392e7249e44498625214a441c5ae423f94be08fc86d8ac506f20e9444990ad269e2d7286dc7d116e6436c0cb87af222a0dd459090cf16ea26145865115874a5ce493c88950d4e1ce441b81a1033e02dc0a98b751ae2460c586423f94be2bdc8cd8895106e08fca548ade847f2d7411f87d116e508fe07a919b112a42c43db87390f721a9c41b819f02a6068405c80b7113224b440f889310e20ddc4df823f0dba12e41418713025a193c02e9183161a3cfc17a447388e62ddc1bd8cfb193620d441e90a512ae1edc5ae85d128d21e5c5ba44738fa211ca884c58929e9441e2e894390f8a51a436f86e325861c8c48f50f78ba242fa873c7b122e54376a9f8894a1ab1ae448fc91f11d935262c48dde87670ecc6a441038766040a17ac3b305e928ae1d98a2a944b0ecc5124009876600223f5c3b30fd53cfe1d9962283a30ecc0e8400b8766002a3fbc3b30fed1f961d987e491db0ecc47648ef876623ba454c3b3115117ee1d985fa920f0ecc48347f387661fca462cf3314be2ccc79f88c521aa1f440df8b77158a2d7451d8841106e0684a5480b713e62b7a86acb7321aa436e8e38adea1ab06fc562828721a923165998f3314be2d4446287d116ee06fc562838721b523165a88a5f08e7)))) (q (q (ReplayFast.packedGroup 6 0x47b4b3581670252079c76490de82535bac5f08129155d34362f1859101d64f0c4f89153038a3c1c3ec49f197da24ec2ad894399fa08dc32f92ba81d75ac42f18d0d13e22f8cb5889f101d61b14b218d0d0bc6250a075c5e3289627c468680eb27865ac42f180bb0b7a13941b68ec1288e16dc22e93a7273e42a40f492e72b7e0f5c29186c71d9243f43aa86092bbd3e7e2728c0525c60272702c3f7246927c68f589f0980f1e0c3ec49f1ad62178c9d380eb0bc65ac49e18d0d13e21d342c28561236607a4b7585ed2cce23f23abc66b2c691d36a0293a709ca301c3498cbd01323b041d5836d038a4e7c0bf82450eae1d347024cbd83ce32f411991270aa91d363a693d09c0b1a4c272851f0a42168421b8bfb197a1552603c3ab128613940f48041038a09bc38e9388980b011c021851c93e3343407596b107564f0c1b685e30fb217749168c9d0c5e16144a1d1b3274d18be3ec89f1274e0db41d587d90bba48b4971809d080e3b04272941f0f5e30142aa9271180e4aac50980ad03ce14247c0862f1285301e2038ec109e60eac1b68251038a4e7c60380ad03ce0bac2838f811c0a250e7779025205e250c7cf4c05887a10dc11981e703d6098450983690e5e14824f8c5dd06da0eac91693a70bba4b8c04e8c0506da0fdc2a98c6713e23af675e86fca5c701bc039942ea45b010400681e9125e09bcb4593969a1b34342f196b1274a3a52686c5e3289634328f5c5e32895343607596b12786178c686858523d61a4c11b9127089d488e4fc8ac0a3d732141d5836d1d2a47ac2c284e50fb21ebc2ee941f046e08c434881e704c20da43979217285e495c95181470a41485e2728a132cfe148495185549a1b5ac42f193a72d623a549e18d0d23e247ac69283dd017603ac1d5836d01c609141b4921722ae1c741855217add602dc509872f0a4247e62b089d10bd947c600681e91bce5bb41184d0dad620eac9e185e3274e34343ec4611801a07a4a1d86111bcd34362ee93a3194f08dcace92ba99431f642ee955f0f06328460ad34d182932860f496432ed24a7a642c00d03d227d262ac35d048e0c8c623c77d03b127ae27589ea980f177c6034c2b927e155a603c17f0f1e2fea4fad2171bcd0b164fa8d6881d75ac42f180eb180e0b1260ac32506460acc10891dc9827132425b9223188e531464345ab8bba0eac1b68de7046e455c0f5892f25f208542d5941697db449c5f64c078b224e9474a8be3812a02648ee801f273d150621c8540917f44e45f642c58bc6512c162456f864a0c8c10f9596858b178cb5882c5274d150621d96d6858b03ac2f185910ade1a4cb5887d30ac24f0c1b685410a7e15146198099117e4a14a11836100060b943688be1058a12dc2618c2a917f03ac2f185912d6215bc3498545186602643e98561273e091486f88bf17c317b447e883721622f8c8708be097c74b8c603964d17c515be2f1944b0bc65ac42b793a6981f2ad40798af28adf15bc0758ccb0bc6150429f8c0f0082508a607c5e3278603ac2b781c50a7e15046658c0e97c32c54a628c13182a23245f04c33adfa379a607c7d9284627d61428d0c8adf178cb5893a701d6178c2c896b11d2a02641b681c5273e05fc122922d04e218f422f86c881d75ac42f180eb0ade1b14b2193a10d8a590c1b68271048a4e7a2b7c5e3289615bcb5880eb0fa64f0c2f193a72d6227d4020836d0bc601bc04e8693038a177c6078447270a4f1c8f84c0f87ee152caef8003284527d605b89f50d265b5ca2d49f5add63f548e185c70bd6274647e87f5906e06822b7d6b1201e3a5407583ab27860db42b7809501321fd44e8835d0f1e0604191831f0efa1e1410f855d04dd2746135827121ce4f1c9ad47f5ad62178c9d396b11d2a15bc04c80eb0d26403c3e983ab27860db42f181c5180a4e7c0bf83f7048a577c13890df04c64f3c3fa8fd5117f12dc2618c331942531462a47f5a386470425b89f920122bf22b7d6b101d61f4cb758fd5238604a62b789f9238103aeb5885e301d64e940758c852d620eac74a809501324774a0a8129029732fc7ea4129a3825a9425b87f481d732747ea91c10296178c64291f913a2512c05b8ec10132020c64e96b107564f0c1b6939f038a422400f82450bbe23f447f88bf103e04a407a80eb045a09b44fa8511266e2feeb4693610aa903ae653844720120f0c0758bfa8297178ca258c9d1faa32148fc91c1087a10dc1fb89d10bc63b0464e84072d620eac9e1836d2bbe000c0f3826904c20da40a593a68feb03cc76b414b8aa64a140a5916905724f3c30787210dfa1fd490180f5181d274664291f901325ac42f189d1180b0eac1b6939f038a091405a85df21be16ccb4692d093a35ac42f193a7190a47e41fb83e32d6232747ea91c10b8a02641b685e30aa64e7c8448245016a23ec138845322464a7c4e8849d18ce03d48e186d9180947e66428e9523f2516e224844f009a1a441f051f98bc647e4a25d529038951060c08d30a3f30fdc2f18ec12d623a541d593c306da449c11b82310d22000c0f381e926ba4e9c2f18551284530168fc8c04990b3214a2054478bba1f62a20cfd5238215bc07a8ed6a87f09bc13881e703d60d743c7935d02a150ee89b92ba97db2fb495d49eb8efa27aa4f8c9f1255d4aee11b92bb046150e611b82310c6e) (q (ReplayFast.packedGroup 6 0x56fc12190ff041a184cb2a91dc81d7037c1c5824306da3b049d281c520260da2025c04b2d6203ac2f18ccb24e2444c121836d04da4e943ec8bfb052608849804bfb80965ac407582430bc6332c938838b06da444c06f93a5038a1834b2a87d91bde43fc1dd404b81d6012c10596b101d6012c807824306da0e2c8738bfb076237bc88283ba99cb08646094bfb99962faa025c5e30096071249bc11b167d012eb5880eb1996178c02591fd021e15f43ec86c30d7a1c7449b964104d2379a49bc38b04860db449b81e90c1a595469f81d88afb090c1b692de80975ac41b680eb0486332c2f1804b0fb21c6496f404bad62177c1b680eb201e090c1c583b103c24d8466585270bc60efc0dc866902fe33941b082b9279e43e438287190e36444c136804b284613cc5fd84070b0a47147ea8fd720121a0c2be891497f75ac4075836d04861c6488980b70bbe403c1c593232dd62fea672c38b04860db40ff83690df21c646c34ccbad6203ac2f185dd2316178c0e296b106da178c76080eb04860e2c1d881e126c2332c2ee91a30362339463391f9a1fe4be2672c5dd0f92157c2ac91d5087610e467251a387160db48fe93a5037206149de4ccbad62177407585e31996462eaaf878307620714a9481871b2b0a4c1924ccb8bc60714b58836d01d6403c121838b076207849b089b90fa632742f18d952316043c0d88ccb0b0a16fc01184610c1e1a7415c964f2225332e1b6900f04860e2c0f0936113721f4c2ee85590ef21f24b3e8def002247b449b8ccb0442468a8c5c24306da0e2c0f09361137217748fe93b90372462c0bf8023279e16fc2c29217234740248d14d95ad6203ac121836d201e0e2c1d881e126c226e43e98c9d0bc617748fc91d50362155ca6585610f9259f42f68def002223f48f68f3b222624dc6ca822108da1fd40628b3ca3f35ac4075824306da403c1c583b103c21f4c64e85dd0f5e0efc9dc9139016e2fee8fc8bfaa4e31b143ec500f811a403c91ac6a729f13c9e15a82191e4d481e10b83bea3d71b6457940238f5e008a8d1cb572c1a2dfa8a9c36d00f20fdc3c78ebd0c7a43ee0fe881b18cd409631896189d7b4a7c75e4ccba7ce4bb264fc5dd2abd27d62758cee8adf180487d412983d255fa075c0eb025204622a0c93b26c227d2094c5e31d8203ac094806d2d620eac9e1836d0362327c2a09327013259ac08b878f286202a4873855d0f0a15ba64fc0eb2d62178c9e1836d19961502609c78506492abe0f4804104d60d7497087d88a8303ac0d885df0bc63b04094806d2d620eac9e1836d264e0264b3581170f1e50c4054826b21be4d84131967d0ab215042af412981d604642f196b1278603ac0948aaf1d820db40d88c130b0a1a4c9c993f11bce08dcb3595cf0f1e000c18d938a982703ac0d896b10bbe4f0c2f18129155e34943e98ec109ca0db481285bd0d8a47a4b21966b286201dc03c8231285e532c0f385610ebe039460985ed11f623f485290b1205e171c64f87bf27f62bac3738b1ca05f2c548708b82a04b03ac0d896b12786178c0948aaf1a4a3b041d5836d205e59acae791ed204940beb5885e3278603ac0948aaf0362177c3e996eb1a6250bca6585610ebe17b447d88fd214a20dc96d8c9f2e5a4fec5754d3180f2449c8a78236955f2abc08c8c5589ca0db42ef81b118aa16148d893930aae1cac335966b2b9e01e4921943098ab077460388bf29952abe08c89439d8213941d5836d0bbe06c44a185850aae4e4c03c966b2b9e50c43c791ed04d6437c001826302ca320cb3e8521086a2aba4a1c1b10bbe07746038942955f06c41d5836d1bce08dc0f5821318aa0c6c4a1ca1f0fb107765f68943299504a607596b12786178c0ee81288227044ca1d92072346182486f968083bb0db476085110d8a361cb21902f155e07140ee869327e2455ca1881691a6107761b685110d8a361c760902f155e590c692966b286201dc9f8945328720c940fe81dca05f144481785910d264c048948236a05f24ec28886c52c861f4c1b681190bbe59aca18807927e235fe2ad85570d1234e627587889a1b05a44864511823214441b68ccbacd630ce3ec89f1830e177caaf878325c20c941ae80771a721e82288c1190a2224ec76083ab06da27c42a087d90bbe0eac1b682850b5608c4345869103ce4be4a0b49f18fb2177c142823704621a2c34881e726ba4be42ac45118b2227c2094c12901d65ac41d593c306da178c76085111a4a1a4c9f88de7046e000c6198aaf0426315487383690aba0acc3d04c33ad6204a42888693278608dc8938c328a23178c09480eb2d624f0c28881191d820eac1b685df030e573c8f68d7f199640bc345869118aa09c48d78d0ca05f4fc461981170a7a02c4a914d7fab9e59ac96a8d7f00f211443c786910f42439c4348d0daabe1f62288c0eb0a2204624fad67d0abd1446b5893c302523214075893b0bc63b041d5836d0bbe47b4b3581670a221504619868b0d221f649cb81e726ba157cb3e92c28a2359ac64283ab06da4b546bf807907ee11444fa878f287e14440f39402825302ec07593c32d62178c7608d0d025234941b68aaf2b9e0eac8f6966b204b2f849f882370f1e084c3d090e70ab92f8638e868918aa09c2557c0750362468cacd8d5d0e3a08da094d6b11a1a1f4c07593c323e2) (ReplayFast.packedGroup 6 0x16f40cb84e504860db4011845d23f256fc51741478bc61f64b58807700962a742f18113028e15842f688fd0b0a065c1b689b90716090c0f591fd1bde319c15091d52cfa0044b29809d0c7a077452b41eb8f92287c42a8a7b2771051e0f583b1032e0db44dc91fd18ce21542be8c83028e364c29092a3201229920f5c3b1032e0db44dc85df0f92287c5139393279e4ee490b916914c904a604692352e4d044e02596b100ee30a41b68a5b0b8a3d242f44077ad62044c02587d300ee293c4ba8a6680ef044cb5882e306da178c1c683b10d920b8c03b85852d62044c308812880ef5ac408983b1071a0db42f180772d620db4025811305c61f4c094874d076229d40f588ed0362573c8eb8079229e027488248ed80965ac42ef82e30e9a0db408987d302520ec453a81eb1a221d7c1c685e3037206142ef81e714d2151453c91370d12455c4768ebc94f32f8c1184a75955217142f48a6b91fa085685882148e9b5ac4171838d02260db42f183b10d92012c08996b105c604a42b096cb0c23177c27283b10d2632f2094c12902320b8c02581132d621f4c53386110b0a1d34525838727ca389cb50875f249a1b149aa9643269a52ba308c04b02265ac4b6587d30252299c3a68a750bd223ec47e90a521621844535838729d229e413d838707120ec47a282a3111129e653f90e114f129ae53990e114d51d3609496b102261f4c0258a4f14ce250c50441298bc65ac41b6811305c60e3409483b10d9354a40c380770b0a1a4c6c9967b27e25054ae783f70efa1574a184077aa52061c2ef819701764c9ca0a95cf0d9244e403b94cb0f1e0c6a364cd25064a1b2411b94390f0a19f42ae8be103fa3324a18412980965ac408982e30fa6177c53381eb09ca178c9e1874d1a221d7c54685850d2604a2546d3c300965ac408982e30fa6299c0f58a8d0362475c8938d3100f22f8a546c5e32d62044c171838d0bbe4f0c1b6804b0fa6299c0f5874d1a221d7c53480bb282a171c2f488fd032e13cc12881b9030a151455791370c121a2415c83690f1e47c40f492c9008e09bc3628a8d1a7e3e02557caaf17c74b2404e81e927d21c741374aaf86da08dc8f8871d0f1e09c453dc0b70fe929a62ef84e5272635942aa914f27111d36b588113071a4f0c02582e30fa6177c53381eb09ca178c2b096cb0d2629a4a0a8165297a4934685875f02534e4c2ac874d025208da534c09923e127c6330855483d70e040f549759496250e7128a5a8c5f011447642e385c63e42308d185290e0e1453445419b9e41ca171d6b102261504025838d282a0db42f183b105c61c7434985910c22555c92f8d032a1a059a171c3b106da178c317859105c6079c8ab933711da5a9c0b3937d2bbd0b8e6148a6714ca474c171462f87620e340cb836d0c5e18440f3915700e223b404e81670f1e4cdc92f93c12d4e1572476c0431d9256da308cc290c2118be61483b10466079c308c6d114ca2a7c0b491d31e6d16ae53f80ff154d150608987d32d61144653f919d154d11b602383e0842b50cc47641eb870a29ea094d1272db5044eb5885e3025207ac089846d02320db419e8215013201b4b3589f124e250c2236c11303d604a4b5885e302320854760809900da0eac1b685df0c5e59ac08b9431015249c413590df22a61504131421582320ec410a411383d604a4b5885e3022604641b6833d042a01b4557809c842b3154288411382264c9c0f54113817607acb58836d0bc60ec41d58bed0c22085403b8cfd287625d43318113220a177c0d894290abd08561d583b112861f620f5c1292d62178c61981eb07120cf410a8099180e305210ac12903d65ac419e83890bc632820f5cc3303d604a4b5885e317c507ae0948c332d62178c0f587d907560ec4893836d0bba4e8c49785ab042a1a44110846d21f507ae0948c332d62178c1d88231046e07ac34587d906da3212619c5e3289630cc09496b10bc6329c0388f792af2027463392712c85329e2f187d92d620eac9e18c33224e04a42f185dd274624bc2d582151a2530ce2f196b102524f0c61987d907561774653959d0efe4fa463386671d7b027403794ca994f329c1198d138d2a4e948124ca786da07ac642d2f918ce4e9475e4c33ad624f0c1d58beb1287177465346c98efa597a236d0130df90b167878a5a8253178c09481c483bb0f74a2f846c82535ac41b685e3071a04a40ee833d282a30ca0eec1292d620e342ef819706da178c9e181b103ba47b4162862f04e209ac31e90df04c61b243078f548c5f01b49c642c58bc65ac409493c301da012c4a18c29153a17b447d912314b2298c5278a5b0dba344a0eec1dd01324c9a0eecc8503b904a6b58804b0bc60b1454e85df2a520ec4094939f071a06e40c2819706da1f643d7828506d248b40f390df1a0608c411980ad235e02748c484450c5d48b61c681970f5e0da42ef81b902fe54a4b4682b925ba319a094c36d025248b2162d6b1071a0ec41b685e3058948b66428610858b177c0dc817f030a1e3c12295290fb248b416251c59db2049472b4d39a04a1a525d3cd390ab52e265d38c0101e62e228d1c5c52855462e34781d887eb196c1fa50f1a1e219949355105867e455a87fcb1d16c64fec5b25013848e544a793c38921cd34fe7eb8fbb2d1e3f1a665c2171e4e23341b44bfb8486))) (q (q (ReplayFast.packedGroup 6 0x1bc412a4f158722476a783c24b05313b06083810b00513af6085820d053501de00180769b2b59441a590f29b1f206c5104d559aae2d926a8d6512c0d344e36e8d8e99ff4fb48704cc9946a00a261ad69116c12a862ba85e4869312a4ba140c986920324578457d830e37aa064c0c900960d245a68a5912ce2b62064c34915e215f41a480c9154206ec55f4aa187062ab45504aaf817a07422bec34915e215f406483490fa62d62550d6a101fe2d322bec0c903760d242be4a8d8dce12bc8c3457d951a2afa1a4c57d069229de261924c8afb15f41a4897b89522bca2bec57d155a0d222bec0c9069215f42548c348dc712a45b1457d837612a42be8ac1070a171c3de84a90a4e33fc4ae88410f864fecafa94ef21fe26bc3af816f0e8a37ac689457d99fe210466440c7818e25ea1a4c9bd0afa0d240258ace8afb0d242be86e3292223b6371804b11d92826572857115b923b6b068ae28dc726f40258a4c8afb0d242be804b0dc515f61a4804b0192149c2be880101ea1a944de8a76900326f456d457d8fa615f455088ec8afb2b6c4008a5a869315f41a480c90376149c5648aaf0d5e425c895457d86923c1c2e485eb11f642b48ce80c90afa0dac2e485eb11fa42c48cb8adb076208522bec5c91b2a17aa1a4c0c90afa0d24760457d81920d2475e81bb0fa62b321a4c3490a4e282457943498b9217ac47d90ad233a0d242be8c358fa62d922bec5c90bd623ec8568383035605bcb5080ed0ac2467447e8837214a3624a43875f1a2e0eac1d783b10ab6449c2be8cec86931f4c1a48d510b9217ac47d90ad233a23f469890b118690d262e485eb11f60e0cb5090a51aaa521c1c4827b07620d22783c5c9097617aa760c1bb15693af61c291870dce06ec5604eada2725bc2703d1971565365647d90ad233a069447e90b1199235ce8708b089aab1ef46a8c5ed11f642b48ce8d41a14a43fa65acacb0aea2af261accb521c230d269fd0a528262b021a4c8c311f63d1415183489a630dac692c3391a4915f6191832506ba0acc15a8213042215f2692c2ad1af915f62ae857c9a373f6c68bcd511dad07de3a8816303ed344e584919d156d29e68cb8ae2897723f48588a78854f12ec1534d0395de15d457e4c2b98561552676d4df15b533ae1c28ab499a317146ab4ccba5fa2d242b88b4099932d8c565919d15f91856069861499830664b3a4aa1870a3c52524ca49154132f62de8d1680cf000c68d400980ce0022653c4a9234532862a28cec993b061c78342df993a2a72167c2df059d32162b18d3a98ab17147034c33871235ca5cac3791729301e025823e931710dc4c54bfd84863412501c39114052fb603a92b897c7047c8074b3d867e1b423adc63f0eb50d6e1ad8cd0926b18846a047fb8d361fea414c3791981002632c80088fd30d6449a473f807620a2316c36f0fd107d620a8cea8193301c5a68c0703ea03242578b3c854f12a459f40c9854e2d345f180c9054e2afc1bc85c515e22d5c8ce90ad19c50a9e5f180c903ea12a45568af31582323c56d85c915e60ddc5b18ce31a3e3b3485690a516122d6c843816f054e2d946c58c092e7d0a9e2c284e50bba4cfc2ac40c9980e032460a81f48193301c5f180c9169a17145fe8af116ae2d643168ce28193301c5a68c0717c607d42e28af1155a269c5ab837719c63b3443e8b4f03ba2c6c19897571362513c4ef88950e761e5439f8743106e2c1c5f68ad92e42067c11e86ad1112032405e82a702be0744412949307660c2260acb4d096e29625fec37706f62ff2603c1f517c612a4579837719fe5452140c281092a09fa5f6c0d303e52f8e0fa8b2d09522cba5f0c1a10f72032c05f86ab0d6a1fca546ce25169907d6546976303ea2afc0fa8acb0a4e2abe3528ac09553079cb334a8d95da07d45978abb14f70e0c6aa4a69a16250ca4bdcba3232e1adc2ca93ea8d932cb45d18ad483eb07d457881f50d920ddc3a6c97b16991b8e56782e315e507d63648a690a4e1d344c38af315fe171422a96d92d5a355c36f86e311f623f445d883721621c9c0cf87b90f6e04fc35a84f703e925d61b782148e9b25d43a64a6994d229ec53fc9bd159d29ee1bb897b048d29a65348af32d620ddc5b180d304a62d6c0ee8b1d0662513c4d886af0e862d840f98b0894f3479457d4a7586560852534c52712ea28263528afc92eb171475648ed94ce259c573482ba9be2b3a3a6d70116c9091e6478ada83eb222c47740d38736036406981311ad107ce1b7927f0c2a09c40f981f5048a091c45146c9965e2cb42938b390d4b11542e282531aae23ec47e88bb106e42c40d0819f21c21edc065813f02be1cec41584e28c2b49fc1374611a80e446c8df457d84ea09c222fcb4d244e2b6a171c5c51745044e22f86a481d708cc9c1823680ef090c665404bad62044c03b85e305c627cc3628d8701d65ac403b89cf0bc65ac4025807702260b8c2be836d04861b141368d8713e6037c3e9838b14ce18443648615052655d450446c989ca065c2ef860d06d20adc85d96852cd118465328a9f23a654ba2bed3a513e50b8eb58804b00ee044c3e9836d14ce171c92681eb9e9217aa0a3c5dd2abe1e0c6ca4113ad6201dc4e781470bc6044c0f581c48543161492b41eb8fb207760c38783143d051e7c881132d6201dc2f181470fb2) (ReplayFast.packedGroup 6 0x1fcc531922715c623d4592839516fe2f8c56489fd032e433c5888cedac2e33ea5f1d22715c6347c58882ad17c643344fecda315f523d65bf8375105f0cc464d47f3a3ca25544ab883b113a466c3f988c1105e33ec52748c1a3ca255441d960d29be2932417c71523ca255441d894b22461ebc4178a4b032e433c52d819f153e3c140ee85cb047d20be8c786d32cb51fce8f2895510761abcb9c837519f6294a38ac37912f913d659a8b2d166e583452a8d77165a47944aa883b033e254c49688c112961abc0a98b2f0ba61154255944511760f0c26d84f5166216e428e858916721c5459543eb87d62df459d8b5917024794b06895714ce22740de96d115990fae1f587f319da20bc47a8b2c905f20bc4fe4ced99da2cd459691e5137a252c56a8d571aef06f455d4d57a14a4504a448aec99db0dec4178b532e762b646768d0b837a2afa676c5d5128e2bc48a084be8fe70fac5aa8b3716f20dec3f9950f14c51fce3f98caf837a2b2261ac76729291fce2ea89bd15c6597457d8e25186916fe0b788b887d70fac5aa8b2d13fa2d621f5c3eb16762ca42df8b8087d70fac3f9882f11e91fce59b8a63164a0dec6d19227018a326c57d8ae32a860cb412186a706162c421f5c7f307d632bc0de8b22995f33b48f28957113a32bc3579543016e26f48cd81bd15c2443c57c4caf995e33b60de8b34995f34b492347f387d606f45bc43eb8fe60faa47ad60d14a91fce67687f319da23d46578b771702493c41f91e4995f56245998caf16e533b65648abb159a20be357837b2e711fce3f9882f11eb2c945948b170d5e0e1cb9c482f86fe20bc59d897d170120be6768b3716c226f44178e252a722b8c05b8afb2a7a1ee23f9c7f3070e23d45928b1d162e2c04b24946091eb23d45bc8caf166923d647a8ced995e2cbc87791e4995f54e48f248f5966e2c449ff832d1bd91fce59d8b81172a48946bb43eb965a2d6458d8abf0baa26ac5ab4317862e23d21f4c3e907d61fca4ddc2ad03ce0dbc4dd4c75867656c260ac5e114421bcc0868989063a33da604c39b1c5233da26fc4df09392f861b7926497431bcc70a4669a9f61bf43348a1691a30db40f3833911a12e3e063823e94f70fac1f48be094ef0e3c7a149a783ce269a50dd585046128062548a7a937742c441b9566934f1ebc1b79265048a0e5415681972a76269c176874f0ea2286c30286ef2619269e0b181610c32270467b489b86de090c6ed8a4089bf0fac1f484df17c120061ae834f05d11d36353929a85e71d7c50142e38b86171465741f1867225d2064c893215a55345a640c7818e07c40258ad9019220045aa40c9818e0b8c59681f114b226ec0648da716ae2c6cbab889b118642245a641f183e22ab406382e3165a0324bb18abf021a54a458d83750e9907c606489bb018e0b8c59689a70bc6369c0f88b5716362afc17983310b92347c414882129ce338c0b88175112a42b441b8a25035927f684e8b4c9377031c5ac80c705c62cb44768b5692f30dec9ea953905fe27f43dc48ed86f6171cb9f8a0119c6225485290b1181122461bd837917410bce1ba8379171d0b8e17180c716aa0bcc0258ad9100331545a642f385c62ab406382f315b206ec55f85c905c65d845aa42f3818e03240dd8abf0b920b8c1b68aad03d50b8e17180c705e62afc0dd8c1485e7031c5ab80c7169a031c3e98b5905c60bcc2b883870b8e031c4d3852710022c6cb0294510ed2389c91780fd02e228aa400c9a705e21b244e18b068e8b0ab419c89ba8d9343844a590ad2bea1d14a7746a5a1da23f2179c3871c1653a2171c7d3018e2d642e382e30096031c56c94b514b10b8e0dd87d3018e2d645ab80c7157e0e1c2e485eb1a1623f43b490b11636438458382a79a6223f2063c2a714ee0bcc17182f3054e031c52d42f3854e0bcc476445f965e224452a42f3854e012c35282f30fa61b242e28a5b08be2cba352c0c91b4e0bce153804b12f217145d185c51aae23f441b8cfb14990a9e17984a90d4a03241cb810d2bb606140bf82a7100209d44c042f38d4a0bcc2f18dc285e71a940648397021a576c0c2817f037654a42f181f102de31d484b82f305c625e65b2897919d90bce5698ae715b60dd46e985c72d5a355c36988fd120a0a7444e823b13b60bcc4335097848644bc13a82970da6437c0fd96d9162a0c0c5944c7596762c5c5978c751ba6355c36988fd225e20dca6f8ad48b7f0dd44be41f18bbe28843bf87790de6369c3e98397032e04347048cf729920d741a7824b06ca153417d84610d1e07c404b8023047216fc1a081632d91409626d88baa027065ca948187199b30cc1448ccca01f07b411c4f07a5323c1c2304c758b8a171c63a4981813604da352c9810d4a2b2456085c52ed91a9680789810d4a2b3455d90132e011a964c090250fa62b0456484c11596149c3525025819226048098acd0b8e17ac5d188fd2ebe2aca809c4a9158129e659b8b7f2eae2c924c0c9811b7a2ab42e490130bd623f48588a78a027032455685c90a0b14142f54981a01e2602364c5eb0d92241444e8ba315ca5d5c569500f8fa64a227aad4df15c93556a6f8ae294f3479453c4981a51203242e489811aaa23f485891972ebe2b9a4c0c9bd050e149c5728981071617244bf8ea9215a2b4cafa94ef2c3a1d1419c8ad084ab)) (q (ReplayFast.packedGroup 6 0xbd452a8aed165e1f444648b3a85eb35dc3e8827b97c62cea12fc2150192033412f827b05ea0deca8788f586f629945258d7114a20dbc0f3966712ba2254a1b975713b608fc529832b2a520ab4b7b845e85eb0dec2ea82f515fa293c68f89ab15d22bac1b781e7055a0cec17387390f6e252c856934f15e50bd67b68d8b14ca4384a0387b90f6e294452e86a70e7242aa13dc27b15fa293c0628cfb2a8620dc41e86a7112a255cbab90e115d64d1c574427b8fa227f212fc2150192033412f827b195e09ec1bd8d7111ea02dc0d095432e4220f4353832b12ae1edc39c8ce705e923d613d837b1ae20bd4448d55708be1a9c195944e88bf079c86f93952b4a3b2217ac1bd156d09ee1bd845f15fa362c17a87b70f7206840cf86a7016e555c58988392c920af44499487111242b413d94ee88bf117c05b81a1106a20dc41e90a5112a255c6cd8d8888bf17544d58d1f08be2bac574833b055a0dbc0f395a72729117e68f8d8b05ea1edc3dc9407033e1ce435381532aae2c2c61a90b516190bd61bd951a84bf1f4457f8b8306ee35c458a836f03ce599c44a975707462ca419582ad2b51033610a80c9019a097c59687d116b20dec56c82f52126296212fc25f15aa0bd422f481dad0e4cba12fc2f50fa2097c5738a4d06f6543a12fc2f50fa2097c9138a668fdf1fbc449963b2eae29444d98a528fdf42b48528d8910c21da41058a5285eb0bd43e88b59037a2afc2ea8b2d11222d5c4d58b1b186a2d442eb87ef169e13942c18db127a91fbea0388211c3e252a17ac2f50d6f26f456a42f5837a1f444de8ae715660bd457243eb91ea0ff217ac5d51a3e26ac56889b315a5033eb1d8aca819b085406480cd019e05065968af10fa20502067c7d1019e2bb45678aff04bf0decb4a40cf819e1adc6bc40cf819e293440e8ada819b085406487d1019a2cb4578814196b23b3c5a640cd819208540de87d114fe033456a8ae715662b946c594070f6e2b7461a8adf1bda0ed43cb9632819b1adc11e8c8f13322aec59c8b3b0706465c4a58953215a429417f888910da57d4a77943704be050407d80f7019a002a10ac0c916a6269c17a821507d6298453a8b7a87d706ec56387d3050e2df210ac9a716a608545bd81bb19d9085657c89a701920bd41f58b7b158e2c3c10a8b23138a1f4c5be94510ed225744b18e27106e42c442380fb2bea05c43b9d407144908561b683390fa62df410a868487d72be45638b7b07d62c8c152832f0fa62df44c7960687d72dec3a189c505e21f4c5be8d6b0d910bd61f58b52814b09dc1968d2d132a224c0fd90ad05fe0c14a7780a50ee61fbc17a4da384f60bfa4d3cb5301922dec4d38ced94c229d60618ced161d269e4d383eb0486071c0868d051b85269e5bd8b3515f20ddc0e38da315c2370c4d38b7d1ae22c3c1b78b5f0dce504c2e890bf14ea25726e1cb7b166a2c8ca8f8dc313621d0c58749a796f62cd46b88b0f13760dbc15689a703ce22545b483a328ce0cacac94dc396f62cd45919757155222526d1cb35191e2be2685c6050f9d32be0de8aca97c72bb47128b2e94f303cc5b049fd9676368c533497da056416c2128e7e91eb2e6436d48c194aa29945338d1914a1127e24f91eb15fd1c56598815d16051b6e3338531a2720a6a27acb1d165e0cc45b1449f8dba1b6c5b2413f801a0472064c13f16a603241f5c9bd15c1032609f80c916f22d4cb068a6103762b1c1f5813f01922d4c5bc960d14c206ec56383b123ca255441d819f1296448c85686af2a86032c05f80b7138a4ee40f08b5f01da2c3c22a84ab0ba606a424f8155117606b4034853106fe002a1f5caf91e1e2d7a09fc0c9027e0fac5aa8ad90d62070494e8a5887d7032409f8a79027e070446040cf818a033c526413f838204fc1f581bf157d0fae52c8b550faa2d64abb828715e104fe0e0813f14c633ec41a90ad07d611960df8ac887d7298c3ea8b81050e4eec57d42c5837e2b3209fc1c107d604fc0e0960d058a293a09fc1c1027e0fae0df960d149504fe14381c10faa583453340c98fc613d41f587af019204fc5aa846516ae342c1bc87151a3e2c1c156836f11ea2bc48cd8895067635f209dc13b144923d61b790f30c5a22543f9c32b29cd11966858b1b06ea119438ad73b15b1119658d8b572eae347c4fe8894827f0fac27a80c90fe604fc23281bd137a2aca232c4650e2a2dfc57d837711ea35c458848f586ee0ab44dd889511e91c568f28957113a466c5f14465872a17643d781bd15922b0435791e5011a252c8679123156e5934561820b17fa3c142dc81071e0e172c2db84e5158904fe1bc813f12fa5a54571413f86f21c544e68b7f1a3e2c4415688f51126225485688372162067c0d087b9280e11945b583b516e6173c45d81ab035a04fc0bb8a2491eb0dbc1d1832b1c42079cad347f387d613d406487f3195e23d453c4d57929642b48ce8b6094f326f457148f596fe29e468f889515522c423f9d1e512ae22743f988f497c706f455a48f5837a2ae41ba83a48fe7255c44e96d081931fcc5aa8a5917c60324578919b112a23d45ab89bb1aad03263f98be316aa296447a8b570f5e032455f8197219e355e4c28b0681930de40644be38fe62d5452c88f516360dd41d2889516ae26144fecaa9160d23d68e38ad8819303241d247f38f5e) (ReplayFast.packedGroup 6 0x23f441b94bb19f614ea3cbccfb15b118463088dff153a37d2308cb551462298a123c24716ca118c3088797180e2b6c52d83850b8e52a441a90a50f8654ac3ca8b628f2f15842b4856314b6366c6fb8b3e8c230e1438291852e5a1b843728a5b0b8e17a447e90b129761edc391853b8b8e17a447e90b1230a08243db89a52275091e5b28cbf1bea2d8209ec62521a902fe05f813d15d1032e1988dd2817f091c4158377027a26ec2e2898d148e031c5838b0d09521154668856b11f623f44ef88db106e42c40d0819f0f6e184406580bf0f2e1cec45d84e102be29ec4128805076614ea523c377155e3b34585839d25ea0774582928d0aea277a451c3d707aa228a4ddc13d161120ae09e8b1285031bf43338554848f04f41238b15160e38645844247827a091c5848b1506ee1b9c8c296d90ac212bc6fb8b04848f2c2458a85c528264d4c585413dae6a04f41408247018e0bf457b8af11a7623f44828837113a20acbab89bb15d50bf62b58af6848f0e742f187e3048e0bf49908bd911fa42c4a038af485fb0bf41238a6b17b223f441b81a1016e291c6bb930d0dde1c6445e874f26f5291e482889d2eae2baa17ec247148e2bda123c2470ae2501c85882fc848f2ffc57a839b0f5e177c0cb85bd076e458c2b085851942116c22e82fd106e42c40cf81530f6e1ce489283d707aa091a5ffc8ed15fd2f662f48d3b0b8a2ffa535c56115ee37dc2b48aee85fb23f417e8af285032bf409ed735027a2f62123c81b1c1504f6782813d195a39a41408247195a15ac6478e2116a1091e6568377169a4e0412389df0bd20dbc1958a6a85030ddc14085c5155f464c2b08df91bee4c824fec39d09e90a069c08377195a464a09ece03018e036409e89fd0efe1de4787413d9c06272406383770b8a464c2b08571076e2b7458f93d5047a0cc4438974f232a49e4b9c88892e4200d414086250e761ab409e8aae9e1f031c4e48b1d05aa0ddc1989721016e22f478749fd9c060ddc98687190e3627f42e291931eda49e43cf8ff09edb1e543ce88d893fb272458e80c70bc21ebc1bb819706625c8405b84871eda458c1eb89fc9edb0ddc1988f0f90422d6a647c0c70ad65a7c6478b5097b35cd47018bd91e0b0e746de4e6d821227043cd90da97b32f6455480c716ae2d8c6568e21895207cc2f54aa981ba0916362955683e72aa447e40d986de508412286c501b24e3c06e939d266a275c2f0839b03e6206c6b493bf1c1627042198a2697b32f647104cad8b863f125ecc37717b232b47369321232539b65fa8e68995b170c2e28cac9cd705f49b74bf58ac23d3a5eccbd9250e2fd24e4c33b13912fd68cd975d16d92f662f0839b0f5e0ddc0cb85bd22c6139422e83b70ac239a42e28bd9047a4f5493c974f11121ce40a982a30a460f5c17d8bf49cd30ddc8c943b78bc21ebc0cb916308ba116c27291e7103628bc6b28a2702c60eda710cae5191e2d5a70fc2451ad9382e6b482fb0abe13b44e04e03873a47426f6ce0316c1291e2b58d3b11f642945238afe986312dc6184ddb961227e458a4dd38ed634f26e1c7671a2136c62c593211fa936be020921a9b372d6c4fc8b6e9aa7354c5b24d9586622b4a0e8c13d03a1362e8588dde86930d24a6f491f8d2e247a6bcc5610f5935de3c0877b05aa22f26b5c383286935461b2829899db4f54a2796372e4132f61e6919f08b6121ca388cbc99d71a9c1a34ce781f201844ec48bd890e45c41ea88bc9897312c3f8c7f11cd225f23f8c41d085210ac736409380ea1fc40494c9b9cfe5b0420b8e72989739ac73e4c0f80a20f7209fc00f027d2fe60a291d897eb05444e081b881b303649954be38cca07625a9c00d02c92d3e36d91469643041ca644a7f946a1e6a53ac79b134d29a6272802293fb117451748038962312a164ca4510060b224d3c48709120f5c4d1c45d0051002e0ab800a932b08f48cd933104b9263e9678328840f0d74158820691eb206c6d741d589ba159c28141d383a6075444440f181e2303a464c38719d522463a18d6a905f1dd459341a382a6068a3f7c5cd0ba22d723b2c4dd28aa501a10ac37b0eca50da0a0c5cb0253501c88c9472819b1da459040c98b965282052c0a5042a1f5c06440c595ca1d9c56f40a5842a03240668141014a2cb43f781290fde29543e88b3b16722cbc0628cfb0ba2550c41a883d0d4e42944ab8d8727fa438458b90cf16051fbe3e88b3b037a2aec59c87ef162e5144b02895d15522c0a3f7c24307223544aba8b03042e0dbc00989a2814b02943e88b5906f62d5c5a68d710ba22c1c4d5956916350bd62ea90251b61097e2dc851e814b097c17a80a506f6090c47a87ef105e2c9c0628c9b2a862fe4353830a905f0dec417837b163a174467d916b17e91fbe1bd82432ad2596c68286d301da56e45848d7116c502961bd824304a259743f78a6513aa2d8c59384ad01e61154a9c940d0f6e1ee436f86a7014a0c2c58947efacba17541218d1f13561fbc5808b1d2a9a0c2c534884085eb1f445c18a6719f620dc41e889512ae5d5c8708b292ad22c5212fc2430fa206f412f837b11222b2c6b882f5156d22463e881bd04be0dec121965d05ea4a34a7388931b2a225217ac8912b420c2a12fcb83159a0de46b88b1506de55a45c18b2921e6350a0a0c2150192050410a80c904be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fc47d90a50ec720ac5b24281a38238948e140bd818e047c2ee80bd01ba5c9c3b180ff0ee6158414091c08ee72d844d782fc8ec71774063838329d215843b1828189ca16f48f482808ec717241c181ad29d247046fd93d916d50a0627285dd23ce206c1408c66817b031c1c180bd09ca16f43f587630ee51fae06380bd0b7a13942e487eb01fe2d84401cd4525ea2cfa3f5c3830ee717240d694e9108215845f340bd870602f450494e90ec703fc56d40bd8b9202f407f91c10bd223f485890d116c102f611e83830b920dac0d694e9108221148e0883710ce21ccae382a31afa067c9ec81a1067202f462e4729817e3e42168d4bd05a246c2392d3af03b107ce1418175017e07ca33bc0c70ac25a9406c8cb483e72b2c0f987d3018e19dcb5292f5196919de9b685e911fa42c441b88fb214a1edc39c8acd298a504c46a8b908ceb2b0c4118acc83e72b2433a8ac1156607cc84546759592179e62a8ac08bcb28045ae4599a24e30aa25dc5c929d252ac2f4911d027509fe1c194e901fe2d720e8c0a9005102f685887b70f72189401a8383047a02f443386ad04fe1c940e842fd87061724a5594e90bd2018407b88fd21620bf2245d0ad1126466a17ed0d113b10ae62b1875c82af0de42e488fb11fa42b441b9087035a067c0d0815b02ae040a09dc0610276067a005c1a1017a067c01a800a82eb05d457442ab892a2bca129cacf18aa2bca0bac0bf05062ad457e85c902ea2bfc46489a115ee031c7668af504a65314a558d110b322baa0bac2830fa602fc55a85c915f605d41558af082eb2bf40ba8d0325424bd417e4175817e2ad42e48afd05060dac2f488fd02ea34945754175817e2ad42e485e911fa42c441b898706fe52aca74817102ea1dca155c4bb1b390a0e05f928884a715846fb8d0281b316f41e684e5236252c48f3874f05aa36ca05fc0bf01b2094c0dd8aec84a703641418a4f15f62bf42668253018e2bc457b82fd0b8612ec2f2425395f62bf452784cd0bc6094c8e38af5159e012c60382fd0b865074895974111fa1a9c39c88370342122c0cf428385561f4c14142ab855606ec14142ab81b20a0c57482ab15e2293c5188afe8557178c1558f330b862bf457f82fd05721b1469d94c511fa2bac19c97188557012c15542b9949e52ec56742ab949e2b3ca5b8af28507036405f8aec82571824b0440d9825606ec06c80bf160508061008282848f1cd415c412b81b2294453580d9017e179c6038b030fa62c445898b090b8613342f588ff125a19d42b5881f11f6448c4c680f50dba200c123812b14b21c4c016915f150a02e42cb84570cee1fac40488a90e761d8c155872894d7036452880d9148f2b44a5b8b088917054c05b848a943715ac3b3972c8c0b133461845e781b2376c52843b7986e3b2c9864349a6a20b4a0b6c6a721b103660b680bf0c0a06ec59785c5069203645998a6b076e2cb425481f30bcd0ede0dd8b2f0692286c06cc5e3018e03643f143498b8a06ec56a83b7166629ac50d83491659286e2e28b331672178c766972f1662270629188fc876f06ec2e28b3913920a1452380c7076e3b34598468d8d1a5422291c5bd106e42c40cf81a10f6e1ee40a980b70e721a9c24485ad0a450ede2de85e107361ebc0cb9163076e117422d858519422704008800d01b6058c1eb8a7526be1b043a7890110365674377867093830bec67b936f1381259e2e1932111a3259c2f4478f83de5b3a3a6c1a10f7202dc88346698c5e19a43a082532a563312334cadd238e2daa317cb7f238e2b92302c16d2d621f4c1d8874d180e170c025836b07361ebc0cb8cbf0c5e0ab446886692a761ce498686050ea24c84ba0462f80960a140f38a1b046233dc9b4862f2cd6045c3c793c88a4716f47ac852294b312dc07a84a28e9b1d340638cad0fa632fc2f588fd106e42c45488a8f153a2962547c0c7195a35bc8f28ad88e9b0dac3e983b10e9a298c5268d1314b51d365ff874d050a0ab44e4823f2e5e259e6be88fc8e9b32fc4b38bff0e9a08fc656856b2e5e2a3c6b788ff15b624b412386dd2a6a1c4a3a6c5e10f5e065c8b184e508b62a843bf881b23ce15842f6874d155d2a861cd94151541259e5ff825316b6259c56e4bff96c6259c5724bd99f3a128a557c7af22c61de440d845d117a1d44af480e08cd319a43518c3295434c342f0839b0f5e065c8b18a1f08ba116c0c280290dfa07b4ace8232953b1acc5264a919aaa2d52547d4bb15c529ee5989407167129ae2b58b38948f2b546898b3693771dac54849a18ad6370a415d4131bd9208e2e38ecc848f12dc07a88231341068e3b38775151d05b605f816d048e17140dd8b391676504c4ae8963106e42c446194070f721edc59886a70e72236c59581a3018e2cb44158b32834716f49aa83cd2a2e16b40d1852291b717142578aa0905712a42b585e4904b2c9ca038b1e8c232b74a038ae48a77357c58b424782da02fc0dd8b2e82db02fc123816d0c2214ec533461193f2422467a8b5882db184453383850dce504c4ae8963106e42c446187b70b8a05b48c2918714ba15842578df714ad18464b389f9211223f45f58ae716761b1467c4247848e2d9429dc6110b8e031c11f853b14b225fc852958714c914ee29d88058ad628c45ab453b8e0a0e148c2972d0dc21b943b685c70bd2) (q (ReplayFast.packedGroup 6 0x5db45ab414b8bc61f8c0a582030576007419f81e10376039c16f8191036221cc36788fd106e42c4317936f0c1a07b47c08bc70f2e29320c8c14b0576007419f81bb05be07841b582030a4e2fac43986cf11fa20dc858862f152207fc3c783bd19ee1684a41829b2406064411095608b43184c27385a08a7f178c6d841ff86ba0ab4604414b8bc61f8c0ff853f06d6178c24b82030a4e0aec00e8397032e0cfc0a5936f0c1a058c0f682ef03ee3b24172874f0fb217b4309913f261917b61ae82b10c260a620a5c2030a4e4c842f1858b057600740ff810d029514fe0d881ff837607fa24bc7af0fb107fe2f18497067e0aec00e81e106d6080c2938397032e178c2be8d1526d60b4429f80e103fe1e3c3ec86cb22e216b42d0930d0536243c336915105d116868bc97150c2515f619f836b055a5ca41058d05053609249898dbe8a7f080c29393210576007419f81e10b8619a42f4449799ee1f62168c35d1c51080e10188ff037608fa101c203018e177c47f82bb003a17b41cb819705a2043c08886170176458c22d833f03624dbc306816303da0bbc76487510e9e0eecaac81d885a3031c10185bd11fe17b415d801d06d6177c1cb819705a202ec8b1845d08b635a40b183d7224a1d443a7825503b1080e2f682bb003a031c47f81bb0096177c3e985e3067e125c08881b1040614fc2c8857d229e35fa2bec111150914fe15d801d11fe06ec02585ed018e29243e98497040615f42e285e911fa42c40d8833f0d2614fc04c921b128a28dc4c585a0928b17a447e90b108821686a1984868a7f0cfc1b593e31479125e15d801d11fe17b406381bb009629243e983972a5215f42e285e911fa20dc24b84b7095e068405b82831ad22a6c349853f0132534224bc8ff0bda0aec00e87d30376031c1b5804b2a5215f42e283972bb6061412a85e3067e29242ef81970b4216448a38eff2082125c24d88cb20be136c38d855501d61e2414593c08b4317147ea853f8d260e5caed85df032e151429f85a108820f446f38d6900064ac414145a18d260e5c22580991ad20a0c05b89d10bd115f65248a011aa5080e1b582ad067215f40c3901319ca1df4b4d85a10b660b5410184888bdb23fc0dd8b8f047e301c47f82bb003a178c4a285ed0b7a13942ef81970fb2008c22d833f0362287c9b7877f0ef22abc306890105dd228e27281970b7a008c22d88a2928b23fc1b582bb003a178c52c82d10fb216f427283972bb6065c011845d1ad2058c0bb83d7224a25143a8874f0c264c3252ccc070bdb292465f85ec8c2f1614a5e817714b10b4627283972bb605fc0c285df032e161416891b102ee479c0ff874f03b2185c61745ed8bda19a647e90b10c5f19a43178a8fa80e2972542ca3714d744e40754a5982c200a251ec111021e0e5c0cb8239147a08da524cc29141252dc8e04a3d851207b45074a378bbe155c2ad84eb09da57146b0860c94372e9c2ab4a019a8223ea47fc2bb003a5ac46de88ff018e2d444b38b3316ee28042548b5c94030decb6c86d31c2a5a5456f48ff85760074b588dbd0bc623fc4e3c7dd12cf04342f08c151a661bcc5108cf706ba0d3c14d890f0cda4544176821d05d123fe08688d5872e576c0c2817f0f360a0c09b80971ad12096121836f234d179ea818296871301f41db4283849235b20bbc4e52be505ce56485e71565007614180bd0b8605d405f801d07120ab419c882511aa0e0c47f84f302e620acb978b8316ae3d144bf417391f623f48568f45106e06ac94a89dd02ee05cc51248ff8d6623ec47e8f45216207ca46acacb14362b3217ec56b05f9209614187d3104903c607893e4904b007414180bd0b86149c41282a7119317a4b97930f1b3a2d5a412c0bd050600744648a0102ea02f4141801d017e209446484f3070646745b189af11a9232619c82ad06d6149c4b34825919228f200ec0bd02ea02fc00e8a370706209427988ff2b1205e44e38b82946f2b2c55c8acd06fa268200ec2830fa602f42938175017e28dc51e8383104a13cc47f8179295600742b5907f261d28f62e18ac92eda2afa51bc0bd02ea02fc4648383104a13cc47f924f140342b447d882a91ff264c59388d58ad612ea412c52726421acca5588fd02f242c441248c98b86149c2f18acb2e5e23f47668523158521ce3b9972f149120ae2e1852717ea17a2317c62f14c91dce2e185ea8d67170c29393210bd11796ae1813a84ff2aec9278b16817b02f405f81750d661dcc60385e3158a09fc8c8969d105617945a8482b81ba40523b9c175017e0a0c05e86b3158a1f4c3b987eb96a226f456f4773908a1dca359c175017e02f43598ac50b921fac411d76d16e51fae5b98ac516a237ec603811f108a28dc17e46b382ea02f43f58b730d662b7a3f5c0bf02ea02f45628b51104621141c194e910561faa422c5e30ac23d3c8c8482b8b9217a447e90b121a1208e5ed8dfb17a51fae07f8caa8e5352e4a6f4281827606aa0f9cb6f280e2e0a05ec175050607cc0638729017a1f4c14084e50b7a1dcc2b087eb16c64bd42ba8b3e8fd746745f3884085030a043b9c3830b9253a42f480ff11f623f45b28d31147a368c58e40bd817a05d23b1c61121a22daca038b7e817b031c05e87730ac21fac8e084e50b7a1d8c5f3895c8fd738946fd8b808ee70e0c2e494e90bd2) (ReplayFast.packedGroup 6 0x531418b85e9054e2ae2062c0eb03e632b42f488fd2162050c24b8a7b018a2db415c8b74818b07cc01182bb003a09dc0758705018a32b42f488fd2162050c24b8a7b295a03b4482889d0de652942f6449781d6008c15d801d04ee1c143e980c482872b2ca038ac2818b125c5d585e90b4223f41c390b1230a3444a5594e90ca2031410487b7134a1ab4312872311de22a449086e90932232c0a185331116501c5ba41f3804603ac0f987d3098217242f488fd21621d7453d45ed8b9214ec19894e689832b2c5618c79158107ce29380eb0576007424b85c90bd223f485885a103e629ec2e485e911f642b4afa94ef00c20e1c47e883713be4954195961d098116865c18ecd16dd14ee7668b1e83e7008c3e980eb092e17242f488fd216207cc07582bb003a008c3e984970b9217a447e883711f64294856838b0a4e57d4a778d8902de01843af8deb1d52130658f899300162b4a24bc67515950f4e07581c6862f03ac94442f7870e23fa011c0eb0bc6071c01180eb05ee0c5c47e84c10b8642c41e988fb214a20dc54886bd1eaa5cc437690ad249e125c15d801d067229da24bcb1b232e2b4a1e9ce07157d0bde0638ac516a20bdc5b943178b86031c46442e786f20dfc58b419d89d24c7a011c82f033a178c07582bb003a071c0118beb055a0ec41c5836b0416280c63a83bd0f1e0c5c103c10b1b95080e124810708ba035405a41f78216081a011c82f033a03ac15d801d0bc6071c1c583b10046063c9b787d905ce16840fb8203041a0a4c29d42e796423af43cd802907ae058c04b96d48583170c43240238bc603ac417819d038e0ec415d801d07160dac2de849709ca1f6437b82e7058218040fb878f04061e5c1af820d141e117401142c18dee0b0434a42e78dee0e2c1b583d3128a04cc04881350fd20a0c5078029123a1e5a160c6f7071646c42c294bd0e9e32f40bb81610c260d94469419d833a0b0499082bb003a2fac3c18a02858303ac0ce96a50b92282466593210bc6125c41782bb003a026c5f591c10fc60dac1d886f7128a1a442f6837f05820d74158861303b250049d780ed0d4e431c0d642c1a642177415d801d073203acb52856105ce0b043bc84eb1b5117b662a8b24858317241bf95250355080e0f78233046218cc0998202833b067407582c111fa42c43b142c19a7621942f4419d8bc6125c41782bb003a2fac3f1836b07620b0464f89e1033a06040c4890f1e290b0615d801d17d6178c3f186f7076220bc1b585dd092e03ac16085910bda1a5431a86312dd2574415793432bf2453c3cd92368bdb1bdc1b585dd07a625140998091026a4cec1418a19005213b42aa855726865a6a160c2bb003a2fac2f187e30dee20bc1d88399092e026c4a2869105820d7415892410bda184c0ec8221275e0bac353896782a64af2160c2bb003a20bc2f1849717d61f8c1d8809b128a1a4437b836b0bba0e64173860f0ef213ac47a91150e72259c2aa84350581259e15d801d105e178c24b8beb0fc60ec404d89450d220e641b586f705ce183c47a8739222a10fc160c487016e259c2e482c092cf03ac5648ab30a271ac4aa142e78ea624e4a90851305cd25161b5839907a6478411b820d0fd225141588a190c262c824a2c6f7073224e41b487790516319a37bc6f70efe319a487c79b000923fe1bf8b2890e7420c37c482f8bc603ac0e247778122083404044c1906e42c454884c10d791dceb0188fc8ea30f3422342e38b8e0b8a29dc53b00511bb63768ae68e4b031c3f546bda1a22b622d1c24306161af42d146ed97462d62334c35d069e15f2322c4152095179e8e28fd48b3b1674a24457d808a5ae229fc10d072e576c0c2817f1ad214ee3cd828287a7025c80742df8a762cea101c227045a179a0a5d1f5105e2e0a075c2bb003a03ac0dd85e30296080c29389c681d703ac15682030a4e065c15d801d0bc6072c1d882df0362333490987771bd50b7e2f181cb076203ac15682030a4e0aec00e857d1ae903ae0a582030a4e0aec00e85e30cd214fc0a580eb0406149c15d801d072e06ec3e983b10f162a8c16f81b10c8a4dbc3b9860d11fa0bbc858952685bf0dac12a82df0f2e0a5c14e820d0e320eec0f791e103ee0f4c04e4645a49a191465446b39eca14d4820453f8a7e080c29385e302960aec334801c8a7f03ac0a582030d6623ec85281bb0fa6149c87f853f0c8b12dc92640eb81d60ab40a582030a4e0aec00e85e30cd20ec46ba81b10af903ae075814b0576007410185270bc619a41cb87d307621e2c551864503624dbc306816303ee07b41dd8ec90532083c16a87248c8b0dac12a82df05aa1e5c14b829d0dda1a043a881ef0c891e5e1ae878f06c919a64e381ca85bf0dac38d940105360d7412586632dd20762075c2bb003a0b7c08685e303960ec40a5836b0406149c2c58397032e03ac3348289041e4f0416a871f275e089c33e46698b86149c99085e911fa0aec00e9717053103ae088810d072e065c378871b051a0a4c9e080eb0d1a0eea16fc2030a4e178c0a582bb003a0b7c4b3862f83761f7216fc2bb003a080c1cb82df0372166c2d385270b864c842f488fd216220dc0d080b72866122216fc2030b86149c99085e3039617a447e90b107620aec00e836b072e15f41688d152342549c17441ff8d161a440ec419196fe))) (q (ReplayFast.packedGroup 6 0x4fe44a546e191a20fa456f8ac516ba571c5b943e988e20fa41c18dfb01fe3d0235bc99714c91ad616a84888d5720bc528469993762ac2312cf091dfe14ac77a459788fe35b224ec5970939123e31280230b86149c01a85e3091d18962f289970a4e00d42f18b6d138220aa270c0ff1611123e5898ecd2e5e2704585427b84f62aea22acc4916c900d606380350b92115442184e11045115631284e116aa115401a85c9091e2bc43c785eb2ec223f4baf8ad8891f18942708b55091e00d2312c4e1004600d42e486252eda2c42312c0350b921384bb685fb932e2dfa270c0f70fa61152238c99716c503de01a80f7018e2ddc0638023161a26fc3648b74854f14a458a40f7804600d4238845501ee00d41c580230b920a9c2708529048659444bf40f7804600d407b8471962a0e1c4d08b1281ef00d401185c9018e234427083830a5226844ea897f215a429423894ef290e362410486bd01f603dc37286e10eda1ad42fd4529932e2e0a270cb0716b222445ab448f9bf62d32153c2a709c22e0c572848f1ea90a9e5ac82a716ad13862b5972f11f64294b98869915cd137e4cd8b10895336d4584448f8c4a1a6222ad2c7006b11540dd803488ab008c55b80c7158a0fa64cb8aca806b178c0e38023018e00d422a8b11160e0fa4586445588aa031c656878f1f9a17aa22acb2d11162cdc1f4c5c32ed900d6011888d006a2c0c58383e9137a2b421f4c0231c2a2e8458486d3162a12a4b6c4035821a0fa401a86f3182a33dc4c486b702de07ec1818ad3137a2c6a01ac3e90d6e031c3f585c3006a137c22a8b59169a0dec24793d52c92138c3e188bb0a5217a226fc6ed0bd60dec2714455919612a45b28d190dc50fa60638e15174232b43698035165a26644458b3b165e12a4668845512fe23f4a669123106e42c427084de806b00d41f484a918462d621f4cc2316c900d60638cad0bd65b6447d88fd16b22ddc4ee8b65224620dc8588455194e06840cf87b90f6e1274050803502aa1aac35a873d07d1223644687f68d6f1adc59648d195ee23264cb8afc911b23440638cad0bd6223447788c9166523be0638cad0bd623244cb8b3891a3232c4cb86e38dc62d5a464c37709c522360638cad11922232465c0c716ba12a442148c992f62bc2446c0c715fa378c57b47f7803a02fc55b415791fa20dc0cf88fb215a421c85883790b92138c3db815709fa04ea0abc37909c6055a1becbe517e20df46214727a9d6338a271c8fd217a24121e9c7c90ab1040e1e9889481f3040c24c80fd01f222ec3fb85330e4e138a3bac32b05d1115e3ba84569117031c59948658b7a269a422c5bd14e91dde08587769087031c5a848258b9a52623f8c5610fe11e5e30088f48f1f2ab40524773999657ba00ec2bb003902f615d80bc848f053c123476381ae387a3aec3991e851d361498bfa8e8b17546dd435b836239c21a9c35306b51ca641b90b10e511b26b0286c88e531d345f34725978e3e02374c15d0d7b17243b985e88d33172439444598d321ba422c89248bcb28cc64244c38986179229dc3750a751ae61c391870bd65a8447d88fd093240945f34677906a20dc33b97128d5b0a9419788428d0b0e145464677a15a4294387448588ba121233ac38301fe12bcb504625906a11c685690a508e257d2302caab233914ee152853a8bdb0e54194430597722f0c1828bbc8bcb33d42f545a18cd648e2260c6050981164e7a68fd50a5a3f1a2b8cf6920c614b4824453b865a33b2281d613106e23f42b885930a0513dea3a894a89832a1c54142c9854a0cbc16444978ad22cca22bd1311abd0c5e4a58955215a20ec18b43d3906e04ea18bc1ab027742b40d681d302750ae61568d74854f0e1c4d0415b906e42c4ab9819e82af0de42e485e9295a52ac47e8061106e42c44d2819f034204ec3db87b902ae056c050862509ee0ecc4ec888d1236115c22a86b883ef48bc71385e51b1107ce6c495f510c21d7c7564179972a0e920b8c4cd1965050e0368cf081d712dc07996a081b305e4414407580ea4a5a066cb75019a2dda011c5e307a6008c15d89cf003903163d783992a620dbc06e80c52e4e26e2062c36f04860374101882504e218f40fb80288047008c0628725018e32b4b4f856b16ae27b45b14023818a15840b88f4f02e203142b080230576007427280d923ce03acb8586f30bba45f43bc877f10360d94aad40eb804603142b0817101b203ac0f9857511da2caa075c0230fa605c4062856101d6050c5658b8303e65a745ba8ddf2b1242c43428b2683e703ac56585bd09ca2f9c2e4895d108223f4a4394ef0bd612545b14143818a15ac42280eb004603142b581f30aea0aec00e838b02e2158406c970b028626cc58c4143933e13cc15d8143003907ce33b8ac482e30c5c01180c501d65a942e482bb003a1f4c8e191c102e22db49ec93532bea53bc6c4948702de03b43af86d3092a50046f585eb04762c9c17f88fa82e30aec00e838b06d617242b889b702861d1429d41438ed23aa49178e27106a04ea062c5e301d6071c01187d30bc603ac0e38143018a07cc17b84f3057605c44ea84ba83e70ce4156836b0b9223420b8c4f3057617242f488fd106e0bdca5594e900c207cca62817113ba28920f9c9930975050e2f1802301d62b2c0a18acd0fa6071a0a1c0eb0b8e) (q (ReplayFast.packedGroup 6 0x5c42e385e911f623f441b81a12c26067c0ac815501f242c406781bb08e3438456540cf803a09dc104811f02e2171c2f488fb11fa20dc0d09613033e05640aa80f9120a2274067848f1bb22ccc79f8e16819f033c55d40f9a14a42b41c394ef2bea521c6c481d301f10b8e06e911282e308240b880350096123c5bb92f516ca2d2c4bb8b8282e3082400e817100962dbc5bb86e91bb22b32104c2092d610a9e00e8c0706da3d2469d4209803a0a9c2e382090bd21a9c47e88372162068487080b714ca444ca5d8ae4854f138c603804b14ce2e0cb058ae68393090c1b68f270432490c6c381c502eb065c1c8824306da444c1b480df01ae0acc3069207005105c602585e516dd03ae01184de817f0cf4b14407784860e4487383bb04860e448739103043201dc2ae826c803b03ac00e80bf02e22bcc57b80c72c9a2bd497a8aef12ee2bf20b8c0eb003a232405f40f7a29e1c7a075c0eb003a02fc07b89f9023e11c45b18c070e8654ac56d40f781ee03ac00e817103760e1452d86e728261a140ba918512ba295c2b08d8a82e303dc00e80bf037605c20bac385018e12d452f4171ac9a297207bc04b23a103ae05e804b003a02fcb268b6f057614a42828b8316ee255497a88c316ca236c5a540bd809603dc0638b5914ce0b8c261401d81d62ad40b880eb017a007401a8175054e4bd40e442a7891e2b120e4cabd0d0a2b020bacab71586519469f894a82e30724075c0bd01d605c40ba8987091e1b2457e417182e203ae05e80eb1c4a007458489af091e1b245b140eb817a0074247803500962c545bb964d16de4bd45a5867516c902f605e80eb156906462638ab681d702f40759223017a0722075ca4b017b02f45278191070e03ac579419182e202f615380bd0322307c42090b10a0a38946b98b628a0b012c81742a780461b8c60f884712c60a9cb988b13054e389423842a78046012c15344e3809614a225ac9a114c907260258acc8323250c0258a6682e32bfc025c02302e2012c05f8191006a123c086815791aa2c32025c171156e072401a8157091e12d428283790b9205c40258b13161a17746d38a21251a1dfc3bc89df05aa15d495a8b04896b05c40ba87f7096a1412270d2930ab112d62e4837702e22c4c270872682af008c0ab417386de079c6d292432219055e0b88b1102e205cc0c884e302e2055c01a848f16122c342e284b50a7e426c89541578322138c128811f02e2141413b8ab71612055c8454505809605c458144e382e21fdc00e817102ea138c5888d8d1611138e0b8804b003a2c0a266cb67030e2c7a263d64d1585130647e83cd0e5112de22d881a858f2d6c8ce8af4858316442aa41eba1d237142f64171832200d40f5848f02e22dd4b268b6d25ea2d8c5a485c5095e17ac8a184e315960dd40ee8b2682e306440f58171006a012c2f1874321c235c41998951068621e416381df13ae1f8a0f5c03500960b020e4c04b039105c602581712c9a064401a848f0582261457281eb0a762c9a1f4d4d72ead0b06b268b3916622cbc4cb897716664bd459541eb96da07745ba419180965ac20b8d28900971f4c0c8804b006a06ec0b8836d01ba090c06282710d4e07ac55b8b111612172442841eb8fa6012c01a819102e206ec06e824306da09c435381eb07d25c9c1c787af06d2031431e872f0d7e0b042ee86f725f245f40ec96592b7e1d3476083be85830b044288b5c87d30fa45b941eb8b8607ac895417182e21f4c0b9c02315a22c4462a8b0882e3012c01a87d302e607ac0b883e9098e12d459f8b6325ea140c5ad43e996fe2d84b26897716d64bd45a341eb8bf612d42384173809606ec3e981730b9217ac47e90b1099a43845bf417195be2dcc62a8b5c809706440f589cf032205c40f5804b047e170c3e984c10a0907ae0b887d307d2008c56891c7162105c635b8c07096e170c0c8836d0fa6265c0b881ea8d6f12dc3e986b716c652dc57246b7a1c21d0c4aa952b11862b8c8458ada8d4b54a40c383b1028d12de35b83e98fa629341f48a6282e312dc0b844cdaec217ac3528ae487d3315452d42fdacb6082c3c8425384860db4889972726f1064617e81bb04a6012c17e87d307d21b84266823f0b8602fc2f185eb11fa20dc858819f0342584c0a980b71bc644ac3db81911f2a2db2370c2fd017e094c35bc04b0d6e08fa1f4c253009608fc17e80bf0fa617ea17ec2fd0fa62bec0ba8afd21c225546c08af285fb178cad686e1003a094c3e982fd180e00d406e83e9156e37ec58443e987d22b2c6fd8b6287d343843a1894b12aa42b4461908b1582422c01a85c9070606ac2f585e9035a05bc263856101da04dc8e083e90bba50bc59f843718590fa66fb8b4285fb0fa455b898d05fa2c4a1f4c52707d11b8e35b8a508dc300743e98b1115922dfc6ab90e084a7094c3e986e115f62b3c8e381bb149d1b8612981bb04a602fc37086e32c9a2b74526960d15b2133456d85c5211203d436e8d7b11f64234353912317b11b8e12980bf0dc231548e38a5a8dc31f4c57186e10376298a370c7d32a561d0c5bf42538fa605cc12986e100461bb2370c17304a61b942e486e10dc659340638c9f0da634d45b0880316b51bb65848dfb16211b965718dfb15b5094e1298afa8dc71b8c6fd919d2c2a2dfa371cb6315b62d8458e87b5047a) (ReplayFast.packedGroup 6 0x3fc357425d853e172419585410666170c36181c7014a0ab4a29825d0aba0b2c97f97390cee1a9c735884485970ddc1bd86ab182a158a12ec0a505821ab435890d12e764af44a9834506ee054c436825d0d56077c0868ec91a090b0606e845e853f17242a08529066607be05e85c283471a4c11b41058376025c3f140d38926134204bc39b0bbe06ec0cb8105037206140bf82cb261a49d451087ab0dde1bac14280d3034608cc11a8341026a025c04d80a50052121c4328d6d17f24304b5941a3834604dc11b936705a60d020d1c0450136451c14f81ef03f218040d141ef83de223a14fc29f0c820764551872d0581034e2ef839b020a06e40bf81850c2a034c09b804523ba0292165c1bb0736177c08281b9030a05fc3bc877f03471b0c05285c90ad215043cd82d506ea2194410867682131e6c052410582121eac08287790736177cace871d036204c40dd86c30d2648c40d186b91b25068e3b985911f6504261cd85df021a042449781330376065c0d1930d0dd608dc1a4834083470e6c2ef810d021224bc0998237020b043414281b1037604cc08281090682068c11a82cb05b207b4a478028834706ec3bf87790ebe1b0c0d88131021a19cc11586930c2a48c438e86b91b261dcc0d18fe306e614da35cc591117a02921b9c6b906e50d269f083490469032e052856b0b9215a42a080cb2eae19dc291c52311291ca6042883125811c9e06e8487277e5d12120c24111111c3e36284868def110c02383de8de71e9435b46ed89fa1cfa374c423113e44442bc400b80162e1a372c00b17150fb600583ec899f002c26745f9801617e20e6c00b03991b8e00595048dc3002c5d746d7801631a2361c00b2a3d1af600594268d73002c9e946b78016215a26ac00b09a91abe0058ac68d5b002c57046ab80162be2268c00b09a115e600585788af7002c2bd457f801615fa26cc00b09b1135e00584d68aef002c2bb45818016160234cc00b17d11a160058c4c8cef002c5b446758016300a2fdc00b196d17ae0058c8a8bd3002c5c945e580162e5a2f1c00b175917260058b348b8f002c63645c5801631ea2e1c00b161d16fe0058c3a8aeb002c4e2456b80162dc22b4c00b1645158e0058b7c8abb002c5bc454180162dea29fc00b168914ee0058bd48a6f002c5ee453380163292298c00b18ad14a60058a608a0b002c606450380162d7a271c00b196113860058c9489bf002c64944c980162a5a263c00b1849130e1c385d5076a25744208d8903561d7c2df44c18ade440225dc5890a4112d60878618895f06dc75c81ca8953199448694410c261e1a24ec0a9025e590224bc37b2e4101de35386c3011a01da247d0411c7e3d92238c5cb0f8e257c4b088df0ffe127429b44598aae4cf42ac43bb8f06138215ec77f2aa908061dd8365053905663d887b303b1029600580a481f73ed47d6840d1f5d028ea73972111b2513c44988950e7a1d2435486af10e2074c41b819f02aa056415e88890146034440987e50fce241c07d86d704010f4e67381aa814f17341bd93d5137a42b485295f529de3624a4387710a6622ec053849908b10a9eac595f4841316ec6f0410386f2539c4148103112507de0fb85411b9e40743ce907a83ef1ce447b8dcf20ea1e8c80f41a380162f0463d8c7718da15cc7f1419198961fc40c8897d084240d20c8c42d2df505d67278fb1024e3a720b8c1251da5055e918853081f317741e940d99fde3f9c7e18e5f12b63f42067c0f30d59031e2e7876481870cc406c40bd8016030a025c407011500d60d186988047317c005c02300150076121836f1136359c135400b819e055c0dd804b0b8e02f44c68ab7070e002c18b81f709761edc3ca8b128017033c05e8ab70096171c00e80c7006a123c584867702ae03e4568898d07164d4c9ec870f29de57d42f5806111f63aa40054157819e0074944810d006a123c05e8156818f033c0b881bb018d05c602580bd16222adc05e84a881f303744f940cf819e03e405e8a4681f35ac405e8c0700960a9c2b085630ad21aac5858b05146237dc58340eb9b0e05d2067c0bd0d55031e02580bd01d62c0a025c04b162a02f606780bd018e03e42e380350ac237dc2de801d02e213945f3895d1082225447e85eb03e606442578abd1bb206ec58c8d2d1655064600e8ac11bb206ec58e8d2d165d05c62e380350ac237dc2de848f16862d7425785eb0d7223f44828ac52b5e22740dd89db092d03e605e8035019e15840638df700965c2a063c04b2c9a2dbc0638b3111da2db2063c0bd009659345b789b7091e06ec0c886c916d902f60678561017a171c06380f902e2301c11f8a490b7a139497a8be72d9623f42f590890992321a0b8c5610a4e4c84b4e85bd098220aa07cc0bd018e140c2b58575180e08fc07c92f50e865b2ca958ad681f3297456e91ab2a55031e0638171047d02f602591c32e1603e405e92f5047d05c64028f7481f3012c2b58b82819f007410480cf01f205c42e385e911f623f485884c3096a0e04152918511121b4c11d8e0908e1130e2e385e911fa42c487095af1c2e2ce225ac1bb157105c610480cf01f2012c5948acd16ca06ec2e28b3b244a27ea07cc20902e2047c2e4801d04ee1ba435e85e902b2055447d88fd01f21fd20b8c5c90bd223f48588504819f007413b8209023e)))) (q (q (ReplayFast.packedGroup 6 0x101c100d1390c89058e3cb82d7278104160de810481130fa406c817f0362065c22b807b043a0e643d782250d3e058c31d819108a202241668249051600a4986804904023a5452b408987321a7c0b1863b08a2064431c861b0d4e0aec29080890ee606f452b95451d2902260448fd482c7065c1cc85dd057a1ebc40d81d9127a49d488a40899fc2395c7c18ed90062213404440d988ae0c3403d83e90bba08741cc833f05761ebc112923d2266062c00f819902720534a9883cb22520a248be8a0f0aa60b5c0e181c70c8a113c08f81310fa217c45a385b702c61b3c677869d08c6206c30d80d91faa3ef4263937f1f25131e74b91c881b3191406c84c71f023c742fb8fba898f0c8474b81e5109e214c467915909a249742634163a4061c1c19087850dda058a1e5c7af073254c40cc801f038e177410e82bb0f5e1f440e1811f026e03a423192b10b76064422885b72272116c23c92d10f92206c30d8b4724061c1c1908785007607944278853119e456426883cb098f3ee42488fc088af0ec4186834086071a142e38303098d0fa6981937710620894111844f07d20c340fd816f06562c645a5873f08ae08fa1f4c873044a088c227883100f60c348b3816f0bd6063c10e81fb06560a1439f823f037e0fa461f8a8b18a22e6c4c283a71776437460843e986560fa454c8c7113de0dd41d08303179e2254a9f8c2687d30cac3b5830910fe42c41f487b721a243843dc8739177e3064353940a8bd717ac186868502de0cac0fd84df0ed60c24440889707620e9c2e34873844a088c2278831061a07ec0b7832b10e632346278c970ed60c244418881108e225c2ae8c97189e32349278b9f037e5d5c637487390e60894111844f10620c340fd816f06561f442f5868509be1f4c3b585c707d20c22439c2250446113c418830d03f605bc1958b431632115c5a54831844a088c3224501a18218fc0ed850708b60f7226ec4dd1296254428080c8840306f4417855d0f06025a0e4c39704aa0802083c7c30d5a1abc08f81970d56029408381c9077d1f0e08f899c83df15a429481ef0f86158a3abc5df0b0a0a848d887571b251f0e3b483810a061744a0787c290271f2414d46c991221b223c7c73902a61e3a401c0791d95031606280a48feb3b4c0d88f468f230e5c6b446a58732184c6a84147830e051ca94401380260e4419e820b0d4a0d741598299038a58943e4860d05d23582352c013279a0cf46ba431b9b06041e35287d30f5e04340cb93cd07620ebc3c8930d06364dcc083431b85120c6a3c8c29322f20c9236dc6db26751e16790870d1e4519f633e8ef108123be233ec41f08263bb2322c7f5100619144098e748c7b45148a343bd8382004a1a4c601214d0c869bf8f8482c73fbc3858ff6820f0e2c14c8f27262901de858883080270cf408387d9067a0e2c009832106ba35d4124824b041601dc0dd8163069252940998237046219f4347877d1c5a07e21a4c66505d208cc6b081f925264b2a190c20b1a0a51f4099834885d31c6c3ec41078416004c1c596b50f020ef43e48133053208dc118863706c901de009838b06da090c1df91030262041c33291130c7a094c03b92ae840f3fac3848fec80270ec4502820705d20ebc00942e9872250f2009c20700260292103c28b2689004e682820700221e6c009816302660a4c1188db9046e1c5c2434013838206ec36983910486004c13a90e721ca09ac31e8c171c7a1e4407686af0f82158a103c207056600a410180a4840f0e44105832082c7280c1058207038206ec19c83912b62058c3e482e91da20d263ec871b046d0ba63e483912b621f6438d82370266010c14b82492525058e15683390376081c0b186650f0a3adc90a4207867221e410386650cda0a6c099865f1115081e1b582ad10f20ce4174872b2bce0d241c8893906ca21cc1039620911719b411b487986d60ce49be8349142e37ac10b8219119a30cc1458163855a0ce475b836b02c621cc5024163855a0ce475b81bb06d60e4459092152526058cafb8043140a0c74622823690e70ab41c8834926fa0ba4af3969b119a1d3c49c48718722263a424c4692496212426c486f8682210a436c6552631215e50a805121690b9619f82e4861f08d411c830f19f92146344918a908b2114428906b081240fa428c413081a40ca422d049204e107c82b48438da205a454f8a891e5d20c687085408dd313ec374482f83761c143f143c187821ee2415d00b10564084386901a9057402c415870b203120ae384900a904b2e0457d8b611c4a2b22155c27d05552016363880490471a8424448139006104c7434805879e48a2401c7f50c8a10a42088e768c8b10b421586448fef206ca0c47f599365b0421784192085034e20a80d28fe310ec9ac47eb935240123f3c3951a151f1e3e38b328fcb14ac2968f6e8f8f2d745628c4915ed1eae1bd94968f1f1ebc0f396b317c105ae27284ed02d51d962e782808e9b1864b1f80288e7f06f429f44f789ee4342397d59d1a711bbe3b3882511c243aa375c37910dd1b0e8e3855c8d7302f42944699a1661ee2320c2cf02d118560ac85b68bd317f47574591829e0da21b9c7a50b010d4689e887284db0014466836306a20234353826d29e10d261b0800305c90d1635585030ac6392c35642d38bd203fc34c42cb8d56) (q (ReplayFast.packedGroup 6 0x6e49b58d1501c246cc74a425581f6101c1f580cb072e06142ed81b91842112a0c2c0cb0395043607d840701960e5c29487d10bb61e2c01a81b92022399c71f8415200903ee25f83972bb606142038b4f019614843e881bf04aa4b1426390a9013a011c022810d1d920a5c11380fa898f0e5caed8185080e2d3c2254255872e177caed816f0a4216ec0df84bf04aa06142038b4f02fe032c0cb853f251a171c74a84c70d1e07240ac84eb0b6e117401481ed00923b2497545c7872e576c0b78521037e032c0c28407169e12fc29f928d215202749c381ed008e3b242438719053914fe203844b270e3ec474e81230fe9148606584df039512fe06584bf068213860df84df8fa613260f78540897f0cac1cb95db030a101c5a780cb032e168c19f86b90fa212fc52a8a6514b6299cae68a52898f17cc32244bf872e576c0c28407019612fc263809c897f0e5c06586b90b76576c0cb8e95097e038422e8249052e089404485f524d1131e0208047045e131c6ea81231d3e102475044c78cfa3bbc77a840d1e0112fe74a804d097e5c7c09284211da912fe7298e550812394222bc71d090d112e7d88e4f082a3eba086c843144659e442b40cb821a06f4417855d0376032ca9480970fb90fb622783d38c8a028a1e5ccef23dd032e0dd81bd105e15740658c150fb9032e0dd81bd01950ebe0cb85b7016206e21d6c44b1932028a1d5c3ab075e0da2183c5bd106e42c45f381a10f7216b467542a7830e54a46c989e92cf5028e0518b2b0a7e06fc29f8abd060e0a9c52b853f126e1f5c5a343078faa2d2a153c1c10a7d0806b68816d86f25cec4498895215a0a9a051c20101460ddc1d28b49112a42c486887b725fe20dc0d080b7033e054c3dc86a70a7e02940b685f312e505b639c942523062f22051c0a315dd058e1d2889303a6261444a8837215a1d9437540a38a7e0eb43e8816d06f2058c05142018a7e0fb41d6416d84022d2c55e853f0fa22d1c29f80a3037a471c52b40d9832e17643d7858322c605fc0c281771345028e0b682010a7e028c5e887d107a62f32051c16d157a028c08f80d9047e0c1c1bc9295249e03b45fe8b1881b314fc5a483cb01b222541da845681b302eca7397570656036222bcb491126225485690b12a9a501c64043cb96925b4444a90b1079650943db43cbada214fc1da88948147028c1d640d98c5a2c62051c16d0146225406c96d114e103660b68abd0a7e1f44a7383cb01b22f321e5c0c5218a2d22051c53f0fa22d1c0b6853f0fa20f2c55e845706f2028a22bc16d07a6031458240a3ab5e028a1e9c0d917090f2e4b88a7114c62a4c1538307a15a12fa153c5d306f20f4c945416d832e2b5c05d83cb02da433c582416d875a0f2c58c8b4906ea0cc4bab88952162224c43e853f072e02ec0de85db02da08fc15e82a72a620c1c3068d690ec60292183c0bb060d0a9e41b853f076a0a9a183c243160a029452082b127e505b605d82430ed62c1418380a502da1ee2183c3972a6229041838d2287db1f445a343cb930a2d221d6cb4b04030eb41008ad706f6424a100c3cb16322d24100837b0a7e0cc44d588d910c62084ae685cd0e72054c11f90b519010f2e5a483b9079643144ed43cb84020dec29f8893112a429485894370f6e08fc1da942487730cec67443ad8402295a1a3c3d705f508061a382010a7e0dec2618b4925fe2d02100c53f037a08021a3c53f037a2af2100cb49040230d45ce42019692080409d4309868e0682181c4630149091e922962b252904ee1bd83a3112617544148895106e20846b8813a84030e7450590c513662bbc7128b3e82bb170c0ae867682c75cec5a34105848e34da06ccce115ad0226111822502c603642288089020a0562044c30d044a088c06c844f06060fa42a5855108a201ec0b1821d226e02241008309247a44cc0c5801f075a07041a083b9026e44a41478289141e0b5c85a83cb19de3dda1e5c71f0fb50ee695880e9239e4e144ff850721690eb69068309861a0fa406c8223044a114422785510a960c0c10080a507a216ec9588cef26520bea100c30d044a088c06c844f06060fa42a5855108a201ec0b19137014a0f44958820102fe0bec306828284030c34181807b226e44d40c58201229a3a54294420184022602181c197247a371a100c289038e0eb4b6f836881b3088c112820101b10a161ee976f07b5036689c8163061a01ec89b8223011207ec0b780d9060613841958309050a171c264810d026e02dc24b4309837607bc26f430381b20c341118089065606f40d881bf16322d2c52b8b2b07020ee474a42a792d2067a06cc30d00f602241f481fb02de03643af8303171a0a9c629430386560c244418847157a0dfcafa81ab0ba63222142c0bd0605058e111808907d20894186832b2ba619bc32283b116322d2c5958b3f2b9a2d2206cc18b029a15542eb853e81130fa418680d90446022206cc5dd00f60a142cc814d031502261f484570bba08941cc80d9032e022422784510aa61f3c14586f502c61a04082c3cf0149022611283e907960c3422b807b01b2041404481b105760fb43e884c70a420a2c52b8b47167e12e4901452187321f2414e44c785760fb43e885dd043a0e643e7828b0dea4ccc84f855514ae2d1c59f84eb1d2a12e434080e723fe18fc8fd8b488797) (ReplayFast.packedGroup 6 0x1e89c8433080e0874337850f00fe08842f3817108961e94003808b0149001e89c82690006057c0298dc7278e4ac489c866f0a1e10cc0038221043a0d948ab82bb02e2179c110844b0f4a047c070809f1dae39547a683e72dfe0e7478e833713aa00bc1d9888686cb014c6e380030c86001c9e3807f06c9057e10e80531b8e000c337850f227205c421985e70442112c3d2815f080e01fc2cd85a7069e4f1c89685270a9e15fc474891701163f647ef864b24dd022e045812507c91146901870b0e1a3fca225cedb1cb204947eb40218cde01fc010436583f2477413282610cde01fc1b283e725625b7c2c843e98e3e157489685d714690f9e08f866f00fe0d940e1821b03710dce660912c86cb047c89685d728090d3e89c8269879a02920afc47f0149001e10e80530c8619bc287913902e210cc2f3840700fe08840038e551cb21e9404583e109e6160447489170d061c14385870d1cba396c34d82690d99022e23f83651cb5001e10e80531b8e000c337850f227205c421985e7023e101c11080071fae3b5c3d28059069e3c74988880d101e452448b83730afe1a0c27984fd0a4e4f1c9c28fdd08fa11dc9018dd70a29001e10e80530c8619bc287913902e210cc2f3811f080e01fc11081251db60d3c3d28ebb005e0f941f084f30b02239447588e9104e204448b808b0d06001c386815f19e63b721f2c47f1dba0d963868683122a45249db857e82e33ec40b88e4e869f4a1450983cd22ae039a1a6cb890b5629ca1a4d4c3228d0bb600f8019023906460c8845101450b4641f9294853f063c3718f5084ab4c0c91c829683df0f9405141c99502498c5fb40eb8d8a03aa0aec0131a0904361cb820b2cb62ff40528111021e06c43629643069a0ca4691948f069212a207dc0fb19761d2c61e40fb8e821d0c61c40f7a66603da01ac03514bd015e0ae80570bb617843ee4057839203ec23f86c500ae028c0658397021a5c4414f94c11b5e06e2086c1c902ba03ec23f847909021b1402b80a3021a032c1cb9711053e44b40dc8daf0d260eb2086c5f30d0e1bc40cb87dd240a288408685b70cda0eb414d80410c1a13a42c541c982ba03ec23f847909021b0435d80570146065c2ef8d8f030a52c42c387dc830b1b0412a82d482bb032c27040fb80ae028c06580fb030a4c0c0e4815d00f20efcb8841c981f6061498180570146032c1cb81c90bb607bc0dc81111006440c90d85f31b5e11aa0f7c0cb072e0a7c03e88551d9644ba0e4c0fb030a04343ee418581f6015c05192b50d2607bc1fb83f9019606142dd858719ba07244c5848308ba00a407082fb144e42dc3ab8d0d0f11072602b80a30b0e16ec0cb81c908a2146423b854e83df032c0df84c883930fdc2ef81970b76161c5138cdd08a2348c1e784770a9618520aececb2b7644b2086c5e1186e288207dc05701461a4c95a871f0de203ec0e4815d03de0ec408641ef8bbe161c0d88a1a8393177c02b80a30d26032c1cb8197037207bc2dd8587088e0f3c23b81c904ab0564b3b41ef8a5202f40f78a130b7e52f4b2685fa82bb177c065810f0526358417d860d0eae286c27685870abe14a405e856f1a1a09ca07dc05701461a4c38f815d01f609542ed86f10d260e5c0cb81b90be60b449b2868d07da32e495881c909de560a12ac0570146057407d81bf0bb61a4c95a871f019608fc3c58255251a3edc176852b0a6a17cc0d88f5685db06c42f989ca84ab42dc16840fb81464ad43c580fb00463eda0aec25500ae028c349871f256a05741a090b72dca176c168c0cb072e0a7c0dc82931b5e506c11a429fa6d63454070415d8f1606fc19f8b3d004605a4372815d1e71095602b80a30d264ad41e684470b125b720f6c6f10d12536203dc9f505a9015e12a85f304aa01ec0df83970682176c3e880570222101c0d8829f05a2453c89c92310c7a19ac1ae834f1172289cb53860d03da15f411a42d1872e156c50d942f0aae1bc432f820f2d4e13b414c86450cd2183214fc05704aa06c403d81bf072e0d040cb85a30fa2044420380cb07fe08fc3c5829f05a2089438d868905320d94551860b0aca15b45b642d18f1608fc2038645013a011c0a58844853f101c34786c10c8a36bcaf8809c84ab01ec12a87d30219095606584c8821b032c35c834080f701ec02b80ed01960e5c0cb80fb0fa206fc94685a3258a043427a84b304aa0cc48478ad284ab2b5459d8b172b2a5022086c4f515ca12cc84740fb8196137c12e407b819601ec02b8111080e027402380fb1f5e3ec42048fac81f7453c535407b80ae101c2258111229e44e411b405781f6101c0658057037e1f4c11f83eb00461e2c28184070b1e32442a0405781f6101c0658397032e015c14f928d258a168c25f405781f6101c1f580cb047e1c142318397032e09dc12a85290fa2176c3c5803503724dac1688d1500ae027408684c70682168c0708fdf00f60a5c1a782ed07ce018c7d1407b880e49dc1f4405781f60e5c06582550a52176c0dc8d1505a24dac11f87d1006a1e2c20383eb0e0a118c13b805700de01ec086829706820d3c12180e1098e3f7c176c4d508560bb226ace7b1c66124c05084d485db101c20a842d0842415c829902704564bcc94782ec898f3bf478484151c71095607d840701960e5c0cb82550682168c05e84bf8bb6))) (q (q (ReplayFast.packedGroup 6 0x1f947b5853520e9035682c90511ec6156c297823e81673d2c305852f1fa502be121836d07160da204fcf61209614bc82b408ba4f636940ec406795ca487c532405398c2028a013d3e10681001e0298643000601fc3378dc70a1e087404580af224e001c09b802707c2027c130806704ca09d46ae82b306465b7c10d81c7117244b204fc027013e000c0298dc7011619bc2878007026e02bc8938db9016630cc12680e8816702bc6dc864300a6009c0458003000e0f846e3866f0a1e04dc893807f26061394a9480b3005202b408481c723ee16da059c18126dd009e00180531b8e022c337850f000e04dc057912700fe088406e879b08fe11f46dc815f26ce30cc01384ed2259009e337807f004e4ac204fc00300a6371c04586430cde143c0038137015e449c03f81d9013e029406e80d50f3611f46dc824f09de16dc61980278042009c896409f8cde022c2878007026e11dc50e40078cde190c02982211b8e000c89c800702e2072c03f808b0a5247dc0108433015e449c08983e1036e1a740ec912d08c227ac3be80b30e9e52bc04f81f8836f06dc2db41cb8e3e07145314113a3ee44b40d381d908b628d4014824d0b2e044a0d3c9eb0efa46a4a57845d252505c6057866f034e1bf433781a7000e14a40578170834f069c00385290042190c02991f70006371c0579127011619bc03f86a329aa44b4276952923ba36e461981c2834f001c29480210c86014c8fb8dc7015e19bc03f83e1034e53540dbc4e52259069e37e81718fa21c0a084c021038d02be00380530006022c08480a50cde143c03f847f08ea11ec09b82830a5202bc01441098116001c00180531b8e190c337850f00fe0884084828b0522069c0b88529105e04dc05280dd0406071c6dc836b141d05c6052866f00fe44b4010864300a647dc0018dc7034e1c1411080070116082c08482910a1e06dc0e584890b6e28d4275879b0c2605c20e5c47708b6117409b86f91ad21f540e141b78ec647746b48a3508ee04dc88981c2834f000c32180530442001c0458109052219bc28781a7036e04dc2948a6300421f5c0dc81c2836f02940d380030c86014c1108dc72272001c045810905220a2c337807f079a19040db81cb0b4a00840a8855d056e388a0e5c47708fa0dca0dbc20b00fe1e6c2948a630fae015c0e141a78006190c02982211b8e001c045820b0212375c05281a72562152c8b941a78006014c89c83cd0c860884003808b02120a44145866f0a1e01fc09b8d6d14c600a471184052caa596417086d08203016408041098cde143c03f871f038a157453191f7026e0424052815f838a11dc1f4408b800e014c110808b0526057c38f81c50aba298c760808b0c86014c110807f043a000c6e380070526082c0af871f05120d3c9e393af0cde076489681a7051e595415b81c509d6077c01081c1256206dc485873905c22c4459b8877164907169018451040d06de2a9890d036e05a20d3c01f0a52045453181bf258a20aa0afc66f24720d3c9e3847b08ea022c1058289051e0a4c003800300a6371c321866f036a153c0d385a502be06dc0fc826726e106de15782cf291d069e23d847500a6000c2db8a3500f645f42758ec114c6490c0b8ca53149a299c27b8a5a815f44b40108a3481170d3c9e38007043a000c0298dc7227219bc1108643224e022c0b881a708ea06dc2a780af0bbe3b1c2db92d703f102be00180531b8e44e40db834f278e069c23a86430442001c0458171224e19bc6f980af038a099c92186c521ce3c9c27583950b6e00843ef41c58006014c6e393c708ea153c893821d1b7230cc9d683950fb619bc0c280210fb906de3379238834f000c32180530442371c89c8007069e4f1c0458171086619bc91c91270cde01fc9ee859d28b212242ac845b188d05c689384330cde01fc2dd847b0a5248e491d87830efa0c540ec81710d460eac3ee41718e3e044c2ae882f0239022e893866f0116060491c408b80a6371c1a7912701160c4c49f816f278e001c001913908660874337807f044200a405480af1aba05c46dc8c3305c207dc0d39329247206d62a5855119dd069e07685bb08f614a429b85050b8a39b411e83770bc651bc0d341718152098c1b693290b7614a473681c682bf371c03f80291d8202c429480210b6d001e00380a4813f099c6ae408b851e0c6489340078006190c0298dc70cde143c0038e95023e01fc0458db9017a47dc010809f0b6e44b422d845d222e07640148117036a06c495b8289059d027e00180530c8619bc2878007011636e405e91f700423a542d6809f146a48e204fc08b1b72014c337850f000e3a5410e807f0052027c0da81b1021e44b489385492759027e00180531b8e19bc2879139000e3a5403f8029015e16740458db9017a10cc1e6811f043a08840e1836b2dbe30cc3eb87d5278249843c481f7164e2d8c5bf8ae509ee2e0a045c00300a6371c321866f0a1e087400381751d2a047c03f81e70116007c05780b1013e167492182670e6a0da4b6f821b0385027e74a811f00fe027c0db80210389027e67785b70f4216ec1b681ca8117371c337850f1d2a047c03f80290116027c8c6811719de082c889928c813f48e474a4007823e014c6e3866f00fe190c0018007015200a4052941b01164ac48c6912c811713b4277880322fd) (ReplayFast.packedGroup 6 0x47bf80851f0a07347be86211f0207d41868f8d0a86200c9bf8f890c921092186c0851f0a07347be862103ea192c2128705260900f676181f5010a3e140e68f7d00023dfc21d8e431f020c0c66a4001839a3df47c0808507c60eb401e881900da02147c2864d0c4207d404d80990a520c3418a89131222447c380924b1d3202a4014800120463e24b358a3f04ee08147b94001a4963a6400091ad08c6127218ac0851f0a193431081f52ed6109419084b907e201a40358f3d1ee6088c1498f7b127e4dd2186c64d0c4222bc45a911f122e1094262858b09e60f1201ec1cd010a0f8c1d68f7d1f0207d47c285270b0a026c04a80990a520c3418a88af223e492c74c80a90052463401e43158c9a0fcc20a8001095a12e449a403d89da07d40428f850c9a0f8c31088af116a447c48b842506421c342628f87235a00f478981451b22157a186c529010a3e14326862103ea3b0c50886b9115e22d40b4911f122e3c4c212803d098a46b20e6c1f5010a110411c81f50882390c2198f7f00be02147c2864d064e149c2c283f3116623c420d81cd046a0a4c894830f05e20c3419d8f8d1e7a0c541d541cd9c863e0476181250a52073409b870d270a3e1a20dc1f50882390c2198f7f00be02147c2864d0a4e0fcc45888cf0b0a3e049bf8f890aba124438f841b270a049c74c432783ea11042198085260e02920fac1f5010a3e1472182bd1f010c563c9928083eb07d47bd80851f0a3e041f283371efa3dfc9288223064e3e2c7b98f8d0f261c8c3f880851f0a193c29385451e7a0b0e0eb83010a4907d60428f8506563e0419b8f7f227208ca042c0851efe07d4721844505863e041728f7d04d2011c2c1926d10310b0e18a81f51c8611140428f7f1f020b947be92511f164a3c7898f7b05d60b0c2e1431583ea08bc72141f59f0217cc0428f7f069e1a2c21c843f1efa00cc02f855d03ea049426284b9017a3b0c18a83f1115e447c1e483c70c5613cc1d5c6d11f150c562538d630cae194c32d8f8d1f123dcc3e4829322521f8437d83150d460eaa239d11f079107d621c855d010a3dfc1a7843f1efa00cc02f808703ea20244038f89223e46e41488f8d0cae0fcc1f8852709564c241e34423a39a108a21cc0851efe1a4c1a74085810a3e02215c00d07bd021691f8f3d0872100423982251ee610ac7c681d710ba48cc18086591c860f9c0428f7d1d864a3c5db8d291e2511ce89c8230885710e40c94085a47e3cf40308439262e217c407822f1c8604941f380851efa4a3c789432d886e10047be924b1f0905c60b88d9e83a725b40e990010a6a405a0e9c52d0fd504ee09d8387057607042158d7103a6597457e860516c504ee196813b07722c24712965d15d1117e42090ad12ea224c3f9432d838206943de80a501ba09ec5818b2f04864e441b794210d4e51dc59b41d38f7a0bdc0e989930d922c9a0e9c2bb0baa09440e0842b1a5a54e41968d4f11261ee485f8d590e7a1d2485681d305fe1a5c3288473035904ee05280dd0276117c58995390f721a9c3db873906de09c411d835d05fe20d4449819f29ce054c3ba445f814a2c041b78b1d1c4a2bac12190f328422574a308b24827717544d58b0102760cac22f442b967217cc05280dd0e8654bc0a9964d1662328c05d90e112a21ff44a590ad13325c9c0de8c2d15760f543648b3b0bb210ac59990b522c64be409592d11aca451a215c0a501ba54bc0a98ca30fa22cdc07485d9037a09fc1d9839502961eb4397832b22d2102c597414b81ba17643e4877b0f0207f43f39243100a22f439340cd8296033206ac42b01a906367169711031912ce35c85c28963081c73244a9840e3a22169c2d30a61123e2f9848e894b03a482d44a18c6a2522235c3b308d510b60f7842c88d707bc205846a89073afc238825e89031cac5f144718cca076a235c3870ece1b64238442b8856341c83c40098d2e0022142c047050911462dc8c62889740f41039072885f1c947f183190b8110b62c69040885714b42958f7088533efc7e582e91fc1109e7de83651f71101e203867a884b101c33f4423880e1342210c4070af1107e203857e883b101c26c441b880e135a1e2c40707890f1e20383c68793101c1e44419880e15da20bc4070b010fce20383f287e3101c1f84415880e46ea1f7c40707dd104e2038682814710940514411884e028a207c4230145103625980a2881712c405144098ae6028a1f4c4cb01450f9e21080a287cb107c05143bb8856028a1d9c56d01450df62b280a286e7106c05143698832028a1b2c41701450d3e20a80a2866f104c05143198822028a189c40f01450bb620680a285d3102c05142e58812028a167c42f01450af621680a2856f10a405140e98cf2028a053cce1014d027e074809e84ab451412a41c9882e0722159c3930e99025e0de8096855f17741dd42538716094a148c7c905d10a3e20f884885170dac17240d3824a034a0d1c09b034504be0978dae80c7018c4364289ad520df213ac60f0f2d09a631a86f684cf06f441742658bba0af2130c00d08d5093e0588f06849b0564398421da6b25ccc0c8421b80322d4a103c41d014506de2528595094106260c4810b042e21c20b8c8751ad5059e4a090d0827f04fc176816682bf495c27293f682271d14a7741098c1614b42958f5281d3)) (q (ReplayFast.packedGroup 6 0x105c472911f01de3df405283cd16d901a60008f83002a390c034808587763e02034c0431efe005472180011f0610d47be803307563e2c21f806589e60192021c0151c8600e479e805b00023e0c1b4852d083e238c8dc83f30c9a196c7c282251ee500e600a8e43008600047c180391efa11240514065882e239488f8303078d010e0008f83002a390c01c8f7d00fa028c7c080431d325304293841f11d62044a768125064d010e051812729da20348a4841f0a4e530201cc0a500723e1400a8e4300023e0c0218369276a3dfa021c0391f0a18d40008f83086a0f347bf80431f1a44847c58b6d09fa0192021c0151c8600042fc8f828073010c0528085122e00e403440858086021400a8e4300023e0c16780a5079a19cc2538d632afa104c30f861d1f163e1c22781b508ea11ec7c085151bae0c82042c015000219cc3278f73011208e201cc0151c8600047c182cf079a00bc01680391e2501a6474880f0086029400a8e4300023e0c16780691ee6107c02585272606017c7bf4069802a390c0008f83059e0f34246806597f23c4a021c0a508c6005472180011f060b3c7be8043006618848d2910b0791010e33980150002390c7c182cf089a192c01ec4051f1900e69428e98802b10e401c84371efe110c7c2864d002a00047c180431e7a00f47bd87a5083e238c8dc82aa807b010c79e8439007210dc7bf84431f0a193400a8f8100023e0c04480a51ee6118c035803d07e60c744598f8b2292107c3cc8f8d0622482a021c439007210dc7bf84431f0a193400a8f8100023e0c0348e0d063a22cc7c591490c7e107c210879909e644847c64039802a3e0421c80011f063df40328039087a3e143d286210f3e1e647bd8f8b1f1a088c7b9864f0dd23c4c16e8c831f0e119c38684251226447c4a683c480733dfc0008439088e03440008f7f1f023e0c14780391e7a021470640399efa3e0474c8469007210e40008f8300de0aac457911f07920f1c31584fb1f163c4c0528043028a145c2428028855700547c08439082a0fcc249849100d63b0c7c48f7305264d02147c00108723dfc7be80151f060cb44599149051e3cf421084f309f64a14789428f9efe0cb4042c8b7265a000421c84471a9a089c7bd939b1ee501967be8015087200047c180651d3202147bf828f065a0aac459432d802a3e0421c80011f06383420a8f3d09260c9e5f68ec2851f000421c8f7d010a111c7bf80d18cb6089c7b94085802a3e0421c80011f0610f47c28621010a192c7c680a5083e118c47288e9223e245c1e2841309e613e43868f8b12323e1a042c439087a3e1400a80011f064694155891480cb3df47c0843900023e0c032843d1f0a492c88f891308264694190870d0c963e1c6c88f8c80cb3df404280651d86000421c80151efe111c6a682271ef63dcc035865b07e622dc99692911bd223e4178827712763cf2032cf8108d200e405b8015087200047c1933901420192042c0151f0210e40008f83023e04cc09a8ec31d32028401c846900cb0a3c38280651efe10f41968f85114a229c386881522923e1c068841904a213cc27c808480cb0194249842307dd0a3e7c0843909a60a3c7bf843d1f090aae8a4841e802b0c9c00082ab1ef6111479e80891ee6149c40c8471002a3dfc32a88031f110c9e2228f3d08720aac7bd8527103210dc7bf832724b500560fa852710323e0421c8f7d002a3a642388f7f087a200c2198f8488e30aac7bd843900020f8c6a6401583ea111479e82ab1ef6149c40c80011f060054789822f12123e12222c43900023e0c2968f7f087a10dc3f6852721210aae29388191f0210e40008f8305563dfc21e843710063e147be8f8906421e943798649199e3c4c74c80151e7a42643f644419f1610fe16e86d0864f00047c1852b0a5a0c9c7c6443980023e0c21c8f7f06323e0221dc5d722c510e67c080011f06081c15b8f7d198e3e12219c321199d07d629380011f0607d47c284330f321e7c3d28f8d1f163dec98d8f73262602942318f81103216847bf806b007907d60008f830a4e10e40008f83076602947c084630ace149c0fa8f3d0a5a3dfc21e84351c863df402d8033078e22ac408843b010d07d60008f83076602942b38527087e3e2c3d18f7b062208940c792591ee63e240d88ec3053607d413e94f515e910fe32f85270e5618cc0ec845b188a4d5498981f4887704946808ec288733e343f6852b1e7a3dfc03e94be886700047c185271f0a1e643cf87a51f1a3e2c7bd931b04690aae0008f830a5a3cf42939175103107d629380011f0607d4721843d10323dfc29691751e7907d67c4865f0a4e00047c182ab1efe14b479e80a503ea3df423f8f811c3a3a620fac03300be00047c18d2100963e2c403872b0e0207d43c642ab9f12197c98192391f023dcc761829b05550fc647191b908350c76326879f07e107d6178831d03e9106e1f983ef0ca6196c2498f891ee63b0c38d87c924cd0fc620f8f8f07e50eb608f80870da200bc16e8f12875713e46f29111082d0c9e1888f3c862b00cc3108903014a2024231847283eb4a447b941cd8d3611c2042d2611f1500062f98000807b4dfc7c48491099d00060fa808500023dfc21d8239039a3df40fa80011efe10ec7218033010a3e147c0803d1226447c18191ac861b04c451f403d807a) (ReplayFast.packedGroup 6 0x2dba10cc21915ce091e2b185f303522cec5c18247112a466cbab8aff17fa2ca2123c0a521620c1ca038b6e843306a459d82051736299a102c0c3159a06f42b140c38352030c57f84551675030e10c81a916762e0c1028b770b9e091c0618b28840b158c05281a916760de42c193d5060e2d9485688950ba60812123cb8303522cec1bc93d51ae242b458a833b048d08665b781a916760de497f8b82840b06a459d837929ce06ac0b781e283eb102c7eb41e383522cec195833306622c5415c8b28835306a45738b650ac60814566827914ce097c3eb8b808353078c0d481f483c7158c0e08205159a158c3eb8b810dfe078a0d4c205159a029436281a90dfe2e042b181c103c72bfc5b280ff034a127c08c8ede83531a9c1028acd014a158c3dc894b215a0704533824306da2d942e980f3035a550c0d4834305ee02dc0b78dc903c6094c10c826b162a37bc0ef86650f760cac19242798382158a11ec23d2145097e25c80f3211d08160df856283eb158c1b6911321e602dc42081a1107a255c3db81e3058a02941718a6705ee4d3c5b241e39b922e0c3a18b14832b065456041cf9cae0c4c7de41cd86d20ba472841b58852109c176840f1f91065655d909d159904561a592cc81df0fa42058a5a81a712442498eea81a30c1c4ae40858ae21acc297852b1ebd01a6054811700ae0452031c47f00c501967588e2f059e3aca031c71d0321017602e80631e020c6477c4063856e0d9477a405d9dfe3bdc19b8f0a809742d40ca825e80870e14b0d4015808600e401880150776396c31a86610d2a128438282251cba392401e92311c69005601c97330002010c7ec86291caa00c431a80390cc2005419581cf00962f1c1378ea309421a5429b8fdb0fae1f441128697178a2f7c0f18f9906f6212c02e865517960e8438089070552224c102876f04f1012e2938da1006218d43ac804d27ae45841ef83dd1f3213cc23b93b50a9e3d347ef857b03ae4cb44754043807219844734015802a08bc01cc03907760da47e340399ca60c6472a403180720eec0518fba802b08bc11280151c9200c401cce51040e3952018d2a30e0a395401c92b31cb64ea471a8031007b125432a806304fa249a01cc661246238ac72a8e351d2a028442d80318942397200ac22507763e6405183bb002a3eea017c7c9152900560008031039e4a8c31a84a10e3a3f6c7ec86550d2e18a49d48ed700c621648aa88a903ca1c8439d82bb0eaa3f72000c0011f0600547218085005e00e400a8e4300023e0c02d805d00be3cf47b98f7f00863dec1128f850f3200f2021c0151c8601747b9805f1efe19bc02d8f3d007200047c187a30f3a3e2c8bb8f8c805f00e40fa80151c8600047c180431f0a01947c6879d0f2a3dec7c5802f014a118c0258f7d086a0f347c08f7f255215ac45888b70ab6233c40880d3075a3b0c294812717da3a62025c0a508c600bc0008f83007201947c687951f161e747bd80151c8600cc7c0804b023e021c404880b223e233c1e3841d09e61c14368833f0fc5012e017852900863e1428184b90d261572017c03900023e0c0328f8d03ea0054721802f09e6108447191b92552012a017c02f00973dfc05280151c86010c7c284351efa00cc0008f83007201947c687951f161e747bd8463044a012c7b98809100e196488f8701078e075c98b84fb1e7a0bc4789814500fa062c0df85a8805f00047c180651f1a005472183e32552029445b881108920f440008f83007201947c687951f161e747bd81f5002a390c02594ed005e047c789823f05ba48242ad4065814a010c7c28065079a01a46228f8a80d3005472180691efe02940218f8500ca0f3401c81f51f02118c0008f830f463dec112841b1ee622c445b88ad119e4cb4408802f005a034c6f494ed1e263a647618277023e57e49564065802a390c0218f85007207d400080651f0501a60218f85007207d400a8e4300023e0c21a80659efa00cc690804b1f1620348a4842109e63112021c03900023e0c3cc8f8d0f3e3e2c00a8e43014a0c547be863f079a448201cc015008608e40218f7b002a390c01c8f3d00b600047c180651f1a1fb42fc82f91efe01a420f843511c623ac7be8f810e0220b4408803323c634240bd80871ee63c4c09c8127024a01fc74c8ec300920742032c0151c8600047c18085002a390c0008f8301a210d47be803307563e2c319872b00ca1d4a068c0011f06005472180391e7a3e0402d8f7f0a5a0fc420f4069802a390c00080851f05010e00a8e4300023e0c04280391e7a01a478980151c8600bc0218f7f00b600047c180ef086a3df427d80d1082d03be00a8e4300d23c4c01780391e7a016c0008f831f0a1adc7be8f8101de1fb4025880d101e452448b8417082613f438683211f1607347c340ef802a390c0348f13005e00e479e805b00023e0c20f80d191d620440254069802a010c7bf80691f0203447c2800103224a947c5861f0cd6390c7c182cf014a03bc20f8527036a203c48b84132afa0c8432794f31ee506d600a8e4329da049491c8ec281df005472180011f060b3c01c8f3d00b623ac4748811122e012c209802d0e1a3a6423f8f8681a3034427980690882005472180011f063e1416780391e7a1fb420f88e9122e3e34325861f2af9034600a8e4300023e0c0348f85059e))))) (q (q (q (ReplayFast.packedGroup 6 0x10e03b80430d5a024c0618067015e1b8c35680c30d6215a42b5829f222a17a42a0878d1ab502be3588267253a14a2049c0770ad2010c2b585030fa6158c04986ab068a06bc0578528812715a42b585210125033e0dd86b880ef140c03b836b06720ab435c83bd03761aac3578d7d1b2d01de28180430ad6170c03b801d0a821d0c06786ab01d606ec35782cb0f6e0e0c16840eb8d56140c356852920fa1f4c2ae40cf80ee00743e983bd00ee150400e85c30a06010c356856b0b96030c03387b5020e252c357833d215a1d7203bc5c30ad61504281940f282623cc35586d300265292021c36d0a0615ac05280770ac6010c06e80cf0ad20ef43559413070a257485290b10f721a9c138823b10ce07c4b1e85c2819f02942b18d5f12ba42c43dc86a705c61aac0d780af83761aba021c529017a15ac03b85630b861f6428180af008615a41c0961b0a81010e05280eb0a82010c35540af8a521abc07995a30a8101de128856b0a06172c3e98067015e14a435c85c3019e041c03b86ae820f0e3c2f081b9063606da067c5410ad21dac294836d014a170c3a182a5065e033c357819705921ea4a0881b70cee15841d981532c4e26e2057c7d301861504281856b105e1abc05785690dc6041c2e190e1110a330a083c82f0d5e029406e80c50d5635ac42090b10f721a9caab40af905e1abc1de86ab015e170c19c89751b2d02be1de86ab105e231435740778b861f6403b8106812756243574067815e024c0e081bf018608fc0338ac114b62bcc12391c7050e2b6a057c093038206fc11f806701862b0452d9577048d024e2b580930a0501dea9980771081019e061815501261f5403386ff0faa0074052816f037e07042f989331bee1b6407889b502f1019e04981bf015e024c0aa816f031e0ef40c683bd0faa007405280c3027a121c1e6806702f104f688a85e9227a1e1c50240af8126070409e818f106628e48fe83bf1452085c13680ae827b06fc049c1e30186055404981710a5212e409e85630db2090486486ac8483030c0aa809302e2078c09e838d032e0db40d8835b23fa0efca9d95fa827b065c3d7813d0a521b0c35641e38186055404984b3036f030c29484b90d5603d42a086dd0e221a9c2e580a521c2252c4a889552246235c41d962f148a114c184867682e3030c357852901e620cc25c8ed6812705bc052882f031e1abc1de80930d5605c435680dd1301019e03386ef02362b0a0bcca650dde29720aac1ef018638fc2058fc6827b0d6c057413b88b646da061c0c302aa05e4531813b164a030c59b837b16c227340528463074a17441bd8893112a429441b90b128d21f143b78651027904ee09d855d037a298c0db8b7f16c217440618b3706f62734052846303c6224c44a90a5216251a43e286510ec204f636f813c83c7030c41c8b36836f2dfc5b085d10276030c59b8835106e429444a946928d6504c4ed875f16e62bec1958187293d04f63db87b9295204f20bcc1e3027704ec56481b704821ef4412855d09862dacb2689b3162104ee5b08ac9048215740618b37164a05e4531813b12f22b8a0bcc0c3166e1ef45648a3b215a224c0bc4241818605520dbc0c3036e05560aa801c836f2dcc5648b6101862cdc71281b714c628ec8568daa836f030c59b855d0276029c57140c38aba11942ae8b7f036e09045b981a52b46070406142478faa0072120c1b70aba11942ae8b7f139a130c3648b6b1622501c4e1894b2bd62c920dbc01d0faa15720aacb37036e0554564417384860dbc9e0817283c706f42ae41b7966e2dfc1bc81b709e6078c0b18b7283c70de45bf8d71162215741da8841112a2d84a7397570ba60cac59281ab072a57220dbcb3716fe4bfc5b5415596fe1ebc2ae8197037a298c4c28b1102aa2dac3a092ff2a560dd41bb8ae3164a433c57d415596fe15744c28b11037a298c0cb85d90f5e02942dd8155164a0ab44e4823f036e225446e919b074e2bec1958a411406082c9098b6115c61d7c0b781b10b9654ac39c87a305de14e430c84db26160a0a0dbc837216252a40cf87b70f1e2b8a0aacb7f0aba261458881bd14c60dd419896111362424cb9c9721112a1ce457186a7016e20dc0cf812d82a6460a088cb7315be5cec59940c3959229e453140c195662ae41ba973a81732bb4567973b15f5007600e8219040a299c0618acd03522cec5c180b915ce030458a833b2a5642545cd87390e822bfc0f18b6f05de12d2060cb830352261459d40b9970606a400e8b3b130a0ee458a401d803a091c5c0401d840a299c10c80c3159a06dc5b284b903522cec088810f04ee2ca41ba80ed13ba5cec84683a515ce5ce405b80c10172224c44a88990d5220dc40f819f025a457c00e8b15054a055412041b796520864076820514ce2bfc129824717020fa412f88931132448c40f892d025a081453383e915fe08640768b65093e42141b981b684bf06a48cd8b3a848f2ca40d48b3b048e06a459d820514ce0294594825306ea27bc1cf8ae7112a2d943628837081a068405b955722dd094e0d48b3b06ea2e0c19881a916760e8444a90b104a5091e1988b828433091c10c8563040a299c0618acd0bb606a459d8b8306622ca41c9952903722ddc0b783b316ca10340f7848e848f0814533824715ce52a487a82538ac602945c194071a92) (q (ReplayFast.packedGroup 6 0x6a60b69756817f002434a408f839e023c0e68fb881173b04b2c808a811f073c0e680a31ca5008e17c856305ee06a401185c305c6140a011c387035202fc18186ad04ae257442082d3290e3624a77886107161b4c3af802301da0a7411d835d0496023c35387b912960bfc2b4408f86d6002c294808f044e198c09b83b1016e5ba40d081d9107a1cdc4ab952684af0dac41b90b103421ee412b886705460cfc6be42d38baa257442094ef05a64ff42a042d3812e0b4a181c0a500162aa429441a983520be63e981ba835306ec0d4809700161abc29483bd0d56389428142f7812e1aba178c0391cae0d3c7e441719caa3f5416780392e663f5a05fc0bf012e002c29485c90d5e15a410281710a810bbe11a912707d90bb60069252838f001c1f641bb812e071a05fc0bf012f002c29481bb012e1f7205ec7631ad1002e05e85c30f861abc281800b012e158c171c5692396150216ec079222d0b468be84b70a9d0b2e05880a910f50b262768602858b338457242c3859e0adc72a42b99cb23f5c1dd8fe0856741a4818840f20c10a4689c8c13228d09c6004910083e306442808183830607c470082cf19a507c61dd82b719b5060e0f88cd682fb57e496c416584de29320aec3751be1040e00484bc81e701bc13840eb8ba6040a067c24323aa0a5a05fc6d70dc21792009c013040e103c7eb40139f760adc7df400b812e1f7419e800b2e52004c105815d294a02fc124818302fa00a41488d60801702943ee87d9067a18bc35c800b00a616f41c984e5030e54a4a0a95cf02ca52f499380cf06c21ec43d980030646214418740cfaa52061c2ef8393032e16dc1d7845b019e00a43be885127e1033ea5182b2801703cc075800b019e1f72155d5a30dd62ce212ecacb1586085455d400b84ba002c029425d812e09742e486770a823664357400b8fa6097415c82c3012e002c16582c505564f7c16442cb8cea208428242c98a66208427142c5812e1f4c15c82c30016097446c42c38fa6172215cc7d30b921f4c6d380970cee1af412e88210a810aae56187410bc50aa66e096c708d90a7e0048948851f580436c8928850f3a747d881231da504263d785e10b6d02ce08480b284f3452c20342718b72027468a85831f3d09b62dd932881df11f453f408f8e3e07142ae406b9ff6401c0518e62801303bc31a86910012089c89c826c8013002434786910bfa01ac99d92ba80d718dc0778f81001218d4319806b10b245541388fba80d7002407786350d223ec47dd8f991f8e0ba403588f925223f540478f4d05e23f7c2a393b284db09b47dd4271807e3ec49d88fdc843738b48d940318cb20b0a00dc06b07e9002631a822f0d2200c40778fd50c6e00047dd86331fba09b491f8f4d00363c7430d868f0c6208947ec85fd032648c4b9991471fbe086c00495f9067e466450a8a1f038d006e27f801a84b3096471541cf839e3f22004cf991a3600247ed426d9caa0c4c7e342678e8633fa12fd541280d03be34780c30d2218dc31a863101de02942439745016e097caa1840b0d6214ea12fc0ef0c62029431a84870d22097a077c69101dd097e2f98253826a04aa123c09b2bfd090602c8086842f142409ec5fd027a005c8a341e38322078c24341f19bfa0af470841e390f61a748db41b79d120d3c82641af8b1a417a0ced419269238fc874418da69250643e741718baa05c20bcc3e7077640da0bbc71502d230747974171866256d209ec5ff07aa1182095c0311f7a3f541f38e5681d703ac33b4107871237341db4093812e029404985891bed024e04b813d020e1c1405285bb0bc21ebc0cb8093047e160c27291631f3e11744518a15118e43f4095821b228e0fb2049c13d01de041c04b81bf02e2149c0f780931f8d05c65978b63130a2c2209ec1bd012d041e04b81bd014a05c46fb8171027a029404b81070e0a17841cd809302ee0fb484084bd07aa49220bbd369270e3cec02392d926c505c62f98096827b025c0528705027905561f48a5a827b17cc2d695f30b5a479c22e81070bc20e6c0aa83890c3204f40ce8f3b097a0fb209ec3890bc20e6cac1813c82ab16b48f3845d0bc20e6c67b936f00524da403c813d87da460425e41078bc21ebc0cb858322c603640de817726de336204bc5e10f5e065c0528541012e030c41787e30086041c8b181dd08ba15a445184b309ca16f43a190e1065e510c4a881530ffa52f428e80e91af1041e04b80f3818620bc33b86b901d759342e1409793a6025c33b80cb0d5615040dd825d2432172204bc0a513a6032c35581bb04ba17241bb80970a460e8a04bc1dd012d02be84c930c812730dc9a4930c80cf070c029c0530fae010a029c043018606fc0298ac100ce2b6c3ea801d0126070452d4093aaee01de1438af280cf010c123804300a62d7403380c321a2252c4aa90a51076357ca548b1d077a296a033c1bf1582173c0618af300ce1f5400e896f037e070407840678faa127a029c0c30086014c03381bf048e1ac436c921d1ba2292a033c1c10085014e02181c1008606fc06180a500ce1b6403b823f00a6292c532948727ea11ac4ae8a5d0b12362a029c043037e029411f836d01861b643f784b902362b2c479895d12c242c43ff94070f722b0c353805321e603c2029c4a300a6114c9aa4077949a046c5594067848e) (ReplayFast.packedGroup 6 0xb4052811f013608d411b819103be000c19583d1079a0f3c2f780b9018207e419d805f130202dc23f824d038a1f34019829704760e9c44a886b2162096c30840338066021c11e405f801602940168021038206ac04d8237046a000c0c883d1079e17bc05c80c107da1c1403c805f100648e42f481c480bf002c04d802d004208d411b80a5035606441e883cf0382000c2f780b9018207e416d833b03be0fb40de811f2ba609d4352808b0066071402f86a7165e265456d40c1801616ec1f6819101ba5c9c0138137072a052c03c87cf1006199c0d3808a8173002c04d802d004208dc19581ab014a064411a81bd03821c1410281ad1b72037409b80ed03aa2b0455d86d921ed008600585f30136008202ac00b25260b22010c00b005a0294382819107da0f441e780210cde4c0c03f8dc706ce015404592dd09d60a4c95889808117002c2dd886903b21a84077848880ab002c9818021005a02942dd81c508fe11d409b8a351d82073c64f9126805b002c05285bb0e0a044432e80b901ba00b437c913d104500b6005802d0172047405280dd100a5c9c3828111145a06ac4f28613013626043e4808b01820f4413081e900aa05a406dd2f501490306005810b0bb2080c0658ec109de596467786d12982328c157816a8117002c06e8981100a4e3cb2183cd0da2022a05cc00b0222047401680a501720a3414982950182070437a87c90e2e04cc098848707a20a2c76040c1801602e4088865d014a16ec38286f9227a1a8409884888173002c088865d0da604740d580a5005a080c0658705038200244c080b701b607ac05c82050df2065487c824b2456521c1c38d0502de258c4b282730ab6211c44e83a504fe2cca05cc00b014a04744c0809b035600b4065820302221c140e08009016e036c0f5844908ee008c2f78a2d07321f24309824d0352083414b80c104760624b5a8a03065602e41d3889510d6434a0d4c00b01b616ec0d4879a83d70294382843504ae1f2438b91ff04023b2c981807d03d60306060824c8403093415780c1840203041628ce11b2909362898ad484030304173972083531fa490841118016029401681ab023a06a408882010413070438287da8403002c2f7829b0cc616ec8be839928c60a741b1824b236e08041e78443049a11dc09b4201ae9211220eac7c129de42bc0ea41f38bde002a088c00b0bde002c10081c1005a1c14088824b0fb645b4ab5917c8223002c0d580a5040204740d4813308920f3c345802d07a23b0401180ed0382032c0ec81f3003a45f43f3818f121a054c0b480c50222030455d41118e0a0b9c08892952c062102100c00b023a02940d481ab026611241e7868b02b200b41e88ec1038216ec38285d709da28d42aa845b10361f6a0d4c00b0382047401680a50b761c1433084350352175c1fc82010262372c43d84870b6618c416887da8403002c08e802d0cc206a41fc85d7080202942dd813701b61fa40f9801d0f5e1a4416841f38016070438287bd0fb5075600581c10db220e459741a9a4724c0c14d411d8e0a04740abc65d017d04760d5802d027e055c08e8fe506323f3a0abc00b005a04fc0e0870502ae06ac06586d915822cbc2ea8839112642b485295f528d207cc0b7875f01662d720abc00b003a1764151411da0be0474823413f8cc2055a08ec3691d0604cc113829a81732b7c56e8ae503aa2b42016c00b0e0a00b432e8059014a16ec0de91af0dfa1a8424480b701ba08f40438aed156a0de405c4087810e0ddc850405f8066021c1bb805e810f2aecae38ad480bf0e9444990ad233a0302016c00b014a06ac0de802d00b21c140e785d9017e09c408180090c0e19841ca805f247a063c0af81cd25a25b9c8ff82090d95017e2ad80b30f8d01660e0800a805b002c2f9802c80672bcc4c38afd15da2ad40d48aea805b002c0e080a5037a047c0168fdb04022cbc5b18af306ee37dc97f8b5a805b0a947f280a508c61c1408f802d016e037409a8131047a397476f805909263f3c21a8fc10066021c404911f1bca0f241e38ff70c4e13cc9308ff2805b002c7f280a5037a070408f8ea7023a3f3c1608443079a04dc72e813f00be00b47928087100e46e49548ff9188a3fdc27e8af515862cc424582c68583026c224411d8016100421a8137059601e408e42a58e12002c0de81c1023e08045978af306ee5ce2100c6dd130e2bb41008ab4847b2b6c11e8af285470e64081428b83fe5954b2c837105c20b5c1184267801616ec32e91af21061bf212bc00b0b7619741a841cf801608140e081bd04ae099c56085d5039d099e13d85d1128d095e00581c115e6427457641cf95e6251c59741cd935a002a0ddc1bd001506b619f87da82d7002c2eb913302d615620d5c5f30015059e0398eca812f0a644018296807f00fc9d54043801617cc1f64023a302002e00580230aba15040dd81670b8643844a590ad0086029404b86af0aea14a4b2686c90cee158c97a84e501d2140c2e9919d0d560ef42b482a5065e0dfc4448267035606b411d856102de03b407c940082cf0aec0058541014a025c35780230aba14a419f82c10d5a4344358894b12a24af4aa190ad0ffa054c05b81670d560ef42b4850306fe174c0d581ad062e03b4279874113021dcc07487a682cf008c2ae838302ce34bc15181df0515))) (q (ReplayFast.packedGroup 6 0x4efc119404b82d6094c002804b047602ec01992e309ca0ea42db8cef08b6008438f80f7047a073203ac00504520014129804b047604d4023926d00b206ec01c807507be4304a2b87270c0217f42ce824b2676017421781cd03f25a24037929303165aec2b791f3022a042c0e2826d17622f5c24a8d1680eb05ac1298005009608ec05d804700b200cc97184e503120f541d485b7033608dc677845b25260d0403a81cd01ee008203ac48110361c7c0d6404b807205ac1298005008e01c402592e3037602ec02f915b0466302c0fc800504a6011c0b5807100964b8c0dd80bb00be0f741d4821680bf05ac9718047033608dc949913280970014129804700e20f7c5fc85fd00bd00e61298005008e012c01c807189ca5bfa01cc00500e200e410580cb009644cc107805fa67607e2025c253000a011c03880390416083c06582230752087c0fd816b047600cc1018059026a00a405d84ed146a33bc22d933b04de10bc0e681f90ebe076c02582eb07be18048f981c50e3e0c1201cc253000a05ac01c823b026a017c27291391855017e0b5804707be515c2fe859d267630aa01cc00504a6011c038822300722fe4b7f81f905224e2a01cc00502d613942cc8c2b04264cea002c253000a04dc0268039277e0f7cb7385fd04b60fb201ec2f102e100e601e8253000a04dc959803907da4d241574039807a5ccc1298005026e013492981f3094202ec02f879b00ea094c0028137009a494c0f980bb00be1e6c25080dd007a06ec02c8039042203947cd80210216086413d8af7159e029c55a40e5800a04dc129804d24a603740dd805900420206085821904f600941d98b5d1d9e2bda01cc253000a04dc026925303e602ec02f879b007a5ccc0dd818f0102198c05f810b00721e2c0668fe880bf066427492b0807b094c002813705464acc02681bb00b205ac27280bb00be18d4929815f050a2524958847701ba1d7c382810b06b206641b1808d124603bc46980e50b32044c68e8dfd1c2600f46c24113843209ec01282bf022617543d584f5066203fc575402596c62b94565802515f9017e05d83ed03064ac409e400584a604c416093db00f2001409e914f173205ac05d805f22c611d4157c71f0041017e1608079229e4f6c15781bb00b2008438f86a700be102459c8acb06f25ce202fc05f16610b1632f81da858300e415742bf95823b3c55a42af9cae3f5415782bd00f2453c15c42b393d206f2157cfc9069e3f52151c11100664f2a018c7230061094e01082530546115c052426184c20f947de42a3836a06440398133026a06ec02c80a5021605b42439139267608749f793330db616b42d3845d0d4e156413d82a52d4e0a8c11c8f9b15ea1d0457e42a58066231c602814500510a8e0c881b526765a9c11c805f09fa4af202fcb6d1586017c5ad425ba2724cec11a40cfa272033a03ac0750eed00b60168fbf1fc2028c72c422d865608ca0fac4ff205104f609e82ed229d04f61168431017613940b58111030616dc09e83dd181e00340fa422da2f60f6415f83db0bfa1fe41f6420782d604447cf4143811e115c020822703e60a7c38e82a3047e0a9412d814324da0274861822d00de349c0dc414382860a6c7e4820707660d3477a425b85d2096a152c08f054a3ee438e8487008204d404e806f1f7a0c642968f5a854b1c74ba4823e8547023c0b591ff090e155c020813523650a76a1681f8852f3ea4838827d1e1509e630f84fd0f3e09e4210402f82d616b4a5786a1005e155a149c0e101ce02b40ef428d8ab6197c0b5810b143507d608881f50306003c323428b88161034531419b8066066c871428582d602fc13889f084ff057453641eb89ca07aa11cc2b308960adc1f29038846f08246a381bc800f08dc003823880d701ac13f83e7096109fe73083bb1ff909d60b596c484e702fc138931c84db09b4139905f06ca411a139c2b7066e413a136d07120aa0c64833426180263f8212dcfc91faa0b947de400b8596002a12bc2c900150936884800a849709b400541e383c6002a079c0f3001508f6241800a84770a140054209ae96002a100c48f001507e6301800a83eb114400541eb9d7e002a0f4c43b0015012e025800a81b3036400541dfa492002a0eac8050015073e25d800a8383130c00541bf876a002a0dec8b9001506a6511800a832b28540054189a16a002a0b6c87b001505ae2eb800a82a7160c005414b8b12002a08ec587001504462dc800a82171f4400540eb8bb2002a062c5db001503063eb800a81731f54005408b837e002a043c5f1001500ce2dd800a80430084061402d805a3ef42088e56805b0b3c2078e508043002c01081c1010e00b40748b39037a3384565402d804200b401981f516c500ce005808700660704010802d01162cbc205800b1c02094405285bb0e0a17cc82d86b108120ecc83292bd16622ccc2f4911502a629a427289010a3d022e0438021005a06ec7eb840b19c22b02043c00b006602940e08021010e102c5978b6315b606ec56083791a3e2c24062845f15e6466c97f8895058e17cc18340878016008404580e915ca32bc0058033014a070406e966513aa2ce45b1811f189205b457e94e7018a021a045c02d1fad021e19582fd2519017e1bc85d31ae203ac18b9598806708240054021801606ac0de81c10042) (q (ReplayFast.packedGroup 6 0x252c856804b0042042c1028dd105ea53bc24c80d08097009402c81bb15750096012810b0041009611e81fb004207cc38e81ab0096009404d823d0d4e02340fd81912ba6078403d404b835608f409a8062804b06ac010823d0e3a1c6436281fb00ea0f3411b81912606012c0124075837600840d5813103f6081402c8075055603b44c04075840a0dec5b392ff16e900960dd8021026e08140688025027201d211ec1fb00424a9c36981fb0042042c10281bb035604c43e0948701da257441b86d5130107e603881f882c302340c241559caa38d424a8e5c81a703440698fff02aa4032069c0d302c2400a077c62301dd08ee0c88167088d0126024972301c1086e0238f3a800b001410d823f0166085613881c7835606d20dfc1fb047e07bc068401ba52249cc00d41a380621c941a78259000104de0d5813180b22aec09981a315862b2ca038955107608540028ac50342026c05b8131026d068e0028df7014904ce085801c826306ec565811d026604c40dd81bf06560cc41998ab9014a2adc1dc8693048e068c0e381e2837f06ec1bd83a3104222540df8ac281d703acb5f423782961d4203ac20500ea2bda119d2d102d908667e58edb09263f5a10bd44d074d084601981d908b61ad2107c1ab0321081e0b595d307f20564664420380660764921975083f706ac00241ed944e070a0f2c63b10d107160e282b883c305641e780ba83af112404741c58586395c15e8fd4836f00cc0ac912d03b2006422d958c8027004c13041ad8cc202fa0cec0e907660a5a0c9c07d07d9036e0a180a481a32d8c0608b2f01b606ac0858193037608fc0528b65033a0344a35419396ba2b0409c8b6481b706ac060819301b600140e140db81b606b20c9c1ad01b606ac04381ad09ca064c08582a713fa06dc05283071a5506de62d8be71a8506b60c9810b033b2d6c5b287412dc5064e0608b2e831705b40524183a2b608d20bdd2c503a505e60a9820682ef1394065c2850195059603881cc827f04fc5724163812a0fb20b0c4951dcd0556248849b1dd104fe69e8adc827b4a340bb41398b9e1d9c1c3889127ea5cc4713895d12c620dc4d28847050104961bc92ff02c503fe13780fe824700142178164823f00cc244411587665cda089c16b08b103fe7f18a4c81fb2b0c537827f14e503de0ac819a81df07948ae842481cb0a2c0aa80c281bb03140dc404f828a013c01440cb82a60642063c45b08ba07641fd8028814f04440b089e281470db4121826b0006444c353838b21ae0782048c51114e5016e1568403291656c201bc3410efa2142018c03100b60d3c1b481ab20b900c6018805b208a0eec01b406184de1704526405b806239e47408319006f06ac0db4031806206ac01b8e810146417201bc3c302f212a2018c0311fd6018489c80a50062016c01b8dad0cc25ccc8a79231001a5b9c0a981e9000a11dc974813f1d2a029c0488faa814f0eec68d8a4e81233c3483b905d23be3ad2030c031006e40ec0308f310cc248c477993b51eba5ccc29391391f4240b40bc812503261ca41808ff480c300c481d914f2e6600dc816817902a657e202dce1b1bba18d43ac4037806239bc74686350cc200dc3fc83dc806f198431a8cdf1b5a5ccc8a79139246200347268e3707be07a423b8e811c62048c97480a110b63a42018c05b1cde00c474482b71d0100c6030815313ce01840a993bf1c8e188c2a28e410a863fd429e816b0a4e337c6d692b11c6244e401b8e4d03ae21648aa81e5057600c4749927d069100c63c9803080c3100c72680811d0214347498b991c6e4e640c993491c823fd474883010f2609f424a8c59033a300202dc061057a0b3c82e82bd0122149c0a985430a8a4efc7fa8f671f025c9489c805b0c463e9c18081d710b221748aa923303ca4b040bd82bb1e6a04e419a409188063e9c040850d20de2e649cc819326923c0c7b38ff520da09f4180879315fa0674593408187fe0ff42fe842a80c30af4816405f8bd24cea01cc03920d60b3c7424039856e0eec7474005814a07cc0028253008e49b402c81bb006600e49ac805f01760184010810b0e3e1a9c23a9457011a16dc27382d504321fbc040832b0446086414d867104f61d7c3d5408184a60014023926d0042042c0dd80610176017c38f86a7011a00cc23a803928ae16dc27382d50432141c980805926b2024414d8025010240247cd858d15e5024633681ed03ee0092030c02104a600140488047026a1c641258029000a04d401987190912114c08586d30376029c02f800500724d64129804724da017402c81bb08c608643f7837b0f8a257441b89a5018e01849158ac5060e0972063c05f000a00e49ac8253008e49b402e8135023e13cc9df83df03422064217861b13050186030813912ba20dcb248a24814f04e4369805f000a00e49ac8253008e49b402e805904322aec59c8b3313322cbc3f78387290e031c36480fd14550246048800480bf0a7c00281bb044e00e4010810b02660a6c10c805f15ee2d7403ace251589017e00280210266042c10c8227053606ec01c935700be0ecc57e8acb16c61b9c07f81ef1df5017e002822702660a6c01c93571f3610b4579404b82660a6a01cc00504a605ac01c8dc104d206ec97184e5075202ec0f4805f02be5c1422d82c48073094c01c80750096) (ReplayFast.packedGroup 6 0xe601081f30182070ca9480750356021c0098099012a00e40528043086e0f34026871908ea0614b53805b240201b40698341045201c48d081f880e35af4b5980b51ad101b601081f30026026406081c32a5201d4043869306564a3411680030b6e28d40388049100235b202dc0210026026406081c32a5206ac3498a2702ca19c40248223043e35b40698ec9251901360d580130d26042c38f811f21e24b42021c021014a004c06081c301320254243816d0d4e16b422e8d6905f600a41aa896702a100e60108013013203040e183971ad20a0c052401783e642e2009c0c10042070c04180130216005c19592c50726098411f88c100b60ab4a2981ab007216b4036804d008501b601080c6809b00840418017258a06ac01c85ad00260cac0e1810b00ea02ec130823f11820ab4a29839300b639ac38e80a5028611740268864802f06ac01081c3002e0e4c00980390b5a01b40468043006a031e088809c811b00840f9801700da00e42d6801300ea070c05d839301061c7405281430336116c1eb92b110a2186409182b50456088418f406d8042004c0e18261072604c201cc0210026070c13083930262008400981c304c20e4c01e8035270e0274023818a806b01b403780dc802f00840f9810b0026020c05d81c3035600d42b7878b02f2005ca1781d70086031438e915b2e1a048a00bc0210026042c01a878b02f206ac0e1866b2c6a005c0c44035804207cc00981ab0176070c01a81a91aca06f48a7802102f2064406280070112055201ac0210106042c0d581bf047e00d40638039010a4014829808d056e08bc82b4039a6b25ccc01c8e8b20c60af483a40c783e600840858083006a06fc00981ab038606cc0798131011b412482983bb1cf5004e010808300262972041c1f30356042c05d80750026029406d808316da04d4066408381b602dc085801d0026020c0638b30810707cc0d5808d014a020c06d80bb00ea049c09ac4e522c64ac42cf95a503d5049e068840d02e1036e010810b011a00740d5801301b604d411f80cd07663f540938ea4819b008400e823f0b9a029406681c2811b00840e181ab0216004c052801d011a036c09a823f0b9a04fc1d980cd96720c1c4ae889528d2276c8cd875f019a0cacb128afc827f00840df81ab02d6395c4c58fc8826b00840e181791d2a06c413640db814a2cc45b6837b1ae2424c585824515b90236085801d002602dc0468b3116da031e1bd84971ae2424c1988b0b15ba0ee458f408d804207cc05281ab017601d4046817909ca458c958859f08b6083c428872b02bd023601081c30356042c0df823f011a03442068e7d1ce60ecc89c8b9926920fac68d8afc811b00840f981bf270e432c036806f037203441c9840d0f160334824404d83e6008402692b101c5018601092be806f07cc0ef86a702c1004e0108061006e004c0d580da80c300dc030806b83560872030c0a5004207cc01b80130d121a3c2798033229e4cec9da8019001a57e4030848723fe077cb8885b5018e03040d581c30ab2069c09a91211a4e4884115928d00d5018638e8012806f004c27996e7001a453c0108013006e05bc06081c30362034403081ab037e08fc1be871b0b1a0802030c1f3004200dc279801322f65b9cb7a80c1038606c403a820504d24efc344868f02b201ec74a8a4d0346018201bc0c109e6004c8bd96f5006e014622d86bb023d00de0f984f300265b9c0288269277e1a244288037011a0bac0ed872d0abe05d2046c03706560cec085802109e6004c8bd96e7040a5bd49df871d03560a34217823f019a04fa01bc021002621440e184f304d20234112834107260ad4194803702eb06ac01e408d83e600840e184f300265b9c046928d07260ad40dc8d752b9d023601084f300265b9c02896f504d205d42858f2b1c760d3c7964013804207cc279827b02fa004c9df8c651316011c8d983df013a4cbc2fe85ff018200640e1821b1a46037438183932d7a0d0494680d280270084279827b02fa071c99d96a7011a004c0d5823909fa07d411c40138356004a046c1ab011909ee021913909e6083c9df8234827b0d0409e41058b5e0412137c06f0549031627280c484db0acc1044173873205ca02ac0330d69007e00f805484c3054c153425d823a574a12dc6932601096608e94b084a71a4ca684247888e06d2084c197021104460888c048297052ca3f423d8222536a11bc0d1174908c6019908283d7054c0f5420982a60822102c6c52c8507ee088851a83a300cc26e41058b6204120e7c1ab1fa906ee72580d083070e9453d416b843a050e0108143036905560c18190827342c43dc87b7134a1d1c48f41378a36073c274960e826b4ed48a7807901b904c671f8b9901b90316062819b068d04ae0108a6481ff008408c40f7a8ae17a43fc409b8d622b52046cf1f1e32103c790407580424c9202cc04d03a1012e01081c2802f04ac01080c5032e014489c81c524a64ed48a797330cc25b9c31a81bd0116005c03c952909ca056445183cb25623a544a484c1258a03440aa801504563ecc1dd8fb0802b0084118801501fd012604c80950051009601080e72e2204740b58049129e1394011861723ce0fdc07b4021814a009402c81bb1576012c012805900422ccc085820502722ce2025c23d0d4e07ec0b5811d0f72)))) (q (q (ReplayFast.packedGroup 6 0x1c02a87cd0f92014400f839d00b601a4243816d0ff600bc96e818713ca4b14437406981be035c01482fb2a95016e00081d525a6037c06b860d1ad101560f980510356001c3d780550336010c986806925f2075436380df00b60bec8da4069820e01240eb405580a2001c8ff86c700d1014600383cf00a20154034c06900e34c34021405580aa11d400380330212010a028c021003e001c02a8475073a00cc02881090385014601083cf000e01c4309824303561f343e480550d7e16c439684eb13ca297c544825500a24bbc06a40718002008400381ab0f92015423a86bf00661bf496e91af0cce113c02893410232156c278810880db1f9c031c01f0042018a034d2f9290901560f98021079e001c00f805503fa1f9c031ca5d14ca0574529405b80524774054824a80ab0f441e781ab000e00cc3e480550c1e181c350927b0406035c014805b00860424ab284f080af008402b801e80b700040f98021003e001c1e7820301ae0f440d5839d006610dc951820700fa01fc52f8107036e0d7c2f680fd00af1bac092834c80ab000401080070f9a0f4402a86670dfa015c02d82dd00f233c408f405b8002015400383d10f9a199c37e824323ba0fe412a4057820e183405e4055800207cc00381ab0f9a1f241e887af00a2010c30681b10dfa4b742ad959d09e20fb40cd804880a3001c0d587cd07a21d8c8ee804903e600041f6959d0dfa090c687404d8042293a021c02100774bec00f4007803e00040108a63000e007201cc021269500de0108a5a804f07cc019816d023e16dc27581e4803f008452a80b90042299402980010042022c531801d1496296ca30895d2162070400bc021151d004e010811901e23c42008c0211495003e0108090801700040108a63149e29341bb973a800f427452d40018042001c085801d000208fc61a802114ca001c009810b003a0dec000823f0b9a029423181ab0e0a525441c87710eda224c44a90a50f8a37dc849813916d9001e0108007000208fc060810b0016079c1dc966712ba0b7a005c0a5001606ac06080131bee306c38a952e800f008400380c10216007452a81bb15a9001e01080c114aa030457680070182042c00580a5003a2b543628243001e03441858b1723962c0a007c02103e6090c00081ab0182004c349810b0722082c0529569012e111c0e183cd02d20432005c0c11671001e06880c115da0084000823f0b9606ac06080130d26042c0038c7d253a52a44de952b0d4e20d4639871f214a37dc3698d5f183a1efc1798c40800f02940d580c1002654ac6fb928280071174024400183e6008400384e50006000406080750026042c0e181b104120a841fb85192c6a1e2425791b10c1e59b2003c0210006000401d81ab010e004c42a80a500d2001c00783f7086e00dc0058487295e012435382d50e66259ca47400f8042004c0038099000200ec001885501a206ac12b855b00521d7c007810f0266042c0608289002e5572007c0210182070a003c02103e6003c000803b000602940348855018201d40d580130d26042c12e83ed0322001c12981e1079e0d0403d82110e3e092c2ce966305620a549e28029059a0542007c021014a000401d800300d2014442a81ab0182004c349810b04b61c3c5f9829d237a009c00340038002000c00f800f002202a401c8213014a07cc06080750356021c0d3805480730084000800302320004001801f0152004401c84eb014a004c349824b00aa1c64702403983e60004001801f036202a400880c100ea06ac04380130b6e155c3d883f700aa029200fc0210076045a008c021007602c408b4003800200ec10580030162004402180288023000c1058391000206ac0099441030231d41278df702d1000e0f9820b0356021c009804d0022007c51a83f70006539401c404d84160e4401d80430052092414c8719000202a412580a4808706ac0098693001e02640c89165046900ee0d580130d260fe40b14039806e0292000c021018206ac00986930216070ca94803919ba034400083ed0322001c1a0804d05de0a2416d805b2362018c38f86d3026617443e2801792ba2594858889d0182060a000c02103e6004c06081c303561a4c01c8cdd01a254a403a80870216010c00080e701c6594c056803b072e005c0268e0f06a6168c36985b7251a1d6c272854d027a07dc87b80fb136231aa01dc02103e600e40d580130d26337400080e3015a010c21b80c103860344a948075010e042c01d84e5035216dc8788bb5148500ee08583e12c8e0aa2000c0210026025402184370182070c0d586930072337406895290a4e042c02b83cd08fe0a2438f829d21e2598c7bc81b302fe0bec94281cd2d6e47740558105057600040fb812b007603d45d9909317dd00ee0d580130d261c1476c8ee31db63aec770864b04f1000611480130d260004036803b0432004c38280ef0c9a193c7cb406d8356004c3498f231e2e3ca478f8f211e3618a40e440438042004c06081c30d2600e4a948087021609640528057006e11e422d87030e3d00e601080c1038600e4a9481ab0182004c34983ed0322001c1a0804300b608d4044801705dd016e16d82d903124f1a026c1ab072e005c6b4808925e1010e0f980130d2606ac0c8825d018201d4085825300a207841e7807b03b21c7c12587912cc5) (q (ReplayFast.packedGroup 6 0x6ac003801f073a00640ef80630f0652bc0c381c2803307cc01081ab003e0e7403a8007000600240f180b7001a075c0c88a4d0f5e00cc35386310e2e27dc168804c8013008400681ab000e007c1ce80090032121c0b686a7038600ac3c18187295d00ae010801f073a4b1410b40198042007c0018007073a0104007845d01c1003e0f9802100ea1ebc01985b70a96070c0978cf68013000401081ab000a007c0068007000629342238019016e002435391150c6217a44fb82270d4a0132004c1f323fe08c42aa8009103500360f980010042000c003800503560034007844700160e64ace80190082002411386a5222a0a4a00cc487027605b2005c0030016007a007c001004200340d580050006059c21e93650bd2072a006c021000a06ac00181e32e225302002c1ab000e00340078015000a00b4b99808e802b008400084e502f2032a007c1ab001a007c1ce8007008600040f983d70736040c01581c4801b000400a800f0356003413983ed0042000400c80150006293453186b101ee00c200cc001002a003c0d5800d04e6064200ac0210002003c006800303560054039898b2196044c02f9548802b0004010800d001e00540d58273036a264402383df25a6072a00ac021001e06ac003800d04ca4cec2ad8015008e0274997820d1025003e006800f003200840d58007000a011c9ac8a5f013a001c0d58d4b0f9202ca00cc021000206ac003800f000a011c1ef899104d2297c53192d300721c1a002c1f300024d640e3810300020e6c002400f8356003c0ba80810059003eb99803c801b06ac0068e3f007a00040068e3f001e0854010896a801f00840068e3f001e25ac0e3400f80020084003815701d63082006c021000e06ac006800f00de02749c38047046600560008214801f06ac003800d0002000c0d583d3011e02fc9df96f50cc617a400a400d880a01f49da9333193e4c340e280212bd9000e0f98021001a000c0038019001e007c1ce80350076327c017933b00e64fbcb5387cf013a4b6496280452d7a21ba017c001006a06ac001802f003100ee00c800300d500d600c800f000602040068007193e003c031400d8002001c0018019001e1f34999800d006a0f7c06792d2806b000400c81ab00064ccc039802f835a064200cc0010006001c00f839d003209c40ab930d009500660d583ed000e000c00c8047003e0e7401540198006071a007c1f30002000c00381ab0032003c0af973302060d2c1ab802f045e08ac1358d2708fe075a017c00103e6001c001800f0032055c98680eb0356057cb99802114be06ac00f839d258a063c0e9400f83e6008400f839d0356001c0018019005e00d41f691391732041c0c69349072a0e6400790ad11264b141d3400f8002008452f81ab14c6003c0ce8a7c806b00040108a5f0356298c9ac81c707ae46cc042809f051603a4553402f83e600840d48d65266600ba00cc1f30006001c3d781ab003e0e7400c872b004600d43bf924325ce00ac0f840358006008ca0c81c707ae001c0d5801f073a00ac1f64023800209c200cc0010006001c0d582710f961f240fe801907ae0f543fb80228057008479d81c2804700841f6932f1e7644bc078805c803307cc0ca818d048d000e0f980070356007c1ce8003079a006401580230f964264ace91510f1a139c0fd40238042000c1e681ab000e007c1ce8023049a07ec36384e70ff600be98681c28047001c0388001004206ac00183cd003200d400f839d000e00ac52f87cd0476099c121861309ce09540a580231a9a31fc0bd402b805600ba01ac5fd0c664d92017c1f3072a0f340fe87cf1b6e1f9c3c09099248618cc126402b8042000403a83cd0f5e00cc0e181070046111c13390cf026e08bc31982fc803300840018007003e0e7400c81dd03850066010801f073a070c01081f30002007c1ce800700064b148d894bd0b521ebc0d5807522c613940cd83cd09e609442318a63034a0e6c00c80350f9200bc02d8d65145e01a406c806104de013c3aa802b25ba09dc01d8e61007e391201dc03b1d563b940508101102e090201dc03f078e3b1474d88a101424bdc080403589ca4c3497c823d0c6620aa00cc4e5014e05145138a0701f2320c4154003800e00d40018c9f00c5000e00181f3000e00d40fe81d500d9000e0f9802114be00d400180190332001c3d781ab003e0e7401d860909de36dc89692b1048e075c1178039258a3eca01dc1f30042007c003803503fa000c0cc839d03561ebc01d92b103fe02bc0e1403b83e6008452f803503fa001c00f839d00a217f43f3803b07320e6c02b80fc807707cc01a80070f9e567401d405183b2490c1e791fe807700840d59099270a072a01ac021000600640d580070f5e007c1ce87c90f9a00d401d805514be3b2c05981f300323b2c0cc803300a1015601081ec80a30534a6a92b103fe091a01dc1f30042001c3d7800303561f243e68035003e0e740ea87530406184cace86672cd6111c01d859d0aaa297c0288a8901aa051401c8a9f1e6d01460288bf9230501460108cf7038500ee0f980210332001c3d781ab006611d46778a35029205340a78a5f01aa098c9728a88806b000496e96592a621b42001c0210076001c0d580550f9a014403c810703ae00d400180df1549000e001816c80f3000401081ab032e) (ReplayFast.packedGroup 5 0x10241d9803d193a0034049806716622c7c34c833106ea00e46b888d90d4e5c8456e8b0b0e7202dc8c14001817200240458ac1001a007436c8053000204742b08003053e01e2001c00d00a6000408e804f1fb500060048007014a003402980010066022c00980b907622b0400e800300324bd47ea8ac302b61e744ae90ea802700240038033011600340298ac100260174031829f09ca02e4561801d08121b640d74013800e00240458ac1001a03a402780010172007436c90c907822acc3539113002e004a019c08b006600fc0228053076201040eb83ed00460134b73403380120004052800d00a6022c97a802f15862accb268ab7014603fa000c009011602940068ac1003200042da8033158600d4b779354806b001c2d8800d00a603a402e8e00800300240458001158600ce05b825f000d0006052805325ea014c27280a50066017c000847700d500c6004804f00b608da00ac1530029002601a800d001200c203cc007009e03a40d5905a80ef1e547ee4031806201d656d802f001900c6018803480e7001c02784a4806b06940254031801a02e400e803500ed002e0068ad5013600c2003c00b0116001c59c406780ce57e40398bf923b213b4089407383ae453c0c8400796c6003405280070f5e002c0498b6d005e59345728b1300e600f403a83a52e72224c44a86a7019220dc22981a1016e047a03ac00b032e0ddc1ba8afd219e2c9a039c00b2c9a2c4c0178ae513922c9c1ba83a52e7249e444a86a70e7220dc0d0819f016e04b2003c00b0116001a038cbfd02e60d049468fb080df1ebc008406d810a156c01e402980da06441f6825d07a2152c0f08061005101b6037819280d707cc2374001800205da010c02100020392033c02102f9018e00081ac80c307cc0cd405f804205e202ec0010509016e01080010515015e00080be80070a1c00140558042019a027c3e9000501360f9815e808f0004969404580422072021c00125b9010600088be807f0084b43403d804208fa01dd08d000500e68498002806f0084a0d4035aaee000a018d29d000500be8e38002805b483c001402b83e61562012c0f50005007e09080028037008408b40198972000a00bc0010dfd004600087da801b0004061400b8002030c0258acb16c6002600180b902360072003cb3916c6427400e40058db21da400d4003814a04ac000802100220cac5318003000e001452686b100120f34006803700c6002c0a38a5d002e297caa18741007202dc0e84011800200845318003149a283400f400d80020084531801f000629346708010801306ac00280030012078c0068019004a52f200cc021001a))) (q (q (ReplayFast.packedGroup 4 0x24c5ad815d130a4bfc58e8b0906ee433c579400f832e0022002c007000a149c2b38055001e007400387671fbd003e0008527014a00340cb8093020e2d6c036802f03622b74312802500e22bd2002c009000a003400e930d0126003c02380430ea6001c03b8fde801f001c01e800f19ee000c052839b144e004c8b4802901124bc402440138002001c67b930d0da6003404980a5032e19cc389892b126242c444e80710016501cbab84cc801f000400180a5261a1ebc51381970362156ca57802b04ea0fdc1fc802700b201a40548037061a47fc007801b046a18c435240098002012a002c0010f7a0042001c0070356000c339806300460a7c0048021261a01b4006801d002600f40d48005081213344ac8b5a800b001c0098003053e008c004930d03560074006802100ae198c03190632082417c0028fa48027001c001829f0046002498681ab003a008408a4009800e0024001829f0046018c0d58031002606a401e83b320c641043b3876b03de2ea40758b908027002400381ab00622b0c2048fd4800700040258007000206ac0108003001a007407480730812004c598828f16b5004e00381ab0042003403983b3007a03a405281970176005402f81e908ee031473f806504da007c78040038006001c074800c8007001c00081ab20b6) (ReplayFast.packedGroup 2 0x5740178ad28027004c006401580120004006806f001e006401e8107000a0e6c3e48093002a06c42c940158012001c2e5875f001a03740b7802d002a44bc0948af4802b001c0068141002700bc56e400f801e01d2002c1ab001a004c00c8005039d004e000807500de0044007c0010012001c007800d165e)) (q (ReplayFast.packedGroup 1 0x4004806f000a0034001839b0f92024c0078019002a1e0c3bf8779000e07f497c805103aa018405b80df1ad203b401d40078002001c006800b0026) (ReplayFast.packedGroup 0 0x2940d580010022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41839 : (runProg 6 (evenMask 217) (s41839,get4 s41839 0) p41839).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h24 h62 h64 h76 h78 h80 h84 h88 h103 h104 h124 h126 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u14 Z1510 14) 29) 62)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u14 Z2339 14) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s41839 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3337,Z7698,(R u1 Z3 1)⟩,⟨Z955,Z4442,Z955,Z955⟩,⟨(R Z1814 u103 103),(R (R Z5563 u103 103) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2508 113),(R Z6606 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z139,Z3575,Z139,Z139⟩,⟨(R Z1170 u24 24),Z4829,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1970,(R Z5761 u103 103),Z1970,Z1970⟩,⟨(R Z2652 u20 20),(R Z6858 u104 104),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z321,Z3762,Z321,Z321⟩,⟨Z1380,(R (R Z4979 u12 12) u76 76),Z1380,Z1380⟩,⟨(R Z2157 u46 46),Z6074,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z2838 u103 103),(R Z7146 u104 104),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z554,(R (R Z4061 u12 12) u76 76),Z554,Z554⟩,⟨(R u29 Z1566 29),(R (R Z5053 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2268 u12 12),(R Z6418 u104 104),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3043,(R (R (R Z7504 u24 24) u88 88) u104 104),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3397,Z7723,(R u65 Z29 65)⟩,⟨(R u84 Z1019 84),Z4566,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1831,Z5610,Z1831,Z1831⟩,⟨(R u49 Z2525 49),Z6690,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3632,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1200,(R Z4873 u124 124),Z1200,Z1200⟩,⟨Z2000,(R Z5795 u103 103),Z2000,Z2000⟩,⟨(R u113 Z2719 113),(R (R Z6973 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z354,Z3820,Z354,Z354⟩,⟨Z1408,(R (R Z4996 u12 12) u76 76),Z1408,Z1408⟩,⟨Z2186,Z6172,Z2186,Z2186⟩,⟨Z2893,(R (R Z7232 u24 24) u88 88),Z2893,Z2893⟩⟩,⟨⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R (R Z4082 u12 12) u76 76),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R (R (R Z1628 u24 24) u30 30) u64 64),Z5284,(R (R (R Z1628 u24 24) u30 30) u64 64),(R (R (R Z1628 u24 24) u30 30) u64 64)⟩,⟨(R u109 Z2316 109),(R (R (R Z6462 u24 24) u88 88) u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3067,Z7592,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3462,(R Z7769 u104 104),(R u65 Z62 65)⟩,⟨Z1065,(R Z4682 u124 124),Z1065,Z1065⟩,⟨Z1859,(R Z5660 u124 124),Z1859,Z1859⟩,⟨(R u113 Z2557 113),Z6774,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u14 Z258 14),Z3675,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1322,(R (R (R Z4929 u12 12) u76 76) u103 103),Z1322,Z1322⟩,⟨Z2044,Z5859,Z2044,Z2044⟩,⟨Z2772,Z7082,Z2772,Z2772⟩⟩,⟨⟨(R u1 Z420 1),Z3860,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5014 u12 12) u76 76),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2222,(R (R Z6248 u24 24) u88 88),Z2222,Z2222⟩,⟨(R u62 Z2958 62),Z7318,(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R u80 Z823 80),(R (R Z4098 u12 12) u76 76),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5459,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2382,(R Z6502 u104 104),Z2382,Z2382⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7648 u24 24) u88 88),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3506,(R Z7800 u104 104),(R u1 Z99 1)⟩,⟨Z1127,(R (R Z4746 u12 12) u76 76),Z1127,Z1127⟩,⟨(R Z1920 u103 103),Z5694,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2604 113),Z6829,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3722,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1351,(R (R Z4961 u12 12) u76 76),Z1351,Z1351⟩,⟨(R u45 Z2096 45),Z6020,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2802,(R (R Z7115 u24 24) u88 88),Z2802,Z2802⟩⟩,⟨⟨Z495,Z3884,Z495,Z495⟩,⟨(R u93 Z1495 93),(R (R (R Z5032 u12 12) u76 76) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2242,Z6352,Z2242,Z2242⟩,⟨Z3000,Z7364,Z3000,Z3000⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z4119 u12 12) u76 76),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1763,Z5509,Z1763,Z1763⟩,⟨(R u109 Z2424 109),Z6560,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u128 (R Z3315 u124 124) 128),(R (R Z7667 u24 24) u88 88),(R u128 (R Z3315 u124 124) 128),(R u128 (R Z3315 u124 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3352,(R Z7706 u104 104),(R u1 Z11 1)⟩,⟨Z962,Z4475,Z962,Z962⟩,⟨Z1819,Z5573,Z1819,Z1819⟩,⟨(R u113 Z2512 113),(R Z6618 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3589,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1186,(R Z4835 u124 124),Z1186,Z1186⟩,⟨(R Z1974 u104 104),(R Z5767 u103 103),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u84 Z2661 84),Z6864,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z331,Z3767,Z331,Z331⟩,⟨Z1384,(R (R (R Z4983 u12 12) u76 76) u103 103),Z1384,Z1384⟩,⟨Z2171,Z6104,Z2171,Z2171⟩,⟨Z2843,(R Z7150 u104 104),Z2843,Z2843⟩⟩,⟨⟨Z558,(R (R Z4066 u12 12) u76 76),Z558,Z558⟩,⟨(R u93 Z1580 93),(R Z5232 u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2279,Z6426,Z2279,Z2279⟩,⟨(R Z3047 u124 124),(R (R Z7508 u24 24) u88 88),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3417,(R Z7741 u104 104),(R u65 Z34 65)⟩,⟨(R u84 Z1029 84),(R Z4580 u124 124),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1835,Z5616,Z1835,Z1835⟩,⟨(R u49 Z2529 49),Z6704,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3639,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1267 29),(R Z4882 u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2032,(R (R Z5820 u103 103) u124 124),Z2032,Z2032⟩,⟨(R u62 Z2736 62),(R (R Z6980 u24 24) u88 88),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R Z375 u16 16),Z3826,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1412,(R (R Z5001 u12 12) u76 76),Z1412,Z1412⟩,⟨Z2192,(R (R Z6188 u24 24) u88 88),Z2192,Z2192⟩,⟨(R Z2916 u61 61),(R (R Z7236 u24 24) u88 88),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z4086 u12 12) u76 76),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u80 Z1638 80),(R Z5291 u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2320 109),(R (R Z6470 u24 24) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3075 u64 64),Z7612,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3467,(R Z7774 u104 104),(R u65 Z66 65)⟩,⟨(R u93 Z1082 93),(R Z4728 u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1866 u104 104),Z5665,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u49 Z2576 49),(R (R Z6806 u24 24) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u14 Z264 14),Z3684,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R Z1330 u30 30),(R (R Z4933 u12 12) u76 76),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2048,(R (R Z5984 u24 24) u88 88),Z2048,Z2048⟩,⟨(R Z2781 u126 126),Z7086,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u65 Z441 65),Z3868,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61),(R (R (R Z5018 u12 12) u76 76) u124 124),(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61)⟩,⟨Z2229,Z6260,Z2229,Z2229⟩,⟨(R u62 Z2964 62),(R (R Z7333 u24 24) u88 88),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R (R Z4103 u12 12) u76 76),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨Z1735,Z5466,Z1735,Z1735⟩,⟨(R u45 Z2386 45),Z6524,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u128 Z3242 128),(R (R Z7653 u24 24) u88 88),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3525,(R Z7805 u104 104),(R u1 Z103 1)⟩,⟨Z1140,Z4770,Z1140,Z1140⟩,⟨Z1937,Z5701,Z1937,Z1937⟩,⟨(R u113 Z2614 113),(R Z6840 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3730,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1356,(R (R Z4966 u12 12) u76 76),Z1356,Z1356⟩,⟨(R u109 Z2116 109),Z6036,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2810,(R Z7120 u104 104),Z2810,Z2810⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z3974 u12 12) u76 76),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u93 Z1499 93),(R (R Z5037 u12 12) u76 76),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2247,Z6364,Z2247,Z2247⟩,⟨Z3006,(R Z7375 u104 104),Z3006,Z3006⟩⟩,⟨⟨(R u84 Z921 84),Z4219,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1782,Z5527,Z1782,Z1782⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6574,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3319,(R (R Z7671 u24 24) u88 88),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,(R Z7710 u104 104),(R u65 Z21 65)⟩,⟨(R u84 Z970 84),Z4498,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1823,Z5588,Z1823,Z1823⟩,⟨(R u113 Z2516 113),Z6630,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3613,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1192,Z4848,Z1192,Z1192⟩,⟨Z1983,Z5778,Z1983,Z1983⟩,⟨(R u84 Z2670 84),Z6874,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z343,Z3793,Z343,Z343⟩,⟨Z1396,(R (R Z4987 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2178,Z6118,Z2178,Z2178⟩,⟨(R (R Z2864 u24 24) u64 64),Z7159,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4071 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1590 93),(R Z5250 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6442,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3051,Z7529,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3427,(R Z7745 u104 104),(R u1 Z38 1)⟩,⟨(R (R u84 Z1036 84) u88 88),(R Z4592 u103 103),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1841,(R Z5628 u103 103),Z1841,Z1841⟩,⟨(R u113 Z2549 113),Z6726,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3645,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1287 93),(R Z4902 u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2036,(R (R Z5829 u103 103) u124 124),Z2036,Z2036⟩,⟨(R u62 Z2749 62),(R Z7009 u104 104),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u80 Z381 80),Z3832,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1420,(R (R Z5005 u12 12) u76 76),Z1420,Z1420⟩,⟨Z2204,Z6208,Z2204,Z2204⟩,⟨(R u113 Z2933 113),Z7252,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z755 80),(R (R (R Z4090 u12 12) u76 76) u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5427,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u109 Z2324 109),(R (R Z6478 u24 24) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7635 u24 24) u88 88) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3493,Z7779,(R u65 Z70 65)⟩,⟨Z1095,(R (R Z4738 u12 12) u76 76),Z1095,Z1095⟩,⟨(R Z1870 u104 104),(R Z5669 u124 124),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u49 Z2586 49),(R (R Z6819 u24 24) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z270,Z3696,Z270,Z270⟩,⟨Z1343,(R (R Z4953 u12 12) u76 76),Z1343,Z1343⟩,⟨Z2052,Z5996,Z2052,Z2052⟩,⟨(R Z2786 u126 126),Z7093,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z455,Z3876,Z455,Z455⟩,⟨(R u93 Z1487 93),(R (R Z5023 u12 12) u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2233,Z6268,Z2233,Z2233⟩,⟨Z2992,(R (R Z7338 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4107 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1751,Z5472,Z1751,Z1751⟩,⟨(R u45 Z2396 45),Z6536,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u128 Z3298 128),(R (R Z7657 u24 24) u88 88),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3536,Z7819,(R u65 Z117 65)⟩,⟨(R Z1145 u88 88),Z4774,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1946 u46 46),(R Z5714 u124 124),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2626,Z6844,Z2626,Z2626⟩⟩,⟨⟨Z308,Z3737,Z308,Z308⟩,⟨Z1360,(R (R Z4970 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2133,Z6050,Z2133,Z2133⟩,⟨Z2820,Z7131,Z2820,Z2820⟩⟩,⟨⟨Z524,Z4009,Z524,Z524⟩,⟨(R (R Z1552 u78 78) u126 126),(R (R Z5042 u12 12) u76 76),(R (R Z1552 u78 78) u126 126),(R (R Z1552 u78 78) u126 126)⟩,⟨Z2254,Z6392,Z2254,Z2254⟩,⟨Z3016,Z7395,Z3016,Z3016⟩⟩,⟨⟨(R u84 Z925 84),Z4322,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1788,Z5541,Z1788,Z1788⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6584,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3324,(R (R Z7676 u24 24) u88 88),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3385,Z7718,(R u65 Z25 65)⟩,⟨Z980,Z4512,Z980,Z980⟩,⟨Z1827,Z5598,Z1827,Z1827⟩,⟨(R u113 Z2521 113),Z6648,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3617,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1196 u88 88),(R Z4865 u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1993,Z5785,Z1993,Z1993⟩,⟨(R u49 Z2693 49),(R (R Z6947 u24 24) u88 88),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z350 u103 103),Z3800,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1403,(R (R Z4992 u12 12) u76 76),Z1403,Z1403⟩,⟨Z2182,Z6136,Z2182,Z2182⟩,⟨(R u128 Z2868 128),(R (R Z7228 u24 24) u88 88),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4077 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1594 93),(R Z5269 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R Z6454 u24 24) u88 88),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩,⟨Z3060,(R (R (R Z7570 u24 24) u88 88) u104 104),Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3455,Z7751,(R u1 Z42 1)⟩,⟨(R (R u84 Z1041 84) u88 88),(R Z4626 u103 103),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1852,Z5637,Z1852,Z1852⟩,⟨(R u113 Z2553 113),Z6746,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u14 Z249 14),Z3652,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1304,(R (R Z4925 u12 12) u76 76),Z1304,Z1304⟩,⟨Z2040,Z5849,Z2040,Z2040⟩,⟨Z2757,Z7039,Z2757,Z2757⟩⟩,⟨⟨Z406,Z3849,Z406,Z406⟩,⟨Z1440,(R (R (R Z5009 u12 12) u76 76) u124 124),Z1440,Z1440⟩,⟨Z2212,Z6240,Z2212,Z2212⟩,⟨Z2946,Z7290,Z2946,Z2946⟩⟩,⟨⟨Z776,(R (R Z4094 u12 12) u76 76),Z776,Z776⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5439,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2356 109),(R (R Z6486 u24 24) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R (R Z7643 u24 24) u88 88),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3500,Z7794,(R u1 Z89 1)⟩,⟨Z1114,(R (R Z4742 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1894,(R (R Z5684 u103 103) u124 124),Z1894,Z1894⟩,⟨(R u49 Z2590 49),(R (R Z6823 u24 24) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z285,Z3715,Z285,Z285⟩,⟨Z1347,(R (R Z4957 u12 12) u76 76),Z1347,Z1347⟩,⟨Z2056,Z6004,Z2056,Z2056⟩,⟨Z2795,(R (R Z7111 u24 24) u88 88),Z2795,Z2795⟩⟩,⟨⟨(R u14 Z476 14),Z3880,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1491 93),(R (R Z5028 u12 12) u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2238,Z6284,Z2238,Z2238⟩,⟨(R Z2996 u124 124),Z7351,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4111 u12 12) u76 76) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1759,(R (R Z5485 u103 103) u124 124),Z1759,Z1759⟩,⟨(R u109 Z2411 109),Z6544,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u128 (R (R Z3311 u124 124) u126 126) 128),(R (R (R Z7662 u24 24) u88 88) u104 104),(R u128 (R (R Z3311 u124 124) u126 126) 128),(R u128 (R (R Z3311 u124 124) u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3566,Z7830,(R u65 Z127 65)⟩,⟨Z1161,Z4813,Z1161,Z1161⟩,⟨Z1960,(R Z5735 u124 124),Z1960,Z1960⟩,⟨Z2645,Z6851,Z2645,Z2645⟩⟩,⟨⟨Z315,Z3756,Z315,Z315⟩,⟨Z1370,(R (R Z4974 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2150,Z6064,Z2150,Z2150⟩,⟨(R Z2834 u103 103),Z7139,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z531,Z4026,Z531,Z531⟩,⟨(R u29 Z1556 29),(R (R Z5047 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2264 u12 12),Z6408,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3037,Z7499,Z3037,Z3037⟩⟩,⟨⟨Z934,Z4366,Z934,Z934⟩,⟨Z1800,Z5550,Z1800,Z1800⟩,⟨(R u49 Z2496 49),Z6594,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3328,(R (R Z7683 u24 24) u88 88),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3339,Z7701,(R u1 Z7 1)⟩,⟨(R Z958 u20 20),Z4446,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1815,Z5567,Z1815,Z1815⟩,⟨(R u113 Z2509 113),(R Z6608 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z141,Z3578,Z141,Z141⟩,⟨(R Z1171 u24 24),(R Z4830 u103 103),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z1971 u104 104),(R Z5762 u103 103),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2653 u20 20),(R Z6859 u104 104),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z323,Z3763,Z323,Z323⟩,⟨Z1381,(R (R Z4980 u12 12) u76 76),Z1381,Z1381⟩,⟨(R Z2159 u46 46),Z6078,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z2839 u103 103),(R Z7147 u104 104),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z555,(R (R Z4062 u12 12) u76 76),Z555,Z555⟩,⟨(R u29 Z1567 29),(R (R (R Z5055 u12 12) u76 76) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2269,(R Z6420 u104 104),Z2269,Z2269⟩,⟨Z3044,(R (R Z7505 u24 24) u88 88),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3399,Z7730,(R u65 Z30 65)⟩,⟨(R u84 Z1023 84),Z4568,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1832,Z5611,Z1832,Z1832⟩,⟨(R u49 Z2526 49),Z6694,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3633,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1254,Z4875,Z1254,Z1254⟩,⟨Z2001,(R Z5811 u124 124),Z2001,Z2001⟩,⟨(R u113 Z2720 113),(R (R (R Z6974 u24 24) u88 88) u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z357,Z3823,Z357,Z357⟩,⟨Z1409,(R (R Z4997 u12 12) u76 76),Z1409,Z1409⟩,⟨Z2187,Z6180,Z2187,Z2187⟩,⟨(R u49 Z2895 49),(R (R Z7233 u24 24) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),(R (R Z4083 u12 12) u76 76),(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46)⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),(R Z5286 u103 103),(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2317 109),(R (R (R Z6464 u24 24) u88 88) u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3068,Z7603,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3463,(R Z7770 u104 104),(R u65 Z63 65)⟩,⟨(R u93 Z1070 93),(R Z4684 u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1860,Z5662,Z1860,Z1860⟩,⟨(R u113 Z2558 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u14 Z261 14),Z3677,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1323,(R (R Z4930 u12 12) u76 76),Z1323,Z1323⟩,⟨Z2045,(R Z5867 u124 124),Z2045,Z2045⟩,⟨Z2773,(R (R Z7083 u24 24) u88 88),Z2773,Z2773⟩⟩,⟨⟨(R u1 Z421 1),Z3861,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u29 Z1473 29),(R (R Z5015 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2223,Z6252,Z2223,Z2223⟩,⟨(R u62 Z2959 62),(R (R Z7320 u24 24) u88 88),(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨(R u80 (R (R Z824 u76 76) u78 78) 80),(R (R Z4099 u12 12) u76 76),(R u80 (R (R Z824 u76 76) u78 78) 80),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,⟨Z1712,Z5460,Z1712,Z1712⟩,⟨(R u45 Z2383 45),(R Z6504 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7649 u24 24) u88 88),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3517,(R Z7801 u104 104),(R u1 Z100 1)⟩,⟨Z1128,(R (R Z4747 u12 12) u76 76),Z1128,Z1128⟩,⟨Z1924,(R Z5695 u124 124),Z1924,Z1924⟩,⟨(R u113 Z2605 113),(R Z6831 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3725,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1353,(R (R Z4962 u12 12) u76 76),Z1353,Z1353⟩,⟨Z2107,Z6024,Z2107,Z2107⟩,⟨Z2804,(R (R Z7116 u24 24) u88 88),Z2804,Z2804⟩⟩,⟨⟨Z505,Z3885,Z505,Z505⟩,⟨(R u93 Z1496 93),(R (R (R (R Z5033 u12 12) u76 76) u103 103) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2243,(R (R Z6354 u24 24) u88 88),Z2243,Z2243⟩,⟨Z3002,Z7367,Z3002,Z3002⟩⟩,⟨⟨(R Z906 u20 20),Z4198,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1765,(R Z5518 u124 124),Z1765,Z1765⟩,⟨Z2435,Z6564,Z2435,Z2435⟩,⟨(R u128 (R (R Z3316 u124 124) u126 126) 128),(R (R Z7668 u24 24) u88 88),(R u128 (R (R Z3316 u124 124) u126 126) 128),(R u128 (R (R Z3316 u124 124) u126 126) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3353,(R Z7707 u104 104),(R u1 Z18 1)⟩,⟨(R u84 Z967 84),Z4476,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1820,Z5576,Z1820,Z1820⟩,⟨(R u113 Z2513 113),(R Z6620 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3591,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1187,Z4839,Z1187,Z1187⟩,⟨Z1975,Z5774,Z1975,Z1975⟩,⟨(R u84 Z2664 84),Z6867,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z332,Z3769,Z332,Z332⟩,⟨Z1385,(R (R Z4984 u12 12) u76 76),Z1385,Z1385⟩,⟨Z2175,Z6106,Z2175,Z2175⟩,⟨Z2846,Z7152,Z2846,Z2846⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4067 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1581 93),Z5237,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6434,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R Z3048 u124 124),(R (R Z7509 u24 24) u88 88),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3420,(R Z7742 u104 104),Z35⟩,⟨(R u84 Z1030 84),Z4586,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1836,(R Z5617 u103 103),Z1836,Z1836⟩,⟨(R u49 Z2530 49),(R (R Z6719 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3641,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1273 29),(R Z4886 u124 124),(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨Z2033,(R Z5824 u103 103),Z2033,Z2033⟩,⟨(R u62 Z2742 62),Z6982,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3827,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1413,(R (R Z5002 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2197,Z6192,Z2197,Z2197⟩,⟨(R u113 Z2921 113),Z7239,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4087 u12 12) u76 76),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5302,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u109 Z2321 109),(R (R Z6472 u24 24) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3077 u64 64),Z7613,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3488,Z7776,(R u65 Z67 65)⟩,⟨(R u93 Z1083 93),(R (R Z4734 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1867 u104 104),Z5666,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2577 49),Z6809,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u14 Z265 14),Z3689,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1335,(R (R (R Z4934 u12 12) u76 76) u124 124),Z1335,Z1335⟩,⟨Z2049,Z5988,Z2049,Z2049⟩,⟨(R Z2782 u126 126),Z7088,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u65 Z446 65),Z3873,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1484 93),(R (R Z5020 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2230,(R Z6262 u104 104),Z2230,Z2230⟩,⟨(R u62 Z2965 62),(R (R Z7334 u24 24) u88 88),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u80 (R (R Z829 u76 76) u78 78) 80),(R (R Z4104 u12 12) u76 76),(R u80 (R (R Z829 u76 76) u78 78) 80),(R u80 (R (R Z829 u76 76) u78 78) 80)⟩,⟨Z1736,Z5468,Z1736,Z1736⟩,⟨(R u45 Z2393 45),Z6526,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u128 Z3244 128),(R (R Z7654 u24 24) u88 88),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3528,(R Z7806 u104 104),(R u1 Z104 1)⟩,⟨(R Z1142 u88 88),Z4771,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1940,(R Z5706 u124 124),Z1940,Z1940⟩,⟨(R u113 Z2615 113),Z6841,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3732,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1357,(R (R Z4967 u12 12) u76 76),Z1357,Z1357⟩,⟨(R u109 Z2121 109),Z6038,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2815,Z7124,Z2815,Z2815⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z3975 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1527 93),(R (R Z5038 u12 12) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2248,Z6366,Z2248,Z2248⟩,⟨Z3009,Z7377,Z3009,Z3009⟩⟩,⟨⟨(R u84 Z922 84),(R Z4222 u103 103),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1783,(R Z5529 u124 124),Z1783,Z1783⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6576,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3320,(R (R Z7673 u24 24) u88 88),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3372,Z7712,(R u65 Z22 65)⟩,⟨(R u84 Z971 84),(R Z4502 u124 124),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1824,Z5589,Z1824,Z1824⟩,⟨(R u113 Z2517 113),Z6638,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z174,Z3614,Z174,Z174⟩,⟨Z1193,(R Z4860 u103 103),Z1193,Z1193⟩,⟨Z1984,(R Z5780 u124 124),Z1984,Z1984⟩,⟨(R u84 Z2673 84),Z6875,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z347,Z3794,Z347,Z347⟩,⟨Z1400,(R (R (R Z4988 u12 12) u76 76) u124 124),Z1400,Z1400⟩,⟨Z2179,(R (R Z6122 u24 24) u88 88),Z2179,Z2179⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7203 u24 24) u88 88),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4073 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1591 93),Z5253,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2302 45),Z6444,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3054,Z7546,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3430,(R Z7746 u104 104),(R u1 Z39 1)⟩,⟨(R (R u84 Z1037 84) u88 88),Z4602,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1846,(R (R Z5629 u103 103) u124 124),Z1846,Z1846⟩,⟨(R u113 Z2550 113),Z6729,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3647,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1292 93),(R (R Z4922 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2037,(R (R Z5832 u103 103) u124 124),Z2037,Z2037⟩,⟨Z2750,(R Z7010 u104 104),Z2750,Z2750⟩⟩,⟨⟨(R u80 Z384 80),Z3833,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1426,(R (R Z5006 u12 12) u76 76),Z1426,Z1426⟩,⟨Z2205,Z6220,Z2205,Z2205⟩,⟨(R u113 Z2934 113),Z7254,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z756 80),(R (R (R Z4091 u12 12) u76 76) u103 103),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5428 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2325 109),(R (R Z6480 u24 24) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7636 u24 24) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3495,Z7780,(R u65 Z71 65)⟩,⟨Z1101,(R (R Z4739 u12 12) u76 76),Z1101,Z1101⟩,⟨Z1871,Z5671,Z1871,Z1871⟩,⟨(R u49 Z2587 49),(R (R Z6820 u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z276,Z3704,Z276,Z276⟩,⟨Z1344,(R (R Z4954 u12 12) u76 76),Z1344,Z1344⟩,⟨Z2053,(R Z5998 u104 104),Z2053,Z2053⟩,⟨Z2787,(R (R Z7107 u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z459,Z3877,Z459,Z459⟩,⟨(R u93 Z1488 93),(R (R Z5024 u12 12) u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2235,Z6270,Z2235,Z2235⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7341 u24 24) u88 88),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4108 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1752,(R Z5482 u103 103),Z1752,Z1752⟩,⟨(R u45 Z2397 45),(R Z6538 u104 104),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u128 Z3299 128),(R (R Z7658 u24 24) u88 88),(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3540,Z7820,(R u65 Z118 65)⟩,⟨Z1146,(R Z4781 u124 124),Z1146,Z1146⟩,⟨(R Z1948 u46 46),(R Z5722 u124 124),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2628,(R Z6848 u104 104),Z2628,Z2628⟩⟩,⟨⟨Z309,Z3738,Z309,Z309⟩,⟨Z1364,(R (R (R Z4971 u12 12) u76 76) u103 103),Z1364,Z1364⟩,⟨Z2136,(R (R Z6054 u24 24) u88 88),Z2136,Z2136⟩,⟨Z2822,Z7132,Z2822,Z2822⟩⟩,⟨⟨Z525,Z4015,Z525,Z525⟩,⟨Z1553,(R (R Z5043 u12 12) u76 76),Z1553,Z1553⟩,⟨Z2256,Z6396,Z2256,Z2256⟩,⟨Z3017,(R (R Z7489 u24 24) u88 88),Z3017,Z3017⟩⟩,⟨⟨Z926,Z4334,Z926,Z926⟩,⟨Z1789,(R Z5543 u103 103),Z1789,Z1789⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6586,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨Z3325,(R (R Z7678 u24 24) u88 88),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3390,Z7719,(R u65 Z26 65)⟩,⟨Z988,Z4556,Z988,Z988⟩,⟨Z1828,Z5601,Z1828,Z1828⟩,⟨Z2522,Z6656,Z2522,Z2522⟩⟩,⟨⟨(R u84 Z186 84),Z3618,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1197 u88 88),Z4867,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1996,(R Z5787 u124 124),Z1996,Z1996⟩,⟨(R u113 Z2708 113),Z6948,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z351 u103 103),Z3810,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1404,(R (R Z4993 u12 12) u76 76),Z1404,Z1404⟩,⟨Z2183,(R Z6140 u104 104),Z2183,Z2183⟩,⟨(R u128 Z2871 128),(R (R Z7229 u24 24) u88 88),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4078 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1595 93),Z5270,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2313 109),(R (R Z6456 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3061,(R (R Z7571 u24 24) u88 88),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3456,Z7754,(R u1 Z43 1)⟩,⟨Z1042,(R Z4628 u103 103),Z1042,Z1042⟩,⟨Z1853,(R Z5644 u124 124),Z1853,Z1853⟩,⟨(R u113 Z2554 113),Z6753,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z251,Z3668,Z251,Z251⟩,⟨Z1307,(R (R Z4926 u12 12) u76 76),Z1307,Z1307⟩,⟨Z2041,(R Z5851 u124 124),Z2041,Z2041⟩,⟨Z2763,(R (R Z7041 u24 24) u88 88),Z2763,Z2763⟩⟩,⟨⟨(R u1 Z408 1),Z3854,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u84 Z1441 84),(R (R Z5011 u12 12) u76 76),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2214,Z6242,Z2214,Z2214⟩,⟨(R u62 Z2947 62),Z7307,(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨(R u80 Z811 80),(R (R Z4095 u12 12) u76 76),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5444,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2357 109),(R (R Z6488 u24 24) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R (R (R Z7644 u24 24) u88 88) u104 104),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3501,(R Z7797 u104 104),(R u1 Z90 1)⟩,⟨(R (R Z1116 u24 24) u30 30),(R (R (R Z4743 u12 12) u76 76) u103 103),(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,⟨(R u109 Z1905 109),(R Z5686 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2591 49),(R (R Z6824 u24 24) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z286,Z3716,Z286,Z286⟩,⟨Z1348,(R (R (R Z4958 u12 12) u76 76) u103 103),Z1348,Z1348⟩,⟨Z2083,Z6006,Z2083,Z2083⟩,⟨Z2796,(R (R Z7112 u24 24) u88 88),Z2796,Z2796⟩⟩,⟨⟨(R u14 Z477 14),Z3881,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u93 Z1492 93),(R (R (R Z5029 u12 12) u76 76) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2239,Z6286,Z2239,Z2239⟩,⟨(R Z2997 u126 126),(R Z7354 u104 104),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4112 u12 12) u76 76) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1760,Z5495,Z1760,Z1760⟩,⟨(R u109 Z2412 109),Z6546,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u128 (R (R Z3312 u124 124) u126 126) 128),(R (R (R Z7663 u24 24) u88 88) u104 104),(R u128 (R (R Z3312 u124 124) u126 126) 128),(R u128 (R (R Z3312 u124 124) u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3570,Z7840,(R u65 Z128 65)⟩,⟨Z1164,Z4814,Z1164,Z1164⟩,⟨Z1967,(R Z5744 u124 124),Z1967,Z1967⟩,⟨Z2649,Z6854,Z2649,Z2649⟩⟩,⟨⟨Z317,Z3758,Z317,Z317⟩,⟨Z1374,(R (R Z4975 u12 12) u76 76),Z1374,Z1374⟩,⟨Z2151,Z6066,Z2151,Z2151⟩,⟨Z2835,Z7141,Z2835,Z2835⟩⟩,⟨⟨(R Z536 u12 12),Z4046,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1557 29),(R (R (R Z5048 u12 12) u76 76) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2265 u12 12),Z6412,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3038,(R (R Z7501 u24 24) u88 88),Z3038,Z3038⟩⟩,⟨⟨Z936,Z4374,Z936,Z936⟩,⟨Z1811,(R Z5556 u124 124),Z1811,Z1811⟩,⟨(R u49 Z2505 49),Z6596,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3331,(R Z7689 u104 104),Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3341,Z7703,(R u1 Z8 1)⟩,⟨(R Z959 u20 20),(R Z4458 u124 124),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1817 u103 103),Z5568,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2510 113),(R Z6614 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z3579,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1172 u24 24),Z4831,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z1972 u104 104),(R Z5764 u103 103),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2654 u20 20),(R Z6861 u104 104),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z328,Z3764,Z328,Z328⟩,⟨Z1382,(R (R Z4981 u12 12) u76 76),Z1382,Z1382⟩,⟨Z2166,Z6094,Z2166,Z2166⟩,⟨Z2840,(R Z7148 u104 104),Z2840,Z2840⟩⟩,⟨⟨Z556,(R (R Z4063 u12 12) u76 76),Z556,Z556⟩,⟨(R u29 Z1568 29),Z5212,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2270,Z6422,Z2270,Z2270⟩,⟨Z3045,(R (R Z7506 u24 24) u88 88),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3412,(R Z7733 u104 104),(R u65 Z31 65)⟩,⟨(R u84 Z1024 84),Z4575,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1833,Z5612,Z1833,Z1833⟩,⟨(R u49 Z2527 49),Z6696,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3635,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u29 Z1255 29),(R Z4879 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2002,(R Z5818 u103 103),Z2002,Z2002⟩,⟨Z2731,(R (R Z6975 u24 24) u88 88),Z2731,Z2731⟩⟩,⟨⟨Z360,Z3824,Z360,Z360⟩,⟨Z1410,(R (R Z4998 u12 12) u76 76),Z1410,Z1410⟩,⟨Z2188,Z6184,Z2188,Z2188⟩,⟨(R u49 Z2902 49),(R (R Z7234 u24 24) u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z724,(R (R Z4084 u12 12) u76 76),Z724,Z724⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R Z5288 u103 103),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u109 Z2318 109),(R (R Z6466 u24 24) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3072,(R Z7605 u104 104),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3464,(R Z7771 u104 104),(R u65 Z64 65)⟩,⟨(R u93 Z1076 93),Z4690,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1864,Z5663,Z1864,Z1864⟩,⟨Z2574,Z6795,Z2574,Z2574⟩⟩,⟨⟨(R u14 Z262 14),Z3679,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1327,(R (R Z4931 u12 12) u76 76),Z1327,Z1327⟩,⟨Z2046,Z5980,Z2046,Z2046⟩,⟨Z2776,Z7084,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z434 65),Z3864,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1474 29),(R (R Z5016 u12 12) u76 76),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2224,Z6256,Z2224,Z2224⟩,⟨Z2962,Z7323,Z2962,Z2962⟩⟩,⟨⟨(R u80 (R (R Z825 u76 76) u78 78) 80),(R (R Z4101 u12 12) u76 76),(R u80 (R (R Z825 u76 76) u78 78) 80),(R u80 (R (R Z825 u76 76) u78 78) 80)⟩,⟨Z1733,(R Z5461 u124 124),Z1733,Z1733⟩,⟨(R u45 Z2384 45),Z6508,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7650 u24 24) u88 88),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3521,(R Z7803 u104 104),(R u1 Z101 1)⟩,⟨Z1138,(R (R (R Z4748 u12 12) u76 76) u124 124),Z1138,Z1138⟩,⟨Z1934,Z5697,Z1934,Z1934⟩,⟨(R u113 Z2612 113),Z6832,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z296,Z3726,Z296,Z296⟩,⟨Z1354,(R (R (R Z4963 u12 12) u76 76) u124 124),Z1354,Z1354⟩,⟨(R u109 Z2110 109),Z6030,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2805,Z7118,Z2805,Z2805⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3886,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1497 93),(R (R (R Z5035 u12 12) u76 76) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2244,(R (R Z6356 u24 24) u88 88),Z2244,Z2244⟩,⟨Z3004,(R Z7370 u104 104),Z3004,Z3004⟩⟩,⟨⟨(R Z907 u20 20),Z4214,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1770,Z5521,Z1770,Z1770⟩,⟨(R (R Z2456 u46 46) u64 64),(R Z6570 u104 104),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3317,(R (R Z7669 u24 24) u88 88),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3355,(R Z7708 u104 104),(R u65 Z19 65)⟩,⟨(R u84 Z968 84),Z4490,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1821,(R Z5578 u124 124),Z1821,Z1821⟩,⟨(R u113 Z2514 113),(R Z6622 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3594,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1190,Z4840,Z1190,Z1190⟩,⟨(R Z1976 u104 104),Z5775,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2666,Z6869,Z2666,Z2666⟩⟩,⟨⟨Z334,Z3773,Z334,Z334⟩,⟨Z1394,(R (R Z4985 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2176,Z6108,Z2176,Z2176⟩,⟨Z2852,Z7153,Z2852,Z2852⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4069 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1582 93),Z5248,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6436,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R Z3049 u124 124),(R (R Z7510 u24 24) u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3422,(R Z7743 u104 104),(R u1 Z36 1)⟩,⟨(R u84 Z1031 84),Z4588,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1837,Z5618,Z1837,Z1837⟩,⟨(R u49 Z2531 49),Z6721,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3642,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1281 93),(R Z4895 u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2034,(R (R Z5825 u103 103) u124 124),Z2034,Z2034⟩,⟨(R u62 Z2743 62),Z6986,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3829,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1414,(R (R Z5003 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2198,Z6200,Z2198,Z2198⟩,⟨(R u113 Z2927 113),(R Z7240 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4088 u12 12) u76 76),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u80 Z1644 80),(R Z5304 u124 124),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 Z2322 109),(R (R Z6474 u24 24) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3078 u64 64),(R (R Z7633 u24 24) u88 88),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3489,Z7777,(R u65 Z68 65)⟩,⟨(R u93 Z1088 93),(R (R Z4736 u12 12) u76 76),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1868,Z5667,Z1868,Z1868⟩,⟨(R u49 Z2578 49),Z6813,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z266,Z3690,Z266,Z266⟩,⟨Z1336,(R (R Z4936 u12 12) u76 76),Z1336,Z1336⟩,⟨Z2050,Z5990,Z2050,Z2050⟩,⟨Z2783,Z7091,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z447 65),Z3874,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1485 93),(R (R (R Z5021 u12 12) u76 76) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2231,(R Z6264 u104 104),Z2231,Z2231⟩,⟨Z2970,(R (R (R Z7335 u24 24) u88 88) u104 104),Z2970,Z2970⟩⟩,⟨⟨Z830,(R (R Z4105 u12 12) u76 76),Z830,Z830⟩,⟨Z1749,Z5469,Z1749,Z1749⟩,⟨(R u45 Z2394 45),Z6528,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u128 Z3246 128),(R (R Z7655 u24 24) u88 88),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3531,(R Z7808 u104 104),(R u65 Z115 65)⟩,⟨(R Z1143 u88 88),Z4772,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1943,Z5712,Z1943,Z1943⟩,⟨(R u113 Z2616 113),Z6842,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z300,Z3733,Z300,Z300⟩,⟨Z1358,(R (R Z4968 u12 12) u76 76),Z1358,Z1358⟩,⟨(R u109 Z2122 109),Z6040,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2817,Z7128,Z2817,Z2817⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z3982,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u93 Z1528 93),(R (R (R Z5039 u12 12) u76 76) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2250,Z6368,Z2250,Z2250⟩,⟨Z3011,Z7380,Z3011,Z3011⟩⟩,⟨⟨(R u84 Z923 84),(R Z4223 u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1786,Z5531,Z1786,Z1786⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6578,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3321,(R (R Z7674 u24 24) u88 88),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3375,Z7715,(R u65 Z23 65)⟩,⟨(R u84 Z972 84),(R Z4504 u124 124),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1825,(R Z5590 u103 103),Z1825,Z1825⟩,⟨(R u113 Z2518 113),Z6640,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3615,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1194,Z4862,Z1194,Z1194⟩,⟨Z1987,Z5782,Z1987,Z1987⟩,⟨(R Z2675 u124 124),(R (R Z6889 u24 24) u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z348 u103 103),Z3797,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1401,(R (R Z4990 u12 12) u76 76),Z1401,Z1401⟩,⟨Z2180,(R (R Z6124 u24 24) u88 88),Z2180,Z2180⟩,⟨(R (R Z2866 u24 24) u64 64),Z7212,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z564,(R (R Z4074 u12 12) u76 76),Z564,Z564⟩,⟨(R u93 Z1592 93),Z5257,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2303 45),(R (R Z6450 u24 24) u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3055,(R (R Z7567 u24 24) u88 88),Z3055,Z3055⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3451,Z7748,(R u1 Z40 1)⟩,⟨(R (R u84 Z1038 84) u88 88),Z4604,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1847,(R Z5631 u103 103),Z1847,Z1847⟩,⟨(R u113 Z2551 113),(R (R Z6736 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z244,Z3649,Z244,Z244⟩,⟨(R u93 Z1293 93),(R (R Z4923 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2038,(R (R Z5836 u103 103) u124 124),Z2038,Z2038⟩,⟨(R u62 Z2751 62),Z7017,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u80 Z390 80),Z3847,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R (R Z1437 u12 12) u20 20),(R (R Z5007 u12 12) u76 76),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨Z2209,Z6224,Z2209,Z2209⟩,⟨(R u113 Z2939 113),(R Z7267 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 Z758 80),(R (R (R Z4092 u12 12) u76 76) u103 103),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5434,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2326 109),(R (R Z6482 u24 24) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R Z7637 u24 24) u88 88),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3496,Z7783,Z87⟩,⟨Z1102,(R (R Z4740 u12 12) u76 76),Z1102,Z1102⟩,⟨(R u45 Z1873 45),(R Z5672 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2588 49),(R (R (R Z6821 u24 24) u88 88) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z277,Z3706,Z277,Z277⟩,⟨Z1345,(R (R Z4955 u12 12) u76 76),Z1345,Z1345⟩,⟨Z2054,(R Z6000 u104 104),Z2054,Z2054⟩,⟨Z2791,(R (R Z7108 u24 24) u88 88),Z2791,Z2791⟩⟩,⟨⟨(R u14 Z465 14),Z3878,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1489 93),(R (R Z5025 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2236,Z6278,Z2236,Z2236⟩,⟨(R (R Z2994 u124 124) u126 126),Z7344,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4109 u12 12) u76 76) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1755,(R Z5483 u103 103),Z1755,Z1755⟩,⟨(R u45 Z2398 45),(R Z6540 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u128 Z3300 128),(R (R (R Z7660 u24 24) u88 88) u104 104),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3542,Z7821,(R u65 Z125 65)⟩,⟨(R Z1147 u88 88),Z4783,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1956,(R Z5731 u103 103),Z1956,Z1956⟩,⟨Z2633,Z6849,Z2633,Z2633⟩⟩,⟨⟨Z310,Z3739,Z310,Z310⟩,⟨Z1368,(R (R Z4972 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2145,(R (R Z6056 u24 24) u88 88),Z2145,Z2145⟩,⟨Z2828,(R Z7137 u104 104),Z2828,Z2828⟩⟩,⟨⟨Z529,Z4016,Z529,Z529⟩,⟨(R u29 Z1554 29),(R (R (R Z5044 u12 12) u76 76) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2259,(R (R Z6402 u24 24) u88 88),Z2259,Z2259⟩,⟨Z3018,Z7494,Z3018,Z3018⟩⟩,⟨⟨Z927,Z4336,Z927,Z927⟩,⟨Z1791,Z5545,Z1791,Z1791⟩,⟨(R u49 Z2490 49),Z6588,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3326,(R (R Z7680 u24 24) u88 88),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3393,Z7720,(R u65 Z27 65)⟩,⟨(R u84 Z1017 84),(R Z4558 u103 103),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1829,(R Z5605 u124 124),Z1829,Z1829⟩,⟨(R u49 Z2523 49),Z6666,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3619,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1198 u88 88),(R Z4868 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1998,(R Z5792 u103 103),Z1998,Z1998⟩,⟨(R u113 Z2713 113),(R (R Z6971 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3811,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1406,(R (R (R Z4994 u12 12) u76 76) u103 103),Z1406,Z1406⟩,⟨Z2184,Z6142,Z2184,Z2184⟩,⟨(R u128 Z2877 128),(R (R (R Z7230 u24 24) u88 88) u104 104),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R Z4079 u12 12) u76 76),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨Z1606,Z5271,Z1606,Z1606⟩,⟨(R u109 Z2314 109),(R (R Z6458 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3062,(R (R Z7576 u24 24) u88 88),Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3458,Z7756,(R u1 Z44 1)⟩,⟨(R u29 Z1044 29),(R Z4632 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1854,(R Z5651 u124 124),Z1854,Z1854⟩,⟨(R u113 Z2555 113),Z6766,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u14 Z255 14),Z3671,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1317,(R (R Z4927 u12 12) u76 76),Z1317,Z1317⟩,⟨Z2042,(R Z5854 u124 124),Z2042,Z2042⟩,⟨Z2764,(R Z7045 u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z414 1),Z3855,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u84 Z1444 84),(R (R Z5012 u12 12) u76 76),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2217,Z6244,Z2217,Z2217⟩,⟨(R u62 Z2953 62),(R (R Z7308 u24 24) u88 88),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u80 Z812 80),(R (R Z4096 u12 12) u76 76),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5450,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2360 109),Z6496,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3211,(R (R Z7645 u24 24) u88 88),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3503,(R Z7798 u104 104),(R u1 Z91 1)⟩,⟨(R (R Z1117 u24 24) u30 30),(R (R Z4744 u12 12) u76 76),(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨(R u109 Z1906 109),Z5689,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2602 113),(R (R Z6825 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z289,Z3718,Z289,Z289⟩,⟨Z1349,(R (R Z4959 u12 12) u76 76),Z1349,Z1349⟩,⟨(R u45 Z2084 45),Z6008,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2797,(R (R Z7113 u24 24) u88 88),Z2797,Z2797⟩⟩,⟨⟨(R u14 Z478 14),Z3882,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1493 93),(R (R (R Z5030 u12 12) u76 76) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2240,Z6288,Z2240,Z2240⟩,⟨(R (R Z2998 u124 124) u126 126),Z7357,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4117 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1761,(R Z5500 u124 124),Z1761,Z1761⟩,⟨(R u109 Z2420 109),Z6552,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u128 (R (R Z3313 u124 124) u126 126) 128),(R (R (R Z7664 u24 24) u88 88) u104 104),(R u128 (R (R Z3313 u124 124) u126 126) 128),(R u128 (R (R Z3313 u124 124) u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3572,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1167,Z4820,Z1167,Z1167⟩,⟨Z1968,(R Z5751 u124 124),Z1968,Z1968⟩,⟨(R Z2650 u20 20),(R Z6856 u104 104),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z318,Z3759,Z318,Z318⟩,⟨Z1375,(R (R (R Z4976 u12 12) u76 76) u124 124),Z1375,Z1375⟩,⟨Z2152,(R Z6070 u104 104),Z2152,Z2152⟩,⟨(R Z2836 u103 103),Z7143,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z550,(R (R Z4054 u12 12) u76 76),Z550,Z550⟩,⟨(R u29 Z1564 29),(R (R Z5050 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2266 u12 12),Z6414,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3041,(R (R Z7502 u24 24) u88 88),Z3041,Z3041⟩⟩,⟨⟨Z953,Z4382,Z953,Z953⟩,⟨(R Z1812 u103 103),Z5558,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2506 113),(R Z6602 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3333,Z7690,Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3351,(R Z7705 u104 104),(R u1 Z9 1)⟩,⟨(R Z960 u20 20),Z4466,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1818,(R Z5569 u124 124),Z1818,Z1818⟩,⟨(R u113 Z2511 113),(R Z6616 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z163 u12 12),Z3581,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1173 u24 24),Z4834,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z1973 u104 104),(R (R Z5765 u103 103) u124 124),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2660,Z6863,Z2660,Z2660⟩⟩,⟨⟨Z329,Z3765,Z329,Z329⟩,⟨Z1383,(R (R Z4982 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2170,Z6096,Z2170,Z2170⟩,⟨Z2841,(R Z7149 u104 104),Z2841,Z2841⟩⟩,⟨⟨Z557,(R (R Z4065 u12 12) u76 76),Z557,Z557⟩,⟨(R u29 Z1569 29),Z5230,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2273,Z6424,Z2273,Z2273⟩,⟨(R Z3046 u124 124),(R (R Z7507 u24 24) u88 88),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3413,Z7739,(R u65 Z32 65)⟩,⟨(R u84 Z1025 84),(R Z4578 u124 124),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1834,(R Z5614 u124 124),Z1834,Z1834⟩,⟨(R u49 Z2528 49),Z6702,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3637,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u29 Z1266 29),(R (R Z4880 u103 103) u124 124),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2031,(R Z5819 u103 103),Z2031,Z2031⟩,⟨Z2734,(R (R Z6978 u24 24) u88 88),Z2734,Z2734⟩⟩,⟨⟨Z366,Z3825,Z366,Z366⟩,⟨Z1411,(R (R (R Z4999 u12 12) u76 76) u124 124),Z1411,Z1411⟩,⟨Z2189,(R (R Z6186 u24 24) u88 88),Z2189,Z2189⟩,⟨(R u49 Z2907 49),(R (R Z7235 u24 24) u88 88),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z4085 u12 12) u76 76),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R (R Z5289 u103 103) u124 124),(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u109 Z2319 109),(R (R Z6468 u24 24) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3073 u64 64),(R Z7607 u104 104),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3465,(R Z7772 u104 104),(R u65 Z65 65)⟩,⟨(R u93 Z1077 93),(R Z4726 u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1865 u104 104),(R Z5664 u103 103),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2575,Z6801,Z2575,Z2575⟩⟩,⟨⟨Z263,Z3680,Z263,Z263⟩,⟨(R Z1329 u30 30),(R (R Z4932 u12 12) u76 76),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2047,(R (R Z5982 u24 24) u88 88),Z2047,Z2047⟩,⟨Z2779,Z7085,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z440 65),Z3866,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1477 29),(R (R Z5017 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2225,Z6258,Z2225,Z2225⟩,⟨(R u62 Z2963 62),(R (R Z7332 u24 24) u88 88),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R Z4102 u12 12) u76 76),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨Z1734,Z5464,Z1734,Z1734⟩,⟨(R u45 Z2385 45),Z6518,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3237 u61 61),(R (R (R Z7652 u24 24) u88 88) u104 104),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3524,(R Z7804 u104 104),(R u1 Z102 1)⟩,⟨Z1139,(R (R Z4750 u12 12) u76 76),Z1139,Z1139⟩,⟨Z1936,(R Z5699 u124 124),Z1936,Z1936⟩,⟨(R u113 Z2613 113),Z6837,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3729,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1355,(R (R Z4965 u12 12) u76 76),Z1355,Z1355⟩,⟨(R u109 Z2115 109),Z6034,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2807,Z7119,Z2807,Z2807⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z3899 u12 12) u76 76),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 Z1498 93),(R (R Z5036 u12 12) u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2245,Z6360,Z2245,Z2245⟩,⟨Z3005,(R Z7372 u104 104),Z3005,Z3005⟩⟩,⟨⟨(R u84 Z920 84),Z4215,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1774,Z5526,Z1774,Z1774⟩,⟨(R (R Z2457 u16 16) u46 46),(R Z6572 u104 104),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3318,(R (R Z7670 u24 24) u88 88),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3357,(R Z7709 u104 104),(R u65 Z20 65)⟩,⟨(R u84 Z969 84),Z4492,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1822,(R Z5581 u124 124),Z1822,Z1822⟩,⟨(R u113 Z2515 113),(R Z6624 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3595,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1191,(R Z4846 u124 124),Z1191,Z1191⟩,⟨Z1980,(R Z5776 u124 124),Z1980,Z1980⟩,⟨(R u84 Z2667 84),Z6872,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z340,Z3774,Z340,Z340⟩,⟨Z1395,(R (R Z4986 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2177,Z6114,Z2177,Z2177⟩,⟨(R Z2861 u64 64),Z7154,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4070 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1583 93),Z5249,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6440,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z3050 u124 124),Z7528,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3424,(R Z7744 u104 104),(R u1 Z37 1)⟩,⟨(R u84 Z1035 84),(R Z4591 u103 103),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1838,Z5624,Z1838,Z1838⟩,⟨(R u49 Z2532 49),(R Z6723 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3644,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1286 93),(R Z4898 u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2035,(R Z5827 u103 103),Z2035,Z2035⟩,⟨(R u62 Z2748 62),Z6990,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z380,Z3830,Z380,Z380⟩,⟨Z1417,(R (R (R Z5004 u12 12) u76 76) u103 103),Z1417,Z1417⟩,⟨Z2199,(R Z6204 u104 104),Z2199,Z2199⟩,⟨(R u113 Z2928 113),Z7245,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z750 u13 13),(R (R (R Z4089 u12 12) u76 76) u103 103),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5306,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u109 Z2323 109),(R (R Z6476 u24 24) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7634 u24 24) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3491,Z7778,(R u65 Z69 65)⟩,⟨Z1091,(R (R Z4737 u12 12) u76 76),Z1091,Z1091⟩,⟨(R Z1869 u104 104),Z5668,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u49 Z2579 49),(R (R Z6818 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u14 Z267 14),Z3691,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1341,(R (R Z4952 u12 12) u76 76),Z1341,Z1341⟩,⟨Z2051,Z5992,Z2051,Z2051⟩,⟨(R Z2784 u126 126),Z7092,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u65 Z452 65),Z3875,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1486 93),(R (R Z5022 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2232,Z6266,Z2232,Z2232⟩,⟨Z2982,(R (R Z7336 u24 24) u88 88),Z2982,Z2982⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4106 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1750,(R Z5470 u124 124),Z1750,Z1750⟩,⟨(R u45 Z2395 45),Z6534,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3263,(R (R Z7656 u24 24) u88 88),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3533,(R Z7809 u104 104),(R u65 Z116 65)⟩,⟨(R Z1144 u88 88),Z4773,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1945 u46 46),Z5713,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u113 Z2617 113),Z6843,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z303,Z3735,Z303,Z303⟩,⟨Z1359,(R (R Z4969 u12 12) u76 76),Z1359,Z1359⟩,⟨(R u109 Z2128 109),Z6046,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2818,(R Z7129 u104 104),Z2818,Z2818⟩⟩,⟨⟨Z512,Z3994,Z512,Z512⟩,⟨(R u93 Z1531 93),(R (R Z5041 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2253,Z6376,Z2253,Z2253⟩,⟨Z3012,Z7386,Z3012,Z3012⟩⟩,⟨⟨(R u84 Z924 84),Z4250,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1787,(R Z5539 u124 124),Z1787,Z1787⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6580,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3323,(R (R Z7675 u24 24) u88 88),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3382,Z7716,(R u65 Z24 65)⟩,⟨Z979,Z4510,Z979,Z979⟩,⟨Z1826,Z5592,Z1826,Z1826⟩,⟨(R u113 Z2519 113),Z6644,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3616,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1195 u88 88),Z4863,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1990,(R Z5783 u124 124),Z1990,Z1990⟩,⟨(R u49 Z2682 49),Z6907,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z349 u103 103),Z3799,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1402,(R (R Z4991 u12 12) u76 76),Z1402,Z1402⟩,⟨Z2181,Z6132,Z2181,Z2181⟩,⟨Z2867,(R (R Z7215 u24 24) u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4075 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1593 93),Z5263,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2306 45),(R (R Z6452 u24 24) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3056,(R (R Z7569 u24 24) u88 88),Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3452,Z7749,(R u1 Z41 1)⟩,⟨(R (R u84 Z1040 84) u88 88),(R Z4625 u103 103),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1848,Z5633,Z1848,Z1848⟩,⟨(R u113 Z2552 113),Z6743,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z247,Z3651,Z247,Z247⟩,⟨(R u93 Z1299 93),(R (R Z4924 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2039,(R Z5844 u124 124),Z2039,Z2039⟩,⟨(R u62 Z2754 62),Z7025,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3848,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R (R Z1439 u12 12) u20 20),(R (R Z5008 u12 12) u76 76),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨Z2210,Z6228,Z2210,Z2210⟩,⟨Z2942,Z7275,Z2942,Z2942⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4093 u12 12) u76 76),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5436,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2328 109),(R (R Z6484 u24 24) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R (R Z7641 u24 24) u88 88),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3498,Z7785,Z88⟩,⟨Z1105,(R (R Z4741 u12 12) u76 76),Z1105,Z1105⟩,⟨(R u45 Z1885 45),(R Z5682 u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u49 Z2589 49),(R (R Z6822 u24 24) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z283,Z3710,Z283,Z283⟩,⟨Z1346,(R (R Z4956 u12 12) u76 76),Z1346,Z1346⟩,⟨Z2055,Z6002,Z2055,Z2055⟩,⟨Z2794,(R (R (R Z7110 u24 24) u88 88) u104 104),Z2794,Z2794⟩⟩,⟨⟨(R u14 Z466 14),Z3879,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1490 93),(R (R (R Z5026 u12 12) u76 76) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2237,Z6280,Z2237,Z2237⟩,⟨(R (R Z2995 u124 124) u126 126),Z7346,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4110 u12 12) u76 76) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1756,(R Z5484 u103 103),Z1756,Z1756⟩,⟨(R u109 Z2409 109),Z6542,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u128 Z3310 128),(R (R (R Z7661 u24 24) u88 88) u104 104),(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3564,Z7823,(R u65 Z126 65)⟩,⟨Z1148,(R Z4810 u124 124),Z1148,Z1148⟩,⟨Z1957,Z5733,Z1957,Z1957⟩,⟨Z2639,Z6850,Z2639,Z2639⟩⟩,⟨⟨Z314,Z3741,Z314,Z314⟩,⟨Z1369,(R (R Z4973 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2146,Z6062,Z2146,Z2146⟩,⟨Z2831,Z7138,Z2831,Z2831⟩⟩,⟨⟨Z530,(R Z4018 u103 103),Z530,Z530⟩,⟨(R u29 Z1555 29),(R (R Z5046 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2263,(R (R Z6404 u24 24) u88 88),Z2263,Z2263⟩,⟨Z3023,Z7498,Z3023,Z3023⟩⟩,⟨⟨Z929,Z4346,Z929,Z929⟩,⟨Z1799,Z5547,Z1799,Z1799⟩,⟨(R u49 Z2492 49),Z6592,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3327,(R (R Z7682 u24 24) u88 88),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3395,Z7721,(R u65 Z28 65)⟩,⟨(R u84 Z1018 84),(R Z4559 u103 103),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1830,Z5608,Z1830,Z1830⟩,⟨(R u49 Z2524 49),Z6668,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z194,Z3620,Z194,Z194⟩,⟨(R Z1199 u88 88),Z4872,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1999,(R (R Z5793 u103 103) u124 124),Z1999,Z1999⟩,⟨(R u113 Z2714 113),(R (R Z6972 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z353,Z3813,Z353,Z353⟩,⟨Z1407,(R (R Z4995 u12 12) u76 76),Z1407,Z1407⟩,⟨Z2185,Z6156,Z2185,Z2185⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z7231 u24 24) u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R (R Z4081 u12 12) u76 76),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u30 30),Z5273,(R (R (R Z1627 u16 16) u24 24) u30 30),(R (R (R Z1627 u16 16) u24 24) u30 30)⟩,⟨(R u109 Z2315 109),(R (R Z6460 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3066,(R Z7589 u104 104),Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3460,Z7757,(R u1 Z45 1)⟩,⟨(R u29 Z1057 29),(R Z4662 u124 124),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1858,Z5653,Z1858,Z1858⟩,⟨(R u113 Z2556 113),Z6770,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3672,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1321,(R (R Z4928 u12 12) u76 76),Z1321,Z1321⟩,⟨Z2043,Z5856,Z2043,Z2043⟩,⟨Z2770,Z7054,Z2770,Z2770⟩⟩,⟨⟨(R u1 Z415 1),Z3857,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u84 Z1450 84),(R (R (R Z5013 u12 12) u76 76) u103 103),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2219,(R (R Z6246 u24 24) u88 88),Z2219,Z2219⟩,⟨(R u62 Z2957 62),Z7310,(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4097 u12 12) u76 76),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5454,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2381 u78 78) u126 126),Z6500,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7646 u24 24) u88 88),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3505,(R Z7799 u104 104),(R u1 Z92 1)⟩,⟨(R (R Z1119 u24 24) u30 30),(R (R Z4745 u12 12) u76 76),(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨(R u109 Z1917 109),Z5693,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2603 113),(R (R Z6826 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z292,Z3719,Z292,Z292⟩,⟨Z1350,(R (R Z4960 u12 12) u76 76),Z1350,Z1350⟩,⟨(R u45 Z2095 45),Z6012,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2801,(R (R Z7114 u24 24) u88 88),Z2801,Z2801⟩⟩,⟨⟨(R Z483 u12 12),Z3883,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1494 93),(R (R (R Z5031 u12 12) u76 76) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2241,Z6350,Z2241,Z2241⟩,⟨Z2999,(R Z7362 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z883,(R (R Z4118 u12 12) u76 76),Z883,Z883⟩,⟨Z1762,(R Z5507 u124 124),Z1762,Z1762⟩,⟨(R u109 Z2421 109),Z6556,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u128 (R Z3314 u126 126) 128),(R (R (R Z7665 u24 24) u88 88) u104 104),(R u128 (R Z3314 u126 126) 128),(R u128 (R Z3314 u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3574,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1169 u24 24),(R Z4823 u124 124),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1969,(R Z5753 u103 103),Z1969,Z1969⟩,⟨(R Z2651 u20 20),(R Z6857 u104 104),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z320,Z3761,Z320,Z320⟩,⟨Z1376,(R (R Z4978 u12 12) u76 76),Z1376,Z1376⟩,⟨Z2156,(R Z6072 u104 104),Z2156,Z2156⟩,⟨(R Z2837 u103 103),(R Z7145 u104 104),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z551,(R (R Z4055 u12 12) u76 76),Z551,Z551⟩,⟨(R u29 Z1565 29),(R (R (R Z5051 u12 12) u76 76) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2267 u12 12),Z6416,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3042,(R (R Z7503 u24 24) u88 88),Z3042,Z3042⟩⟩,⟨⟨Z954,(R Z4390 u103 103),Z954,Z954⟩,⟨(R Z1813 u103 103),(R Z5560 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2507 113),(R Z6604 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3335,(R Z7697 u104 104),Z3335,Z3335⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41839 ok41839)
